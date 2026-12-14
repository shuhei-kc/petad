// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 478 (shuhei-kc)
//
// docs/proofs/fast-ref-equivalence.md の検査 L。証明の補題ごとに、途中の状態を3通りで突き合わせる。
//   (1) Ref  : solver/upstream/peta_shock_solver.h に読み出しの行だけを足した写し（instrument.py が作る）
//   (2) Fast : src/petad_fast_solver.h に読み出しの行だけを足した写し
//   (3) 仕様 : このファイルにある、定義をそのまま書いた遅い計算（到達可能性の閉包、不動点の素朴な反復）
// 写しが元と同じ結果を返すことも、毎回、元のファイルをそのまま使った結果と比べて確かめる。
//
//   lemmas enum N MAXDEG PALETTE [THREADS] [MINDEG]   小さいグラフの全数列挙（enumerate.cpp と同じ列挙）
//   lemmas random SHAPE CASES SEED MAXN [THREADS]     乱数。SHAPE は mixed / check / chain
//   lemmas designed                                   手で作ったグラフ（証明の中で例として使うもの）
// 食い違いがあれば、最初の1件を lemmas_fail.txt に書き出し、終了コード 1 を返す。
#include <algorithm>
#include <atomic>
#include <chrono>
#include <climits>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <limits>
#include <map>
#include <mutex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>

// ---- 元のファイル（1文字も変えていないもの）
#include "peta_shock_solver.h"
#include "solve_pipeline.h"
#ifdef PROOF_FAST_HEADER
#include PROOF_FAST_HEADER // 検査が誤りを見つけられることを確かめるときに、わざと壊した Fast を渡す（mutants.py）
#else
#include "petad_fast_solver.h"
#endif

// ---- 読み出し先。PROOF_... は引数を写し取るだけで、solver の状態には触らない。
namespace proof {
using petad::Index;
struct Avoid { bool seen = false; std::vector<Index> active; std::vector<uint8_t> reached; };
struct Event { Index v; int level; Index j; }; // 状態 v に、閾値 level で、手 j を選んで値を付けた
struct Rec {
	// Ref
	bool r_cores_seen = false; std::vector<Index> r_cores[2];
	bool r_positive_seen = false; std::vector<int> r_a_value, r_b_value; std::vector<Index> r_a_choice, r_b_choice;
	std::vector<Event> r_admit[2];                         // positive(π) が値を付けた順
	Avoid r_avoid[2];
	std::vector<std::pair<Index, Index>> r_avoid_order[2]; // avoid_checks(π) が到達済みにした順（状態、記録した手）
	bool r_filled_seen = false; std::vector<int> r_values; std::vector<Index> r_policy_filled;
	bool r_distance_seen = false; std::vector<Index> r_distance;
	bool r_depth_seen = false; std::vector<Index> r_policy_depth;
	bool r_fallback = false;
	std::vector<uint8_t> r_restricted_raw, r_restricted; std::vector<Index> r_policy_reverted;
	// Fast
	bool f_cores_seen = false; std::vector<Index> f_cores[2];
	bool f_positive_seen = false; std::vector<int16_t> f_value; std::vector<Index> f_choice;
	std::vector<Index> f_admit;                            // positive0 のキューから出た順（値を付けた順と同じ）
	Avoid f_avoid;
	bool f_filled_seen = false; std::vector<int16_t> f_val; std::vector<Index> f_policy_filled;
	bool f_distance_seen = false; std::vector<Index> f_dist_raw;
	bool f_depth_seen = false; std::vector<Index> f_policy_depth, f_dist, f_roots; bool f_dist_exact_depth = false, f_ok = false;
	bool f_fallback = false; std::vector<uint8_t> f_fallback_restricted;
	bool f_signed_seen = false; std::vector<Index> f_policy_signed; bool f_dist_exact_signed = false;
	bool f_ties_seen = false; std::vector<uint8_t> f_ties_restricted; std::vector<uint16_t> f_depth; std::vector<Index> f_roots_ties; bool f_dist_exact_ties = false;
};
thread_local Rec rec;
} // namespace proof

#define PROOF_REF_CORES(C0_, C1_) { auto& R_ = ::proof::rec; R_.r_cores_seen = true; R_.r_cores[0] = (C0_); R_.r_cores[1] = (C1_); }
#define PROOF_REF_POSITIVE(AV_, AC_, BV_, BC_) { auto& R_ = ::proof::rec; R_.r_positive_seen = true; R_.r_a_value = (AV_); R_.r_a_choice = (AC_); R_.r_b_value = (BV_); R_.r_b_choice = (BC_); }
#define PROOF_REF_ADMIT(P_, V_, LEVEL_, J_) { ::proof::rec.r_admit[P_].push_back(::proof::Event{(V_), (LEVEL_), (J_)}); }
#define PROOF_REF_AVOID_REACH(P_, V_, J_) { ::proof::rec.r_avoid_order[P_].emplace_back((V_), (J_)); }
#define PROOF_REF_AVOID(P_, ACT_, RCH_) { auto& A_ = ::proof::rec.r_avoid[P_]; A_.seen = true; A_.active = (ACT_); A_.reached = (RCH_); }
#define PROOF_REF_FILLED(VAL_, POL_) { auto& R_ = ::proof::rec; R_.r_filled_seen = true; R_.r_values = (VAL_); R_.r_policy_filled = (POL_); }
#define PROOF_REF_DISTANCE(DIST_) { auto& R_ = ::proof::rec; R_.r_distance_seen = true; R_.r_distance = (DIST_); }
#define PROOF_REF_DEPTH_POLICY(POL_) { auto& R_ = ::proof::rec; R_.r_depth_seen = true; R_.r_policy_depth = (POL_); }
#define PROOF_REF_FALLBACK() { ::proof::rec.r_fallback = true; }
#define PROOF_REF_RESTRICTED_RAW(RES_) { ::proof::rec.r_restricted_raw = (RES_); }
#define PROOF_REF_REVERTED(RES_, POL_) { auto& R_ = ::proof::rec; R_.r_restricted = (RES_); R_.r_policy_reverted = (POL_); }

#define PROOF_FAST_CORES(C0_, C1_) { auto& R_ = ::proof::rec; R_.f_cores_seen = true; R_.f_cores[0] = (C0_); R_.f_cores[1] = (C1_); }
// Fifo を使うのは positive0 と距離の計算の 2 か所。positive0 が終わるまでの分だけを記録する。
#define PROOF_FAST_POP(V_) { auto& R_ = ::proof::rec; if (!R_.f_positive_seen) R_.f_admit.push_back(V_); }
#define PROOF_FAST_POSITIVE(VAL_, CH_) { auto& R_ = ::proof::rec; R_.f_positive_seen = true; R_.f_value = (VAL_); R_.f_choice = (CH_); }
#define PROOF_FAST_AVOID(ACT_, RCH_) { auto& A_ = ::proof::rec.f_avoid; A_.seen = true; A_.active = (ACT_); A_.reached = (RCH_); }
#define PROOF_FAST_FILLED(VAL_, POL_) { auto& R_ = ::proof::rec; R_.f_filled_seen = true; R_.f_val = (VAL_); R_.f_policy_filled = (POL_); }
#define PROOF_FAST_DISTANCE(DIST_) { auto& R_ = ::proof::rec; R_.f_distance_seen = true; R_.f_dist_raw = (DIST_); }
#define PROOF_FAST_DEPTH_POLICY(POL_, DIST_, ROOTS_, EXACT_, OK_) { auto& R_ = ::proof::rec; R_.f_depth_seen = true; R_.f_policy_depth = (POL_); R_.f_dist = (DIST_); R_.f_roots = (ROOTS_); R_.f_dist_exact_depth = (EXACT_); R_.f_ok = (OK_); }
#define PROOF_FAST_FALLBACK(RES_) { auto& R_ = ::proof::rec; R_.f_fallback = true; R_.f_fallback_restricted = (RES_); }
#define PROOF_FAST_SIGNED_DONE(POL_, EXACT_) { auto& R_ = ::proof::rec; R_.f_signed_seen = true; R_.f_policy_signed = (POL_); R_.f_dist_exact_signed = (EXACT_); }
#define PROOF_FAST_TIES(RES_, DEPTH_, ROOTS_, EXACT_) { auto& R_ = ::proof::rec; R_.f_ties_seen = true; R_.f_ties_restricted = (RES_); R_.f_depth = (DEPTH_); R_.f_roots_ties = (ROOTS_); R_.f_dist_exact_ties = (EXACT_); }

// ---- 読み出しの行を足した写し。名前空間だけを変えて、元のものと同じプログラムに入れる。
#undef PETA_SHOCK_SOLVER_H_INCLUDED
#define PetaRetrograde PetaRetrogradeHooked
#include "hooked_peta_shock_solver.h"
#undef PetaRetrograde
#define petad_fast petad_fast_hooked
#include "hooked_petad_fast_solver.h"
#undef petad_fast

namespace {

using petad::GMove;
using petad::Index;
using petad::NONE;
constexpr int MATE = 32000;
constexpr int DMAX = 9999;
constexpr Index HIGH = 0x80000000u, LEAF_FIRST = 0xfffffffeu;
constexpr Index SPEC_MAX_STATES = 192; // これより大きいグラフでは、仕様との比較（閉包を使うもの）を省く

struct Case {
	std::vector<uint64_t> off;
	std::vector<GMove> g;
	std::vector<uint8_t> checked;
	petad::GraphData data() const {
		static const GMove none{};
		return {checked.size(), off.data(), g.empty() ? &none : g.data(), checked.data()};
	}
};

// 状態（局面 × 手番）から見たグラフ。solve_pipeline.h の PetaGraph とは別に書いてある。
struct View {
	const Case& c;
	Index n() const { return Index(c.checked.size() * 2); }
	Index npos() const { return Index(c.checked.size()); }
	Index deg(Index v) const { return Index(c.off[v / 2 + 1] - c.off[v / 2]); }
	const GMove& mv(Index v, Index j) const { return c.g[c.off[v / 2] + j]; }
	bool leaf(Index v, Index j) const { return mv(v, j).leaf != 0; }
	Index child(Index v, Index j) const { return Index(mv(v, j).data) * 2 + (1 - (v & 1)); }
	int score(Index v, Index j) const { return int(int16_t(uint16_t(mv(v, j).data))); }
	int owner(Index v) const { return int(v & 1); }
	bool checked(Index v) const { return c.checked[v / 2] != 0; }
};

// 長さ1以上の道での到達可能性（Warshall）。get(v,w): v から w へ行ける。get(v,v): v は循環の上にある。
struct Reach {
	Index n; size_t words; std::vector<uint64_t> m;
	template<class Edges> Reach(Index size, Edges edges) : n(size), words((size + 63) / 64), m(size_t(size) * ((size + 63) / 64), 0) {
		for (Index v = 0; v < n; ++v) edges(v, [&](Index w) { m[size_t(v) * words + w / 64] |= uint64_t(1) << (w % 64); });
		for (Index k = 0; k < n; ++k)
			for (Index i = 0; i < n; ++i)
				if (get(i, k)) for (size_t x = 0; x < words; ++x) m[size_t(i) * words + x] |= m[size_t(k) * words + x];
	}
	bool get(Index v, Index w) const { return (m[size_t(v) * words + w / 64] >> (w % 64)) & 1; }
};

// 仕様: 「player の手は王手だけ、相手の手は自由」で作る循環の上にある状態（昇順）。
std::vector<Index> spec_core(const View& g, int player) {
	Reach r(g.n(), [&](Index v, auto add) {
		for (Index j = 0; j < g.deg(v); ++j) {
			if (g.leaf(v, j)) continue;
			const Index w = g.child(v, j);
			if (g.owner(v) != player || g.checked(w)) add(w);
		}
	});
	std::vector<Index> out;
	for (Index v = 0; v < g.n(); ++v) if (r.get(v, v)) out.push_back(v);
	return out;
}

// 仕様: 双方が王手を続ける循環があるか。
bool spec_mutual(const View& g) {
	Reach r(g.n(), [&](Index v, auto add) {
		for (Index j = 0; j < g.deg(v); ++j) if (!g.leaf(v, j) && g.checked(g.child(v, j))) add(g.child(v, j));
	});
	for (Index v = 0; v < g.n(); ++v) if (r.get(v, v)) return true;
	return false;
}

// 仕様: positive(player) の value。順序に依らない定義（閉包と最大安全集合の反復）で求める。
// all_levels なら 32000 から 1 までの全部の閾値を回す（leaf の無い閾値を飛ばしてよいことの確認）。
std::vector<int> spec_positive(const View& g, int player, const std::vector<Index>& opponent_core, bool all_levels) {
	const Index n = g.n();
	std::vector<int> value(n, 0);
	std::vector<uint8_t> level_used(MATE + 1, 0);
	for (Index v = 0; v < n; ++v)
		for (Index j = 0; j < g.deg(v); ++j)
			if (g.leaf(v, j)) { const int s = g.score(v, j); if (s >= -MATE && s <= MATE) level_used[s < 0 ? -s : s] = 1; }
	auto payoff = [&](Index v, Index j) { return g.owner(v) == player ? g.score(v, j) : -g.score(v, j); };
	for (int level = MATE; level > 0; --level) {
		if (!all_levels && level != MATE && !level_used[level]) continue;
		auto good = [&](Index v, Index j) { return g.leaf(v, j) ? payoff(v, j) >= level : value[g.child(v, j)] != 0; };
		for (;;) {
			// 閉包: 自分の手番は良い手が1つあれば入る。相手の手番は全部の手が良ければ入る。
			for (bool changed = true; changed;) {
				changed = false;
				for (Index v = 0; v < n; ++v) {
					if (value[v]) continue;
					bool any = false, all = true;
					for (Index j = 0; j < g.deg(v); ++j) { if (good(v, j)) any = true; else all = false; }
					if (g.owner(v) == player ? any : all) { value[v] = level; changed = true; }
				}
			}
			// 相手の王手循環の中で、条件を満たし続けられる最大の集合。
			std::vector<uint8_t> in(n, 0);
			for (Index v : opponent_core) in[v] = value[v] == 0;
			for (bool changed = true; changed;) {
				changed = false;
				for (Index v : opponent_core) {
					if (!in[v]) continue;
					bool any = false, all = true;
					for (Index j = 0; j < g.deg(v); ++j) {
						bool fine = good(v, j);
						if (!fine && !g.leaf(v, j)) {
							const Index w = g.child(v, j);
							fine = in[w] && (g.owner(v) == player || g.checked(w));
						}
						if (fine) any = true; else all = false;
					}
					if (!(g.owner(v) == player ? any : all)) { in[v] = 0; changed = true; }
				}
			}
			bool added = false;
			for (Index v : opponent_core) if (in[v]) { value[v] = level; added = true; }
			if (!added) break;
		}
	}
	return value;
}

// 仕様: avoid_checks(player) の対象と、出口へ到達できる集合（最小不動点）。
proof::Avoid spec_avoid(const View& g, int player, const std::vector<Index>& core, const std::vector<int>& values) {
	proof::Avoid out;
	std::vector<int> index(g.n(), -1);
	auto own = [&](Index v) { return g.owner(v) == player ? values[v] : -values[v]; };
	for (Index v : core) if (own(v) > -MATE && own(v) <= 0) { index[v] = int(out.active.size()); out.active.push_back(v); }
	out.reached.assign(out.active.size(), 0);
	auto edge_value = [&](Index v, Index j) { return g.leaf(v, j) ? g.score(v, j) : -values[g.child(v, j)]; };
	for (bool changed = true; changed;) {
		changed = false;
		for (size_t i = 0; i < out.active.size(); ++i) {
			if (out.reached[i]) continue;
			const Index v = out.active[i];
			bool any = false, all = true;
			for (Index j = 0; j < g.deg(v); ++j) {
				if (g.owner(v) == player && edge_value(v, j) != values[v]) continue; // 自分は値を保つ手だけ
				bool fine;
				if (g.leaf(v, j)) fine = true;
				else {
					const Index w = g.child(v, j);
					fine = index[w] < 0 || (g.owner(v) == player && !g.checked(w)) || out.reached[size_t(index[w])];
				}
				if (fine) any = true; else all = false;
			}
			if (g.owner(v) == player ? any : all) { out.reached[i] = 1; changed = true; }
		}
	}
	out.seen = true;
	return out;
}

// 仕様: prefer_signed_depth の distance。層ごとの定義で求める（キューの順序を使わない）。
std::vector<Index> spec_distance(const View& g, const std::vector<int>& values) {
	const Index n = g.n();
	std::vector<Index> dist(n, NONE);
	auto vp = [&](Index v, Index j) { return (g.leaf(v, j) ? g.score(v, j) : -values[g.child(v, j)]) == values[v]; };
	for (Index v = 0; v < n; ++v) {
		bool leaf = false, internal = false;
		for (Index j = 0; j < g.deg(v); ++j) if (vp(v, j)) { if (g.leaf(v, j)) leaf = true; else internal = true; }
		if (leaf && (values[v] >= 0 || !internal)) dist[v] = 0;
	}
	for (Index k = 0;; ++k) {
		std::vector<Index> next;
		for (Index v = 0; v < n; ++v) {
			if (dist[v] != NONE) continue;
			bool any_k = false, all_done = true, has_internal = false;
			for (Index j = 0; j < g.deg(v); ++j) {
				if (!vp(v, j) || g.leaf(v, j)) continue;
				has_internal = true;
				const Index d = dist[g.child(v, j)];
				if (d == NONE) all_done = false; else if (d == k) any_k = true;
			}
			// 値が非負: 層 k の子が1つあれば k+1。値が負: 値を保つ内部手の子が全部確定し、最大が k なら k+1。
			if (values[v] >= 0 ? any_k : (has_internal && all_done && any_k)) next.push_back(v);
		}
		if (next.empty()) break;
		for (Index v : next) dist[v] = k + 1;
	}
	return dist;
}

// 仕様: certify_with の後半（player ごと）。(a) 自分の連続王手の循環の上の状態、(b) 正の値の領域で相手が王手でない手を
// 含めて回り続けられる循環。marks は restrict 付きで呼んだときに 1 が立つ状態。
struct Certify { std::vector<Index> cycle_states; bool violation = false; std::vector<uint8_t> marks; };
template<class Permits>
Certify spec_certify(const View& g, int player, const std::vector<Index>& core, const std::vector<int>& values, Permits permits) {
	const Index n = g.n();
	auto own = [&](Index v) { return g.owner(v) == player ? values[v] : -values[v]; };
	auto follows = [&](Index v, Index j) { return g.owner(v) != player || permits(v, j); };
	std::vector<uint8_t> in_core(n, 0);
	for (Index v : core) in_core[v] = 1;
	Certify out;
	out.marks.assign(n, 0);
	Reach a(n, [&](Index v, auto add) {
		if (!in_core[v]) return;
		for (Index j = 0; j < g.deg(v); ++j) {
			if (g.leaf(v, j)) continue;
			const Index w = g.child(v, j);
			if (in_core[w] && follows(v, j) && own(v) > -MATE && own(w) > -MATE && (g.owner(v) != player || g.checked(w))) add(w);
		}
	});
	for (Index v = 0; v < n; ++v)
		if (a.get(v, v)) { out.cycle_states.push_back(v); if (g.owner(v) == player) out.marks[v] = 1; }
	Reach b(n, [&](Index v, auto add) {
		for (Index j = 0; j < g.deg(v); ++j) {
			if (g.leaf(v, j)) continue;
			const Index w = g.child(v, j);
			if (follows(v, j) && own(v) > 0 && own(w) > 0) add(w);
		}
	});
	for (Index v = 0; v < n; ++v) {
		if (g.owner(v) == player || own(v) <= 0) continue;
		for (Index j = 0; j < g.deg(v); ++j) {
			if (g.leaf(v, j)) continue;
			const Index w = g.child(v, j);
			if (own(w) > 0 && !g.checked(w) && b.get(v, w) && b.get(w, v)) {
				out.violation = true;
				for (Index u = 0; u < n; ++u)
					if (g.owner(u) == player && b.get(v, u) && b.get(u, v)) out.marks[u] = 1;
			}
		}
	}
	return out;
}

// 局面単位のグラフ（値が 0 でない局面、値を保つ内部手、勝ち側は permits の手だけ）から roots を除くと循環が残らないか。
template<class Permits>
bool acyclic_without_roots(const Case& c, const std::vector<int>& val, const std::vector<Index>& roots, Permits permits) {
	const Index n = Index(c.checked.size());
	std::vector<uint8_t> state(n, 0); // 0 未訪問, 1 探索中, 2 完了
	for (Index r : roots) state[r] = 2;
	std::vector<std::pair<Index, Index>> dfs;
	for (Index root = 0; root < n; ++root) {
		if (state[root] || val[root] == 0) continue;
		state[root] = 1;
		dfs.emplace_back(root, 0);
		while (!dfs.empty()) {
			const Index p = dfs.back().first;
			const Index j = dfs.back().second;
			if (j == Index(c.off[p + 1] - c.off[p])) { state[p] = 2; dfs.pop_back(); continue; }
			++dfs.back().second;
			const GMove& m = c.g[c.off[p] + j];
			if (m.leaf || val[p] != -val[m.data]) continue;
			if (val[p] > 0 && !permits(p, j)) continue;
			const Index q = Index(m.data);
			if (state[q] == 1) return false;
			if (state[q] == 0) { state[q] = 1; dfs.emplace_back(q, 0); }
		}
	}
	return true;
}

// 仕様: 方策を辿った道の長さ（leaf に着くまでの内部手の数）。循環に入るなら無限（NONE）。
std::vector<Index> spec_path_length(const Case& c, const std::vector<Index>& policy) {
	const Index n = Index(c.checked.size());
	std::vector<Index> len(n, 0);
	std::vector<uint8_t> state(n, 0);
	std::vector<Index> path;
	for (Index root = 0; root < n; ++root) {
		if (state[root]) continue;
		path.clear();
		Index v = root;
		bool infinite = false, at_leaf = false;
		Index base = 0;
		for (;;) {
			if (state[v] == 1) { infinite = true; break; }
			if (state[v] == 2) { if (len[v] == NONE) infinite = true; else base = len[v] + 1; break; }
			state[v] = 1;
			path.push_back(v);
			const GMove& m = c.g[c.off[v] + policy[v]];
			if (m.leaf) { at_leaf = true; break; }
			v = Index(m.data);
		}
		// path の最後から順に確定する。leaf で終わったなら最後の局面が 0。
		Index value = at_leaf ? 0 : base;
		for (size_t i = path.size(); i-- > 0;) {
			if (infinite) len[path[i]] = NONE;
			else { len[path[i]] = value; ++value; }
			state[path[i]] = 2;
		}
	}
	return len;
}

struct Result { std::string error; petad::SolveOutput out; };
template<class F> Result run(F f, const petad::PetaGraph& g) {
	Result r;
	try { f(g, r.out); } catch (const std::exception& e) { r.error = e.what(); if (r.error.empty()) r.error = "(empty)"; }
	return r;
}
std::string same_result(const Result& a, const Result& b) {
	if (a.error != b.error) return "error \"" + a.error + "\" vs \"" + b.error + "\"";
	return a.error.empty() ? petad::compare_outputs(a.out, b.out) : std::string();
}

struct Stats {
	unsigned long long cases = 0, solved = 0, spec_checked = 0, all_levels_checked = 0;
	unsigned long long with_core = 0, both_states_in_core = 0, avoid_order_differs = 0;
	unsigned long long fallback = 0, restricted = 0, saturated = 0, roots_used = 0, rootless_after_fallback = 0;
	std::map<std::string, unsigned long long> errors;
	void add(const Stats& o) {
		cases += o.cases; solved += o.solved; spec_checked += o.spec_checked; all_levels_checked += o.all_levels_checked;
		with_core += o.with_core; both_states_in_core += o.both_states_in_core; avoid_order_differs += o.avoid_order_differs;
		fallback += o.fallback; restricted += o.restricted; saturated += o.saturated; roots_used += o.roots_used;
		rootless_after_fallback += o.rootless_after_fallback;
		for (const auto& e : o.errors) errors[e.first] += e.second;
	}
};

#define CHECK(cond, what) do { if (!(cond)) return std::string(what); } while (0)

// 1件を調べる。問題がなければ空文字列。
std::string check_case(const Case& c, Stats& st, unsigned long long serial) {
	using RefSolver = YaneuraOu::Book::PetaRetrograde::Solver<petad::PetaGraph>;
	const petad::GraphData data = c.data();
	const petad::PetaGraph graph(data);
	const View g{c};
	const Index n = g.n(), np = g.npos();
	auto& R = proof::rec;

	// E: 元のファイルどうし。
	const Result ref = run([](const petad::PetaGraph& x, petad::SolveOutput& o) { petad::solve_reference<YaneuraOu::Book::PetaRetrograde::Solver>(x, o); }, graph);
	const Result fast = run([](const petad::PetaGraph& x, petad::SolveOutput& o) { petad_fast::solve(x, o); }, graph);
	{ const std::string why = same_result(ref, fast); if (!why.empty()) return "E: Ref と Fast: " + why; }
	(void)sizeof(RefSolver);

	// 写しは元と同じ結果を返すか（読み出しの行が動作を変えていないこと）。
	R = proof::Rec();
	const Result ref_h = run([](const petad::PetaGraph& x, petad::SolveOutput& o) { petad::solve_reference<YaneuraOu::Book::PetaRetrogradeHooked::Solver>(x, o); }, graph);
	const Result fast_h = run([](const petad::PetaGraph& x, petad::SolveOutput& o) { petad_fast_hooked::solve(x, o); }, graph);
	{ const std::string why = same_result(ref, ref_h); if (!why.empty()) return "写しの Ref が元と違う: " + why; }
	{ const std::string why = same_result(fast, fast_h); if (!why.empty()) return "写しの Fast が元と違う: " + why; }

	++st.cases;
	if (!ref.error.empty()) ++st.errors[ref.error]; else ++st.solved;
	const bool spec = n <= SPEC_MAX_STATES;
	if (spec) ++st.spec_checked;

	// L0: 起こり得るエラーは5種類だけ（certify 由来のエラーは起きない）。
	static const char* const EXPECTED[] = {
		"peta_shock: Position without moves", "peta_shock: Leaf value outside [-32000,32000]",
		"peta_shock: Mutual continuous-check cycle is not supported; no book written",
		"peta_shock: Conflicting positive guarantees", "peta_shock: Cannot interrupt own checks at the computed value"};
	if (!ref.error.empty()) {
		bool known = false;
		for (const char* e : EXPECTED) known = known || ref.error == e;
		CHECK(known, "L0: 想定外のエラー: " + ref.error);
	}
	// 命題 S1・S2（§4.17）: Conflicting と Cannot interrupt は起きない。起きたら命題の反例なので、そのグラフを書き出して止まる。
	// （下の L6・L7 には、この 2 つが起きた場合の Ref と Fast の一致を見る行が残っているが、ここを通る限り実行されない。）
	CHECK(ref.error != EXPECTED[3], "S1: Conflicting positive guarantees が起きた（命題 S1 の反例）");
	CHECK(ref.error != EXPECTED[4], "S2: Cannot interrupt own checks が起きた（命題 S2 の反例）");

	// L1: 入力検査（最初に見つかる誤りと文言）。
	std::string scan_error;
	for (Index p = 0; p < np && scan_error.empty(); ++p) {
		if (c.off[p] == c.off[p + 1]) { scan_error = EXPECTED[0]; break; }
		for (uint64_t x = c.off[p]; x < c.off[p + 1]; ++x)
			if (c.g[x].leaf) { const int s = int(int16_t(uint16_t(c.g[x].data))); if (s < -MATE || s > MATE) { scan_error = EXPECTED[1]; break; } }
	}
	if (!scan_error.empty()) {
		CHECK(ref.error == scan_error, "L1: 入力検査のエラーが仕様と違う");
		CHECK(!R.r_cores_seen && !R.f_cores_seen, "L1: 入力検査で失敗したのに先へ進んでいる");
		return std::string();
	}
	CHECK(ref.error != EXPECTED[0] && ref.error != EXPECTED[1], "L1: 入力は正しいのに入力検査のエラー");

	// L3: 相互王手。
	if (spec) CHECK(spec_mutual(g) == (ref.error == EXPECTED[2]), "L3: 相互王手の判定が仕様と違う");
	if (ref.error == EXPECTED[2]) { CHECK(!R.r_cores_seen && !R.f_cores_seen, "L3: 相互王手で失敗したのに先へ進んでいる"); return std::string(); }

	// L4: cores。
	CHECK(R.r_cores_seen && R.f_cores_seen, "L4: cores まで進んでいない");
	for (int p = 0; p < 2; ++p) CHECK(R.r_cores[p] == R.f_cores[p], "L4: cores が Ref と Fast で違う");
	{
		std::vector<Index> image = R.r_cores[0];
		for (Index& v : image) v ^= 1;
		std::sort(image.begin(), image.end());
		CHECK(image == R.r_cores[1], "L4: cores[1] が cores[0] の φ 像でない");
		if (spec) for (int p = 0; p < 2; ++p) CHECK(spec_core(g, p) == R.r_cores[p], "L4: cores が仕様と違う");
	}
	bool both = false;
	for (size_t i = 0; i + 1 < R.r_cores[0].size(); ++i) both = both || (R.r_cores[0][i] ^ 1) == R.r_cores[0][i + 1];
	if (!R.r_cores[0].empty()) ++st.with_core;
	if (both) ++st.both_states_in_core;

	// L5: positive。
	CHECK(R.r_positive_seen && R.f_positive_seen, "L5: positive まで進んでいない");
	CHECK(R.r_a_value.size() == n && R.f_value.size() == n && R.f_choice.size() == np, "L5: 配列の大きさ");
	bool conflict = false;
	for (Index v = 0; v < n; ++v) {
		CHECK(R.r_a_value[v] == int(R.f_value[v]), "L5: a.value が Ref と Fast で違う");
		CHECK(R.r_b_value[v] == R.r_a_value[v ^ 1], "L5: b.value が a.value の φ 像でない");
		CHECK(R.r_a_value[v] >= 0 && R.r_a_value[v] <= MATE, "L5: value の範囲");
		conflict = conflict || (R.r_a_value[v] && R.r_b_value[v]);
		if (v & 1) { CHECK(R.r_a_choice[v] == NONE, "L5: 相手番の状態に choice がある"); continue; }
		const Index fc = R.f_choice[v / 2];
		if (R.r_a_value[v] == 0) { CHECK(R.r_a_choice[v] == NONE && fc == NONE, "L5: 値が 0 なのに choice がある"); continue; }
		const Index rc = R.r_a_choice[v];
		CHECK(rc < g.deg(v), "L5: choice が手の範囲外");
		if (fc == LEAF_FIRST) {
			// 「値と同点の最初の leaf」であること
			bool first = g.leaf(v, rc) && g.score(v, rc) == R.r_a_value[v];
			for (Index j = 0; j < rc; ++j) first = first && !(g.leaf(v, j) && g.score(v, j) == R.r_a_value[v]);
			CHECK(first, "L5: LEAF_FIRST が Ref の choice（最初の同点 leaf）に対応しない");
		} else CHECK(fc == rc, "L5: a.choice が Ref と Fast で違う");
	}
	for (Index v = 0; v < n; ++v) CHECK(R.r_b_choice[v ^ 1] == R.r_a_choice[v], "L5: b.choice が a.choice の φ 像でない");
	{
		// 補題 7: 値を付ける出来事の列（どの状態に、どの順で）が Ref と Fast で同じ。Fast の側は、キューから出た順で見る。
		const auto& a = R.r_admit[0];
		const auto& b = R.r_admit[1];
		CHECK(a.size() == R.f_admit.size(), "L5: 値を付けた状態の数が Ref と Fast で違う");
		for (size_t k = 0; k < a.size(); ++k) {
			CHECK(a[k].v == R.f_admit[k], "L5: 値を付ける順が Ref と Fast で違う（補題 7）");
			CHECK(a[k].level == R.r_a_value[a[k].v] && a[k].j == R.r_a_choice[a[k].v], "L5: 値を付けた出来事の記録が value・choice と合わない");
		}
		// 命題 C (i): Conflicting に掛からないなら、positive(1) の出来事の列は positive(0) の φ 像（状態・閾値・選んだ手）。
		if (!conflict) {
			CHECK(a.size() == b.size(), "C: positive(1) が値を付けた数が positive(0) と違う");
			for (size_t k = 0; k < a.size(); ++k)
				CHECK(b[k].v == (a[k].v ^ 1) && b[k].level == a[k].level && b[k].j == a[k].j, "C: positive(1) が値を付ける順が positive(0) の φ 像でない（命題 C (i)）");
		}
	}
	if (spec) {
		CHECK(spec_positive(g, 0, R.r_cores[1], false) == R.r_a_value, "L5: a.value が仕様（順序に依らない定義）と違う");
		CHECK(spec_positive(g, 1, R.r_cores[0], false) == R.r_b_value, "L5: b.value が仕様と違う");
		if (n <= 24 && serial % 64 == 0) {
			++st.all_levels_checked;
			CHECK(spec_positive(g, 0, R.r_cores[1], true) == R.r_a_value, "L5: 全部の閾値を回した仕様と a.value が違う");
		}
	}
	CHECK(conflict == (ref.error == EXPECTED[3]), "L6: Conflicting positive guarantees の判定");
	if (conflict) return std::string();

	// L6: values と局所ミニマックス。
	std::vector<int> values(n);
	for (Index v = 0; v < n; ++v) values[v] = g.owner(v) == 0 ? R.r_a_value[v] - R.r_b_value[v] : R.r_b_value[v] - R.r_a_value[v];
	auto edge_value = [&](Index v, Index j) { return g.leaf(v, j) ? g.score(v, j) : -values[g.child(v, j)]; };
	auto vp = [&](Index v, Index j) { return edge_value(v, j) == values[v]; };
	for (Index v = 0; v < n; ++v) {
		CHECK(values[v] == values[v ^ 1], "L6: values が対称でない");
		int best = INT_MIN;
		for (Index j = 0; j < g.deg(v); ++j) best = std::max(best, edge_value(v, j));
		CHECK(best == values[v], "L6: 局所ミニマックスが成り立たない");
	}

	// L7: avoid_checks。
	CHECK(R.r_avoid[0].seen && R.f_avoid.seen, "L7: avoid_checks まで進んでいない");
	CHECK(R.r_avoid[0].active == R.f_avoid.active && R.r_avoid[0].reached == R.f_avoid.reached, "L7: avoid_checks(0) が Ref と Fast で違う");
	const bool ok0 = std::find(R.r_avoid[0].reached.begin(), R.r_avoid[0].reached.end(), uint8_t(0)) == R.r_avoid[0].reached.end();
	if (spec) {
		for (int p = 0; p < 2; ++p) {
			const proof::Avoid s = spec_avoid(g, p, R.r_cores[p], values);
			if (p == 1 && !R.r_avoid[1].seen) {
				// avoid_checks(0) が失敗すると (1) は呼ばれない。仕様どうしで φ 像であることだけ見る。
				continue;
			}
			CHECK(s.active == R.r_avoid[p].active && s.reached == R.r_avoid[p].reached, "L7: avoid_checks が仕様（最小不動点）と違う");
		}
	}
	if (R.r_avoid[1].seen) {
		// player 1 側は φ 像（集合として）。
		std::vector<std::pair<Index, uint8_t>> x, y;
		for (size_t i = 0; i < R.r_avoid[0].active.size(); ++i) x.emplace_back(R.r_avoid[0].active[i] ^ 1, R.r_avoid[0].reached[i]);
		for (size_t i = 0; i < R.r_avoid[1].active.size(); ++i) y.emplace_back(R.r_avoid[1].active[i], R.r_avoid[1].reached[i]);
		std::sort(x.begin(), x.end());
		CHECK(x == y, "L7: avoid_checks(1) の到達集合が (0) の φ 像でない");
		// 命題 C (ii): 到達済みにした順を「自分の状態の列」と「相手の状態の列」に分けると、(1) の側は (0) の側の φ 像で、記録した手も同じ。
		// 2 つを混ぜた全体の順は φ 像になるとは限らない。ならなかった件数を数える。
		std::vector<std::pair<Index, Index>> own[2], opp[2];
		for (int p = 0; p < 2; ++p)
			for (const auto& e : R.r_avoid_order[p]) (int(g.owner(e.first)) == p ? own[p] : opp[p]).push_back(e);
		CHECK(own[0].size() == own[1].size() && opp[0].size() == opp[1].size(), "C: avoid_checks(1) が到達済みにした数が (0) と違う");
		for (size_t k = 0; k < own[0].size(); ++k)
			CHECK(own[1][k].first == (own[0][k].first ^ 1) && own[1][k].second == own[0][k].second, "C: avoid_checks(1) の自分の状態の列か記録した手が (0) の φ 像でない（命題 C (ii)）");
		for (size_t k = 0; k < opp[0].size(); ++k)
			CHECK(opp[1][k].first == (opp[0][k].first ^ 1), "C: avoid_checks(1) の相手の状態の列が (0) の φ 像でない（命題 C (ii)）");
		bool image = true;
		for (size_t k = 0; k < R.r_avoid_order[0].size(); ++k) image = image && R.r_avoid_order[1][k].first == (R.r_avoid_order[0][k].first ^ 1);
		if (!image) ++st.avoid_order_differs;
	} else CHECK(!ok0, "L7: avoid_checks(0) が成功したのに (1) が呼ばれていない");
	CHECK(!ok0 == (ref.error == EXPECTED[4]), "L7: Cannot interrupt own checks の判定");
	if (!ok0) return std::string();

	// L8: 穴埋め後の方策。ここまで来たら、以後は失敗しない。
	CHECK(ref.error.empty(), "L8: 穴埋めまで進んだのに失敗している: " + ref.error);
	CHECK(R.r_filled_seen && R.f_filled_seen, "L8: 穴埋めまで進んでいない");
	CHECK(R.r_values == values, "L8: values");
	for (Index v = 0; v < n; ++v) {
		CHECK(R.r_policy_filled[v] < g.deg(v) && vp(v, R.r_policy_filled[v]), "L8: 方策が値を保つ手でない");
		CHECK(R.r_policy_filled[v] == R.r_policy_filled[v & ~Index(1)], "L8: solve() の後の方策が対称でない");
	}
	for (Index p = 0; p < np; ++p) {
		CHECK(int(R.f_val[p]) == values[2 * p], "L8: val が Ref と Fast で違う");
		CHECK(R.f_policy_filled[p] == R.r_policy_filled[2 * p], "L8: 穴埋め後の方策が Ref と Fast で違う");
	}
	if (spec) {
		// solve() の certify は、Ref が実際に作った方策（奇数状態は φ 像とは限らない）でも通る。
		for (int p = 0; p < 2; ++p) {
			const Certify s = spec_certify(g, p, R.r_cores[p], values, [&](Index v, Index j) { return R.r_policy_filled[v] == j; });
			CHECK(s.cycle_states.empty() && !s.violation, "L8: solve() の certify が通らないはずの方策");
		}
	}

	// L9/L10: 距離、signed depth。
	CHECK(R.r_distance_seen && R.f_distance_seen && R.r_depth_seen && R.f_depth_seen && R.f_signed_seen, "L10: signed depth まで進んでいない");
	for (Index p = 0; p < np; ++p) {
		CHECK(R.r_distance[2 * p] == R.r_distance[2 * p + 1], "L10: distance が対称でない");
		const Index raw = R.f_dist_raw[p];
		CHECK(((raw & HIGH) ? NONE : raw) == R.r_distance[2 * p], "L10: distance が Ref と Fast で違う");
		CHECK(R.f_dist[p] == R.r_distance[2 * p], "L10: 方策を選んだ後の dist が distance と違う");
		CHECK(R.r_policy_depth[2 * p] == R.r_policy_depth[2 * p + 1] && R.r_policy_depth[2 * p] == R.f_policy_depth[p], "L10: 距離で選び直した方策が違う");
	}
	if (spec) CHECK(spec_distance(g, values) == R.r_distance, "L10: distance が仕様（層ごとの定義）と違う");
	CHECK(R.f_dist_exact_depth, "L10: 距離が確定した局面に、距離に合う手が無い");
	{
		std::vector<Index> roots;
		for (Index p = 0; p < np; ++p) if (values[2 * p] != 0 && (R.f_dist[p] == NONE || R.f_dist[p] >= Index(DMAX))) roots.push_back(p);
		CHECK(roots == R.f_roots, "L10: roots が定義と違う");
	}
	std::vector<int> val(np);
	for (Index p = 0; p < np; ++p) val[p] = values[2 * p];
	for (Index p = 0; p < np; ++p)
		if (val[p] > 0) CHECK(R.f_policy_depth[p] == R.f_policy_filled[p], "S4: 勝ち側の局面の方策が、距離による選び直しで変わった");
	CHECK(acyclic_without_roots(c, val, R.f_roots, [&](Index p, Index j) { return R.f_policy_depth[p] == j; }), "L10: roots を通らない循環がある（by_policy）");
	CHECK(R.r_fallback == !R.f_ok && R.r_fallback == R.f_fallback, "L10: 戻し経路に入るかどうかが Ref と Fast で違う");
	std::vector<Index> guaranteed(n);
	for (Index v = 0; v < n; ++v) guaranteed[v] = R.r_policy_filled[v & ~Index(1)];
	if (spec) {
		bool pass = true;
		Certify s[2];
		for (int p = 0; p < 2; ++p) {
			s[p] = spec_certify(g, p, R.r_cores[p], values, [&](Index v, Index j) { return R.r_policy_depth[v] == j; });
			pass = pass && s[p].cycle_states.empty() && !s[p].violation;
		}
		CHECK(pass == !R.r_fallback, "L10: 距離で選び直した方策の certify が仕様と違う");
		CHECK(!s[0].violation && !s[1].violation, "S4: 距離で選び直した直後の方策に、正値循環の違反がある");
		std::vector<Index> image = s[0].cycle_states;
		for (Index& v : image) v ^= 1;
		std::sort(image.begin(), image.end());
		CHECK(image == s[1].cycle_states && s[0].violation == s[1].violation, "L10: player 1 側の検査結果が player 0 側の φ 像でない");
	}
	if (R.r_fallback) {
		++st.fallback;
		CHECK(R.r_restricted_raw.size() == n && R.r_restricted.size() == n && R.f_fallback_restricted.size() == np, "L10: restricted の大きさ");
		for (Index p = 0; p < np; ++p) {
			CHECK(R.r_restricted_raw[2 * p] == R.r_restricted_raw[2 * p + 1], "L10: 戻し経路の restricted が対称でない");
			CHECK((R.r_restricted[2 * p] != 0) == (R.f_fallback_restricted[p] != 0), "L10: 戻し経路の restricted が Ref と Fast で違う");
			CHECK(R.r_policy_reverted[2 * p] == R.f_policy_signed[p] && R.r_policy_reverted[2 * p + 1] == R.f_policy_signed[p], "L10: 戻した後の方策が違う");
		}
		if (spec) {
			for (int p = 0; p < 2; ++p) {
				const Certify s = spec_certify(g, p, R.r_cores[p], values, [&](Index v, Index j) { return R.r_policy_depth[v] == j || guaranteed[v] == j; });
				CHECK(!s.violation, "S4: 戻し経路で新旧の手を混ぜたとき、正値循環の違反がある");
				for (Index v = 0; v < n; ++v)
					if (g.owner(v) == p) CHECK((s.marks[v] != 0) == (R.r_restricted_raw[v] != 0), "L10: 戻し経路の restricted が仕様と違う");
			}
		}
		CHECK(!R.f_dist_exact_signed, "L10: 戻し経路の後は dist_exact が偽のはず");
	} else {
		CHECK(R.f_policy_signed == R.f_policy_depth && R.f_dist_exact_signed, "L10: 戻し経路に入っていないのに方策が変わった");
	}
	for (Index p = 0; p < np; ++p) CHECK(ref.out.selected[p] == R.f_policy_signed[p], "L10: 最終の方策が出力と違う");

	// 報告用の数（出力4配列には入らない）も同じか。
	CHECK(ref.out.core_states[0] == fast.out.core_states[0] && ref.out.core_states[1] == fast.out.core_states[1]
		&& ref.out.restricted_positions == fast.out.restricted_positions && ref.out.finite_depth_nodes == fast.out.finite_depth_nodes
		&& ref.out.propagation_edges == fast.out.propagation_edges && ref.out.local_calls == fast.out.local_calls && ref.out.local_edges == fast.out.local_edges,
		"報告用の数（core_states など）が Ref と Fast で違う");

	// L11: depth と同点。
	CHECK(R.f_ties_seen, "L11: ties まで進んでいない");
	const std::vector<Index> length = spec_path_length(c, ref.out.selected);
	std::vector<int> depth(np);
	bool any_restricted = false, any_saturated = false;
	for (Index p = 0; p < np; ++p) {
		depth[p] = length[p] == NONE ? DMAX : int(std::min<Index>(length[p], Index(DMAX)));
		CHECK(int(R.f_depth[p]) == depth[p], "L11: depth が仕様（方策の道の長さ）と違う");
		CHECK(int(ref.out.vd_depth[p]) == std::min(depth[p] + 1, DMAX), "L11: vd_depth");
		CHECK(int(ref.out.vd_value[p]) == -val[p], "L12: vd_value");
		CHECK((ref.out.keep_ties[p] == 0) == (R.f_ties_restricted[p] != 0), "L11: 同点の制限が Ref と Fast で違う");
		any_restricted = any_restricted || ref.out.keep_ties[p] == 0;
		any_saturated = any_saturated || depth[p] >= DMAX;
	}
	if (any_restricted) ++st.restricted;
	if (any_saturated) ++st.saturated;
	auto tie = [&](Index v, Index j) {
		if (!vp(v, j)) return false;
		const int d = g.leaf(v, j) ? 0 : std::min(depth[g.child(v, j) / 2] + 1, DMAX);
		return d == depth[v / 2];
	};
	CHECK(R.f_dist_exact_ties == R.f_dist_exact_signed && R.f_roots_ties == R.f_roots, "L11: roots が途中で変わった");
	if (R.f_dist_exact_ties) {
		++st.roots_used;
		CHECK(acyclic_without_roots(c, val, R.f_roots_ties, [&](Index p, Index j) { return tie(2 * p, j); }), "L11: roots を通らない循環がある（tie）");
	} else if (!acyclic_without_roots(c, val, R.f_roots_ties, [&](Index p, Index j) { return tie(2 * p, j); })) {
		++st.rootless_after_fallback; // 戻し経路の後は、roots を通らない循環があり得る（D4）。だから Fast は roots を使わない
	}
	if (spec) {
		std::vector<uint8_t> marks(np, 0);
		for (int p = 0; p < 2; ++p) {
			const Certify s = spec_certify(g, p, R.r_cores[p], values, tie);
			for (Index v = 0; v < n; ++v) if (s.marks[v]) marks[v / 2] = 1;
			if (p == 0) for (Index q = 0; q < np; ++q) CHECK((marks[q] != 0) == (ref.out.keep_ties[q] == 0), "L11: 同点の制限は player 0 側だけで決まるはず");
		}
		for (Index q = 0; q < np; ++q) CHECK((marks[q] != 0) == (ref.out.keep_ties[q] == 0), "L11: 同点の制限が仕様と違う");
		for (int p = 0; p < 2; ++p) {
			const Certify s = spec_certify(g, p, R.r_cores[p], values, [&](Index v, Index j) { return marks[v / 2] ? ref.out.selected[v / 2] == j : tie(v, j); });
			CHECK(s.cycle_states.empty() && !s.violation, "L11: 制限した後の certify が通らない");
		}
	}
	return std::string();
}

// ---- 入力の作り方

struct Rng {
	uint64_t s;
	uint64_t next() { uint64_t z = (s += 0x9e3779b97f4a7c15ull); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull; z = (z ^ (z >> 27)) * 0x94d049bb133111ebull; return z ^ (z >> 31); }
	int uni(int lo, int hi) { return lo + int(next() % uint64_t(hi - lo + 1)); }
	bool chance(double p) { return double(next() >> 11) * (1.0 / 9007199254740992.0) < p; }
};

Case gen_mixed(Rng& r, int maxn, bool heavy_check) {
	Case c;
	const int n = r.uni(1, r.chance(0.7) ? std::min(maxn, 10) : maxn);
	static const double PC[] = {0.0, 0.1, 0.3, 0.6, 0.9};
	static const double PL[] = {0.05, 0.2, 0.5, 0.8};
	const double p_check = heavy_check ? PC[r.uni(2, 4)] : PC[r.uni(0, 3)];
	const double p_leaf = heavy_check ? PL[r.uni(0, 1)] : PL[r.uni(0, 3)];
	const double p_local = r.chance(0.5) ? 0.0 : 0.7; // 近い番号の局面へつなぐ
	const double p_dup = r.chance(0.3) ? 0.15 : 0.0;  // 直前の手と同じ中身の手
	const int dmax = r.uni(1, 5);
	const int kind = r.uni(0, 3);
	const bool rare = r.chance(0.02); // 手のない局面・範囲外の leaf をまれに混ぜる
	auto value = [&]() -> int {
		if (rare && r.chance(0.05)) { static const int out[] = {32001, -32001, 32767, -32768}; return out[r.uni(0, 3)]; }
		switch (kind) {
		case 0: return r.uni(-2, 2);
		case 1: { static const int w[] = {0, 32000, -32000, 31999, -31999, 1, -1}; return w[r.uni(0, 6)]; }
		case 2: return r.uni(-32000, 32000);
		default: return r.chance(0.5) ? 0 : r.uni(-1, 1) * r.uni(1, 3) * 100;
		}
	};
	c.checked.resize(size_t(n));
	c.off.assign(size_t(n) + 1, 0);
	for (int p = 0; p < n; ++p) {
		c.checked[size_t(p)] = r.chance(p_check);
		const int degree = (rare && r.chance(0.05)) ? 0 : r.uni(1, dmax);
		for (int j = 0; j < degree; ++j) {
			GMove m;
			if (j > 0 && r.chance(p_dup)) m = c.g.back();
			else if (r.chance(p_leaf)) m = GMove::leaf_move(0, int16_t(value()));
			else m = GMove::internal(0, uint32_t(r.chance(p_local) ? std::min(n - 1, std::max(0, p + r.uni(-2, 2))) : r.uni(0, n - 1)));
			m.move = uint16_t(j + 1);
			c.g.push_back(m);
		}
		c.off[size_t(p) + 1] = c.g.size();
	}
	return c;
}

// 長い一本道（depth が 9999 に届く）。途中に脇道・戻り・同点、末端に leaf か循環。
Case gen_chain(Rng& r) {
	Case c;
	const int n = r.chance(0.25) ? r.uni(19990, 20010) : r.uni(9995, 10005);
	static const double PS[] = {0.0, 0.01, 0.05};
	static const double PC[] = {0.0, 0.02, 0.2};
	const double p_side = PS[r.uni(0, 2)], p_check = PC[r.uni(0, 2)];
	static const int EV[] = {0, 1, -1, 32000, -32000, 5};
	const int end_value = EV[r.uni(0, 5)];
	c.checked.resize(size_t(n));
	c.off.assign(size_t(n) + 1, 0);
	for (int p = 0; p < n; ++p) {
		c.checked[size_t(p)] = r.chance(p_check);
		uint16_t move = 1;
		auto side = [&]() {
			switch (r.uni(0, 4)) {
			case 0: c.g.push_back(GMove::leaf_move(move++, int16_t(r.uni(-2, 2)))); break;
			case 1: c.g.push_back(GMove::leaf_move(move++, int16_t(end_value))); break;
			case 2: c.g.push_back(GMove::leaf_move(move++, int16_t(-end_value))); break;
			case 3: c.g.push_back(GMove::internal(move++, uint32_t(std::min(n - 1, p + r.uni(2, 4))))); break;
			default: c.g.push_back(GMove::internal(move++, uint32_t(std::max(0, p - r.uni(1, 30))))); break;
			}
		};
		if (p + 1 < n) {
			const bool with_side = r.chance(p_side), before = r.chance(0.5);
			if (with_side && before) side();
			c.g.push_back(GMove::internal(move++, uint32_t(p + 1)));
			if (with_side && !before) side();
		} else {
			const int kind = r.uni(0, 2);
			if (kind != 0) c.g.push_back(GMove::internal(move++, uint32_t(std::max(0, p - r.uni(1, 30)))));
			if (kind != 1) c.g.push_back(GMove::leaf_move(move++, int16_t(end_value)));
		}
		c.off[size_t(p) + 1] = c.g.size();
	}
	return c;
}

void dump(const Case& c, const std::string& why) {
	std::ofstream o("lemmas_fail.txt");
	o << "# " << why << "\n";
	for (size_t p = 0; p + 1 < c.off.size(); ++p) {
		o << p << (c.checked[p] ? " CHK:" : ":");
		for (uint64_t x = c.off[p]; x < c.off[p + 1]; ++x) { if (c.g[x].leaf) o << " L" << c.g[x].value(); else o << " ->" << c.g[x].data; }
		o << "\n";
	}
}

void report(const Stats& all) {
	std::printf("  cases %llu: solved %llu, failed identically %llu; compared with the slow specification %llu (all thresholds %llu)\n",
		all.cases, all.solved, all.cases - all.solved, all.spec_checked, all.all_levels_checked);
	for (const auto& e : all.errors) std::printf("    %llu  %s\n", e.second, e.first.c_str());
	std::printf("  with check core %llu, both states of a position in one core %llu, avoid_checks(1) order not the image of (0) %llu\n",
		all.with_core, all.both_states_in_core, all.avoid_order_differs);
	std::printf("  signed-depth fallback %llu, restricted ties %llu, saturated depth %llu, roots-limited search used %llu, cycle avoiding roots after fallback %llu\n",
		all.fallback, all.restricted, all.saturated, all.roots_used, all.rootless_after_fallback);
	std::printf("  -> all checks passed\n");
}

} // namespace

int main(int argc, char** argv) {
	const std::string mode = argc > 1 ? argv[1] : "";
	std::atomic<bool> failed{false};
	std::mutex mu;
	Stats all;
	auto fail = [&](const Case& c, const std::string& why) {
		std::lock_guard<std::mutex> lock(mu);
		if (!failed.exchange(true)) { dump(c, why); std::printf("FAILED: %s (lemmas_fail.txt)\n", why.c_str()); }
	};
	if (mode == "enum" && argc >= 5) {
		const int n = std::atoi(argv[2]), maxdeg = std::atoi(argv[3]);
		std::vector<int> palette;
		{ std::stringstream ss(argv[4]); std::string tok; while (std::getline(ss, tok, ',')) palette.push_back(std::atoi(tok.c_str())); }
		const unsigned threads = argc > 5 ? unsigned(std::atoi(argv[5])) : std::max(1u, std::thread::hardware_concurrency());
		const int mindeg = argc > 6 ? std::atoi(argv[6]) : 0;
		std::vector<GMove> options;
		for (int v : palette) options.push_back(GMove::leaf_move(0, int16_t(v)));
		for (int q = 0; q < n; ++q) options.push_back(GMove::internal(0, Index(q)));
		std::vector<std::vector<GMove>> rows;
		for (int d = mindeg; d <= maxdeg; ++d) {
			std::vector<size_t> digit(size_t(d), 0);
			for (;;) {
				std::vector<GMove> row;
				for (int j = 0; j < d; ++j) { GMove m = options[digit[size_t(j)]]; m.move = uint16_t(j + 1); row.push_back(m); }
				rows.push_back(row);
				int k = d - 1;
				while (k >= 0 && ++digit[size_t(k)] == options.size()) digit[size_t(k--)] = 0;
				if (k < 0) break;
			}
		}
		const unsigned long long per_position = 2ull * rows.size();
		unsigned long long total = 1;
		for (int i = 0; i < n; ++i) total *= per_position;
		std::printf("lemmas enum N=%d deg=%d..%d palette=%s: cases %llu, threads %u\n", n, mindeg, maxdeg, argv[4], total, threads);
		std::fflush(stdout);
		auto worker = [&](unsigned t) {
			Stats st;
			std::vector<unsigned long long> digit(size_t(n), 0);
			Case c;
			c.checked.assign(size_t(n), 0);
			c.off.assign(size_t(n) + 1, 0);
			unsigned long long serial = t;
			for (unsigned long long first = t; first < per_position && !failed; first += threads) {
				digit.assign(size_t(n), 0);
				digit[0] = first;
				for (;;) {
					c.g.clear();
					for (int p = 0; p < n; ++p) {
						const auto& row = rows[size_t(digit[size_t(p)] / 2)];
						c.checked[size_t(p)] = uint8_t(digit[size_t(p)] & 1);
						c.g.insert(c.g.end(), row.begin(), row.end());
						c.off[size_t(p) + 1] = c.g.size();
					}
					const std::string why = check_case(c, st, serial += 7);
					if (!why.empty()) { fail(c, why); break; }
					int k = n - 1;
					while (k >= 1 && ++digit[size_t(k)] == per_position) digit[size_t(k--)] = 0;
					if (k < 1) break;
				}
			}
			std::lock_guard<std::mutex> lock(mu);
			all.add(st);
		};
		std::vector<std::thread> pool;
		for (unsigned t = 0; t < threads; ++t) pool.emplace_back(worker, t);
		for (auto& th : pool) th.join();
		if (failed) return 1;
		report(all);
		return all.cases == total ? 0 : 3;
	}
	if (mode == "random" && argc >= 6) {
		const std::string shape = argv[2];
		const unsigned long long cases = std::strtoull(argv[3], nullptr, 10), seed = std::strtoull(argv[4], nullptr, 10);
		const int maxn = std::atoi(argv[5]);
		const unsigned threads = argc > 6 ? unsigned(std::atoi(argv[6])) : std::max(1u, std::thread::hardware_concurrency());
		if (shape != "mixed" && shape != "check" && shape != "chain") { std::printf("unknown shape %s\n", shape.c_str()); return 2; }
		std::printf("lemmas random %s: cases %llu, seed %llu, max positions %d, threads %u\n", shape.c_str(), cases, seed, maxn, threads);
		std::fflush(stdout);
		auto worker = [&](unsigned t) {
			Stats st;
			for (unsigned long long i = t; i < cases && !failed; i += threads) {
				Rng r{seed * 0x100000001b3ull + i * 0x9e3779b97f4a7c15ull + 12345};
				const Case c = shape == "chain" ? gen_chain(r) : gen_mixed(r, maxn, shape == "check");
				const std::string why = check_case(c, st, i);
				if (!why.empty()) { fail(c, "case " + std::to_string(i) + ": " + why); break; }
			}
			std::lock_guard<std::mutex> lock(mu);
			all.add(st);
		};
		std::vector<std::thread> pool;
		for (unsigned t = 0; t < threads; ++t) pool.emplace_back(worker, t);
		for (auto& th : pool) th.join();
		if (failed) return 1;
		report(all);
		return all.cases == cases ? 0 : 3;
	}
	if (mode == "designed") {
		Stats st;
		unsigned long long serial = 0;
		auto leaf = [](int v) { return GMove::leaf_move(0, int16_t(v)); };
		auto to = [](int q) { return GMove::internal(0, uint32_t(q)); };
		auto build = [](const std::vector<std::vector<GMove>>& rows, const std::vector<int>& chk) {
			Case c;
			c.off.assign(1, 0);
			for (size_t p = 0; p < rows.size(); ++p) {
				for (size_t j = 0; j < rows[p].size(); ++j) { GMove m = rows[p][j]; m.move = uint16_t(j + 1); c.g.push_back(m); }
				c.off.push_back(c.g.size());
				c.checked.push_back(uint8_t(std::find(chk.begin(), chk.end(), int(p)) != chk.end()));
			}
			return c;
		};
		// D0: 局面が 0 個。
		{ const Case c = build({}, {}); const std::string why = check_case(c, st, serial++); if (!why.empty()) { fail(c, "D0: " + why); return 1; } }
		// D1: 同じ局面の両方の状態（2p と 2p+1）が1つの core に入る形。p=0, c=1, d=2, z=3。被王手は p, c, z。
		//     0→1, 0→2 / 1→2 / 2→0, 2→3 / 3→0。各局面に leaf を付けない・前に付ける・後ろに付ける、の全部の組み合わせ。
		{
			const int values[] = {-32000, -1, 0, 1, 32000};
			unsigned long long both_before = st.both_states_in_core, order_before = st.avoid_order_differs, count = 0;
			bool example_seen = false;
			std::vector<int> option(4, 0); // 0: なし。1..5: 前に values[k-1]。6..10: 後ろに values[k-6]
			for (;;) {
				std::vector<std::vector<GMove>> rows = {{to(1), to(2)}, {to(2)}, {to(0), to(3)}, {to(0)}};
				for (int p = 0; p < 4; ++p) {
					if (option[size_t(p)] >= 6) rows[size_t(p)].push_back(leaf(values[option[size_t(p)] - 6]));
					else if (option[size_t(p)] >= 1) rows[size_t(p)].insert(rows[size_t(p)].begin(), leaf(values[option[size_t(p)] - 1]));
				}
				const Case c = build(rows, {0, 1, 3});
				const std::string why = check_case(c, st, serial++);
				if (!why.empty()) { fail(c, "D1: " + why); return 1; }
				++count;
				if (option == std::vector<int>{3, 3, 4, 0}) {
					// 証明の文書の §6「主張 1・2 について」の例（0: L0 →1 →2 / 1: L0 →2 / 2: L1 →0 →3 / 3: →0）。
					// avoid_checks が到達済みにする順は、(0) が 0,1,3,7、(1) が 0,1,2,6。(0) の φ 像は 1,0,2,6 なので、局面 0 の 2 つの状態の順が逆になる。
					std::vector<Index> order[2];
					for (int p = 0; p < 2; ++p) for (const auto& e : proof::rec.r_avoid_order[p]) order[p].push_back(e.first);
					example_seen = order[0] == std::vector<Index>{0, 1, 3, 7} && order[1] == std::vector<Index>{0, 1, 2, 6};
					if (!example_seen) { std::printf("FAILED: D1 の例で、avoid_checks が到達済みにする順が文書と違う\n"); return 1; }
				}
				int k = 3;
				while (k >= 0 && ++option[size_t(k)] == 11) option[size_t(k--)] = 0;
				if (k < 0) break;
			}
			std::printf("D1: %llu graphs, both states of a position in one core in %llu of them\n", count, st.both_states_in_core - both_before);
			if (st.both_states_in_core - both_before != count) { std::printf("FAILED: D1 は全部が「両方の状態が1つの core」になるはず\n"); return 1; }
			std::printf("D1: avoid_checks(1) order is not the image of avoid_checks(0) in %llu of them; the example in the proof document %s\n",
				st.avoid_order_differs - order_before, example_seen ? "is as described" : "was not seen");
			if (!example_seen || st.avoid_order_differs == order_before) { std::printf("FAILED: D1 には、avoid_checks の順が φ 像にならない例があるはず\n"); return 1; }
		}
		// D2/D3: roots に「距離が 9999 以上」を入れる必要がある形。局面 0 は勝ち側で、手は 1（長い一本道）と last（0 へ戻るだけの局面）。
		//     一本道は 1→2→…→len（len に leaf。局面 0 の値が +5 になる符号にする）。len=9999 なら局面 0 の距離は 9999 で、
		//     0 と last の間の同点の循環が制限される（keep_ties[0]=0）。len=9998 なら距離は 9998 で、同点にならない（keep_ties[0]=1）。
		for (int len : {9999, 9998}) {
			std::vector<std::vector<GMove>> rows(size_t(len) + 2);
			rows[0] = {to(1), to(len + 1)};
			for (int i = 1; i < len; ++i) rows[size_t(i)] = {to(i + 1)};
			rows[size_t(len)] = {leaf(len % 2 ? -5 : 5)};
			rows[size_t(len) + 1] = {to(0)};
			const Case c = build(rows, {});
			const std::string why = check_case(c, st, serial++);
			if (!why.empty()) { fail(c, std::string(len == 9999 ? "D2: " : "D3: ") + why); return 1; }
			const petad::GraphData data = c.data();
			const petad::PetaGraph graph(data);
			petad::SolveOutput out;
			petad::solve_reference<YaneuraOu::Book::PetaRetrograde::Solver>(graph, out);
			const int expected_keep = len == 9999 ? 0 : 1;
			std::printf("%s: chain %d, Ref: value %d, vd_depth %d, keep_ties %d (expected %d)\n", len == 9999 ? "D2" : "D3", len, -int(out.vd_value[0]), int(out.vd_depth[0]), int(out.keep_ties[0]), expected_keep);
			if (int(out.keep_ties[0]) != expected_keep || out.vd_value[0] != -5) { std::printf("FAILED: keep_ties[0] か値が想定と違う\n"); return 1; }
		}
		// D4: 戻し経路の後は roots に限って調べてはいけない形（乱数で見つけた 7 局面）。値は局面 0, 3, 5, 6 が +28561、1, 2 が -28561。
		//     距離は全局面で確定して 3 以下なので、roots は空。局面 2（負けの側、距離 3）は、距離で選び直すと最長の手 2→0 になる。
		//     0 は被王手で、0 から 2 へ戻れるので、2→0→2 が負けの側の連続王手の循環になり、戻し経路で 2 の手は元の 2→6 に戻る。
		//     すると depth(2) = 1 になり、0→2 と 5→2 が同点の手になる。同点の手のグラフに循環 0→2→0、2→5→2 ができ、
		//     2→5 は王手でない（5 は被王手でない）ので違反で、0 と 5 が制限される（keep_ties[0] = keep_ties[5] = 0）。
		{
			const Case c = build({
				{to(1), leaf(15971), to(2)},
				{to(6)},
				{to(6), to(0), to(5), to(6)},
				{to(1)},
				{leaf(-3062), to(6), to(5), to(6)},
				{to(2), to(4), to(1), to(4)},
				{leaf(28561), to(0)},
			}, {0, 1, 3, 4});
			const unsigned long long fallback_before = st.fallback, rootless_before = st.rootless_after_fallback;
			const std::string why = check_case(c, st, serial++);
			if (!why.empty()) { fail(c, "D4: " + why); return 1; }
			const petad::GraphData data = c.data();
			const petad::PetaGraph graph(data);
			petad::SolveOutput out;
			petad::solve_reference<YaneuraOu::Book::PetaRetrograde::Solver>(graph, out);
			std::printf("D4: fallback %llu, cycle avoiding roots %llu, Ref keep_ties:", st.fallback - fallback_before, st.rootless_after_fallback - rootless_before);
			for (uint8_t k : out.keep_ties) std::printf(" %d", int(k));
			std::printf("\n");
			std::printf("    values:");
			for (int16_t v : out.vd_value) std::printf(" %d", -int(v));
			std::printf(", selected[2] %u, vd_depth[2] %d, roots %zu\n", unsigned(out.selected[2]), int(out.vd_depth[2]), proof::rec.f_roots_ties.size());
			if (st.fallback - fallback_before != 1 || st.rootless_after_fallback - rootless_before != 1 || !proof::rec.f_roots_ties.empty()
				|| out.keep_ties[0] != 0 || out.keep_ties[5] != 0 || out.selected[2] != 0 || out.vd_depth[2] != 2) {
				std::printf("FAILED: D4 は「戻し経路に入り、roots が空で、同点の手に循環があり、keep_ties[0]=keep_ties[5]=0、局面 2 の手は 2→6」になるはず\n");
				return 1;
			}
		}
		// D5: Fast のキュー（Fifo）が「消費済みの前半を詰める」処理（F:38–41）を通る形。2^20 個以上を出した時点で、キューに同じ数以上が残っている必要がある。
		//     局面は 3M 個（M = 2^20）。i は leaf(+1) だけ、M+i は i への手だけ、2M+i は M+i への手だけを持つ（0 ≤ i < M）。
		//     positive0 でも距離の計算でも、最初に M 個が入り、1 個出すたびに 1 個入るので、2^20 個出したところで詰める処理が走る。
		//     詰め方を誤ってキューの中身が欠けると、局面 2M+i の値か距離が変わる。
		{
			const uint32_t M = uint32_t(1) << 20;
			Case c;
			c.off.reserve(size_t(M) * 3 + 1); c.g.reserve(size_t(M) * 3); c.checked.assign(size_t(M) * 3, 0);
			c.off.push_back(0);
			for (uint32_t p = 0; p < M * 3; ++p) {
				c.g.push_back(p < M ? GMove::leaf_move(1, 1) : GMove::internal(1, p - M));
				c.off.push_back(c.g.size());
			}
			const std::string why = check_case(c, st, serial++);
			if (!why.empty()) { std::printf("FAILED: D5: %s\n", why.c_str()); return 1; }
			const petad::GraphData data = c.data();
			const petad::PetaGraph graph(data);
			petad::SolveOutput out;
			petad::solve_reference<YaneuraOu::Book::PetaRetrograde::Solver>(graph, out);
			bool as_expected = true;
			for (uint32_t i = 0; i < M && as_expected; ++i)
				as_expected = out.vd_value[i] == -1 && out.vd_depth[i] == 1 && out.vd_value[M + i] == 1 && out.vd_depth[M + i] == 2
					&& out.vd_value[2 * M + i] == -1 && out.vd_depth[2 * M + i] == 3;
			std::printf("D5: %u positions, values and depths %s\n", M * 3, as_expected ? "as expected" : "NOT as expected");
			if (!as_expected) { std::printf("FAILED: D5 の値か depth が想定と違う\n"); return 1; }
		}
		report(st);
		return 0;
	}
	std::printf("usage: lemmas designed\n       lemmas enum N MAXDEG PALETTE [THREADS] [MINDEG]\n       lemmas random mixed|check|chain CASES SEED MAXN [THREADS]\n");
	return 2;
}
