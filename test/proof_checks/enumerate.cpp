// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 478 (shuhei-kc)
//
// 小さいグラフを全数列挙し、solve_reference（upstream の Solver を無改変で使う）と petad_fast::solve の
// 成否・エラー文・出力4配列を突き合わせる。docs/proofs/fast-ref-equivalence.md の検査 E。
//
//   enumerate N MAXDEG PALETTE [THREADS] [MINDEG]
//     N        局面数
//     MAXDEG   1局面の手数の上限（MINDEG 以上 MAXDEG 以下のすべての手数を列挙する。MINDEG の既定は 0）
//     PALETTE  leaf の評価値をコンマ区切りで（例: -1,0,1,32000,-32000）
//   各局面について「被王手か否か」×「手の並び（各手は leaf(PALETTE の値) か、N 局面のどれかへの内部手）」のすべてを、
//   全局面の組み合わせで列挙する。件数は (2 × Σ_d (|PALETTE|+N)^d)^N。
// 食い違いがあれば、最初の1件を enumerate_fail.txt に書き出し、終了コード 1 を返す。
#include "peta_shock_solver.h"
#include "solve_pipeline.h"
#ifdef PROOF_FAST_HEADER
#include PROOF_FAST_HEADER
#else
#include "petad_fast_solver.h"
#endif

#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using petad::GMove;
using petad::Index;

namespace {

struct Result { std::string error; petad::SolveOutput out; };
template<class F> Result run(F f, const petad::PetaGraph& g) {
	Result r;
	try { f(g, r.out); } catch (const std::exception& e) { r.error = e.what(); if (r.error.empty()) r.error = "(empty)"; }
	return r;
}

struct Stats {
	unsigned long long total = 0, solved = 0, with_core = 0, with_restricted = 0, saturated = 0;
	std::map<std::string, unsigned long long> errors;
	void add(const Stats& o) {
		total += o.total; solved += o.solved; with_core += o.with_core; with_restricted += o.with_restricted; saturated += o.saturated;
		for (const auto& e : o.errors) errors[e.first] += e.second;
	}
};

} // namespace

int main(int argc, char** argv) {
	if (argc < 4) { std::printf("usage: enumerate N MAXDEG PALETTE [THREADS] [MINDEG]\n"); return 2; }
	const int n = std::atoi(argv[1]), maxdeg = std::atoi(argv[2]);
	std::vector<int> palette;
	{ std::stringstream ss(argv[3]); std::string tok; while (std::getline(ss, tok, ',')) palette.push_back(std::atoi(tok.c_str())); }
	const unsigned threads = argc > 4 ? unsigned(std::atoi(argv[4])) : std::max(1u, std::thread::hardware_concurrency());
	const int mindeg = argc > 5 ? std::atoi(argv[5]) : 0;

	// 1局面の「手の並び」をすべて作る。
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
	std::printf("enumerate N=%d deg=%d..%d palette=%s: rows %zu, cases %llu, threads %u\n", n, mindeg, maxdeg, argv[3], rows.size(), total, threads);
	std::fflush(stdout);

	std::atomic<bool> failed{false};
	std::mutex mu;
	Stats all;
	auto worker = [&](unsigned t) {
		Stats st;
		std::vector<unsigned long long> digit(size_t(n), 0);
		std::vector<uint64_t> off(size_t(n) + 1, 0);
		std::vector<GMove> g;
		std::vector<uint8_t> checked(size_t(n), 0);
		// 先頭の局面の選び方を threads 個に分ける。
		for (unsigned long long first = t; first < per_position && !failed; first += threads) {
			digit.assign(size_t(n), 0);
			digit[0] = first;
			for (;;) {
				g.clear();
				for (int p = 0; p < n; ++p) {
					const auto& row = rows[size_t(digit[size_t(p)] / 2)];
					checked[size_t(p)] = uint8_t(digit[size_t(p)] & 1);
					g.insert(g.end(), row.begin(), row.end());
					off[size_t(p) + 1] = g.size();
				}
				static const GMove none{};
				const petad::GraphData data{uint64_t(n), off.data(), g.empty() ? &none : g.data(), checked.data()};
				const petad::PetaGraph graph(data);
				const Result a = run([](const petad::PetaGraph& x, petad::SolveOutput& o) { petad::solve_reference<YaneuraOu::Book::PetaRetrograde::Solver>(x, o); }, graph);
				const Result b = run([](const petad::PetaGraph& x, petad::SolveOutput& o) { petad_fast::solve(x, o); }, graph);
				std::string why;
				if (a.error != b.error) why = "error \"" + a.error + "\" vs \"" + b.error + "\"";
				else if (a.error.empty()) why = petad::compare_outputs(a.out, b.out);
				++st.total;
				if (a.error.empty()) {
					++st.solved;
					st.with_core += a.out.core_states[0] > 0;
					st.with_restricted += a.out.restricted_positions > 0;
					st.saturated += a.out.finite_depth_nodes < uint64_t(n);
				} else ++st.errors[a.error];
				if (!why.empty()) {
					std::lock_guard<std::mutex> lock(mu);
					if (!failed.exchange(true)) {
						std::ofstream o("enumerate_fail.txt");
						o << "# " << why << "\n";
						for (int p = 0; p < n; ++p) {
							o << p << (checked[size_t(p)] ? " CHK:" : ":");
							for (uint64_t x = off[size_t(p)]; x < off[size_t(p) + 1]; ++x) { if (g[x].leaf) o << " L" << g[x].value(); else o << " ->" << g[x].data; }
							o << "\n";
						}
						std::printf("MISMATCH: %s (enumerate_fail.txt)\n", why.c_str());
					}
					break;
				}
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
	std::printf("  cases %llu: solved %llu (with check core %llu, with restricted ties %llu, with saturated depth %llu), failed identically %llu\n",
		all.total, all.solved, all.with_core, all.with_restricted, all.saturated, all.total - all.solved);
	for (const auto& e : all.errors) std::printf("    %llu  %s\n", e.second, e.first.c_str());
	std::printf("  -> all identical\n");
	return all.total == total ? 0 : 3;
}
