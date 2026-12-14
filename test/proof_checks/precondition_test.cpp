// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 478 (shuhei-kc)
//
// graph_precondition.h の試験。正しいグラフを通し、前提を1つずつ破ったグラフをそれぞれ見つけることを確かめる。
#include "solve_pipeline.h"
#include "graph_precondition.h"

#include <cstdio>
#include <string>
#include <vector>

using petad::GMove;

int main() {
	int failures = 0, cases = 0;
	auto expect = [&](const char* name, const std::string& got, const char* prefix) {
		++cases;
		const bool ok = prefix[0] ? got.compare(0, std::string(prefix).size(), prefix) == 0 : got.empty();
		std::printf("%-28s %s%s\n", name, ok ? "ok" : "FAILED: ", ok ? "" : got.c_str());
		failures += !ok;
	};
	// 局面 0: [→1, leaf 5]、局面 1: [leaf -3]、局面 2: [→0, →2]
	std::vector<uint64_t> off = {0, 2, 3, 5};
	std::vector<GMove> g = {GMove::internal(1, 1), GMove::leaf_move(2, 5), GMove::leaf_move(1, -3), GMove::internal(1, 0), GMove::internal(2, 2)};
	std::vector<uint8_t> checked = {0, 1, 0};
	auto data = [&]() { return petad::GraphData{checked.size(), off.data(), g.data(), checked.data()}; };
	auto check = [&]() { return petad_proof::check_graph_preconditions(data(), off.size(), g.size(), checked.size()); };
	expect("valid graph", check(), "");
	{ const std::vector<uint64_t> zero = {0}; expect("no positions", petad_proof::check_graph_preconditions(petad::GraphData{0, zero.data(), nullptr, nullptr}, 1, 0, 0), ""); }
	{ expect("g_off is null", petad_proof::check_graph_preconditions(petad::GraphData{0, nullptr, nullptr, nullptr}, 0, 0, 0), "P1"); }
	{ expect("g_off too short", petad_proof::check_graph_preconditions(data(), off.size() - 1, g.size(), checked.size()), "P1"); }
	{ petad::GraphData d = data(); d.g = nullptr; expect("g is null", petad_proof::check_graph_preconditions(d, off.size(), g.size(), checked.size()), "P1"); }
	{ petad::GraphData d = data(); d.checked = nullptr; expect("checked is null", petad_proof::check_graph_preconditions(d, off.size(), g.size(), checked.size()), "P1"); }
	{ auto keep = off; off[0] = 1; expect("g_off[0] != 0", check(), "P1"); off = keep; }
	{ auto keep = off; off[2] = 1; expect("g_off decreases", check(), "P1"); off = keep; }
	{ auto keep = off; off[3] = 6; expect("g_off beyond g", check(), "P1"); off = keep; }
	{ auto keep = off; off[3] = 4; expect("g longer than g_off", check(), "P1"); off = keep; }
	{ auto keep = g; g[0].data = 3; expect("child out of range", check(), "P2"); g = keep; }
	{ auto keep = g; g[4].data = 0xffffffffu; expect("child is NONE", check(), "P2"); g = keep; }
	{ auto keep = g; g[1].data = 0xffff8000u; expect("leaf with high bits (allowed)", check(), ""); g = keep; }
	{ expect("checked too short", petad_proof::check_graph_preconditions(data(), off.size(), g.size(), 2), "P1"); }
	{ petad::GraphData d = data(); d.n = (uint64_t(1) << 30) + 1; expect("too many positions", petad_proof::check_graph_preconditions(d, d.n + 1, g.size(), d.n), "P3"); }
	{
		// 1局面に 2^31 - 1 手（上限より 1 多い）。手の配列は読まれる前に拒否されるので、確保しない。
		const uint64_t many = (uint64_t(1) << 31) - 1;
		const std::vector<uint64_t> one = {0, many};
		const uint8_t flag = 0;
		expect("too many moves", petad_proof::check_graph_preconditions(petad::GraphData{1, one.data(), nullptr, &flag}, 2, many, 1), "P4");
	}
	std::printf(failures ? "%d FAILED\n" : "all %d ok\n", failures ? failures : cases);
	return failures ? 1 : 0;
}
