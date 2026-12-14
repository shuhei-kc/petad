// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 478 (shuhei-kc)
//
// docs/proofs/fast-ref-equivalence.md §2 の前提 P1〜P4 を、solve の前に確かめる。
// solve_pipeline.h を先に include すること。証明の対象の3ファイルには手を入れていない（採用しても Fast の識別子は変わらない）。
// 掛かる時間は 局面数 + 手数 に比例する。
#pragma once

#include <cstdint>
#include <string>

namespace petad_proof {

// 前提を満たせば空文字列を返す。満たさなければ、どの前提がどこで破れているかを返す。
// g_off_count・g_count・checked_count には、g_off・g・checked の実際の要素数を渡す（配列の大きさは GraphData からは分からないため）。
// この関数は、渡された要素数の範囲の外を読まない。
// 確かめないこと: 渡された要素数が本当かどうか、ポインターの整列、確かめた後に中身が変わらないこと（P5）。
inline std::string check_graph_preconditions(const petad::GraphData& d, uint64_t g_off_count, uint64_t g_count, uint64_t checked_count) {
	const uint64_t max_positions = uint64_t(1) << 30;       // P3
	const uint64_t max_degree = (uint64_t(1) << 31) - 2;    // P4
	if (d.n > max_positions) return "P3: " + std::to_string(d.n) + " positions (more than 2^30)";
	if (!d.g_off) return "P1: g_off is null";
	if (g_off_count != d.n + 1) return "P1: g_off has " + std::to_string(g_off_count) + " entries for " + std::to_string(d.n) + " positions (needs one more than the positions)";
	if (checked_count != d.n) return "P1: checked has " + std::to_string(checked_count) + " entries for " + std::to_string(d.n) + " positions";
	if (d.n && !d.checked) return "P1: checked is null";
	if (d.g_off[0] != 0) return "P1: g_off[0] is " + std::to_string(d.g_off[0]) + ", not 0";
	for (uint64_t p = 0; p < d.n; ++p) {
		const uint64_t b = d.g_off[p], e = d.g_off[p + 1];
		if (e < b) return "P1: g_off decreases at position " + std::to_string(p);
		if (e > g_count) return "P1: moves of position " + std::to_string(p) + " end at " + std::to_string(e) + ", beyond the " + std::to_string(g_count) + " entries of g";
		if (e - b > max_degree) return "P4: position " + std::to_string(p) + " has " + std::to_string(e - b) + " moves";
		if (e > b && !d.g) return "P1: g is null";
		for (uint64_t x = b; x < e; ++x)
			if (!d.g[x].leaf && d.g[x].data >= d.n)
				return "P2: move " + std::to_string(x - b) + " of position " + std::to_string(p) + " points to position " + std::to_string(d.g[x].data) + " (only " + std::to_string(d.n) + " positions)";
	}
	if (d.g_off[d.n] != g_count) return "P1: g_off ends at " + std::to_string(d.g_off[d.n]) + " but g has " + std::to_string(g_count) + " entries";
	return std::string();
}

} // namespace petad_proof
