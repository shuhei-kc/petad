#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Copyright (C) 2026 478 (shuhei-kc)
#
# docs/proofs/fast-ref-equivalence.md §7 の検査をビルドして走らせる。1つでも不一致があれば、そこで止まって 0 以外を返す。
#
#   test/proof_checks/run.sh WORK_DIR            短い版（4コアで10分ほど）
#   FULL=1 test/proof_checks/run.sh WORK_DIR     全部（4コアで数時間。§7 の表の件数はこちら。時間のかかる列挙は最後に回してある）
#
# 環境変数:
#   CXX       コンパイラ（既定 g++）
#   CXXFLAGS  最適化フラグ（既定 -O2）。本番と同じフラグで確かめるときはここに書く
#   THREADS   スレッド数（既定は論理コア数）
#   FULL=1    大きい列挙と件数の多い乱数、-DPETAD_FAST_PARANOID のビルド、sanitizer のビルド、壊した Fast の検査も行う
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
WORK=${1:?usage: run.sh WORK_DIR}
CXX=${CXX:-g++}
CXXFLAGS=${CXXFLAGS:--O2}
THREADS=${THREADS:-$(nproc)}
FULL=${FULL:-0}
mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd)
INC=(-I"$ROOT/solver/upstream" -I"$ROOT/src" -I"$WORK/hooked" -I"$ROOT/test/proof_checks")

echo "== compiler: $("$CXX" --version | head -1) / flags: $CXXFLAGS"
python3 "$ROOT/test/proof_checks/instrument.py" "$WORK/hooked"

build() { # build NAME SOURCE [extra flags...]
	local name=$1 src=$2; shift 2
	# shellcheck disable=SC2086
	"$CXX" -std=c++17 $CXXFLAGS -Wall -Wextra "${INC[@]}" "$@" "$ROOT/test/proof_checks/$src" -o "$WORK/$name" -lpthread
}
run() { # run PROGRAM ARGS...
	echo "-- $*"
	(cd "$WORK" && "./$1" "${@:2}")
}

build enumerate enumerate.cpp
build lemmas lemmas.cpp
build precondition_test precondition_test.cpp

echo "== E: 全数列挙（Ref と Fast の成否・エラー文・4配列）"
run enumerate 1 4 -2,-1,0,1,2,32000,-32000,31999,-31999,32001,-32001 "$THREADS"
run enumerate 2 3 -1,0,1,32000,-32000 "$THREADS"
run enumerate 3 2 -1,0,1 "$THREADS"

echo "== L: 補題ごとの照合（途中の状態を Ref・Fast・仕様の3通りで）"
run lemmas designed
run lemmas enum 2 3 -1,0,1,32000,-32000 "$THREADS"
run lemmas enum 3 2 -1,0,1 "$THREADS"
if [ "$FULL" = 1 ]; then
	run lemmas enum 2 4 -1,0,1 "$THREADS"
	run lemmas enum 4 2 0 "$THREADS" 1
	run lemmas random mixed 5000000 11 40 "$THREADS"
	run lemmas random check 5000000 12 16 "$THREADS"
	run lemmas random mixed 300000 13 300 "$THREADS"
	run lemmas random chain 5000 14 0 "$THREADS"
else
	run lemmas random mixed 200000 1 40 "$THREADS"
	run lemmas random check 200000 2 12 "$THREADS"
	run lemmas random chain 300 3 0 "$THREADS"
fi

echo "== 前提条件の検査（graph_precondition.h）"
run precondition_test

if [ "$FULL" = 1 ]; then
	echo "== 省いた検査を実行させた Fast（-DPETAD_FAST_PARANOID）"
	build enumerate_paranoid enumerate.cpp -DPETAD_FAST_PARANOID
	run enumerate_paranoid 2 3 -1,0,1,32000,-32000 "$THREADS"
	run enumerate_paranoid 3 2 -1,0,1 "$THREADS"

	echo "== sanitizer（範囲外の読み書き・未定義動作）"
	SAN=(-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined -D_GLIBCXX_ASSERTIONS)
	"$CXX" -std=c++17 "${SAN[@]}" "${INC[@]}" "$ROOT/test/proof_checks/enumerate.cpp" -o "$WORK/enumerate_san" -lpthread
	"$CXX" -std=c++17 "${SAN[@]}" "${INC[@]}" "$ROOT/test/proof_checks/lemmas.cpp" -o "$WORK/lemmas_san" -lpthread
	run enumerate_san 2 3 -1,0,1,32000,-32000 "$THREADS"
	run enumerate_san 3 2 -1,0,1 "$THREADS"
	run lemmas_san designed
	run lemmas_san random mixed 100000 21 40 "$THREADS"
	run lemmas_san random check 100000 22 16 "$THREADS"
	run lemmas_san random chain 200 23 0 "$THREADS"

	echo "== M: わざと壊した Fast を検査が見つけるか"
	CXX="$CXX" CXXFLAGS="$CXXFLAGS" python3 "$ROOT/test/proof_checks/mutants.py" "$WORK/mutants"

	echo "== E: 大きい全数列挙"
	run enumerate 2 4 -1,0,1 "$THREADS"
	run enumerate 4 2 0,1 "$THREADS"
	run enumerate_paranoid 4 2 0,1 "$THREADS"
	run enumerate 3 3 -1,0,1 "$THREADS"
fi
echo "== 全部通った"
