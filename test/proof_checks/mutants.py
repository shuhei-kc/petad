#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# Copyright (C) 2026 478 (shuhei-kc)
"""検査が誤りを見つけられることを確かめる。Fast を1か所ずつわざと壊した写しを作り、検査に掛ける。

  python3 test/proof_checks/mutants.py WORK_DIR [名前 ...]

壊した写しは WORK_DIR にだけ作る。src/ のファイルは読むだけで、変えない。
1件ごとに、最初に不一致を出した検査の名前を表示する。名前を並べると、その変更だけを試す。

変更には 2 種類ある。
  - 結果を変える変更（MUTANTS のうち EQUIVALENT に無いもの）。検査が不一致を出すはずである。全部の検査を通ってしまったら失敗。
  - 結果を変えない変更（EQUIVALENT にあるもの）。元のコードの条件が、他の条件から必ず成り立つ場合である。
    なぜ結果が変わらないかは docs/proofs/fast-ref-equivalence.md の §7.4 に証明がある。検査は全部通るはずで、不一致が出たら
    その証明が誤りということなので失敗にする。
どちらかの失敗があれば、終了コード 1 を返す。
"""
import os
import subprocess
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
FAST = os.path.join(ROOT, 'src', 'petad_fast_solver.h')

# (名前, 行番号, 元の文字列, 置き換える文字列, 何を壊したか)
MUTANTS = [
    ('leaf_first', 544, 'pol = first_leaf;', 'pol = first_vp;', '「値と同点の最初の leaf」を「値を保つ最初の手」にする'),
    ('left_plus1', 483, 'left[p] = internal + (best == INT_MIN ? 0u : 1u);', 'left[p] = internal;', '相手番の状態の残り数に leaf の分を入れない'),
    ('level_skip', 253, 'if (level != MATE && !has_leaf[size_t(level)]) continue;', 'if (!has_leaf[size_t(level)]) continue;', '32000 の leaf が無いとき、閾値 32000 を飛ばす'),
    ('safety_check', 198, 'if ((v & 1) && !chk[m.data]) return -1;', '', 'safety で、相手の手が王手であることを求めない'),
    ('cores_sort', 174, 'std::sort(cores[1].begin(), cores[1].end());', '', 'cores[1] を並べ直さない'),
    ('conflict', 519, 'val[p] = int16_t(a0 - a1);', 'val[p] = int16_t(a0);', '値を a0 - a1 でなく a0 にする'),
    ('avoid_exit', 326, 'if (m.leaf || k < 0 || (!(v & 1) && !chk[m.data])) hit(i, j);', 'if (m.leaf || k < 0) hit(i, j);', 'avoid_checks で「自分の王手でない手」を出口にしない'),
    ('avoid_skip', 525, 'if (!avoid_checks0()) fail("peta_shock: ", "Cannot interrupt own checks at the computed value");', '', 'avoid_checks を呼ばない'),
    ('dist_negative', 583, 'if (need < 0) {', 'if (need <= 0) {', '値 0 の局面でも、全部の子の確定を待つ'),
    ('dist_leaf', 573, 'if (leaf && (val[p] >= 0 || pending == 0))', 'if (leaf)', '負けの局面でも leaf があれば距離 0 にする'),
    ('fallback_revert', 620, 'for (Index p = 0; p < npos; ++p) if (restricted[p]) policy[p] = guaranteed[p];', '', '戻し経路で方策を保証手に戻さない'),
    ('fallback_region', 619, 'region_cycles(either, nullptr, &restricted);', '', '戻し経路で、正値循環による制限を外す'),
    ('fallback_cc', 618, 'for (Index v : checking_cycles0(either)) if (!(v & 1)) restricted[v >> 1] = 1;', '', '戻し経路で、自分の連続王手の循環による制限を外す'),
    ('signed_cc', 612, 'const bool ok = checking_cycles0(by_policy).empty()', 'const bool ok = true', '距離で選び直した方策で、自分の連続王手の循環を見ない'),
    ('signed_region', 613, '&& !region_cycles(by_policy, dist_exact ? &roots : nullptr, nullptr);', ';', '距離で選び直した方策で、正値循環を見ない'),
    ('ties_cc', 671, 'for (Index v : checking_cycles0(tie)) if (!(v & 1)) restricted[v >> 1] = 1;', '', '同点で、自分の連続王手の循環による制限を外す'),
    ('ties_region', 672, 'region_cycles(tie, dist_exact ? &roots : nullptr, &restricted);', '', '同点で、正値循環による制限を外す'),
    ('roots_9999', 595, 'if (D >= Index(petad::BOOK_DEPTH_MAX) && val[p] != 0) roots.push_back(p);', '', 'roots に「距離が 9999 以上」の局面を入れない'),
    ('roots_always', 672, 'region_cycles(tie, dist_exact ? &roots : nullptr, &restricted);', 'region_cycles(tie, &roots, &restricted);', '戻し経路の後でも roots に限って調べる'),
    ('loser_edges', 440, 'if (idx[c] == NONE && low[c] == comp && !chk[c]) { bad = true; break; }', 'if (idx[c] == NONE && low[c] == comp) { bad = true; break; }', '正値循環で、子が被王手でも違反にする'),
    ('depth_shortcut', 634, 'if (dist_exact) // 距離確定局面は方策を辿ると距離が1ずつ減って leaf に着く', 'if (true)', '戻し経路の後でも距離を depth に使う'),
    ('fifo_compact', 39, 'buf.erase(buf.begin(), buf.begin() + std::ptrdiff_t(head));', 'buf.erase(buf.begin(), buf.begin() + std::ptrdiff_t(head) + 1);', 'キューを詰めるときに、まだ出していない要素を 1 個余分に捨てる'),
    ('cc_own', 365, 'if (own_w <= -MATE) continue;', '', '連続王手の循環で、子の値が -32000 でも辺に入れる'),
]

# 結果を変えない変更と、その理由（証明は docs/proofs/fast-ref-equivalence.md の §7.4）。
EQUIVALENT = {
    'safety_check': 'cores[1] の偶数状態は全部被王手（補題 5 の (5a)）なので、消した条件は core 内の子では必ず成り立つ',
    'cores_sort': '並びが効くのは safety の結果を並べる順だけで、1 回の結果に同じ局面の 2 つの状態が両方入ることは無い（命題 S1）ので、並べ直さなくても結果の並びは同じ',
    'avoid_exit': '王手でない手の子は cores[0] に入らない（(5a)）ので、消した条件は「対象の外への手」の条件に含まれる',
    'signed_region': '距離で選び直しても勝ち側の方策は変わらないので、選び直した直後の方策に正値循環の違反は無い（命題 S4）',
    'fallback_region': '同じ理由で、戻し経路で新旧の手を混ぜても正値循環の違反は無い（命題 S4）',
    'cc_own': '値が -32000 の状態からは辺を出さない（F:355）ので、そこへ入る辺を足しても循環は増えない',
}

# (検査の名前, プログラム, 引数)。上から順に掛け、最初に不一致を出したところで止める。
BATTERY = [
    ('enumerate N=2 deg<=3', 'enumerate', ['2', '3', '-1,0,1,32000,-32000']),
    ('enumerate N=3 deg<=2', 'enumerate', ['3', '2', '-1,0,1']),
    ('lemmas designed', 'lemmas', ['designed']),
    ('lemmas random check', 'lemmas', ['random', 'check', '200000', '1', '12']),
    ('lemmas random mixed', 'lemmas', ['random', 'mixed', '200000', '1', '40']),
    ('lemmas random chain', 'lemmas', ['random', 'chain', '300', '1', '0']),
]


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    work = os.path.abspath(sys.argv[1])
    only = sys.argv[2:]
    known = [m[0] for m in MUTANTS]
    for name in only + list(EQUIVALENT):
        if name not in known:
            sys.exit('%s という名前の変更は無い' % name)
    os.makedirs(work, exist_ok=True)
    cxx = os.environ.get('CXX', 'g++')
    flags = os.environ.get('CXXFLAGS', '-O2').split()
    subprocess.check_call([sys.executable, os.path.join(ROOT, 'test', 'proof_checks', 'instrument.py'), os.path.join(work, 'hooked')])
    with open(FAST, 'rb') as f:
        lines = f.read().replace(b'\r\n', b'\n').decode('utf-8').split('\n')
    survived, refuted, tried = [], [], 0
    for name, number, old, new, what in MUTANTS:
        if only and name not in only:
            continue
        tried += 1
        if lines[number - 1].count(old) != 1:
            sys.exit('%s: %d 行目に %r が無い' % (name, number, old))
        changed = list(lines)
        changed[number - 1] = changed[number - 1].replace(old, new)
        header = os.path.join(work, 'mutant_%s.h' % name)
        with open(header, 'w', encoding='utf-8', newline='\n') as f:
            f.write('\n'.join(changed))
        common = [cxx, '-std=c++17'] + flags + ['-I' + os.path.join(ROOT, 'solver', 'upstream'), '-I' + os.path.join(ROOT, 'src'),
                  '-I' + os.path.join(work, 'hooked'), '-DPROOF_FAST_HEADER="%s"' % header]
        built = {}
        found = None
        for label, program, args in BATTERY:
            if program not in built:
                exe = os.path.join(work, '%s_%s' % (program, name))
                subprocess.check_call(common + [os.path.join(ROOT, 'test', 'proof_checks', program + '.cpp'), '-o', exe, '-lpthread'])
                built[program] = exe
            try:
                r = subprocess.run([built[program]] + args, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1800)
            except subprocess.TimeoutExpired:
                found = label + '（終わらない）'
                break
            if r.returncode != 0:
                found = label + ('' if r.returncode == 1 else '（異常終了 %d）' % r.returncode)
                break
        if name in EQUIVALENT:
            status = ('証明に反して不一致: ' + found) if found else '全部一致（結果を変えない変更）'
            if found:
                refuted.append(name)
        else:
            status = ('検出: ' + found) if found else '検出できず'
            if not found:
                survived.append(name)
        print('%-16s %-40s %s' % (name, status, what), flush=True)
        for exe in built.values():
            os.remove(exe)
    if survived:
        print('結果を変えるはずなのに検出できなかったもの: ' + ', '.join(survived))
    if refuted:
        print('結果を変えないはずなのに不一致が出たもの: ' + ', '.join(refuted))
    if survived or refuted:
        sys.exit(1)
    equivalent = sum(1 for m in MUTANTS if m[0] in EQUIVALENT and (not only or m[0] in only))
    print('%d 種類を試した。結果を変える %d 種類は全部検出し、結果を変えない %d 種類は全部一致した' % (tried, tried - equivalent, equivalent))


if __name__ == '__main__':
    main()
