#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# Copyright (C) 2026 478 (shuhei-kc)
"""証明の対象の2ファイルに、途中の状態を読み出すための行を足した写しを作る。

  python3 test/proof_checks/instrument.py OUT_DIR

作るもの:
  OUT_DIR/hooked_peta_shock_solver.h   solver/upstream/peta_shock_solver.h + 読み出しの行
  OUT_DIR/hooked_petad_fast_solver.h   src/petad_fast_solver.h + 読み出しの行

守っていること（第三者が確かめられるように）:
  - 元のファイルの SHA-256（改行を LF にそろえたもの）が、証明が対象にした版と同じでなければ止まる。
  - 足すのは「PROOF_...(...)」という1行だけ。元の行は1文字も変えない・消さない・並べ替えない。
    作った写しから PROOF_ で始まる行を取り除くと、元のファイル（LF）とバイト単位で同じになる。これを毎回確かめてから書き出す。
  - 足す場所は「行番号」と「その行の中身」の両方で指定し、どちらかが合わなければ止まる。
  - PROOF_... はマクロで、test/proof_checks/lemmas.cpp が定義する。引数を写し取るだけで、solver の状態は変えない。
"""
import hashlib
import os
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))

# 改行を LF にそろえたときの SHA-256。リポジトリによって CRLF で置いてあるファイルがあるので、LF にそろえてから比べる。
PINNED = {
    'solver/upstream/peta_shock_solver.h': '477e3ac4e25e43f173ec620b8a7d0f5bd3ba44c255d6b2cc1d9da4e574e42507',
    # リポジトリにある形（CRLF）の SHA-256 は 88b60f8ff99d4be1680952528272b8d992493c483c281c2f7f80c8a5075abfcd
    'src/petad_fast_solver.h': '3bdae56d719219b25bc882fdfa89c9c6dc9a4d055e35d6423cb6af5dc9a4e429',
    'src/solve_pipeline.h': '908e56f167343362e40babbc2b3d920468cf1a230a760e85d4a70033c8593b39',
    'src/output_compare.h': '8e3eab6a409d527445086be98d1f15fed31b99aa56c1b36e311e5cdd3b7363ea',
}

# (行番号, その行の中身（前後の空白を除く）, 'before' か 'after', 足す行)
HOOKS = {
    'solver/upstream/peta_shock_solver.h': [
        (235, 'queue.push_back(v);', 'after', 'PROOF_REF_ADMIT(player, v, level, j)'),
        (285, 'queue.push_back(i);', 'after', 'PROOF_REF_AVOID_REACH(player, active[i], j)'),
        (308, 'bool ok = true;', 'before', 'PROOF_REF_AVOID(player, active, reached)'),
        (412, 'const auto guaranteed = policy; // depthの選好よりも優先すべき、検証済みの元の保証手。', 'before', 'PROOF_REF_DISTANCE(distance)'),
        (427, 'if (certify()) return true;', 'before', 'PROOF_REF_DEPTH_POLICY(policy)'),
        (427, 'if (certify()) return true;', 'after', 'PROOF_REF_FALLBACK()'),
        (434, '}, &restricted);', 'after', 'PROOF_REF_RESTRICTED_RAW(restricted)'),
        (440, 'return certify();', 'before', 'PROOF_REF_REVERTED(restricted, policy)'),
        (456, 'auto a = positive(0), b = positive(1);', 'before', 'PROOF_REF_CORES(cores[0], cores[1])'),
        (456, 'auto a = positive(0), b = positive(1);', 'after', 'PROOF_REF_POSITIVE(a.value, a.choice, b.value, b.choice)'),
        (470, 'return certify();', 'before', 'PROOF_REF_FILLED(values, policy)'),
    ],
    'src/petad_fast_solver.h': [
        (36, 'const Index v = buf[head++];', 'after', 'PROOF_FAST_POP(v)'),
        (334, 'bool ok = true;', 'before', 'PROOF_FAST_AVOID(active, reached)'),
        (491, 'if (!cores[0].empty()) local_index.assign(size_t(npos) * 2, -1);', 'before', 'PROOF_FAST_CORES(cores[0], cores[1])'),
        (512, 'positive0(value, choice, left, order, first, level_count, has_leaf);', 'after', 'PROOF_FAST_POSITIVE(value, choice)'),
        (550, 'auto by_policy = [&](Index p, Index j) { return policy[p] == j; };', 'before', 'PROOF_FAST_FILLED(val, policy)'),
        (589, 'mark("distance");', 'before', 'PROOF_FAST_DISTANCE(dist)'),
        (614, 'if (!ok) {', 'before', 'PROOF_FAST_DEPTH_POLICY(policy, dist, roots, dist_exact, ok)'),
        (620, 'for (Index p = 0; p < npos; ++p) if (restricted[p]) policy[p] = guaranteed[p];', 'before', 'PROOF_FAST_FALLBACK(restricted)'),
        (627, 'mark("signed_depth");', 'before', 'PROOF_FAST_SIGNED_DONE(policy, dist_exact)'),
        (680, 'mark("ties");', 'before', 'PROOF_FAST_TIES(restricted, depth, roots, dist_exact)'),
    ],
}

OUT_NAMES = {
    'solver/upstream/peta_shock_solver.h': 'hooked_peta_shock_solver.h',
    'src/petad_fast_solver.h': 'hooked_petad_fast_solver.h',
}


def read_lf(rel):
    with open(os.path.join(ROOT, rel), 'rb') as f:
        data = f.read().replace(b'\r\n', b'\n')
    digest = hashlib.sha256(data).hexdigest()
    if digest != PINNED[rel]:
        sys.exit('%s: SHA-256 (LF) は %s。証明が対象にした版 %s と違うので止める。' % (rel, digest, PINNED[rel]))
    return data


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    out_dir = sys.argv[1]
    os.makedirs(out_dir, exist_ok=True)
    for rel in PINNED:
        data = read_lf(rel)
        if rel not in HOOKS:
            continue
        lines = data.decode('utf-8').split('\n')
        before, after = {}, {}
        for number, text, where, hook in HOOKS[rel]:
            if lines[number - 1].strip() != text:
                sys.exit('%s:%d の中身が想定と違う: %r' % (rel, number, lines[number - 1]))
            if not hook.startswith('PROOF_'):
                sys.exit('足す行は PROOF_ で始めること: %r' % hook)
            (before if where == 'before' else after).setdefault(number, []).append(hook)
        result = []
        for i, line in enumerate(lines, 1):
            result.extend(before.get(i, []))
            result.append(line)
            result.extend(after.get(i, []))
        stripped = [line for line in result if not line.startswith('PROOF_')]
        if '\n'.join(stripped).encode('utf-8') != data:
            sys.exit('%s: PROOF_ の行を除いても元に戻らない' % rel)
        target = os.path.join(out_dir, OUT_NAMES[rel])
        with open(target, 'wb') as f:
            f.write('\n'.join(result).encode('utf-8'))
        print('%s -> %s（%d 行を足した）' % (rel, target, len(result) - len(lines)))
    print('対象の版の SHA-256（LF）:')
    for rel, digest in PINNED.items():
        print('  %s  %s' % (digest, rel))


if __name__ == '__main__':
    main()
