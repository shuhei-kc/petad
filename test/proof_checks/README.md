# test/proof_checks — 同値性の証明に付く検査

`docs/proofs/fast-ref-equivalence.md`（Fast solver と Ref solver の同値性の証明）の、補題ごとの主張を機械で確かめる検査。
証明を読まなくても動かせる。証明の対象のファイル（`solver/upstream/peta_shock_solver.h`、`src/solve_pipeline.h`、`src/petad_fast_solver.h`）は読むだけで、変えない。

## 動かし方

```bash
test/proof_checks/run.sh /tmp/proof_checks
```

```bash
FULL=1 test/proof_checks/run.sh /tmp/proof_checks
```

1 つ目は短い版（4 コアで 10 分ほど）。2 つ目は全部（数時間）で、証明の文書の §7 の表はこちらの結果である。
要るものは C++17 のコンパイラ（g++ か clang++）と Python 3 だけ。作業用のファイルは引数のフォルダーにだけ作る。
不一致が 1 件でもあれば、最初の 1 件のグラフをファイル（`enumerate_fail.txt` か `lemmas_fail.txt`）に書いて、0 以外で終わる。

本番と同じコンパイラ・同じフラグで確かめるときは、環境変数で渡す。

```bash
CXX=clang++ CXXFLAGS="-O3 -ffast-math -march=corei7-avx" FULL=1 test/proof_checks/run.sh /tmp/proof_checks
```

## ファイル

| ファイル | 中身 |
|---|---|
| `run.sh` | 下の全部をビルドして走らせる |
| `enumerate.cpp` | 検査 E。小さいグラフを全部列挙して、Ref と Fast の成否・エラー文・出力 4 配列を比べる。元のファイルだけを使う |
| `instrument.py` | 対象の 2 ファイルに「途中の状態を読み出す行」だけを足した写しを作る。元のファイルの SHA-256 が証明の対象の版と違えば止まる |
| `lemmas.cpp` | 検査 L。補題ごとに、途中の状態を Ref・Fast・仕様（定義をそのまま書いた遅い計算）の 3 通りで比べる |
| `mutants.py` | 検査 M。Fast を 1 か所ずつわざと壊して、上の検査が見つけるかを確かめる |
| `graph_precondition.h` | 証明の前提 P1〜P4 を、solve の前に確かめる関数（採用するかは運用の判断。証明の文書の §8） |
| `precondition_test.cpp` | `graph_precondition.h` の試験 |

## 検査 E（enumerate）

```bash
enumerate N MAXDEG PALETTE [THREADS] [MINDEG]
```

局面数 N、1 局面の手数 MINDEG〜MAXDEG、leaf の評価値が PALETTE のどれか、というグラフを 1 つ残らず作る。
1 局面は「被王手か否か」×「手の並び（各手は leaf か、N 局面のどれかへの内部手）」で、自己ループ・同じ子への重複手・手のない局面・leaf と内部手の任意の並びを全部含む。
件数は (2 × Σ_d (PALETTE の個数 + N)^d)^N。

## 検査 L（lemmas）

```bash
lemmas designed
lemmas enum N MAXDEG PALETTE [THREADS] [MINDEG]
lemmas random mixed|check|chain CASES SEED MAXN [THREADS]
```

1 つのグラフについて、次を順に確かめる。左の番号は証明の補題。

| 補題 | 確かめること |
|---|---|
| — | 元のファイルどうしで、成否・エラー文・4 配列が同じ（検査 E と同じ）。写しが元と同じ結果を返す（読み出しの行が動作を変えていない） |
| 4.17 | エラー文は、入力検査の 2 つと相互王手の、3 つのどれか。Conflicting（命題 S1）、Cannot interrupt（命題 S2）、certify 由来のエラー（補題 11・13・20、命題 S3）は出ない。出たら命題の反例なので、そのグラフを書き出して止まる |
| 1 | 入力検査のエラーが、仕様（最初に当たる局面と文）と同じ |
| 4 | 相互王手の判定が、仕様（状態のグラフの到達可能性）と同じ |
| 5 | cores が Ref と Fast で同じ。cores[1] が cores[0] の φ 像。仕様と同じ |
| 6、7 | a.value が Ref と Fast で同じ。b.value が a.value の φ 像。仕様（順序に依らない定義。一部は 32000 個の閾値を全部回す）と同じ。選ぶ手が同じ（`LEAF_FIRST` の読み替えを含む）。値を付ける順（どの状態に、どの順で）が Ref と Fast で同じ |
| 8 | Conflicting の判定。values が対称。局所ミニマックス |
| 9 | avoid_checks の対象と到達済みの集合が Ref と Fast で同じ。player 1 の側が φ 像。仕様（最小不動点）と同じ |
| 命題 C（§6） | Conflicting に掛からないとき、positive(1) が値を付ける出来事の列（状態・閾値・選んだ手）が、positive(0) の列の φ 像。avoid_checks(1) が到達済みにした順を「自分の状態の列」と「相手の状態の列」に分けると、それぞれ avoid_checks(0) の φ 像で、記録した手も同じ。2 つを混ぜた全体の順が φ 像にならなかった件数を数える |
| 10、11 | 穴埋め後の方策が値を保つ手で、Ref と Fast で同じ、かつ対称。その方策で certify の 2 つの検査が両 player とも通る（仕様） |
| 14 | 距離が対称で、Ref と Fast で同じ。仕様（層ごとの定義）と同じ。選び直した方策が同じ。距離に合う手が必ず見つかる |
| 17 | roots が定義どおり。roots を除くと循環が残らない（`by_policy` と `tie` の両方）。戻し経路の後は roots を通らない循環があり得るので、その件数を数える |
| 12、15、16、18 | 選び直した方策の certify の成否が、仕様（両 player の検査 (a)(b)）と同じ。player 1 の結果が player 0 の φ 像。戻し経路に入るかどうか・印の付く局面・戻した後の方策が同じ |
| S4（4.17） | 距離による選び直しで、値が正の局面の方策が変わらない。選び直した直後の方策にも、戻し経路で新旧の手を混ぜたものにも、正値循環の違反が無い（仕様） |
| 19 | depth が、仕様（方策を辿った道の長さを 9999 で止めたもの）と同じ |
| 20 | 同点の制限が Ref と Fast で同じで、仕様とも同じ。player 0 の印だけで決まる。制限した後の certify が両 player とも通る（仕様） |
| — | 報告用の数（`core_states` など）が Ref と Fast で同じ |

仕様との比較のうち到達可能性の閉包を使うものは、状態が 192 個（局面 96 個）以下のグラフでだけ行う。それより大きいグラフ（`chain` など）では、Ref と Fast の比較と、線形時間でできる仕様との比較だけを行う。

入力の作り方:

- `designed`: 手で作ったグラフ。D0 は局面 0 個。D1 は「同じ局面の 2 つの状態が 1 つの core に入る」形（14,641 通り。そのうち 1 つは文書の §6 の例で、avoid_checks が到達済みにする順が文書のとおりであることも確かめる）。
  D2・D3 は「距離がちょうど 9999 / 9998」の形。
  D4 は「戻し経路の後、同点の手のグラフに roots を通らない循環ができる」形（7 局面）。D5 は「Fast のキューが、読み終えた前半を消して詰める」形（約 315 万局面。メモリを 0.7 GB ほど使う）。
  それぞれ、なぜその形が要るかは証明の文書の §7.3。
- `enum`: 検査 E と同じ全数列挙。
- `random mixed`: 局面数 1〜MAXN。被王手の割合・leaf の割合・手数・評価値の分布・近い局面へつなぐ割合・重複手を、グラフごとに変える。まれに手のない局面と範囲外の leaf を混ぜる。
- `random check`: `mixed` の、被王手が多く leaf が少ないもの（王手循環が多い）。
- `random chain`: 1 万〜2 万局面の一本道に、脇道・戻り・同点・循環を混ぜたもの（depth が 9999 に届く）。

乱数は自前の生成器（splitmix64）なので、コンパイラや標準ライブラリが違っても同じ SEED なら同じ入力になる。

## 検査 M（mutants）

```bash
python3 test/proof_checks/mutants.py /tmp/proof_mutants
```

Fast の写しを 1 か所だけ書き換えて（`src/` のファイルは変えない）、検査 E と検査 L に掛ける。書き換えの一覧と理由は `mutants.py` の先頭にある。
書き換えには 2 種類ある。結果を変えるはずのもの（検査が見つけなければ失敗）と、結果を変えないことを証明できるもの（検査が何も見つけないことを確かめる。証明は文書の §7.4）。
名前を並べると、その書き換えだけを試す。

```bash
python3 test/proof_checks/mutants.py /tmp/proof_mutants roots_always signed_region
```

## 対象の版が変わったら

`instrument.py` は、対象の 4 ファイルの SHA-256（改行を LF にそろえたもの）が証明の対象の版と違えば止まる。
ファイルを変えたときは、証明の該当する補題を読み直し、`instrument.py` の `PINNED` と `HOOKS`（行番号と行の中身）、`mutants.py` の `MUTANTS` を直してから走らせる。
