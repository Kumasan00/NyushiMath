---
name: prove-parallel
description: 主張が確定済み（証明は sorry）の複数の大問を、大問ごとにサブエージェントを立てて並列に証明し（別解の追加を含む）、主張が改変されていないかを検証する。「並列で証明」「まとめて証明」「別解を書く」などのときに使う。主張がまだ雛形のときは state-parallel。
---

# 複数大問の並列証明

対象：主張（`def` と主定理）の PR が main に merge 済みで、証明が `sorry` の `Solution.lean` 群、または別解（CLAUDE.md「証明の書き方」）を足したい `Solution.lean` 群。主張は書かない・変えない。

## 0. 準備

1. 対象ファイルを確定する（ユーザー指定。なければ `grep -rl sorry NyushiMath --include=Solution.lean` から聞く）。
2. 対象ファイルに未 commit の変更がないことを `git status --short <files>` で確認する。あればユーザーに確認する。main を最新にして、そこからブランチ `prove/{大学}-{年}`（別解だけなら `alt/{大学}-{年}-{内容}`）を切る（CLAUDE.md「Issue と PR」）。大学×年度の Issue の番号を控える。
3. 基準 commit を記録する：`git rev-parse HEAD`（ブランチを切った main の HEAD）。
4. 別解の指定を整理する：ユーザーが小問と手法を指定したら（例：「(2) を複素数で」）、大問ごとにプロンプトの「別解」欄に書く。対象の大問に開いた別解候補の Issue があれば（`gh issue list --label alt --state open`）、どれを今回やるかユーザーに確かめ、その種類・手法名・方針を「別解」欄に書く。指定がなければ「指定なし」と書く（エージェントが、本番で使える手法や数学的に有用な解法を選んで別解を書く）。
5. 対象が Common を import しているなら、その Common を先に `lake build <module>` しておく（サブエージェントは `lake build` を使わないため）。

## 1. サブエージェントを起動

大問ごとに1つ、general-purpose エージェントを起動する。同時に3〜4個まで（Mathlib の elaboration はメモリを食う）。worktree は使わない（Mathlib キャッシュの再取得が重く、担当ファイルは重ならない）。

プロンプトのひな形：

```
大学入試数学の Lean 4 / Mathlib 形式化リポジトリ（NyushiMath）で、次のファイルの sorry を証明で埋めてほしい。

- 担当ファイル：<path>/Solution.lean
- 問題文：<path>/README.md
- 別解：<指定された小問と手法。なければ「指定なし」>

最初に CLAUDE.md と見本 NyushiMath/Tokyo/Y2026/Humanities/Problem01/Solution.lean を読み、規約に従うこと（補題は模範解答の1ステップ単位、補助補題は private にせず日本語 docstring を付ける）。

制約：
- 既存の def・主定理の主張・docstring は一切変えない。変えてよいのは sorry の置き換え、補題の追加、別解の追加、および使われていない仮定の名前への `_` の前置（unused variable の警告が出たとき。仮定は消さない）だけ。すでに証明が書かれている定理の証明も変えない。
- 別解は CLAUDE.md の規約どおり、主定理の後に `namespace Alt.{手法名}` で置く。定理名と主張は主定理と同じにする（主張は主定理から字面どおり写す）。docstring は `(2) 別解（手法）：…`。
- 別解の指定が「指定なし」でも、本番で使える手法や数学的に有用な解法は、できるだけ別解として置く（CLAUDE.md の3つの場合のどれでもよい）。例：模範解答として知られる解法が複数あって筋が違うもの、大学数学や Mathlib の一般的な定理で見通しよく示せるもの、受験で証明なしに使われる事実の sorry を全探索で回避できるもの。主証明が本番で実行できる方法では詰まったが、高校範囲外の手法なら示せるときは、主証明を sorry のまま残し、別解を置く。主証明と筋が同じで書き方が違うだけのものは別解にしない。
- 別解にも主証明と同じく sorry を残してよい。書き切れなかった別解も、方針が補題の形で立っていれば sorry つきで残す。ただし「sorry の回避」の別解には sorry を残さない。
- 担当ファイル以外は編集しない（NyushiMath.lean・Lib・Common も含む）。git commit もしない。
- 証明を書く前に、使う事実（公式・答案で暗黙に前提する事実・型や成分の言い換え）が NyushiMath/Lib/ にないか探す（CLAUDE.md「Lib」節の「使い方」。モジュール docstring の一覧と定理の docstring を、公式名・式・Mathlib の用語で grep する）。あれば `import NyushiMath.Lib.…` を足して `NyushiMath.…` と完全修飾で使い、担当ファイルで導き直さない。Lib の定理が合わない（仮定が強い、型が違う）とき・Lib に置くべき事実に気づいたときは、担当ファイルの補題で済ませ、報告に書く。
- 確認は `lake env lean <担当ファイル>` で行う。`lake build` は使わない（並列実行で衝突するため）。
- Lean が便宜上決めている値（`x / 0 = 0`、負の数の `√` = 0、`ℕ` の引き算の切り捨てなど）に頼らない（CLAUDE.md「証明の書き方」）。分母 ≠ 0 などは問題文の仮定から導いて使う。field_simp・simp が黙って閉じた場合も確かめる。
- 証明できなかった箇所は sorry のまま残してよい。

最後に報告：埋めた定理、足した別解（小問・手法・どの場合に当たるか）、残った sorry とどこで詰まったか、Lib に置くべき事実・合わなかった Lib の定理、`lake env lean` の最終結果。
```

## 2. 検証（各エージェント完了ごと）

1. 主張が変わっていないこと：

   ```
   git diff -U0 <基準commit> -- <file> | grep '^-[^-]'
   ```

   出力が `sorry` を含む行と、仮定名に `_` を前置しただけの行なら OK（別解は追加だけなので、ここには出ない）。`theorem … := by sorry` のように主張と `sorry` が同じ行にあると、このチェックは主張の書き換えを見逃す。その場合は `git diff <基準commit> -- <file>` で、該当する定理の主張を目で照合する。
2. 残った `sorry`：`grep -n sorry <file>`。
3. 別解があれば（`grep -n '^namespace Alt\.' <file>`）、`lake build <module>` してから（同時に走らせる `lake build` は自分の1つだけにする）、スクラッチパッドに次のファイルを書いて `lake env lean` で確かめる。別解ごとに2行足す。

   ```lean
   import <module>
   open <namespace> in
   example : type_of% @part2 = type_of% @Alt.Complex.part2 := by with_reducible rfl
   #print axioms <namespace>.Alt.Complex.part2
   ```

   エラーがなければ OK（主張が主定理と一致）。axioms の `sorryAx` は、手順 2 で見た残した `sorry` か、受験で証明なしに使う事実の `sorry` に由来するなら OK。「sorry の回避」の別解は `sorryAx` がないこと。
4. 規約を目視で確認する：Lean の便宜上の値に頼っていないこと（`grep -nE 'div_zero|inv_zero|sqrt_eq_zero|log_zero|tsub_eq_zero|deriv_zero_of_not|integral_undef' <file>`。分母 ≠ 0 などに当たる仮定に `_` が前置されていたら、その仮定を使わずに閉じた理由を確かめる）、補題の粒度、日本語 docstring、`private` を付けていないこと、Lib の定理を完全修飾（`NyushiMath.…`）で呼び、Lib にある事実を導き直していないこと、担当外のファイルが変わっていないこと（`git status --short`）。別解は、手法名の namespace と docstring の括弧書き、CLAUDE.md の3つの場合のどれに当たるか、主証明と筋が違うか。

## 3. 仕上げ

全エージェントの完了後に `lake build` を実行し、全体が通ることを警告まで含めて確認する。自分では commit しない。ユーザーへの報告：大問ごとの完了 / 足した別解（小問・手法） / 残った `sorry` / 詰まった箇所。Lib に切り出せそうな補題・書けなかった別解に気づいたら、Lib 候補・別解候補の Issue にするかユーザーに確かめる。受験で証明なしに使う事実として `sorry` のまま置いた定理は、PR を作る前に `fact` の Issue を立てる（CLAUDE.md「Issue と PR」）。ユーザーのレビュー（手直し・Lib への切り出しを含む）が済んで頼まれてから、検証を通った大問をまとめて1つの commit にして push し、PR を作る（タイトルは `Prove Kyoto 2026 science problems 1-5` の形、ラベル `proof`（別解は `alt`）と大学、本文は `.github/pull_request_template.md` に従う）。大学×年度の Issue は `Refs #N`、この PR でその Issue の作業が終わるなら `Closes #N`。片付けた別解候補の Issue も `Closes #N`。merge はユーザーが行う。
