---
name: prove-parallel
description: 主張が確定済み（証明は sorry）の複数の大問を、大問ごとにサブエージェントを立てて並列に証明し、主張が改変されていないかを検証する。「並列で証明」「まとめて証明」などのときに使う。主張がまだ雛形のときは state-parallel。
---

# 複数大問の並列証明

対象：主張（`def` と主定理）が commit 済みで、証明が `sorry` の `Solution.lean` 群。主張は書かない・変えない。

## 0. 準備

1. 対象ファイルを確定する（ユーザー指定。なければ `grep -rl sorry NyushiMath --include=Solution.lean` から聞く）。
2. 対象ファイルに未 commit の変更がないことを `git status --short <files>` で確認する。あればユーザーに確認する。
3. 基準 commit を記録する：`git rev-parse HEAD`。
4. 対象が Common を import しているなら、その Common を先に `lake build <module>` しておく（サブエージェントは `lake build` を使わないため）。

## 1. サブエージェントを起動

大問ごとに1つ、general-purpose エージェントを起動する。同時に3〜4個まで（Mathlib の elaboration はメモリを食う）。worktree は使わない（Mathlib キャッシュの再取得が重く、担当ファイルは重ならない）。

プロンプトのひな形：

```
大学入試数学の Lean 4 / Mathlib 形式化リポジトリ（NyushiMath）で、次のファイルの sorry を証明で埋めてほしい。

- 担当ファイル：<path>/Solution.lean
- 問題文：<path>/README.md

最初に CLAUDE.md と見本 NyushiMath/Tokyo/Y2026/Humanities/Problem01/Solution.lean を読み、規約に従うこと（補題は模範解答の1ステップ単位、補助補題は private にせず日本語 docstring を付ける）。

制約：
- 既存の def・主定理の主張・docstring は一切変えない。変えてよいのは sorry の置き換えと補題の追加、および使われていない仮定の名前への `_` の前置（unused variable の警告が出たとき。仮定は消さない）だけ。
- 担当ファイル以外は編集しない（NyushiMath.lean・Common も含む）。git commit もしない。
- 確認は `lake env lean <担当ファイル>` で行う。`lake build` は使わない（並列実行で衝突するため）。
- 証明できなかった箇所は sorry のまま残してよい。

最後に報告：埋めた定理、残った sorry とどこで詰まったか、`lake env lean` の最終結果。
```

## 2. 検証（各エージェント完了ごと）

1. 主張が変わっていないこと：

   ```
   git diff -U0 <基準commit> -- <file> | grep '^-[^-]'
   ```

   出力が `sorry` を含む行と、仮定名に `_` を前置しただけの行なら OK。`theorem … := by sorry` のように主張と `sorry` が同じ行にあると、このチェックは主張の書き換えを見逃す。その場合は `git diff <基準commit> -- <file>` で、該当する定理の主張を目で照合する。
2. 残った `sorry`：`grep -n sorry <file>`。
3. 規約を目視で確認する：補題の粒度、日本語 docstring、`private` を付けていないこと、担当外のファイルが変わっていないこと（`git status --short`）。

## 3. 仕上げ

全エージェントの完了後に `lake build` を実行し、全体が通ることを警告まで含めて確認する。自分では commit しない。ユーザーへの報告：大問ごとの完了 / 残った `sorry` / 詰まった箇所。ユーザーのレビュー（手直し・Lib への切り出しを含む）が済んで commit を頼まれてから、検証を通った大問をまとめて1つの commit にする（例：`Prove Kyoto 2026 science problems 1-5`）。
