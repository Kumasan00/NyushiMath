# TodaiMath

東大入試数学の Lean 4 / Mathlib による形式化。

## 書き方規約

- 想定読者は Lean / Mathlib を読める人。問題文と主張を見比べて納得でき、証明の流れも追えることを優先する。
- コメント・docstring は日本語。
- 見本：`TodaiMath/Y2026/Humanities/Problem01/Solution.lean`。ファイル形式は雛形（`scripts/add-year.sh`）に従う。
- 新年度は `scripts/add-year.sh YEAR` で雛形を作る。理文共通問題は `TodaiMath/Y{年}/Common/{名前}/` に置く。
- 問題の設定は `def` に切り出し、docstring に問題文のどの条件かを1行で書く。
- 主定理名は小問ごとに `part1`, `part2`, …。小問がなければ `main`。
- 「求めよ」型は答えを主張に直接書く（`answer` 定義に分けない）。範囲を問う問題は `(∃ …, 条件 ∧ 値 = S) ↔ S ∈ …` の形。
- 補助補題は `private` にせず、docstring を付けて公開する（doc-gen4 で公開ドキュメントになる）。
- 1つの証明が30行を超えたら補題に分ける目安。
- その他は Mathlib のスタイルに従う。
