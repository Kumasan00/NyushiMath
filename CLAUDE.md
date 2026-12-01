# TodaiMath

東大入試数学の Lean 4 / Mathlib による形式化。

## 原則

Lean が保証するのは証明の正しさだけで、主張が問題文どおりかは人が照合するしかない。規約はこの照合を楽で確実にするためにある。優先順位は「主張の忠実さ > 証明の読みやすさ > 短さ」。想定読者は Lean / Mathlib を読める人。

## 主張の書き方

- 問題の設定は `def` に切り出し、docstring に問題文のどの条件かを1行で書く。
- `def` には問題文の条件を字面どおりに書く。解答の途中で導く事実（言い換え・計算結果）は入れず、補題として証明する。
  - 例：「頂点が (-3, 1)」は `∃ a, ∀ x, f x = a * (x + 3) ^ 2 + 1` と書く（「2根の中点が -3」とは書かない）。「囲まれる図形の面積」は点集合の `volume` で書く（定積分では書かない）。
- 問題文にない仮定は足さない。
- 「求めよ」型は答えを主張に直接書き、主張だけ読めば答えがわかるようにする（`answer` 定義に分けない）。
  - 範囲：`(∃ …, 条件 ∧ 値 = S) ↔ S ∈ …`
  - 最大値・最小値：`IsGreatest (f '' D) M` / `IsLeast (f '' D) m`
- 主定理名は小問ごとに `part1`, `part2`, …。小問がなければ `main`。docstring は `(1) …` と小問番号から始め、結論を1文で書く。

## 証明の書き方

- 補題は模範解答の1ステップ（解答で1文になる主張）の単位で切る。
- 補助補題は `private` にせず、docstring を付けて公開する（doc-gen4 で公開ドキュメントになる）。
- コメント・docstring は日本語。その他は Mathlib のスタイルに従う。
- `sorry` を残した commit は可。主張だけ先に確定してよい。

## Lib

`TodaiMath/Lib/` には、受験数学で公式として証明なしに使われるが Mathlib に（その形では）ない定理を置く（例：2曲線で挟まれた面積 = ∫(上 - 下)、1/6公式）。

- 置くのは定理だけ。`def` は置かない（主張の照合で Lib まで読ませないため）。主張の `def` は Mathlib の言葉だけで書く。
- 2問以上で使うもの、または受験で公式として定着しているものに限る。Mathlib にそのままあるものは置かない。
- 主張は受験での形（`∫ x in a..b`、`Set.Icc` など）で書き、docstring に公式名を書く。
- namespace は `TodaiMath`。Solution.lean では `public import TodaiMath.Lib.…` とし、`TodaiMath.…` と完全修飾で呼んで Lib の定理だと分かるようにする。

## 構成

- 見本：`TodaiMath/Y2026/Humanities/Problem01/Solution.lean`。
- `TodaiMath/Y{年}/{Science|Humanities}/Problem{NN}/`：`README.md`（問題文。Markdown + LaTeX）と `Solution.lean`。問題文は README.md が正本。
- 新年度は `scripts/add-year.sh YEAR` で雛形を作る。ファイル形式は雛形に従う。`TodaiMath.lean` もこのスクリプトが生成するので、Common や Lib のファイルを追加したら再実行する（既存の Solution.lean は上書きされない）。
- 理文共通問題：本体は `TodaiMath/Y{年}/Common/{名前}/` に置き、主定理名は理科の小問番号に合わせる。各コースの `Problem{NN}` は README.md から Common へリンクし、Solution.lean は Common を import して自コースの小問番号で `partN` を再掲する（例：`TodaiMath/Y2026/Humanities/Problem04`）。

## コマンド

- `lake exe cache get`：Mathlib のビルド済みキャッシュを取得。
- `lake build TodaiMath.Y2026.Humanities.Problem01.Solution`：1ファイルを確認。全体は `lake build`。
