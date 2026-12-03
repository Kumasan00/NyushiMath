# NyushiMath

大学入試数学の Lean 4 / Mathlib による形式化。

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
- 空欄補充型（マーク式を含む）は「求めよ」型として書く。
  - 主定理は空欄ごとでなく小問ごと。1つの小問の空欄は `∧` でまとめ、入れ子の小問は `part2_1` のようにする。docstring には空欄記号も書く（`(1) (ア) …、(イ) …`）。
  - マークの桁や「根号の中を最小に」などの解答形式は主張に入れず、値だけを書く。
  - 式で答える空欄は `∀ t, 条件 → 値 = f t`、「軌跡の方程式は (オ) = 0」は点集合の等式で書く。
  - 前の空欄の答えを参照する設定（「t が (イ) < t < (ウ) を満たすとき」）は `def` に値を書き込み、docstring に「(イ)(ウ) の値を代入」と添える。
  - 選択肢から選ぶ問いは、正解の選択肢の数学的内容を主張にする（選択肢の番号は書かない）。
- 大学が出題ミスを発表した問題（小問）は形式化しない（仮定を足して直すこともしない）。README.md には問題文を起こし、問題として成り立っていないこと（大学の発表内容）を書く。
- 大学が訂正・補足を出した問題は、README.md に訂正後の問題文だけを書く（訂正前の文は残さない）。補足は問題文の後に別段落で、出所が分かるように書く（例：`補足説明（試験中に配布）：…`）。主張は訂正・補足を反映した問題文に従う。

## 証明の書き方

- 補題は模範解答の1ステップ（解答で1文になる主張）の単位で切る。
- 補助補題は `private` にせず、docstring を付けて公開する（doc-gen4 で公開ドキュメントになる）。
- コメント・docstring は日本語。その他は Mathlib のスタイルに従う。
- `sorry` を残した commit は可。主張だけ先に確定してよい。

## Lib

`NyushiMath/Lib/` には、受験数学で公式として証明なしに使われるが Mathlib に（その形では）ない定理を置く（例：2曲線で挟まれた面積 = ∫(上 - 下)、1/6公式）。

- 置くのは定理だけ。`def` は置かない（主張の照合で Lib まで読ませないため）。主張の `def` は Mathlib の言葉だけで書く。
- 2問以上で使うもの、または受験で公式として定着しているものに限る。Mathlib にそのままあるものは置かない。
- 主張は受験での形（`∫ x in a..b`、`Set.Icc` など）で書き、docstring に公式名を書く。
- namespace は `NyushiMath`。Solution.lean では雛形の `public import Mathlib` の後に `import NyushiMath.Lib.…` を足し（Lib は証明でしか使わないので `public` を付けない。Lib や Common 経由の推移的な Mathlib import に頼らない）、`NyushiMath.…` と完全修飾で呼んで Lib の定理だと分かるようにする。

## 対象

2025年度入試（現行学習指導要領の初年度）以降の、次の大学の一般選抜（前期日程・後期日程）の数学。共通テスト利用方式、数学単独でない試験（総合問題など）は対象外。

- 国立：東京大学 `Tokyo`、京都大学 `Kyoto`、大阪大学 `Osaka`、名古屋大学 `Nagoya`、東北大学 `Tohoku`、九州大学 `Kyushu`、北海道大学 `Hokkaido`、東京科学大学 `ScienceTokyo`、一橋大学 `Hitotsubashi`
- 私立：早稲田大学 `Waseda`（商学部・社会科学部・教育学部・理工学部）、慶應義塾大学 `Keio`（経済学部・商学部・医学部・薬学部・理工学部）

## 構成

- 見本：`NyushiMath/Tokyo/Y2026/Humanities/Problem01/Solution.lean`。
- `NyushiMath/{大学}/Y{年}/{コース}/Problem{NN}/`：`README.md`（問題文。Markdown + LaTeX）と `Solution.lean`。問題文は README.md が正本。
  - コースは問題冊子の単位。国立は `Science`（理系）/ `Humanities`（文系）、コースが1つなら文系の大学（一橋）は `Humanities`。東京科学大は `SciEng`（理工学系）/ `MedDent`（医歯学系。医学科の冊子を使い、歯学科の冊子は扱わない）。私立は学部（`SciEng`、`Medicine`、`Economics`、`Commerce`、`SocialSciences`、`Education`、`Pharmacy` など）。
  - 後期日程はコース名に `Late` を前置する（`LateScience`、`LateHumanities` など）。前期日程は何も付けない。
  - README.md の末尾に `## 答え` 節を置き、小問ごとに答えだけを問題文と同じ記法で書く（過程は書かない）。問題文を README.md に起こすときに一緒に書く。主張を書いたら、主定理の結論と一致することを確かめる。示せ型の小問は `(1) 証明問題（[Solution.lean](Solution.lean) の \`part1\`）` と書く。問題文がリンクだけの README.md（共通問題）には書かず、問題文を置いた README.md に書く。
- 雛形は `scripts/add-year.sh 大学 年 [コース:問題数 …]` で作る（東大以外は `コース:問題数` が必須）。ファイル形式は雛形に従う。新しいコース名はスクリプトの `course_label` に追加する。
- `NyushiMath.lean` は `scripts/update-imports.sh` が生成する（`add-year.sh` も最後に呼ぶ）。Common や Lib のファイルを追加したら再実行する。
- 共通問題：同じ大学・同じ年度の複数コースで共通の問題だけが対象。本体は `NyushiMath/{大学}/Y{年}/Common/{名前}/` に置き、主定理名は主となるコース（国立は理系、私立は理工学部）の小問番号に合わせる。各コースの `Problem{NN}` は README.md から Common へリンクし、Solution.lean は Common を import して自コースの小問番号で `partN` を再掲する（例：`NyushiMath/Tokyo/Y2026/Humanities/Problem04`）。大学や年度をまたいで使う事実は Lib に置く。

## コマンド

- `lake exe cache get`：Mathlib のビルド済みキャッシュを取得。
- `lake build NyushiMath.Tokyo.Y2026.Humanities.Problem01.Solution`：1ファイルを確認。全体は `lake build`。
