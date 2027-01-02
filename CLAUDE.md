# NyushiMath

大学入試数学の Lean 4 / Mathlib による形式化。

## 原則

Lean が保証するのは証明の正しさだけで、主張が問題文どおりかは人が照合するしかない。規約はこの照合を楽で確実にするためにある。優先順位は「主張の忠実さ > 証明の読みやすさ > 短さ」。想定読者は Lean / Mathlib を読める人。

## 対象

1985年度入試以降の、大学の一般選抜（2020年度入試までは一般入試。国公立大学は前期日程・後期日程で、その区分がない年度は2次試験）の数学。共通テスト・センター試験の利用方式、数学単独でない試験（総合問題など）は対象外。

問題文の保存と形式化は別の段階で、形式化していない問題は問題文（README.md）だけを置く（「構成」節）。

これまでに扱った大学（学部・日程を挙げた大学は、その学部・日程）：

- 国立：東京大学 `Tokyo`、京都大学 `Kyoto`、大阪大学 `Osaka`、名古屋大学 `Nagoya`、東北大学 `Tohoku`、九州大学 `Kyushu`、北海道大学 `Hokkaido`、東京科学大学 `ScienceTokyo`、東京工業大学 `TokyoTech`（2024年度まで。2025年度からは東京科学大学の理工学系）、一橋大学 `Hitotsubashi`、千葉大学 `Chiba`、神戸大学 `Kobe`、筑波大学 `Tsukuba`、横浜国立大学 `YNU`、電気通信大学 `UEC`、浜松医科大学 `HamamatsuMed`、滋賀医科大学 `ShigaMed`
- 公立：京都府立医科大学 `KyotoPrefMed`、奈良県立医科大学 `NaraMed`（後期）、和歌山県立医科大学 `WakayamaMed`
- 私立：早稲田大学 `Waseda`（商学部・社会科学部・教育学部・基幹理工学部・創造理工学部・先進理工学部）、慶應義塾大学 `Keio`（経済学部・商学部・医学部・薬学部・理工学部）、東京理科大学 `TUS`（理学部第一部。冊子は「学部共通」と「数学科・応用数学科指定」の2つ）、東京慈恵会医科大学 `Jikei`（医学部医学科）、日本医科大学 `NMS`（医学部 前期・後期）、大阪医科薬科大学 `OMPU`（医学部 前期・後期）

大学の ID と名前は `metadata.json` の `universities` と GitHub の大学のラベル（名前が ID、説明が大学名）に揃える。大学を足すときは、この3つとリポジトリ直下の README.md の「対象」を直す。

## 構成

- `NyushiMath/{大学}/Y{年}/{コース}/Problem{NN}/`：`README.md`（問題文。Markdown + LaTeX）と `Solution.lean`。問題文は README.md が正本。形式化していない問題は README.md だけを置き、`Solution.lean` は主張を書くときに足す。
- 見本：`NyushiMath/Tokyo/Y2026/Humanities/Problem01/Solution.lean`。ファイル形式は雛形（`scripts/add-year.sh` が作る）に従う。モジュール docstring には、雛形の見出しと問題文へのリンクのほか、記法・表し方の注記（「さいころを n 回投げた結果を `ω : Fin n → Fin 6` で表す」など）と共通問題の注記（「共通問題」節）だけを書き、解法の方針は書かない。
- コースは問題冊子の単位。
  - 国公立は `Science`（理系）/ `Humanities`（文系）。冊子が1つの大学は、文系の大学（一橋）なら `Humanities`、理系の大学（東工大）なら `Science`、医科大学なら `Medicine`。電通大は学域が1つなので `InfoEng`（情報理工学域）。冊子が文理共通なら `General`（千葉・筑波）。京大の2007〜2010年度は理系の冊子が2つなので `ScienceKo`（理系・甲）/ `ScienceOtsu`（理系・乙）。京大の1989〜1991年度の後期は理学部とそれ以外の理系で問題が違うので、理学部を `FacultyOfScience`（理学部）、それ以外を `Science` とする（`LateFacultyOfScience`・`LateScience`）。阪大の1989〜1996年度の後期も、理学部と工学部・基礎工学部で問題が違うので、同じように分ける。阪大の2013〜2016年度の前期にあった理学部数学科の専門数学は `Math`（理学部数学科 専門数学）。北大の1985〜1994年度（1990年度からは前期）は理系の冊子が2つなので `ScienceI`（理I系・医・歯）/ `ScienceIIAndIII`（理II系・理III系・水産）。後期は `LateScience`。名大の1997〜2005年度は経済学部の冊子が文系と別なので `Economics`（経済学部）。名大の後期は学部・学科ごとに問題が違うので、`LateEngineering`（工学部）/ `LateFacultyOfScience`（理学部）/ `LateSocialSystemInformatics`（情報文化学部 社会システム情報学科）/ `LateNaturalInformatics`（情報文化学部 自然情報学科）とする。九大の1990・1991年度の前期は文学部の問題が文系と別なので `FacultyOfLetters`（文学部）。九大の2003〜2005年度の後期は理学部数学科の問題が工学部と別なので、理学部数学科を `LateMath`、工学部を `LateScience` とする。
  - 東京科学大は `SciEng`（理工学系）/ `Medicine`（医歯学系の医学科。歯学科の冊子は扱わない）。早稲田大の `SciEng` は基幹・創造・先進理工学部（3学部で冊子が共通）。慈恵医大の `Medicine` は医学科（看護学科の冊子は扱わない）。東京理科大は `SciCommon`（理学部第一部 学部共通）/ `Math`（理学部第一部 数学科・応用数学科指定）。
  - 私立は学部（`SciEng`、`Medicine`、`Economics`、`Commerce`、`SocialSciences`、`Education`、`Pharmacy` など）。
  - 後期日程はコース名に `Late` を前置する（`LateScience`、`LateHumanities` など）。前期日程は何も付けない。前期・後期の区分がない年度も何も付けない。ただし A日程・B日程の両方で試験をした京大の1987・1988年度と阪大・九大の1988年度は、`ScheduleA`・`ScheduleB` を前置する（`ScheduleAScience`・`ScheduleAHumanities`・`ScheduleBHumanities`）。名大の1988・1989年度も同じく、`ScheduleAScience`・`ScheduleAHumanities`・`ScheduleBEconomics` とする。九大の `ScheduleBHumanities` は法・経済学部。
  - コースの表示名は `metadata.json` で管理する。新しいコース名は `courses` に、その大学だけのコース名・表示名は `universities` の大学の `courses` に追加する（`Late` を前置した名前は書かない）。
- 選択問題（「次の [I]，[II] のいずれか一方を選択して解答せよ」）は独立した問題として `Problem{NN}I/`・`Problem{NN}II/` に分ける（雛形の `Problem{NN}` を分け、名前空間と見出しを直す）。主定理名はそれぞれの中で `part1`, `part2`, …。
- 同じ大学・同じ年度の複数コースで共通の問題は `NyushiMath/{大学}/Y{年}/Common/{名前}/` に置く（「共通問題」節）。
- `NyushiMath/Lib/`：受験で証明なしに使われる事実の定理（「Lib」節）。
- `NyushiMath.lean` は `scripts/update-imports.sh` が生成する。

## コマンド

- `lake exe cache get`：Mathlib のビルド済みキャッシュを取得。
- `lake build NyushiMath.Tokyo.Y2026.Humanities.Problem01.Solution`：1ファイルを確認。全体は `lake build`。
- `scripts/add-year.sh [--readme-only] 大学 年 [コース:問題数 …]`：雛形（`Problem{NN}/README.md`（空）と `Solution.lean`）を作り、最後に `update-imports.sh` を呼ぶ。`--readme-only` を付けると README.md だけを作る。すでにあるファイルは書き換えないので、問題文だけを保存した問題を形式化するときは、`--readme-only` なしでもう一度実行して `Solution.lean` を足す。東大以外は `コース:問題数` が必須（例：`scripts/add-year.sh Kyoto 2025 Science:6 Humanities:5`）。
- `scripts/update-imports.sh`：`NyushiMath.lean`（全ファイルを import するルート）を生成し直す。Common・Lib のファイルを追加したら実行する。

## 作業の流れ

大学×年度の Issue で進捗を追い、段階ごとに PR を出す（「Issue と PR」節）。問題文だけを保存するときは、1.（`--readme-only`）と 2. で止める。形式化するときに 1. をもう一度実行して 3. に進む。

1. 雛形を作る（`scripts/add-year.sh`、「コマンド」節）。
2. 問題文と `## 答え` を README.md に起こす（「README.md」節）。
3. 主張（`def` と主定理）を書き、証明は `sorry` のままユーザーのレビューに回す。複数の大問をまとめて書くときは skill `state-parallel`。
4. 主張が確定したら証明する（別解を足すときも）。複数の大問をまとめて証明するときは skill `prove-parallel`。

作業中の確認は、編集したファイルの `lake build <module>` で行う（通ったファイルを確かめ直したり、全体の `lake build` をくり返したりしない）。Lib・Common・`def` を変えたときは、それを import するファイルも確かめる。PR の前に1回、全体の `lake build` が警告まで含めて通ることを確かめる（段階ごとの確認項目は PR テンプレートにある）。`sorry` を残した PR は可（PR の「残した `sorry`」に書く）。

## Issue と PR

main には直接 commit せず、すべての変更（規約・Lib・スクリプトを含む）を PR で入れる。merge は squash で、ユーザーが行う。

- Issue（テンプレートは `.github/ISSUE_TEMPLATE/`）：
  - 形式化は大学×年度ごとに1つ（「大学×年度の形式化」。題名は `東北大学 2026年度`、大学のラベルを付ける）。PR が merge されたら本文の進捗を更新する。問題文だけを保存するときは立てず、形式化を始めるときに立てる。
  - Lib の候補・別解の候補は「Lib 候補」「別解候補」で立てる（ラベル `lib`・`alt`）。作業中に気づいたものは、ユーザーに確かめてから立てる。`lib` は Lib に置く（置いた）定理だけに付ける。
  - 受験で証明なしに使う事実として `sorry` のまま置いた定理（「証明の書き方」）は、定理1つにつき「証明なしに使う事実」で立てる（ラベル `fact`、Lib にあるか Solution.lean にあるかによらない。Solution.lean なら大学のラベルも）。証明が終わっていないだけの `sorry` は立てず、大学×年度の Issue の進捗で追う。
  - 既存の形式化の良くないところ（証明の遠回り・重複、補題の切り方、扱いにくい `def` など）は、大問ごとに「形式化の見直し」で立てる（ラベル `refactor` と大学）。はじめから良くなかったものも、主張の変更や Lib・Mathlib への追加で合わなくなったものも含む。Solution.lean を読んで確かめたものだけを、ユーザーに確かめてから立てる。主証明を別の解法に差し替えて今の証明を別解に残すものは「別解候補」で立てる。
  - 主張を変える PR・Lib に定理を足す PR では、影響を受ける既存の証明に遠回り・重複が残らないか確かめる。その PR で直さないものは、「形式化の見直し」で立てる。
  - 規約・スクリプトなどの変更は、議論が要るときだけ立てる（ラベル `convention`）。
- PR（テンプレートは `.github/pull_request_template.md`）：
  - 種類ごとに1つ出す。形式化は段階（転記・主張・証明）ごとに分ける。ラベルは種類のものを付け、形式化と見直しの PR には大学のラベルも付ける。ブランチは main から切り、名前は `{種類}/{内容}`。

    | 種類 | ラベル | ブランチの例 |
    | --- | --- | --- |
    | 問題文と `## 答え` の README.md への転記 | `transcription` | `transcribe/tohoku-2026-science` |
    | 主張 | `statement` | `state/tohoku-2026-science-3-6` |
    | 証明 | `proof` | `prove/tohoku-2025` |
    | 別解 | `alt` | `alt/tokyo-2026-science-3-complex` |
    | Lib | `lib` | `lib/beta-integral` |
    | 証明なしに使う事実の `sorry` を埋める | `fact` | `fact/regular-icosahedron-similar` |
    | 既存の形式化の見直し | `refactor` | `refactor/kyoto-2026-max-card` |
    | 規約・スクリプトなど | `convention` | `convention/…` |

  - 見直しで `def`・主定理の主張を変えるなら、ラベルは `statement` にし、証明も合わせて直す。
  - タイトルは squash merge の commit メッセージになるので、英語でこれまでの commit と同じ形にする（`State Tohoku 2026 science problems 3-6`、`Prove Tohoku 2025 problems`）。
  - 本文で大学×年度の Issue を `Refs #N` で参照し、その Issue を終える PR だけ `Closes #N` にする（問題文だけを保存する転記の PR は Issue なしでよい）。Lib・別解・事実・見直しの Issue は、それを片付ける PR で `Closes #N`。新しく証明なしに使う事実の `sorry` を置いた PR は、merge 前にその Issue を立てて本文に書く。
  - 証明・別解のブランチは、主張の PR が main に merge されてから切る（squash で commit が変わるので、merge 前のブランチに積まない）。

## README.md

- 見出しは Solution.lean の雛形の見出しと同じ `# {大学名} {年}年度入試 {コース表示} 第{N}問`（例：`# 東京大学 2026年度入試 文科 第1問`、`# 一橋大学 2025年度入試 後期 文系 第5問 [I]`）。`add-year.sh` は README.md を空で作るので、見出しは自分で書く。
- 問題文の表記（`## 答え` も同じ）：
  - 句読点は `，`・`。` に揃える（式を並べるときも `$a$，$b$`）。
  - 問題文中の数は `$…$` に入れる（`$2$ 点`）。点の名前は `\mathrm{P}`、不等号は `\leqq`・`\geqq`、省略は `\ldots`、積分は `\, dx`。ベクトルは原文の記法に従う（`\overrightarrow{\mathrm{OA}}`・`\vec{a}`）。
  - 分数は `$…$` と `cases` の中では `\dfrac`、`$$…$$` の直下では `\frac`、分数の中・指数の中では `\frac`。
  - 別行立ては `$$` だけの行で挟み、中身を2字下げする（環境の中はさらに2字下げ）。
  - 式の並びの区切り（`a_1 = 1, \quad a_2 = 2`）と条件の前（`\quad (n = 1, 2, 3, \ldots)`）は `\quad`。
  - 小問は行頭に、問題冊子の番号の表記（`(1)`・`(i)`・`(a)`・`問 1` など）と入れ子の仕方のまま書く。全角の括弧は半角に揃え（`（1）` → `(1)`）、`問 1` の後は全角スペースで区切る（例：`NyushiMath/Kyoto/Y2025/Science/Problem01`）。
  - 空欄は文中でも式中でも `$\boxed{\text{ア}}$` と書き、枠の中の括弧の有無は冊子に合わせる（`ア`・`(ア)`）。冊子で枠なしに空欄を指す箇所（「空欄 (あ) には」など）は素の括弧で書く（例：`NyushiMath/Keio/Y2025/Medicine/Problem01`）。
- 選択問題は選択の指示の文も書き、問題文の後にもう一方の README.md へのリンクを置く。
- 問題文の図：問題の設定を与える図（グラフの辺、図形の配置など）も例示のための図も、同じディレクトリに `figure.svg` を描いて README.md に埋め込む。代替テキストは簡潔にし、図の下に「（図：…）」と、図を見なくても内容（点・線の結び方、位置関係など）が分かる説明を書く（例：設定の図は `NyushiMath/Hitotsubashi/Y2025/Humanities/Problem05`、例示の図は `NyushiMath/Hitotsubashi/Y2026/Humanities/Problem05`）。
- 問題文の表：縦罫線や外枠が必要な表（正規分布表など）は、同じディレクトリに罫線と外枠を描いた `table.svg` を置き、簡潔な代替テキストを付けて README.md に埋め込む。
- 末尾に `## 答え` 節を置き、小問ごとに答えだけを問題文と同じ記法で書く（過程は書かない）。
  - 問題文を README.md に起こすときに一緒に書く。主張を書いたら、主定理の結論と一致することを確かめる。
  - 示せ型の小問は `(1) 証明問題（[Solution.lean](Solution.lean) の \`part1\`）` と書く。
  - 図示・グラフの概形を描く小問は、読めば図やグラフが描ける程度に特徴（増減・極値・漸近の様子、図形の構成など）を文章で書く。その後に図を添える。
    - 図は同じディレクトリに `answer-2.svg` のように小問番号を付けた名前（小問がなければ `answer.svg`）で描き、文章の後に埋め込む。代替テキストは簡潔にする（例：`NyushiMath/Tokyo/Y2026/Science/Problem03`）。
    - 含む境界は実線、含まない境界は破線、含む点は塗りつぶした点、含まない点は白抜きの点で描く。漸近線などの補助線は灰色の細い破線にする。
    - 正本は文章で、図は補助。図にしか現れない情報を作らない（境界を含むか、端点・交点の座標、漸近線なども文章に書く）。
    - 図は答えの式から描く（既存の図を写さない）。曲線は式から計算した点列で描き、座標を目分量で書かない。
    - 主張を書いたら、図も主定理の結論と一致することを確かめる（Lean は図を検査しない）。
    - 対象は、答えそのものが図になる小問だけ。値・式で答える小問に説明用の図は添えない。
  - 問題文がリンクだけの README.md（共通問題）には書かず、問題文を置いた README.md に書く。

## 主張の書き方

### 基本

- 問題の設定は `def` に切り出し、docstring に問題文のどの条件かを1行で書く。
- `def` には問題文の条件を字面どおりに書く。解答の途中で導く事実（言い換え・計算結果）は入れず、補題として証明する。
  - 例：「頂点が (-3, 1)」は `∃ a, ∀ x, f x = a * (x + 3) ^ 2 + 1` と書く（「2根の中点が -3」とは書かない）。「囲まれる図形の面積」は点集合の `volume` で書く（定積分では書かない）。
  - 問題文が条件で定める関数・数列（漸化式、場合分け、並べ方など）は、条件を述語の `def` にして主定理の仮定にとる（例：`NyushiMath/Osaka/Y2025/Humanities/Problem02` の `Seq`、`NyushiMath/ScienceTokyo/Y2026/Medicine/Problem03` の `IsF`）。条件を満たす関数を床関数・閉じた式などで定義し直さない（条件を満たすことが解答で導く事実になるから）。
- 問題文にない仮定は足さない。問題文の前提（「r は正の実数」）は仮定にとるが、主張から導ける条件（`0 < a` など）は仮定にしない。図形の言葉に含まれる非退化条件（「三角形」は3点が異なり同一直線上にない、「長方形」は辺の長さが正）は、問題文の条件として書く。
- 問題文で定義されない点（分母が 0、根号の中が負など）での値に意味を持たせない。Lean ではそこにも値（`x / 0 = 0` など）が入るので、定義域は仮定や集合で制限する。
- 主定理の仮定で受けるものは、次の場合に、条件を満たすものの存在を補題で示す。仮定が満たせないと主定理は空虚に真になり、`def` の書き損じを Lean が検出しないから。主張の段階では `sorry` でよい。
  - 図形の配置・形（点のとり方・並び方、正多角形・正多面体など）を、条件を述語の `def`（`Setting`、`IsRegularIcosahedron` など）にして受けるとき（例：`NyushiMath/Osaka/Y2025/Common/PerpendicularFoot` の `exists_setting`、`NyushiMath/ScienceTokyo/Y2025/Medicine/Problem01` の `exists_isRegularIcosahedron`）。
  - 問題文が途中で導入する対象（「交点を E とする」「2つの解を α，β とする」「極大値をとる x を α とする」）を受けるとき。
  - 問題文が最大値・最小値・極限・級数の和の存在を前提にその性質を問う（「最小値が 1 以下となる条件を求めよ」）とき（例：`NyushiMath/ScienceTokyo/Y2025/SciEng/Problem03` の `exists_isQ`）。仮定で受けず、主張を `∃ m, IsLeast … m ∧ m ≤ 1` の形にしても、存在しないと左辺が黙って偽になるので、同じく示す。
  - 問題文が条件で定める関数・数列（上の規則）を受けるときは、その存在が自明でなく、問いの前提になるなら示す。

### 主定理の形

- 「求めよ」型は答えを主張に直接書き、主張だけ読めば答えがわかるようにする（`answer` 定義に分けない）。
  - 範囲：`(∃ …, 条件 ∧ 値 = S) ↔ S ∈ …`
  - 最大値・最小値：`IsGreatest (f '' D) M` / `IsLeast (f '' D) m`
  - 求める対象（値の集合、最大を与える点、接する条件、軌跡など）が主定理の中で入れ子になって答えと見分けにくいときは、対象のほうを `def` に切り出し、主定理を `対象 = 答え` / `対象 ↔ 答え` の形にする。docstring には問題文のどの問いかを書く（例：`/-- (4) の対象：a + r = 1 の範囲で V を最大にする (a, r)。 -/`）。
  - 前の小問の答えを参照する設定（「(2) で求めた各 (a, b, c) について」「(1) で求めた a の値に対して」）は、答えが値（有限個の値を含む）なら値を書き込み、docstring に「(2) の答えを代入」と添える（前の小問の主定理で値が正しいことは保証される）。答えが範囲・領域・軌跡なら、前の小問の対象（その条件を満たすもの全体）を `def` にして受ける（例：`NyushiMath/Tokyo/Y2025/Science/Problem06` の `region`）。
- 主定理名は小問ごとに、問題冊子の番号の表記によらず順に `part1`, `part2`, …。小問がなければ `main`。docstring は README.md と同じ小問番号（`(1) …`、`(i) …`、`問1 …` など）から始め、結論を1文で書く。
- 空欄補充型（マーク式を含む）は「求めよ」型として書く。
  - 主定理は空欄ごとでなく小問ごと。1つの小問の空欄は `∧` でまとめ、入れ子の小問は `part2_1` のようにする。docstring には空欄記号も書く（`(1) (ア) …，(イ) …`）。
  - マークの桁や「根号の中を最小に」などの解答形式は主張に入れず、値だけを書く。
  - 式で答える空欄は `∀ t, 条件 → 値 = f t`、「軌跡の方程式は (オ) = 0」は点集合の等式で書く。
  - 前の空欄の答えを参照する設定（「t が (イ) < t < (ウ) を満たすとき」）は `def` に値を書き込み、docstring に「(イ)(ウ) の値を代入」と添える。
  - 選択肢から選ぶ問いは、正解の選択肢の数学的内容を主張にする（選択肢の番号は書かない）。

### 対象ごとの書き方

- 座標平面・座標空間の点は、問題文の条件や図形の定め方が距離・長さ・角・内積（ベクトルの大きさ、半径、垂直を含む）を使うなら `EuclideanSpace ℝ (Fin 2)`・`EuclideanSpace ℝ (Fin 3)`、座標の式・ベクトルの1次結合・平面や直線・面積や体積だけで定まるなら `ℝ × ℝ`・`ℝ × ℝ × ℝ` で表す（`ℝ × ℝ` の `dist` は max ノルムによるもので、ユークリッド距離ではない）。座標の与えられない点・ベクトルの問題も、距離・角・内積を使わないなら `ℝ × ℝ × ℝ`。距離・垂直などの条件を座標の式（円の方程式、成分で書いた内積など）に直して `ℝ × ℝ` で書かない（解答で導く言い換えだから）。図形の名前（「立方体」など）は、図形が座標や辺のベクトルで定まり、その性質を条件として使わないなら数えない。
- 円・球面と直線・平面が「接する」は、共有点がただ1つであることで書く（接点 Q を名指すなら `(ℓ : Set _) ∩ C = {Q}`、名指さないなら `((ℓ : Set _) ∩ C).encard = 1`）。Mathlib の `Sphere.IsTangent`・`Sphere.IsTangentAt` は主張に使わない（半径に垂直なことで定義されていて、解答で導く事実を先取りするから）。証明では `NyushiMath/Lib/Circle.lean` の `inter_sphere_eq_singleton_iff`・`encard_inter_sphere_eq_one_iff` で言い換える（例：`NyushiMath/Kyushu/Y2026/LateScience/Problem01`）。
- 曲線の長さ・道のりは、a ≦ t ≦ b で点 f(t) が描く曲線なら Mathlib の `arcLength f a b`（値は `ℝ≥0∞`）で書き、`toReal` をとらない（長さが ∞ のとき 0 になり、有限であることが主張の外に出るから）。速さの積分で定義しない（解答で使う公式だから）。点の型は上の規則による（長さは距離で定まるので、平面なら `EuclideanSpace ℝ (Fin 2)`）。パラメータで与えられない曲線（図形の周など）の長さは `μH[1]` で書く（例：`NyushiMath/Tohoku/Y2025/Science/Problem06`）。証明では `NyushiMath/Lib/ArcLength.lean` の `arcLength_eq_ofReal_integral_sqrt`・`arcLength_graph_eq_integral_sqrt` などで速さの積分に言い換える（例：`NyushiMath/Kyushu/Y2025/LateScience/Problem04` の `IsTheta1`）。
- 三角形の内接円・傍接円・外接円は、Mathlib の `Affine.Simplex.insphere`・`incenter`・`exsphere`・`circumsphere` を主張に使わず、条件を述語の `def` にする（内接円なら「3辺のそれぞれに、その辺上の点で接する」、外接円なら「3頂点を通る」）。`insphere`・`exsphere` は中心・半径を内心・傍心の公式（辺の長さを重みにした位置ベクトル、r = 2S/(a+b+c)）で定義していて、解答で導く事実を先取りするから。`circumsphere` も含め、問題文の円であることを確かめるには Mathlib の補題（接すること、接点が辺上にあること、ただ1つであること）をたどる必要があり、`Simplex` を作るにはアフィン独立性の証明も要るので、主張を読むだけで照合できなくなるから。条件を満たす円の存在は補題で示す（例：`NyushiMath/Chiba/Y2025/General/Problem03` の `IsIncircle`）。
- 「曲線と直線で囲まれた部分」は、次の順に当てはまる読みを決めて書き、どの境界で囲まれるかを docstring に書く。以下、S は境界になる曲線・直線・線分の和集合で、問題文が挙げるものをそのまま入れる（曲線を弧に縮めると問題文の言い換えになる。問題文が「0 ≦ x < π/2 の範囲で」などと範囲を限るときは、曲線をその範囲に限る）。
  1. 帯：グラフ y = f(x)、y = g(x)（x 軸など y = (定数) を含む）と2直線 x = a、x = b（y 軸を含む）で囲まれるときは、`{p | p.1 ∈ Icc a b ∧ p.2 ∈ uIcc (f p.1) (g p.1)}` と書く。グラフが2直線の間や外で交わると、2直線の間の部分が2直線の一方にしか接しない成分に分かれたり、2直線の外にも有界な成分ができたりして、3. では書けないから（例：筑波大 2025 第6問 (3)、早稲田大 教育 2025 第4問 (3)）。2直線を挙げずに x の範囲 a ≦ x ≦ b を与えるときも、その範囲全体にわたる部分を指すなら同じ形で書く（例：`NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem05II`）。範囲の一部だけが囲まれるなら（例：電通大 2025 第1問 (5)）3. で書く。
  2. 部分ごとに扱う問い（「2つの部分の面積が等しい」など）：Sᶜ の有界な連結成分それぞれの `closure` を集めた集合にする（例：`NyushiMath/Tohoku/Y2025/Humanities/Problem04`）。
  3. それ以外：「S 上にない点 p のうち、p を含む Sᶜ の連結成分が有界なもの全体」の `closure`、つまり `closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)}` と書く（例：`NyushiMath/Tohoku/Y2026/Humanities/Problem04`）。ただし、挙げられた境界すべてで囲まれる1つの図形を指しているのに、境界の一部だけで囲まれる有界な連結成分もできるとき（「垂線、曲線 C、x 軸、y 軸で囲まれる」で、C が垂線の先でも y 軸と交わるなど）は、その `frontier` が境界のどの曲線・直線とも共有点をもつ成分に限る（例：`NyushiMath/Kyushu/Y2025/LateScience/Problem04` の `region`）。境界が3つ以上のときは、そのような成分ができないか確かめる。
  - 2.・3. で `closure` をとるのは、囲まれた部分が境界を含むから。S との和集合にはしない（囲まれた部分の外にのびる曲線・直線まで入る）。問題文が境界を除くと書いているときは、`closure` をとらない（1. では `Ioo`・`uIoo` にする）。
  - 2.・3. を `regionBetween` や不等式で直接書かない。どちらが上か・交点の x 座標は解答で導く事実だから。1. でも `uIcc` を使い、上下を決めつけない。成分を内側の点で指定しない（その点が内側にあることは解答で導く事実だから）。
  - 証明では `NyushiMath/Lib/RegionBetween.lean` の `closure_enclosed_eq_between`（1つの成分なら `connectedComponentIn_eq_regionBetween` と `closure_regionBetween`）などで、境界を含む縦線集合 `{p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (u p.1) (v p.1)}` に言い換える。面積は `NyushiMath/Lib/Area.lean` の `area_between` で求める。
  - 多角形も、「K の周で囲まれた図形」「3本の接線によって囲まれる三角形」のように囲まれた部分として与えられるなら、上の 3. で書く（頂点の凸包で書くと、囲まれた部分が凸包になること・頂点が直線どうしの交点であることを先取りする）。3直線で囲まれた三角形は、証明では `NyushiMath/Lib/EnclosedTriangle.lean` の `enclosed_three_lines_eq_interior_convexHull`・`volume_closure_enclosed_three_lines` で3交点の凸包に言い換える（例：`NyushiMath/Tokyo/Y2026/Common/CubicTangents`）。問題文が頂点を挙げて三角形・長方形・凸多角形（正多角形を含む）と言う図形（「三角形 PQR」「長方形 EFGH」）は、頂点の凸包（`convexHull`）で書いてよい（例：`NyushiMath/Osaka/Y2026/Science/Problem01`）。面積は凸包の `volume` で書き、辺の長さの積などの公式で定義しない。
- 極限・無限級数は `Tendsto`・`HasSum` で書き、`∑'`（`tsum`）・`limUnder` を使わない。これらは収束しないときにも値（`tsum` なら 0）を持つので、収束することが主張の外に出てしまう。

### 出題ミス・訂正

- 大学が出題ミスを発表した問題（小問）は形式化しない（仮定を足して直すこともしない）。README.md には問題文を起こし、問題として成り立っていないこと（大学の発表内容）を書く。
- 大学が訂正・補足を出した問題は、README.md に訂正後の問題文だけを書く（訂正前の文は残さない）。補足は問題文の後に別段落で、出所が分かるように書く（例：`補足説明（試験中に配布）：…`）。主張は訂正・補足を反映した問題文に従う。

## 証明の書き方

- 補題は模範解答の1ステップ（解答で1文になる主張）の単位で切る。
- 主定理の証明（主証明）は本番の試験で実行できる方法で書く。何が本番で実行できるか（高校範囲、証明なしに使われる事実）は、その問題の年度の課程で判断する（行列が範囲だった年度の問題は行列で解いてよい）。場合分け・数え上げを `decide`・`interval_cases`・`fin_cases` などで機械に任せるのは、受験生が手で書き出せる規模（目安は数十通りまで）に限る。機械が実際に調べる範囲で判定する（答えが小さくても、全体を総当たりするなら該当する）。`native_decide` は使わない。
- Lean が便宜上決めている値（`x / 0 = 0`、`0⁻¹ = 0`、負の数の `√` = 0、`log 0 = 0`、`ℕ` の引き算の切り捨て、微分できない点の `deriv` = 0、可積分でない関数の積分 = 0、収束しない級数の `tsum` = 0 など）に頼らない。証明の各ステップは数学の式変形として成り立つようにし、分母 ≠ 0・根号の中 ≥ 0 などは問題文の仮定から導いて使う。`field_simp`・`simp` がこれらの値を使って黙って閉じる場合も書き直す。分母 ≠ 0 に当たる仮定が証明で使われていない（`clear` しても通る）なら疑う。
- Mathlib の定理でほぼ直接（引数を渡す・数行の書き換えで）示せることは、Mathlib の定理を使う。原始関数・帰納法などで自前に組み直さない（多項式の定積分は `integral_pow`・`integral_id`、ₙCₖ の式は `Nat.cast_choose_eq_descPochhammer_div`、距離の2乗は `EuclideanSpace.dist_sq_eq`（平面・空間の成分では `NyushiMath.dist_sq_eq_fin_two`・`NyushiMath.dist_sq_eq_fin_three`）など）。遠回り（√ を経由して2乗に戻すなど）より、目的の形に近い定理を探して使う。
- Lib にある事実は Lib の定理を使い、Solution.lean で導き直さない。証明を書く前に Lib を探す（「Lib」節の「使い方」）。
- 受験で証明なしに使われる事実（正多面体の構造など）は、本番で実行できる方法でなくてよい。総当たりでしか割に合う証明ができなければ総当たりで示してよい。それも重ければ、Tau Ceti に証明があればそれを使う（「Tau Ceti」節）。なければ `sorry` のまま補題（Lib に置く条件を満たすなら Lib。「Lib」節）に置いてよい（例：`Lib/Polyhedron.lean`）。置いたら `fact` の Issue を立てる（「Issue と PR」節）。
- 補助補題は `private` にせず、docstring を付けて公開する（doc-gen4 で公開ドキュメントになる）。Lib の補助補題は `private` にする（「Lib」節の「補助補題」）。
- コメント・docstring は日本語。句読点は README.md と同じく `，`・`。`。その他は Mathlib のスタイルに従う。
- 証明後に「仮定が使われていない」（unused variable）の警告が出たら、その仮定の名前に `_` を前置する（`h` → `_h`）。主定理の仮定でもそうし、仮定そのものは消さない。ただし `_` を付ける前に、その仮定が分母 ≠ 0・根号の中 ≥ 0 などに当たるなら、Lean が便宜上決めている値に頼って閉じていないか確かめる（上の規則）。

### 別解

主定理の証明とは別に、次の別解を置いてよい。

- 高校範囲の別の解法：主証明と筋の違う、本番でも実行できる解法（模範解答や予備校の解答の別解など）。主証明と同じ規約で書く。
- 高校範囲外の手法：大学数学（線形代数・複素解析・群論など）や Mathlib の一般的な定理を使うと見通しよく示せる解法。本番で実行できる方法でなくてよい。ただし場合分け・数え上げを機械に任せる規模の制限は主証明と同じ。
- `sorry` の回避：主定理が上のような `sorry` に依存し、本番では手でできない全探索なら `sorry` なしに示せるときの、全探索の証明。

置き方：

- 同じファイルの主定理の後、問題の namespace の中に、手法名の namespace `Alt.{手法名}`（`Alt.Complex`、`Alt.Brute` など。UpperCamelCase の英語）で置く。
- 定理名は主定理と同じ（`Alt.Complex.part2`）にし、docstring は `(2) 別解（複素数平面）：…` と手法を括弧で書く。
- 別解だけで使う補題も同じ namespace に置き、補題の切り方は主証明と同じ（その解法の1ステップ）。
- 主証明では使わず、2つ以上の別解で使う補題は、問題の namespace の直下に置かず、次のように置く。
  - ある解法の1ステップなら、その別解の namespace に置き、ほかの別解からは完全修飾名で呼ぶ（例：`NyushiMath/Tokyo/Y2025/Science/Problem04` の `Alt.Factorization.isSquare_f_iff`）。
  - どの解法にも属さず、Lib に置く条件（「Lib」節）を満たすなら Lib に置く。すでに Lib にあれば Lib の定理を使う。
  - どの解法にも属さず、その問題に固有なら `Alt` の直下に置く（例：`NyushiMath/Tokyo/Y2025/Science/Problem06` の `Alt.mem_region_iff`）。
- 上の2つの例外：別解だけで使う補題でも、主証明で使う補題と組になっているもの（場合ごとに並べた補題など）は、組を分けずに問題の namespace の直下に置いてよい（例：`NyushiMath/Tokyo/Y2025/Humanities/Problem03` の `count_tf`・`stateProb_succ_tf`。組のほかの `_tt`・`_ft`・`_ff` は主証明で使う）。
- 主証明がまだ `sorry` でも、別解を先に置いてよい。
- 別解にも主証明と同じく `sorry` を残してよい（証明が終わっていないもの、受験で証明なしに使う事実）。ただし「`sorry` の回避」の別解は `sorry` に依存しない。

## 共通問題

同じ大学・同じ年度の複数コースで共通の問題だけが対象。大学や年度をまたいで使う事実は Lib に置く。

- 本体は `NyushiMath/{大学}/Y{年}/Common/{名前}/` に置き、主定理名は主となるコース（国公立は理系、私立は理工学部。京大の2007〜2010年度は理系・乙で、乙にない問題は理系・甲）の小問番号に合わせる。
- Common の README.md と Solution.lean の見出しは `# {題名}（{大学} {年}年度入試 理系 第4問・文系 第3問）`。コースの呼び方は各コースの見出しに合わせ（東大は理科・文科）、番号が同じなら `理系・文系 第2問`、一部の小問だけ共通なら小問のあるコースに共通の小問番号を書く（`理系 第4問 (1)・文系 第5問`、`理科 第4問 (1)(2)・文科 第4問 (2)(3)`）。
- 各コースの Solution.lean は Common を `public import` し（主張が Common の `def` を使うので `public` を付ける）、Common の namespace を `open` して、自コースの小問番号で `partN` を再掲する（例：`NyushiMath/Tokyo/Y2026/Humanities/Problem04`）。モジュール docstring の問題文リンクの後に、どの小問が共通かを自コースから見た文と Common の場所を書く（`(2)(3) は理科 第4問 (1)(2) と共通。設定と証明は \`NyushiMath.Tokyo.Y2026.Common.CubicTangents\` にある。`。問題全体が共通なら `理科 第2問と共通。…`）。
- 問題全体が共通なら、Common の README.md に問題文と `## 答え` を書き、問題文の後に各コースへのリンク（`- [理系 第4問](../../Science/Problem04/README.md)`）を置く。各コースの README.md は見出しと `[理系・文系共通の問題文（{題名}）](../../Common/{名前}/README.md)` だけにする（例：`NyushiMath/Nagoya/Y2025/Common/CoinFlips`）。
- 一部の小問だけ共通なら、問題文と `## 答え` は各コースの README.md に書き、問題文の後に、どの小問が共通かを自コースから見た文で書き（`(1)(2) が文系 第2問 (1)(3) と共通。(3) は理系のみの設問。`）、もう一方のコースと Common の Solution.lean へのリンクを書く。Common の README.md は見出しと各コースの問題文へのリンク（`- [理系 第4問の問題文](../../Science/Problem04/README.md)`）だけにする（例：`NyushiMath/Kyoto/Y2025/Common/PlaneFixedPoint`）。

## Lib

`NyushiMath/Lib/` には、受験で証明なしに使われる事実のうち Mathlib に（その形では）ないものを、問題の主張の書き方に合わせた形の定理で置く。Solution.lean の証明に模範解答のステップだけを残し（「証明の書き方」）、同じ事実を問題ごとに導き直さないため。

### 置くもの

- 置くのは次の3種類。
  - 公式：受験で公式として明示されるもの（例：2曲線で挟まれた面積 = ∫(上 - 下)、1/6公式）。
  - 暗黙の前提：答案で断らずに前提されるもの（例：曲線で囲まれた部分は2曲線の間の領域、円に外接する多角形の周の長さは辺の長さの和）。主張を問題文に忠実に書くと高校範囲を超える言葉（連結成分、Hausdorff 測度など）が要るので、その言葉を受験での形に橋渡しする形になることが多い（例：`closure_enclosed_eq_between`）。
  - 形式化の言い換え：紙の上では同じものとして書き分けないが、Lean では証明が要るもの（例：`ℝ × ℝ` と `EuclideanSpace ℝ (Fin 2)` で図形の面積が変わらないこと、内積・距離の成分への展開）。
- 問題に固有でないものに限る。2問以上で使うか、1問だけでも受験で一般に証明なしに使われる事実（問題の設定（特定の関数・図形・数値）に触れずに、受験の言葉で述べられるもの）であること。1問だけで使う、その問題に固有の事実は Solution.lean の補題にする。判定は族で行い、族のどれかが満たせば一般形も置く。
- Mathlib にある形は置かない。Mathlib の定理1つに引数を渡すだけで使える形は、一般形でも特殊形でも置かない。置くのは、使う側で2段以上の書き換え（座標への展開・副条件の処理・受験の記法への変換など）が要り、同じ書き換えが2問以上でくり返される形。判定は Lib での証明の長さでなく、使う側の手間で行う（Lib での証明が1行でも置いてよい）。
  - 例：ベクトルの成分表示（内積・大きさ・距離の2乗・和・差・実数倍など。`NyushiMath/Lib/Coordinate.lean`）は、Mathlib の n 次元の形（`PiLp.inner_apply`・`EuclideanSpace.real_norm_sq_eq`・`EuclideanSpace.dist_sq_eq` など）を平面・空間の成分に展開した特殊形として置く（展開した形は次元ごとにしか書けない）。特殊角の三角関数の値（`NyushiMath/Lib/Trigonometric.lean`）も、0 から 2π までの角の族として置く。
  - 同じ形が Mathlib に入ったら、Mathlib の定理に乗り換えて Lib から消す。
- 置くのは定理だけ。`def`・`instance`・`notation` は置かず、`@[simp]` などの属性も付けない（主張の照合で Lib まで読ませないため。属性を付けると、Lib を import しただけで Solution.lean の `simp` などの動きが変わる）。主張の `def` は Mathlib の言葉だけで書く。

### 定理の形

- 定理は一般形と特殊形の族で置く。
  - 一般形：入試で使う可能性のある最も一般的な形で書く。入試に現れる型・次元・パラメータをすべて覆うところまで一般化し、それより先には進めない（平面と空間 → 内積空間 `E`、ℝ と ℂ → 体 `K`、問題ごとに指数が違う → 任意の `m n`）。新しい `def` が要る一般化はしない。Mathlib にもっと一般的な定理があれば、それをこの形に特殊化して証明する。
  - 特殊形：使う問題が出てから足す（一般形は先に置いてよい）。使う問題がなくても置いてよいのは、受験で公式として名前が定着している形（1/6公式、ヘロンの公式、点と平面の距離の公式など）と、使われている定理と対になる形（sin と cos、平面と空間、増加と減少、≦ と < など）だけ。一般形から証明し、docstring にどの一般形のどの場合かを書く（例：1/6公式は「ベータ積分の公式で m = n = 1 の場合」）。
  - 例：`integral_sub_pow_mul_sub_pow`（ベータ積分）→ `integral_sub_mul_sub`（1/6公式）、`infDist_hyperplane` → `infDist_line`・`infDist_plane`、`volume_annularSector` → `volume_sector`。
- 関数についての仮定（連続・微分可能・可測など）は、公式が使う範囲（区間 `Icc a b` など）でだけ置く。区間の外で定義されない・連続でない関数（tan・log・√ を含む式など）を、延長した関数を作らずに渡せるようにするため。
- 記法は一般形・特殊形とも、問題の主張で使う言葉（点集合の `volume`、`connectedComponentIn`、`μH[1]`、`Metric.infDist` など）と受験での形（`∫ x in a..b`、`Set.Icc` など）で書く。高校範囲を超える言葉は、問題の主張で使うものに限る。docstring には公式名（名前がなければ、受験でどう使われる事実か）を書く。一般化するのは型・次元・パラメータだけ（Lib は証明でしか使わないので、抽象化しても主張の照合は重くならない）。
- 座標平面・座標空間の型は、その定理を使う問題の主張の型に合わせる（「主張の書き方」）。`EuclideanSpace ℝ (Fin n)` の図形に `ℝ × ℝ`・`ℝ × ℝ × ℝ` の定理を使うときは、`volume_preimage_toLp_fin_two`・`volume_preimage_toLp_fin_three` で言い換える。
- 定理名は Mathlib の命名に従い、型と値の形を次のように書き分ける。
  - 同じ事実を複数の型で置くとき（族）は、接尾辞で型を区別する。一般形（内積空間・n 次元など）と `ℝ × ℝ`・`ℝ × ℝ × ℝ` の形は接尾辞なし、`EuclideanSpace ℝ (Fin 2)`・`EuclideanSpace ℝ (Fin 3)` の形は `_fin_two`・`_fin_three`、`ℂ` の形は `_complex`（例：`area_triangle`・`area_triangle_fin_two`・`area_triangle_complex`）。接尾辞は名前の末尾に付ける（`mem_sphere_iff_fin_two`）。
  - 一般形と `ℝ × ℝ`・`ℝ × ℝ × ℝ` の形の名前がぶつかるときだけ、後者に `_prod` を付ける。
  - 1つの型でしか置いていない定理には接尾辞を付けなくてよい。あとからほかの型の形を足すときに、族全体をこの規則に合わせて改名する。
  - 面積の一般形を `volume` でなく `μHE[2]` で述べた形は `_hausdorff`（`area_triangle_sin_hausdorff`。座標平面で `volume` の形が `area_triangle_sin`）。
  - `area_` は面積を実数（`toReal`）で与える公式に付ける。測度そのもの（`ℝ≥0∞`）の等式と立体の体積は `volume_`（測度が `μHE[2]` なら `euclideanHausdorffMeasure_`、一般の Haar 測度なら `addHaar_`）。
  - Mathlib の root の定理、Solution.lean でよく `open` する名前空間（`Real`・`Set`・`Finset`・`MeasureTheory` など）の定理と同じ名前にしない（`Finset.sum_cons` があるので `sum_cons` は避ける）。Solution.lean は名前空間 `NyushiMath.…` の中にあるので、`open Finset` して `sum_cons` と書くと Lib の定理が優先され、Mathlib の定理が隠れる。

### 補助補題

- Lib の定理の証明の途中だけで使い、受験で使う事実としては述べられない補題（座標や媒介変数をとり直す段、場合分けの1つ、不等式の評価など）は、使う定理と同じファイルに `private` で置き、docstring を付ける。Lib は受験で証明なしに使う事実の集まりで、その証明の途中の段は Solution.lean から使うものではないから。`private` にすれば、Solution.lean やほかのファイルからは見えず、名前もぶつからない。
- 補助補題には「置くもの」の条件、「定理の形」の族・記法・定理名の規則を当てはめず、モジュール docstring の一覧にも載せない。「証明の書き方」（Lean が便宜上決めている値に頼らないなど）は同じ。
- Lib の中でしか使っていなくても、受験の事実として述べられるもの（一般形、対になる形、名前の定着した公式）は補助補題ではなく、Lib の定理として公開する。
- 補助補題を Solution.lean やほかの Lib のファイルから使いたくなったら、Lib に置く条件を満たすか確かめる。満たせば `private` を外し、定理の形と docstring を Lib の定理として整えて、一覧に載せる。満たさなければ、使う側に補題を置く。

### ファイル

- ファイルは話題ごとに分ける（`Circle.lean`：円と直線・2円の位置関係、`Integral.lean`：定積分）。足す定理が既存のファイルの題に収まればそこに足し、収まらなければ新しいファイルを作る（定理が1つのファイルでもよい）。ファイルを足したら `scripts/update-imports.sh` を実行する。
- モジュール docstring は、そのファイルの目次として書く：題（`# 円と直線・2円の位置関係`）、置いた事実の一覧（公式名と式）、主張で使う型・記法、Mathlib に近い定理があればその名前とそれとの違い（Mathlib にその形ではないことを、後から確かめられるように）。定理を足す・消す・変えるときは、一覧も直す。

### 使い方

- namespace は `NyushiMath`。Solution.lean では雛形の `public import Mathlib` の後に `import NyushiMath.Lib.…` を足し（Lib は証明でしか使わないので `public` を付けない。Lib や Common 経由の推移的な Mathlib import に頼らない）、`NyushiMath.…` と完全修飾で呼んで Lib の定理だと分かるようにする。
- 証明を書く前に、使う事実が Lib にないか探す。モジュール docstring の一覧と定理の docstring を、公式名・式・Mathlib の用語で検索する（`grep -rn '1/6公式' NyushiMath/Lib`）。Lib にある事実を Solution.lean で導き直さない。
- Lib の定理が合わない（仮定が強い、型・形が違う）ときは、Solution.lean で回り道（関数の延長、型の移し替えのくり返しなど）をせず、Lib の定理を直すか足す。Lib に置く条件を満たす事実に気づいたときも同じ（ユーザーに確かめてから「Lib 候補」の Issue を立てる。「Issue と PR」節）。

## Tau Ceti

[Tau Ceti](https://github.com/TauCetiProject/TauCeti)（Apache-2.0）に依存する（lakefile の `require`）。目的は、受験で証明なしに使われる事実の `sorry` を減らすこと。

- 使うのは、受験で証明なしに使われる事実の証明に要るものだけ。
- import は使うモジュールだけを書く（`import TauCeti.Analysis.Convex.Polyhedron.Face`。`TauCeti.lean` は空）。Lib と同じく証明でしか使わないので `public` を付けない。
- 主張には現れないので、Tau Ceti の `def` は照合しなくてよい。Tau Ceti から使う結果は、Lib の定理（なければ Solution.lean の補題）に Mathlib の言葉で主張を書き直し、証明の中で Tau Ceti の結果に橋渡しする。Solution.lean・Lib の主張には Tau Ceti の `def` を書かない。
- `rev` は commit hash で固定し、Tau Ceti の `lake-manifest.json` の mathlib の rev がこちらと同じ commit を選ぶ（Tau Ceti は Mathlib の master を追う）。Mathlib を上げるときは Tau Ceti も合う commit に上げ、`lake update TauCeti` で manifest を更新する（素の `lake update` は他の依存も動かす）。
- 同じ内容が Mathlib に入ったら、Mathlib に乗り換える。
