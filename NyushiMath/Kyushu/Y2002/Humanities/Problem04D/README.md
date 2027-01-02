# 九州大学 2002年度入試 文系 第4問 [D]

次の問 $\boxed{\text{D}}$，$\boxed{\text{E}}$，$\boxed{\text{F}}$ より $1$ 問を選択して解答しなさい。

空間内の図形について次の問いに答えよ。

(1) $\triangle\mathrm{ABC}$ の面積は

$$
  \frac{1}{2}\sqrt{|\overrightarrow{\mathrm{AB}}|^2|\overrightarrow{\mathrm{AC}}|^2 - (\overrightarrow{\mathrm{AB}} \cdot \overrightarrow{\mathrm{AC}})^2}
$$

に等しいことを示せ。ここで，$\overrightarrow{\mathrm{AB}} \cdot \overrightarrow{\mathrm{AC}}$ はベクトル $\overrightarrow{\mathrm{AB}}$ とベクトル $\overrightarrow{\mathrm{AC}}$ との内積を表す。必要ならば，二つのベクトルのなす角のコサインと内積の関係式を用いてよい。

(2) $a$ を正の定数とし，右図の平行六面体 $\mathrm{ABCD}$-$\mathrm{EFGH}$ を考える。$|\overrightarrow{\mathrm{AB}}| = |\overrightarrow{\mathrm{AD}}| = 1$，$|\overrightarrow{\mathrm{AE}}| = 2a$ とし，$\angle\mathrm{FBC} = \angle\mathrm{BCD} = 90^\circ$，$\angle\mathrm{EAB} = 120^\circ$ とする。面 $\mathrm{EFGH}$ 上に点 $\mathrm{P}$ をとり，点 $\mathrm{P}$ から辺 $\mathrm{EF}$ 上に垂線 $\mathrm{PI}$ を下ろし，点 $\mathrm{P}$ から辺 $\mathrm{EH}$ 上に垂線 $\mathrm{PJ}$ を下ろす。$x = |\overrightarrow{\mathrm{EI}}|$，$y = |\overrightarrow{\mathrm{EJ}}|$ とするとき，$\triangle\mathrm{ACP}$ の面積を $a$，$x$，$y$ を用いて表せ。

![平行六面体 ABCD-EFGH](figure.svg)

（図：平行六面体 $\mathrm{ABCD}$-$\mathrm{EFGH}$。底面は平行四辺形 $\mathrm{ABCD}$，上の面は $\mathrm{EFGH}$ で，$\mathrm{AE}$，$\mathrm{BF}$，$\mathrm{CG}$，$\mathrm{DH}$ が辺である。点 $\mathrm{P}$ は面 $\mathrm{EFGH}$ 上，点 $\mathrm{I}$ は辺 $\mathrm{EF}$ 上，点 $\mathrm{J}$ は辺 $\mathrm{EH}$ 上にあり，線分 $\mathrm{PI}$，$\mathrm{PJ}$ が引かれている。）

(3) 問 (2) で点 $\mathrm{P}$ が面 $\mathrm{EFGH}$ 上を動くとき，$\triangle\mathrm{ACP}$ の面積の最小値を求めよ。

(1) が理系 第4問 [A] (1) と共通。(2)(3) は文系のみの設問（理系は辺の長さと角の条件が違う）。[理系 第4問 [A]](../../Science/Problem04A/README.md)・[共通の Lean ファイル](../../Common/TriangleAreaFormula/Solution.lean)

ほかの選択問題は [第4問 [E]](../Problem04E/README.md)，[第4問 [F]](../Problem04F/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{1}{2}\sqrt{(x - y - a)^2 + 6a^2}$

(3) $0 < a \leqq 1$ のとき $\dfrac{\sqrt{6}}{2}a$，$a > 1$ のとき $\dfrac{1}{2}\sqrt{7a^2 - 2a + 1}$
