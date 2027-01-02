# 九州大学 2001年度入試 理系 第4問 [A]

次の問 $\boxed{\text{A}}$，$\boxed{\text{B}}$，$\boxed{\text{C}}$ より $1$ 問を選択して解答しなさい。

複素数平面上の点 $z$ を考える。

(1) 実数 $a$，$c$ と複素数 $b$ が $|b|^2 - ac > 0$ をみたすとき

$$
  az\overline{z} + \overline{b}z + b\overline{z} + c = 0
$$

をみたす点 $z$ は $a \neq 0$ のとき，どのような図形を描くか。ただし，$\overline{z}$ は $z$ に共役な複素数を表す。

(2) $0$ でない複素数 $d$ と複素数平面上の異なる $2$ 点 $p$，$q$ に対して

$$
  d(z - p)(\overline{z} - \overline{q}) = \overline{d}(z - q)(\overline{z} - \overline{p})
$$

をみたす点 $z$ はどのような図形を描くか。

(1) が文系 第4問 [D] (1) と共通。(2) は文系 第4問 [D] (2) と設定が異なる。[文系 第4問 [D]](../../Humanities/Problem04D/README.md)・[共通の Lean ファイル](../../Common/ComplexCircle/Solution.lean)

ほかの選択問題は [第4問 [B]](../Problem04B/README.md)，[第4問 [C]](../Problem04C/README.md)。

## 答え

(1) 点 $-\dfrac{b}{a}$ を中心とする半径 $\dfrac{\sqrt{|b|^2 - ac}}{|a|}$ の円

(2) $d$ が実数のとき，$2$ 点 $p$，$q$ を通る直線。$d$ が実数でないとき，点 $\dfrac{dp - \overline{d}q}{d - \overline{d}}$ を中心とする半径 $\left|\dfrac{d(p - q)}{d - \overline{d}}\right|$ の円（$2$ 点 $p$，$q$ を通る）。
