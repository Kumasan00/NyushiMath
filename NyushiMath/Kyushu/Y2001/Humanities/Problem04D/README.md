# 九州大学 2001年度入試 文系 第4問 [D]

次の問 $\boxed{\text{D}}$，$\boxed{\text{E}}$，$\boxed{\text{F}}$ より $1$ 問を選択して解答しなさい。

複素数平面上の点 $z$ を考える。

(1) 実数 $a$，$c$ と複素数 $b$ が $|b|^2 - ac > 0$ をみたすとき

$$
  az\overline{z} + \overline{b}z + b\overline{z} + c = 0
$$

をみたす点 $z$ は $a \neq 0$ のとき，どのような図形を描くか。ただし，$\overline{z}$ は $z$ に共役な複素数を表す。

(2) $0$ でない複素数 $d$ に対して

$$
  dz(\overline{z} + 1) = \overline{d}\,\overline{z}(z + 1)
$$

をみたす点 $z$ はどのような図形を描くか。

(1) が理系 第4問 [A] (1) と共通。(2) は理系 第4問 [A] (2) と設定が異なる。[理系 第4問 [A]](../../Science/Problem04A/README.md)・[共通の Lean ファイル](../../Common/ComplexCircle/Solution.lean)

ほかの選択問題は [第4問 [E]](../Problem04E/README.md)，[第4問 [F]](../Problem04F/README.md)。

## 答え

(1) 点 $-\dfrac{b}{a}$ を中心とする半径 $\dfrac{\sqrt{|b|^2 - ac}}{|a|}$ の円

(2) $d$ が実数のとき，実軸。$d$ が実数でないとき，点 $\dfrac{\overline{d}}{d - \overline{d}}$ を中心とする半径 $\left|\dfrac{d}{d - \overline{d}}\right|$ の円（$2$ 点 $0$，$-1$ を通る）。
