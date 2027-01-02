# 九州大学 2023年度入試 文系 第3問

点 $\mathrm{O}$ を原点とする座標平面上の $\vec{0}$ でない $2$ つのベクトル

$$
  \vec{m} = (a, c), \quad \vec{n} = (b, d)
$$

に対して，$D = ad - bc$ とおく。以下の問いに答えよ。

(1) $\vec{m}$ と $\vec{n}$ が平行であるための必要十分条件は $D = 0$ であることを示せ。

以下，$D \ne 0$ であるとする。

(2) 座標平面上のベクトル $\vec{v}$，$\vec{w}$ で

$$
  \vec{m} \cdot \vec{v} = \vec{n} \cdot \vec{w} = 1, \quad \vec{m} \cdot \vec{w} = \vec{n} \cdot \vec{v} = 0
$$

を満たすものを求めよ。

(3) 座標平面上のベクトル $\vec{q}$ に対して

$$
  r\vec{m} + s\vec{n} = \vec{q}
$$

を満たす実数 $r$ と $s$ を $\vec{q}$，$\vec{v}$，$\vec{w}$ を用いて表せ。

(2) が理系 第3問 (2) と共通。(1)(3) は文系のみの設問。[理系 第3問](../../Science/Problem03/README.md)・[共通の Lean ファイル](../../Common/DualVectors/Solution.lean)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\vec{v} = \left(\dfrac{d}{D}, -\dfrac{b}{D}\right)$，$\vec{w} = \left(-\dfrac{c}{D}, \dfrac{a}{D}\right)$

(3) $r = \vec{q} \cdot \vec{v}$，$s = \vec{q} \cdot \vec{w}$
