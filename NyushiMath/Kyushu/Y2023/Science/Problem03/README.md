# 九州大学 2023年度入試 理系 第3問

点 $\mathrm{O}$ を原点とする座標平面上の $\vec{0}$ でない $2$ つのベクトル

$$
  \vec{m} = (a, c), \quad \vec{n} = (b, d)
$$

に対して，$D = ad - bc$ とおく。座標平面上のベクトル $\vec{q}$ に対して，次の条件を考える。

> 条件 I　$r\vec{m} + s\vec{n} = \vec{q}$ を満たす実数 $r$，$s$ が存在する。
>
> 条件 II　$r\vec{m} + s\vec{n} = \vec{q}$ を満たす整数 $r$，$s$ が存在する。

以下の問いに答えよ。

(1) 条件 I がすべての $\vec{q}$ に対して成り立つとする。$D \ne 0$ であることを示せ。

以下，$D \ne 0$ であるとする。

(2) 座標平面上のベクトル $\vec{v}$，$\vec{w}$ で

$$
  \vec{m} \cdot \vec{v} = \vec{n} \cdot \vec{w} = 1, \quad \vec{m} \cdot \vec{w} = \vec{n} \cdot \vec{v} = 0
$$

を満たすものを求めよ。

(3) さらに $a$，$b$，$c$，$d$ が整数であるとし，$x$ 成分と $y$ 成分がともに整数であるすべてのベクトル $\vec{q}$ に対して条件 II が成り立つとする。$D$ のとりうる値をすべて求めよ。

(2) が文系 第3問 (2) と共通。(1)(3) は理系のみの設問。[文系 第3問](../../Humanities/Problem03/README.md)・[共通の Lean ファイル](../../Common/DualVectors/Solution.lean)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\vec{v} = \left(\dfrac{d}{D}, -\dfrac{b}{D}\right)$，$\vec{w} = \left(-\dfrac{c}{D}, \dfrac{a}{D}\right)$

(3) $D = 1$，$-1$
