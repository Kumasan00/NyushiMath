# 大阪大学 2003年度入試 理系 第5問

(1) 平面上において座標軸に平行な主軸（長軸，短軸）をもち，$x$ 軸，$y$ 軸の両方に接する楕円を考える。その中心の $x$ 座標を $a$ とする。このような楕円のうち点 $\mathrm{A}(1, 2)$ を通るものが存在するための $a$ の範囲を求めよ。ただし円は楕円の特別な場合とみなすものとする。

(2) (1)の楕円がちょうど $2$ つ存在するような $a$ に対して，その $2$ つの楕円の中心を $\mathrm{B}$，$\mathrm{C}$ とする。$\triangle\mathrm{ABC}$ の面積を $S(a)$ で表すときこの関数のグラフをかけ。

## 答え

(1) $a \geqq \dfrac{1}{2}$

(2) 定義域は $\dfrac{1}{2} < a < 1$，$a > 1$ で，$S(a) = \dfrac{2a\sqrt{2a - 1}}{|a - 1|}$。

- $\dfrac{1}{2} < a < 1$ で単調に増加し，$\displaystyle\lim_{a \to \frac{1}{2} + 0} S(a) = 0$，$\displaystyle\lim_{a \to 1 - 0} S(a) = \infty$。点 $\left(\dfrac{1}{2}, 0\right)$ は含まず，$a \to \dfrac{1}{2} + 0$ で接線の傾きは $\infty$ になる。
- $1 < a \leqq \dfrac{3 + \sqrt{5}}{2}$ で減少，$a \geqq \dfrac{3 + \sqrt{5}}{2}$ で増加し，$a = \dfrac{3 + \sqrt{5}}{2}$ で極小値 $\sqrt{22 + 10\sqrt{5}}$ をとる。$\displaystyle\lim_{a \to 1 + 0} S(a) = \infty$，$\displaystyle\lim_{a \to \infty} S(a) = \infty$。
- 漸近線は直線 $a = 1$。変曲点は $a = 3 \pm \sqrt{6}$ の $2$ 点で，$\dfrac{1}{2} < a < 3 - \sqrt{6}$，$a > 3 + \sqrt{6}$ で上に凸，$3 - \sqrt{6} < a < 1$，$1 < a < 3 + \sqrt{6}$ で下に凸。

![S(a) のグラフ](answer-2.svg)
