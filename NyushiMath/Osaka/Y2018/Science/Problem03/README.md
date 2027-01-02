# 大阪大学 2018年度入試 理系 第3問

$2$ つの関数

$$
  f(t) = 2\sin t + \cos 2t, \quad g(t) = 2\cos t + \sin 2t
$$

を用いて定義される座標平面上の曲線

$$
  C : x = f(t), \quad y = g(t) \quad \left(0 \leqq t \leqq \frac{\pi}{2}\right)
$$

を考える。

(1) $t$ が $0 \leqq t \leqq \dfrac{\pi}{2}$ の範囲を動くとき，$f(t)$ および $g(t)$ の最大値を求めよ。

(2) $t_1$，$t_2$ を $0 \leqq t_1 < t_2 \leqq \dfrac{\pi}{2}$ かつ $f(t_1) = f(t_2)$ を満たす実数とする。このとき，$g(t_1)^2 - g(t_2)^2 > 0$ が成り立つことを示せ。

(3) $C$ と直線 $x = 1$ が囲む領域の面積 $S$ を求めよ。

## 答え

(1) $f(t)$ の最大値 $\dfrac{3}{2}$，$g(t)$ の最大値 $\dfrac{3\sqrt{3}}{2}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $S = \dfrac{\pi}{2} - \dfrac{4}{3}$
