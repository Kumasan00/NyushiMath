# 大阪大学 1989年度入試 後期 理学部 第2問

関数 $y = \sin x \ \left(0 < x \leqq \dfrac{\pi}{2}\right)$ のグラフを $G$ とし，直線 $x = \dfrac{\pi}{2}$ を $m$ として，$G$ と $m$ の交点を $\mathrm{R}$ とする。$G$ 上の点 $\mathrm{P}(t, \sin t) \ \left(t \ne \dfrac{\pi}{2}\right)$ における $G$ の法線を $\ell$ とし，$\ell$ と $m$ との交点を $\mathrm{Q}$ とする。

(1) 点 $\mathrm{P}$ がグラフ $G$ 上を $\mathrm{R}$ に近づくとき，点 $\mathrm{Q}$ の $y$ 座標はどんな値に収束するか。

(2) グラフ $G$ と直線 $\ell$ と $m$ によって囲まれた部分の面積 $S$ を求めよ。

(3) $x$ 軸と直線 $\ell$ と $m$ で囲まれた三角形の面積を $T$ とおく。このとき，

$$
  \lim_{t \to \frac{\pi}{2}} \frac{T}{S} = 0
$$

となることを示せ。

## 答え

(1) $0$

(2) $S = \cos t - \left(\dfrac{\pi}{2} - t\right)\sin t + \dfrac{1}{2\cos t}\left(\dfrac{\pi}{2} - t\right)^2$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
