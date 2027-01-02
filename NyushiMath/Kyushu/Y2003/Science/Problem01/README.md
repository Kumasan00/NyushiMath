# 九州大学 2003年度入試 理系 第1問

$xy$ 平面上で，

$$
  x = r(t)\cos t, \quad y = r(t)\sin t \quad (0 \leqq t \leqq \pi)
$$

で表される曲線を $C$ とする。

(1) $r(t) = e^{-t}$ のとき，$x$ の最小値と $y$ の最大値を求め，$C$ の概形を図示せよ。

(2) 一般に，すべての実数 $t$ で微分可能な関数 $r(t)$ に対し，

$$
  \int_0^{\pi} \{r(t)\}^2 r'(t)\sin^2 t\cos t \, dt = \int_0^{\pi} \{r(t)\}^3\left(\sin^3 t - \frac{2}{3}\sin t\right) dt
$$

が成り立つことを示せ。ここで，$r'(t)$ は $r(t)$ の導関数である。

(3) (1) で求めた曲線 $C$ と $x$ 軸とで囲まれる図形を，$x$ 軸のまわりに一回転してできる立体の体積 $V$ は

$$
  V = \frac{2\pi}{3}\int_0^{\pi} e^{-3t}\sin t \, dt
$$

と表せることを示せ。

## 答え

(1) $x$ の最小値は $-\dfrac{\sqrt{2}}{2}e^{-\frac{3}{4}\pi}$（$t = \dfrac{3}{4}\pi$ のとき），$y$ の最大値は $\dfrac{\sqrt{2}}{2}e^{-\frac{\pi}{4}}$（$t = \dfrac{\pi}{4}$ のとき）。

$C$ は点 $(1, 0)$（$t = 0$）から点 $(-e^{-\pi}, 0)$（$t = \pi$）まで，原点のまわりを反時計回りに回りながら原点に近づく曲線で，両端の点を含み，両端以外は $y > 0$ の部分にある。$x$ は $0 \leqq t \leqq \dfrac{3}{4}\pi$ で減少，$\dfrac{3}{4}\pi \leqq t \leqq \pi$ で増加し，$y$ は $0 \leqq t \leqq \dfrac{\pi}{4}$ で増加，$\dfrac{\pi}{4} \leqq t \leqq \pi$ で減少する。$y$ 軸とは点 $(0, e^{-\frac{\pi}{2}})$（$t = \dfrac{\pi}{2}$）で交わり，両端の点での接線の傾きはともに $-1$ である。

![曲線 C の概形](answer-1.svg)

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
