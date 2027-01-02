# 東京工業大学 2016年度入試 理系 第5問

次のように媒介変数表示された $xy$ 平面上の曲線を $C$ とする：

$$
  \begin{cases}
    x = 3\cos t - \cos 3t \\
    y = 3\sin t - \sin 3t
  \end{cases}
$$

ただし $0 \leqq t \leqq \dfrac{\pi}{2}$ である。

(1) $\dfrac{dx}{dt}$ および $\dfrac{dy}{dt}$ を計算し，$C$ の概形を図示せよ。

(2) $C$ と $x$ 軸と $y$ 軸で囲まれた部分の面積を求めよ。

## 答え

(1) $\dfrac{dx}{dt} = -3\sin t + 3\sin 3t = 6\sin t \cos 2t$，$\dfrac{dy}{dt} = 3\cos t - 3\cos 3t = 6\sin t \sin 2t$

$C$ は点 $(2, 0)$（$t = 0$）と点 $(0, 4)$（$t = \dfrac{\pi}{2}$）を両端とする曲線で，両端を含む。$y$ はつねに増加し，$x$ は $0 \leqq t \leqq \dfrac{\pi}{4}$ で増加，$\dfrac{\pi}{4} \leqq t \leqq \dfrac{\pi}{2}$ で減少する。$x$ 座標が最大の点は $(2\sqrt{2}, \sqrt{2})$（$t = \dfrac{\pi}{4}$）で，そこでの接線は $y$ 軸に平行である。点 $(2, 0)$ では $x$ 軸に接し，点 $(0, 4)$ での接線は $x$ 軸に平行である。点 $(2, 0)$ から点 $(2\sqrt{2}, \sqrt{2})$ までは下に凸，点 $(2\sqrt{2}, \sqrt{2})$ から点 $(0, 4)$ までは上に凸である。

![C の概形](answer-1.svg)

(2) $3\pi$
