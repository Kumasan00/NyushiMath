# 九州大学 1991年度入試 理系 第5問

$$
  f(x) = ax + e^{-x}\sin x, \quad g(x) = e^{-x}(\cos x - \sin x)
$$

とする。

(1) $y = g(x)$ $(x \geqq 0)$ のグラフの概形を描け。

(2) $f(x)$ が区間 $0 < x < 2\pi$ 内で極値として極大値のみを $1$ つだけもつとき，$a$ の範囲を定めよ。

## 答え

(1) $g'(x) = -2e^{-x}\cos x$ である。グラフは点 $(0, 1)$ から始まり，$0 \leqq x \leqq \dfrac{\pi}{2}$ で減少し，以後，長さ $\pi$ の区間ごとに増加と減少をくり返す。$m = 0, 1, 2, \ldots$ として，$x = \dfrac{\pi}{2} + 2m\pi$ で極小値 $-e^{-\frac{\pi}{2} - 2m\pi}$，$x = \dfrac{3}{2}\pi + 2m\pi$ で極大値 $e^{-\frac{3}{2}\pi - 2m\pi}$ をとる。$x$ 軸とは $x = \dfrac{\pi}{4} + m\pi$ で交わる。$\displaystyle\lim_{x \to \infty} g(x) = 0$ で，$x$ 軸が漸近線である（グラフは $x$ 軸の上下に振動しながら近づく）。

![y = g(x) のグラフ](answer-1.svg)

(2) $-1 < a \leqq -e^{-\frac{3}{2}\pi}$
