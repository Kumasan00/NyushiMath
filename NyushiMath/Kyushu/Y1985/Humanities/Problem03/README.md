# 九州大学 1985年度入試 文系 第3問

$xy$ 平面上の $2$ つの曲線 $y = x^2$，$y = a^2\left(x - \dfrac{1}{a}\right)^2$ $(0 < a < 1)$ について，次の(1)，(2)に答えよ。

(1) 上の $2$ つの曲線の概形をかき，この $2$ つの曲線が囲む部分を斜線で示せ。

(2) (1)の斜線部分を $x$ 軸のまわりに $1$ 回転させて得られる回転体の体積 $V_a$ を求めよ。さらに，$\displaystyle\lim_{a \to 0} V_a$ を求めよ。

## 答え

(1) $y = x^2$ は原点を頂点とする下に凸の放物線，$y = a^2\left(x - \dfrac{1}{a}\right)^2$ は点 $\left(\dfrac{1}{a}, 0\right)$ を頂点とし点 $(0, 1)$ を通る，それより開き方の大きい下に凸の放物線である。$2$ つの曲線は $2$ 点 $\left(-\dfrac{1}{1 - a}, \dfrac{1}{(1 - a)^2}\right)$，$\left(\dfrac{1}{1 + a}, \dfrac{1}{(1 + a)^2}\right)$ で交わり，囲む部分は $-\dfrac{1}{1 - a} \leqq x \leqq \dfrac{1}{1 + a}$，$x^2 \leqq y \leqq a^2\left(x - \dfrac{1}{a}\right)^2$ の部分である。

![2つの曲線の概形と囲む部分](answer-1.svg)

(2) $V_a = \dfrac{8\pi(1 + a^2)}{5(1 - a^2)^4}$，$\displaystyle\lim_{a \to 0} V_a = \frac{8}{5}\pi$
