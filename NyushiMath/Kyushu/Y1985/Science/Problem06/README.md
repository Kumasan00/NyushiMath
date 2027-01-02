# 九州大学 1985年度入試 理系 第6問

次の(1)，(2)に答えよ。

(1) $-\dfrac{\pi}{2} < t < \dfrac{\pi}{2}$ とするとき，座標平面上の点 $\mathrm{P} = \left(\tan t, \dfrac{\tan 3t}{\tan 2t}\right)$ のグラフをかけ。ここで $\dfrac{\tan 3t}{\tan 2t}$ の $t = 0$ での値は $\displaystyle\lim_{t \to 0} \frac{\tan 3t}{\tan 2t}$ とする。

(2) $-\dfrac{\pi}{2} < x < \dfrac{\pi}{2}$ とする。実数 $a$ に対して $a = \dfrac{\tan 3x}{\tan 2x}$ を満たす $x$ の個数を求めよ。

## 答え

(1) 曲線 $y = \dfrac{(3 - x^2)(1 - x^2)}{2(1 - 3x^2)}$ から $2$ 点 $(1, 0)$，$(-1, 0)$ を除いたもの。$y$ 軸に関して対称で，$2$ 直線 $x = \pm\dfrac{1}{\sqrt{3}}$ を漸近線とする $3$ つの部分からなる。$-\dfrac{1}{\sqrt{3}} < x < \dfrac{1}{\sqrt{3}}$ では，$x = 0$ で極小値 $\dfrac{3}{2}$ をとり，$x \to \pm\dfrac{1}{\sqrt{3}}$ のとき $y \to \infty$ となる。$x > \dfrac{1}{\sqrt{3}}$ では，$x \to \dfrac{1}{\sqrt{3}} + 0$ のとき $y \to -\infty$ で，増加して（$x = 1$ の点 $(1, 0)$ は除く）$x = \sqrt{\dfrac{5}{3}}$ で極大値 $\dfrac{1}{9}$ をとり，その後は減少して点 $(\sqrt{3}, 0)$ を通り，$x \to \infty$ のとき $y \to -\infty$ となる。

![点 P のグラフ](answer-1.svg)

(2) $x = 0$ での $\dfrac{\tan 3x}{\tan 2x}$ の値は，(1)と同じく $\dfrac{3}{2}$ とする。

- $a < 0$ のとき $4$ 個
- $a = 0$ のとき $2$ 個
- $0 < a < \dfrac{1}{9}$ のとき $4$ 個
- $a = \dfrac{1}{9}$ のとき $2$ 個
- $\dfrac{1}{9} < a < \dfrac{3}{2}$ のとき $0$ 個
- $a = \dfrac{3}{2}$ のとき $1$ 個
- $a > \dfrac{3}{2}$ のとき $2$ 個
