# 北海道大学 2004年度入試 理系 第1問

次の漸化式で定義される複素数の数列

$$
  \begin{aligned}
    z_1 &= 1 \\
    z_{n+1} &= \frac{1 + i\sqrt{3}}{2} z_n + 1 \quad (n = 1, 2, \ldots)
  \end{aligned}
$$

を考える。ただし，$i$ は虚数単位である。

(1) $z_2$，$z_3$ を求めよ。

(2) 上の漸化式を

$$
  z_{n+1} - \alpha = \frac{1 + i\sqrt{3}}{2}(z_n - \alpha)
$$

と表したとき，複素数 $\alpha$ を求めよ。

(3) 一般項 $z_n$ を求めよ。

(4) $z_n = -\dfrac{1 - i\sqrt{3}}{2}$ となるような自然数 $n$ をすべて求めよ。

## 答え

(1) $z_2 = \dfrac{3 + i\sqrt{3}}{2}$，$z_3 = 1 + i\sqrt{3}$

(2) $\alpha = \dfrac{1 + i\sqrt{3}}{2}$

(3) $z_n = \dfrac{1 + i\sqrt{3}}{2} + \dfrac{1 - i\sqrt{3}}{2}\left(\dfrac{1 + i\sqrt{3}}{2}\right)^{n-1}$

（$z_n = \dfrac{1 + i\sqrt{3}}{2} + \cos\dfrac{(n - 2)\pi}{3} + i\sin\dfrac{(n - 2)\pi}{3}$ とも書ける。）

(4) $n = 6m - 1$ $(m = 1, 2, 3, \ldots)$，すなわち $6$ で割った余りが $5$ である自然数 $n$
