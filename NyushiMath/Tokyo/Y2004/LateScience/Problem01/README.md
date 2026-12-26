# 東京大学 2004年度入試 後期 理科 第1問

$r$ は正の実数とし，角 $\theta$ は $0 < \theta < \dfrac{\pi}{2}$ を満たすとする。$xy$ 平面の原点 $\mathrm{O}$ を $\mathrm{P}_0$，$(1, 0)$ を $\mathrm{P}_1$ として，点 $\mathrm{P}_2$，$\mathrm{P}_3$，$\ldots$ を，以下の条件 (a)，(b)，(c) が $n = 0, 1, 2, \ldots$ に対して満たされるようにとる。

(a) $\mathrm{P}_{n+1}\mathrm{P}_{n+2} = r\mathrm{P}_n\mathrm{P}_{n+1}$

(b) $\angle\mathrm{P}_n\mathrm{P}_{n+1}\mathrm{P}_{n+2} = \theta$

(c) 点 $\mathrm{P}_n$，$\mathrm{P}_{n+2}$，$\mathrm{P}_{n+3}$ は同一直線上にある。

このとき次の問に答えよ。

(1) $r$ を $\theta$ を用いて表せ。

(2) 点 $\mathrm{P}_n$ の座標を $(x_n, y_n)$ とする。複素数 $z_n = x_n + y_n i$ を $\theta$ を用いて表せ。

(3) 数列 $\{x_n\}$，$\{y_n\}$ がともに収束するための必要十分条件は $\dfrac{\pi}{3} < \theta < \dfrac{\pi}{2}$ であることを証明せよ。

以下 $\dfrac{\pi}{3} < \theta < \dfrac{\pi}{2}$ とする。極限値 $\displaystyle\lim_{n \to \infty} x_n$，$\displaystyle\lim_{n \to \infty} y_n$ を，それぞれ $\theta$ の関数と考えて，$\alpha(\theta)$，$\beta(\theta)$ とおく。

(4) 極限値

$$
  \lim_{\theta \to \frac{\pi}{3} + 0} \alpha(\theta), \quad \lim_{\theta \to \frac{\pi}{3} + 0} \beta(\theta)
$$

をそれぞれ求めよ。

(5) $\dfrac{\pi}{3} < \theta < \dfrac{\pi}{2}$ における $\beta(\theta)$ の最大値を求めよ。

## 答え

(2)，(4)，(5) は，$\mathrm{P}_2$ を $y_2 > 0$ となるようにとった場合の答えである。

(1) $r = 2\cos\theta$

(2) $z_n = \dfrac{1 - \{-2\cos\theta(\cos\theta - i\sin\theta)\}^n}{1 + 2\cos\theta(\cos\theta - i\sin\theta)}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $\displaystyle\lim_{\theta \to \frac{\pi}{3} + 0} \alpha(\theta) = \dfrac{1}{2}$，$\displaystyle\lim_{\theta \to \frac{\pi}{3} + 0} \beta(\theta) = \dfrac{\sqrt{3}}{6}$

(5) $\dfrac{1}{3}$
