# 京都大学 1990年度入試 後期 理学部 第3問

関数 $y = \log x$ のグラフ上の $1$ 点 $\mathrm{P}(s, \log s)$ $(s \geqq 1)$ における接線と $y$ 軸の交点を $\mathrm{Q}$ とする。グラフ上に定点 $\mathrm{A}(1, 0)$ をとる。$\mathrm{AP}$ 間のグラフの長さを $\overset{\frown}{\mathrm{AP}}$，線分 $\mathrm{PQ}$ の長さを $\overline{\mathrm{PQ}}$ とし，$t = \overline{\mathrm{PQ}} - \overset{\frown}{\mathrm{AP}}$ とする。$t$ は $s$ の関数である：$t = t(s)$。

(1) $\dfrac{dt}{ds}$ を $s$ で表わせ。また $t$ は $s$ の減少関数であることを示せ。

$t_0 = \displaystyle\lim_{s \to \infty} t$ とおく。以下 $t_0 < t \leqq t(1)$ の範囲で考える。

(2) $u = \dfrac{1}{s}$，$v = \sqrt{1 + u^2}$ とおくとき，$\dfrac{du}{dt}$，$\dfrac{dv}{dt}$ を $u$ の関数として表わせ。

(3) $u$ を $t$ の関数として表わせ。また，$t_0$ の値を求めよ。

## 答え

(1) $\dfrac{dt}{ds} = -\dfrac{1}{s\sqrt{s^2 + 1}}$。$t$ が $s$ の減少関数であることは証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{du}{dt} = \sqrt{1 + u^2}$，$\dfrac{dv}{dt} = u$

(3) $u = \dfrac{1}{2}\left\{(\sqrt{2} + 1)e^{t - \sqrt{2}} - (\sqrt{2} - 1)e^{\sqrt{2} - t}\right\}$，$t_0 = \sqrt{2} - \log(1 + \sqrt{2})$
