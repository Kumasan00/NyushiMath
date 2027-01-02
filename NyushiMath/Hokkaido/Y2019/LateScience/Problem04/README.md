# 北海道大学 2019年度入試 後期 理系 第4問

関数 $f(x) = \sqrt{x^2 - 1} \quad (x \geqq 1)$ と関数 $g(t) = \dfrac{e^t + e^{-t}}{2} \quad (t \geqq 0)$ を考える。ただし，$e$ は自然対数の底とする。

(1) $g(t) \geqq 1$ を示せ。

(2) $a > 0$ とする。定積分 $\displaystyle\int_0^a f(g(t))g'(t)\, dt$ を求めよ。

(3) 座標平面上の曲線 $y = f(x)$ を $C$ とする。$p > 1$ とし，$C$ 上の点 $(p, f(p))$ における接線を $\ell$ とする。このとき，曲線 $C$，直線 $\ell$，$x$ 軸で囲まれた図形の面積 $S$ を $p$ で表せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{e^{2a} - e^{-2a}}{8} - \dfrac{a}{2}$

(3) $S = \dfrac{1}{2}\log\left(p + \sqrt{p^2 - 1}\right) - \dfrac{\sqrt{p^2 - 1}}{2p}$
