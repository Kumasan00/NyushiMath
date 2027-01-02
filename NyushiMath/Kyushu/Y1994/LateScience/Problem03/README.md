# 九州大学 1994年度入試 後期 理系 第3問

$a$，$b$ をある実数とし，

$$
  I = \int_a^b e^{-x}\sin x \, dx, \quad J = \int_a^b e^{-x}\cos x \, dx
$$

とする。

(1) $2$ つの等式

$$
  I - J = e^{-a}\sin a - e^{-b}\sin b, \quad I + J = e^{-a}\cos a - e^{-b}\cos b
$$

が成り立つことを示せ。

(2) $n$ を正の整数とし，区間 $[(n - 1)\pi, n\pi]$ において，関数 $y = e^{-x}\sin x$ のグラフと $x$ 軸とで囲まれた部分の面積 $A_n$ を求めよ。

(3) $A_n$ $(n = 1, 2, \ldots)$ の総和 $\displaystyle S = \sum_{n=1}^{\infty} A_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $A_n = \dfrac{1}{2}(e^\pi + 1)e^{-n\pi}$

(3) $S = \dfrac{e^\pi + 1}{2(e^\pi - 1)}$
