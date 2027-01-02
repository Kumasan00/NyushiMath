# 東北大学 2001年度入試 後期 理系 第5問

$a > 0$ に対して，曲線

$$
  y = \frac{e^{ax} + e^{-ax}}{2a} \quad (-1 \leqq x \leqq 1)
$$

の長さを $L(a)$ とする。

(1) この曲線の概形を描け。

(2) $L(a)$ を求めよ。

(3) $L(a)$ は $a$ の関数として単調増加関数であることを示せ。

## 答え

(1) $y$ 軸に関して対称で下に凸の曲線。$-1 \leqq x \leqq 0$ で減少，$0 \leqq x \leqq 1$ で増加し，$x = 0$ で最小値 $\dfrac{1}{a}$ をとる。両端は点 $\left(\pm 1, \dfrac{e^a + e^{-a}}{2a}\right)$（端点を含む）。

![曲線の概形](answer-1.svg)

(2) $L(a) = \dfrac{e^a - e^{-a}}{a}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
