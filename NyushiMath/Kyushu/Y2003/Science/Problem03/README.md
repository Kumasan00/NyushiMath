# 九州大学 2003年度入試 理系 第3問

座標平面上で，$x$ 座標と $y$ 座標がともに整数である点を格子点と呼ぶ。格子点を頂点とし，辺の長さが $1$ である正方形（周は含まない）を単位正方形と呼ぶことにする。$p$，$n$ を自然数とし，領域

$$
  D_n = \{(x, y) \mid 0 \leqq x, \; x^p \leqq y \leqq n\}
$$

を考え，その面積を $S_n$ とする。$L_n$ と $M_n$ を，それぞれ $D_n$ に含まれる格子点の個数および単位正方形の個数とする。

(1) グラフ $y = x^p$ $\left(0 \leqq x \leqq n^{\frac{1}{p}}\right)$ と交わる単位正方形の個数は $n$ であることを示せ。

(2) 不等式 $M_n < S_n < M_n + n$ を示せ。また，面積 $S_n$ を求めよ。

(3) 極限値 $\displaystyle\lim_{n \to \infty} n^{-\frac{p+1}{p}} L_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 前半は証明問題（[Solution.lean](Solution.lean) の `part2`）。$S_n = \dfrac{p}{p + 1}n^{\frac{p+1}{p}}$

(3) $\dfrac{p}{p + 1}$
