# 東京工業大学 2000年度入試 理系 第4問

$n$ は $2$ 以上の自然数とする。関数

$$
  \begin{aligned}
    y &= e^x & & \cdots\cdots \text{(ア)} \\
    y &= e^{nx} - 1 & & \cdots\cdots \text{(イ)}
  \end{aligned}
$$

について以下の問いに答えよ。

(1) (ア) と (イ) のグラフは第 $1$ 象限においてただひとつの交点を持つことを示せ。

(2) (1) で得られた交点の座標を $(a_n, b_n)$ としたとき

$$
  \lim_{n \to \infty} a_n \quad \text{と} \quad \lim_{n \to \infty} na_n
$$

を求めよ。

(3) 第 $1$ 象限内で (ア) と (イ) のグラフおよび $y$ 軸で囲まれた部分の面積を $S_n$ とおく。このとき

$$
  \lim_{n \to \infty} nS_n
$$

を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\displaystyle \lim_{n \to \infty} a_n = 0$，$\displaystyle \lim_{n \to \infty} na_n = \log 2$

(3) $2\log 2 - 1$
