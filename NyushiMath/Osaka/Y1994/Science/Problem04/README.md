# 大阪大学 1994年度入試 理系 第4問

各自然数 $n$ に対して曲線 $y = e^{nx} - 1$ と円 $x^2 + y^2 = 1$ の第 $1$ 象限における交点の座標を $(p_n, q_n)$ とする。

(1) $x \geqq 0$ のとき不等式 $e^{nx} - 1 \geqq nx$ が成り立つことを証明せよ。

(2) (1) の結果を用いて $\displaystyle\lim_{n \to \infty} p_n = 0$ を証明せよ。

(3) (2) の結果を用いて $\displaystyle\lim_{n \to \infty} q_n$ および $\displaystyle\lim_{n \to \infty} np_n$ を求めよ。

(4) $4$ 点 $(0, 0)$，$(p_n, 0)$，$(0, q_n)$，$(p_n, q_n)$ を頂点とする長方形の面積を $S_n$ で表し，また曲線 $y = e^{nx} - 1$，$x$ 軸，直線 $x = p_n$ で囲まれた図形の面積を $T_n$ で表すことにする。このとき，$\displaystyle\lim_{n \to \infty} \frac{T_n}{S_n}$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\displaystyle\lim_{n \to \infty} q_n = 1$，$\displaystyle\lim_{n \to \infty} np_n = \log 2$

(4) $\displaystyle\lim_{n \to \infty} \frac{T_n}{S_n} = \frac{1}{\log 2} - 1$
