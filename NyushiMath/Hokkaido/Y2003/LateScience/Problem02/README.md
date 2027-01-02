# 北海道大学 2003年度入試 後期 理系 第2問

実数 $a$ に対して，

$$
  a_1 = a, \quad a_{n+1} = ra_n(1 - a_n) \quad (n = 1, 2, 3, \ldots)
$$

で定まる数列 $a_1, a_2, \ldots, a_n, \ldots$ を考える。ただし $0 < r < 1$ とする。

(1) $a_1 = a_2 = \ldots = a_n = \ldots$ となる初項の値が $2$ つあることを示し，その値 $p$，$q$ $(p < q)$ を求めよ。

(2) $a$ が $p < a < q$ を満たすとき，

$$
  a_n < a_{n+1} \quad (n = 1, 2, 3, \ldots)
$$

を示せ。

(3) (2) と同じ条件のもとで $\displaystyle\lim_{n \to \infty} a_n = 0$ を示せ。

## 答え

(1) $p = 1 - \dfrac{1}{r}$，$q = 0$（$2$ つあることは証明問題（[Solution.lean](Solution.lean) の `part1`））

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
