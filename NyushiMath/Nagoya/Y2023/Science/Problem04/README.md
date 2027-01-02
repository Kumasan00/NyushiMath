# 名古屋大学 2023年度入試 理系 第4問

$n$ を正の整数とし，$n$ 次の整式 $P_n(x) = x(x + 1) \cdots (x + n - 1)$ を展開して $P_n(x) = \displaystyle\sum_{m=1}^{n} {}_n\mathrm{B}_m x^m$ と表す。

(1) 等式 $\displaystyle\sum_{m=1}^{n} {}_n\mathrm{B}_m = n!$ を示せ。

(2) 等式

$$
  P_n(x + 1) = \sum_{m=1}^{n} ({}_n\mathrm{B}_m \cdot {}_m\mathrm{C}_0 + {}_n\mathrm{B}_m \cdot {}_m\mathrm{C}_1 x + \cdots + {}_n\mathrm{B}_m \cdot {}_m\mathrm{C}_m x^m)
$$

を示せ。ただし，${}_m\mathrm{C}_0$，${}_m\mathrm{C}_1$，$\ldots$，${}_m\mathrm{C}_m$ は二項係数である。

(3) $k = 1, 2, \ldots, n$ に対して，等式 $\displaystyle\sum_{j=k}^{n} {}_n\mathrm{B}_j \cdot {}_j\mathrm{C}_k = {}_{n+1}\mathrm{B}_{k+1}$ を示せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
