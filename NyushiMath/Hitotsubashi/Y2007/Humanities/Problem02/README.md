# 一橋大学 2007年度入試 文系 第2問

数列 $\{a_n\}$，$\{b_n\}$，$\{c_n\}$ を

$$
  \begin{aligned}
    & a_1 = 2, \quad a_{n+1} = 4a_n \\
    & b_1 = 3, \quad b_{n+1} = b_n + 2a_n \\
    & c_1 = 4, \quad c_{n+1} = \frac{c_n}{4} + a_n + b_n
  \end{aligned}
$$

と順に定める。放物線 $y = a_n x^2 + 2b_n x + c_n$ を $H_n$ とする。

(1) $H_n$ は $x$ 軸と $2$ 点で交わることを示せ。

(2) $H_n$ と $x$ 軸の交点を $\mathrm{P}_n$，$\mathrm{Q}_n$ とする。$\displaystyle\sum_{k=1}^{n} \mathrm{P}_k \mathrm{Q}_k$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{4}{3}\left\{1 - \left(\dfrac{1}{4}\right)^n\right\}$
