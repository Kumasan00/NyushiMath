# 大阪大学 2003年度入試 理系 第1問

$a$ を正の実数，$w = a(\cos 5^\circ + i\sin 5^\circ)$ とする。ただし $i$ は虚数単位である。また，複素数の列 $\{z_n\}$ を $z_1 = w$，$z_{n+1} = z_n w^{2n+1} \quad (n = 1, 2, \ldots)$ で定める。

(1) $z_n$ が実数になるための必要十分条件は $n$ が $6$ の倍数であることを示せ。

(2) 複素数平面で原点を $\mathrm{O}$ とし $z_n$ を表す点を $\mathrm{P}_n$ とする。$1 \leqq n \leqq 17$ であるような $n$ について，$\triangle\mathrm{OP}_n\mathrm{P}_{n+1}$ が直角二等辺三角形となるような $n$ と $a$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $n = 4$，$a = 2^{\frac{1}{18}}$ または $a = 2^{-\frac{1}{18}}$
