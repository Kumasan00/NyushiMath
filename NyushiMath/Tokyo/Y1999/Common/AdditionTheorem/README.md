# 三角関数の加法定理（東京大学 1999年度入試 理科・文科 第1問）

(1) 一般角 $\theta$ に対して $\sin\theta$，$\cos\theta$ の定義を述べよ。

(2) (1) で述べた定義にもとづき，一般角 $\alpha$，$\beta$ に対して

$$
  \begin{aligned}
    \sin(\alpha + \beta) &= \sin\alpha\cos\beta + \cos\alpha\sin\beta, \\
    \cos(\alpha + \beta) &= \cos\alpha\cos\beta - \sin\alpha\sin\beta
  \end{aligned}
$$

を証明せよ。

- [理科 第1問](../../Science/Problem01/README.md)
- [文科 第1問](../../Humanities/Problem01/README.md)

## 答え

(1) 座標平面上で，原点 $\mathrm{O}$ を中心とする半径 $1$ の円と，$x$ 軸の正の部分を始線とする角 $\theta$ の動径との交点を $\mathrm{P}(x, y)$ とするとき，$\cos\theta = x$，$\sin\theta = y$ と定める。

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
