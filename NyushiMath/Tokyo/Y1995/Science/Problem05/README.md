# 東京大学 1995年度入試 理科 第5問

サイコロを $n$ 回投げて，$xy$ 平面上の点 $\mathrm{P}_0$，$\mathrm{P}_1$，$\ldots$，$\mathrm{P}_n$ を次の規則 (a)，(b) によって定める。

(a) $\mathrm{P}_0 = (0, 0)$

(b) $1 \leqq k \leqq n$ のとき，$k$ 回目に出た目の数が $1$，$2$，$3$，$4$ のときには，$\mathrm{P}_{k-1}$ をそれぞれ東，北，西，南に $\left(\dfrac{1}{2}\right)^k$ だけ動かした点を $\mathrm{P}_k$ とする。また $k$ 回目に出た目の数が $5$，$6$ のときには $\mathrm{P}_k = \mathrm{P}_{k-1}$ とする。ただし $y$ 軸の正の向きを北と定める。

このとき以下の問に答えよ。

(1) $\mathrm{P}_n$ が $x$ 軸上にあれば，$\mathrm{P}_0$，$\mathrm{P}_1$，$\ldots$，$\mathrm{P}_{n-1}$ もすべて $x$ 軸上にあることを示せ。

(2) $\mathrm{P}_n$ が第 $1$ 象限 $\{(x, y) \mid x > 0, y > 0\}$ にある確率を $n$ で表せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{1}{4}\left\{1 - 2\left(\dfrac{2}{3}\right)^n + \left(\dfrac{1}{3}\right)^n\right\}$
