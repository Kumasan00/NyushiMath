# 一橋大学 1992年度入試 後期 文系 第3問

行列 $\begin{pmatrix} 1 & 2 \\ 1 & 1 \end{pmatrix}$ で表される $1$ 次変換を $f$ とする。座標平面上の点 $\mathrm{P}_n(x_n, y_n) \ (n = 1, 2, 3, \ldots)$ を $\mathrm{P}_1(1, 1)$，$\mathrm{P}_{n+1} = f(\mathrm{P}_n)$ によって定める。また，原点を $\mathrm{O}$ で表す。

(1) $x_n$，$y_n$ を $x_{n+1}$，$y_{n+1}$ で表せ。

(2) 線分 $\mathrm{OP}_n$ 上には両端の点以外に格子点がないことを証明せよ。ただし，格子点とは $x$ 座標，$y$ 座標がともに整数であるような点のことである。

## 答え

(1) $x_n = -x_{n+1} + 2y_{n+1}$，$y_n = x_{n+1} - y_{n+1}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
