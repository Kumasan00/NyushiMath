# 名古屋大学 2007年度入試 後期 理学部 第2問

平面上の点の列 $\mathrm{P}_n(x_n, y_n) \ (n = 0, 1, \ldots)$ を以下のように定める。

$$
  \begin{pmatrix} x_0 \\ y_0 \end{pmatrix} = \begin{pmatrix} 1 \\ 0 \end{pmatrix}, \quad \begin{pmatrix} x_{n+1} \\ y_{n+1} \end{pmatrix} = \begin{pmatrix} a & b \\ c & a \end{pmatrix} \begin{pmatrix} x_n \\ y_n \end{pmatrix}
$$

ただし，$t$ は $0 < t < 2$ をみたす定数とし，$a = 1 - \dfrac{t^2}{2}$，$b = -\dfrac{t}{2}(2 + t)$，$c = \dfrac{t}{2}(2 - t)$ とする。

(1) すべての $n$ に対して，点 $\mathrm{P}_n$ が楕円 $x^2 + \dfrac{2 + t}{2 - t}y^2 = 1$ 上にあることを示しなさい。

(2) $t = 1$ とするとき，すべての $n$ に対して $\mathrm{P}_{n+N} = \mathrm{P}_n$ をみたす最小の自然数 $N$ を求めなさい。

(3) $M$ を $3$ 以上の自然数とする。このとき，すべての $n$ に対して $\mathrm{P}_{n+M} = \mathrm{P}_n$ が成り立つような $t \ (0 < t < 2)$ が存在することを示しなさい。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $N = 6$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
