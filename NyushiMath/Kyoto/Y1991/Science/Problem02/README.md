# 京都大学 1991年度入試 理系 第2問

行列 $\begin{pmatrix} 1 & -1 \\ -2 & 2 \end{pmatrix}$ で表される $1$ 次変換を $f$ とする。

(1) $f$ による全平面の像は直線 $l : 2x + y = 0$ であることを示せ。

(2) 平面上の点 $\mathrm{P}(x, y)$ に対し，$l$ 上の点で $\mathrm{P}$ との距離が最小となる点を $\mathrm{Q}$ とし，$f$ による像が $\mathrm{Q}$ となる点のうちで，原点との距離が最小となる点を $\mathrm{P}'$ とする。$\mathrm{P}'$ の座標 $(x', y')$ を $x$，$y$ で表せ。

(3) 点 $\mathrm{P}(x, y)$ に点 $\mathrm{P}'(x', y')$ を対応させる写像を $g$ とする。合成写像 $f \circ g \circ f$ および $g \circ f \circ g$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $x' = \dfrac{x - 2y}{10}$，$y' = \dfrac{-x + 2y}{10}$

(3) $f \circ g \circ f = f$（行列 $\begin{pmatrix} 1 & -1 \\ -2 & 2 \end{pmatrix}$ で表される $1$ 次変換），$g \circ f \circ g = g$（行列 $\dfrac{1}{10}\begin{pmatrix} 1 & -2 \\ -1 & 2 \end{pmatrix}$ で表される $1$ 次変換）
