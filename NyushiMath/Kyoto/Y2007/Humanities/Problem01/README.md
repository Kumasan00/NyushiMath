# 京都大学 2007年度入試 文系 第1問

以下の各問にそれぞれ答えよ。

問 1　$A = \begin{pmatrix} 2 & 4 \\ -1 & -1 \end{pmatrix}$，$E = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ とするとき，$A^6 + 2A^4 + 2A^3 + 2A^2 + 2A + 3E$ を求めよ。

問 2　四角形 $\mathrm{ABCD}$ を底面とする四角錐 $\mathrm{OABCD}$ を考える。点 $\mathrm{P}$ は時刻 $0$ では頂点 $\mathrm{O}$ にあり，$1$ 秒ごとに次の規則に従ってこの四角錐の $5$ つの頂点のいずれかに移動する。

規則：点 $\mathrm{P}$ のあった頂点と $1$ つの辺によって結ばれる頂点の $1$ つに，等しい確率で移動する。

このとき，$n$ 秒後に点 $\mathrm{P}$ が頂点 $\mathrm{O}$ にある確率を求めよ。

問 1 が理系・甲 第1問 問 1 と共通。問 2 は文系のみの設問。[理系・甲 第1問](../../ScienceKo/Problem01/README.md)・[共通の Lean ファイル](../../Common/MatrixPolynomial/Solution.lean)

## 答え

問 1　$\begin{pmatrix} 3 & 4 \\ -1 & 0 \end{pmatrix}$

問 2　$\dfrac{1}{4} + \dfrac{3}{4}\left(-\dfrac{1}{3}\right)^n$
