# 東北大学 2024年度入試 後期 理系 第2問

$n$ を正の整数とし，$\mathrm{O}$ を原点とする $xy$ 平面上の放物線 $C : y = x^2$ を考える。$C$ 上の $(2^n + 1)$ 個の点 $\mathrm{P}_{n,0}$，$\mathrm{P}_{n,1}$，$\mathrm{P}_{n,2}$，$\ldots$，$\mathrm{P}_{n,2^n}$ を，$k = 0$，$1$，$\ldots$，$2^n$ に対して $\mathrm{P}_{n,k}$ の $x$ 座標が $\dfrac{k}{2^n}$ であるものとして定める。線分 $\mathrm{P}_{n,0}\mathrm{P}_{n,1}$，線分 $\mathrm{P}_{n,1}\mathrm{P}_{n,2}$，$\ldots$，線分 $\mathrm{P}_{n,2^n-1}\mathrm{P}_{n,2^n}$，線分 $\mathrm{P}_{n,2^n}\mathrm{P}_{n,0}$ の $(2^n + 1)$ 本の線分で囲まれてできる $(2^n + 1)$ 角形の面積を $S_n$ とおく。

(1) 相異なる $3$ 点 $\mathrm{O}$，$\mathrm{A}(a, c)$，$\mathrm{B}(b, d)$ が同一直線上にないとする。三角形 $\mathrm{OAB}$ の面積を $T$ とおくとき，等式

$$
  T = \frac{1}{2}|ad - bc|
$$

を示せ。

(2) $k$ を $1 \leqq k \leqq 2^n$ を満たす整数とする。三角形 $\mathrm{P}_{n+1,2k-2}\mathrm{P}_{n+1,2k-1}\mathrm{P}_{n+1,2k}$ の面積を求めよ。ただし，(1) の等式を用いてよい。

(3) $S_n$ を $n$ を用いて表せ。また，極限値 $\displaystyle\lim_{n \to \infty} S_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{1}{8^{n+1}}$

(3) $S_n = \dfrac{1}{6}\left(1 - \dfrac{1}{4^n}\right)$，$\displaystyle\lim_{n \to \infty} S_n = \frac{1}{6}$
