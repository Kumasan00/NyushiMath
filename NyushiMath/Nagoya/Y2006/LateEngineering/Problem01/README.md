# 名古屋大学 2006年度入試 後期 工学部 第1問

$\mathrm{A}$，$\mathrm{B}$ $2$ つの町がある。毎年 $1$ 月 $1$ 日に，$\mathrm{A}$ 町の前年の住民のうち $4$ 割が $\mathrm{B}$ 町に，$\mathrm{B}$ 町の前年の住民のうち $2$ 割が $\mathrm{A}$ 町に，それぞれ引っ越す（住民の数は十分に多く，引っ越す住民の割合は正確に $4$ 割，$2$ 割と見なしてよい）。それ以外には住民の移動はなく，$\mathrm{A}$ 町，$\mathrm{B}$ 町両方をあわせた住民の数は不変である。次の各問に答えよ。

(1) ある年の末に $\mathrm{A}$ 町と $\mathrm{B}$ 町それぞれに住んでいる住民の数を $a_0$，$b_0$ とする。$1$ 年後に $\mathrm{A}$ 町と $\mathrm{B}$ 町それぞれに住んでいる住民の数 $a_1$，$b_1$ を表す式を

$$
  \begin{pmatrix} a_1 \\ b_1 \end{pmatrix} = M \begin{pmatrix} a_0 \\ b_0 \end{pmatrix}
$$

とおくとき，$2 \times 2$ の行列 $M$ を具体的に示せ。

(2) 以下の式を満足する実数 $\alpha$，$\beta$ の値を求めよ。ただし $E$ は $2 \times 2$ の単位行列である。

$$
  M(M - \alpha E) = \beta(M - \alpha E)
$$

(3) (2) で与えられた式は，$\alpha$ と $\beta$ を入れ換えても成り立つ。このことと (2) の結果を用いて $M^n$ を求めよ。ただし $n$ は正の整数とする。

(4) $n$ 年後に $\mathrm{A}$ 町と $\mathrm{B}$ 町それぞれに住んでいる住民の数を $a_n$ と $b_n$ とで表す。このとき，つぎの極限を求めよ。

$$
  \lim_{n \to \infty} \frac{a_n}{b_n}
$$

## 答え

(1) $M = \begin{pmatrix} \dfrac{3}{5} & \dfrac{1}{5} \\ \dfrac{2}{5} & \dfrac{4}{5} \end{pmatrix}$

(2) $(\alpha, \beta) = \left(1, \dfrac{2}{5}\right), \left(\dfrac{2}{5}, 1\right)$

(3) $M^n = \dfrac{1}{3}\begin{pmatrix} 1 + 2\left(\dfrac{2}{5}\right)^n & 1 - \left(\dfrac{2}{5}\right)^n \\ 2 - 2\left(\dfrac{2}{5}\right)^n & 2 + \left(\dfrac{2}{5}\right)^n \end{pmatrix}$

(4) $\dfrac{1}{2}$
