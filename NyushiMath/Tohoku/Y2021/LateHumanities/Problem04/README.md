# 東北大学 2021年度入試 後期 文系 第4問

$n$ を正の整数とする。$\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ の $3$ 種類の文字から重複を許して $n$ 個の文字を一列に並べるとき，$\mathrm{A}$ と $\mathrm{B}$ が隣り合わない並べ方の総数を $f_n$ とする。たとえば $n = 2$ のとき，このような並べ方は

$$
  \mathrm{AA}, \quad \mathrm{AC}, \quad \mathrm{BB}, \quad \mathrm{BC}, \quad \mathrm{CA}, \quad \mathrm{CB}, \quad \mathrm{CC}
$$

の $7$ 通りあるので，$f_2 = 7$ である。以下の問いに答えよ。

(1) $\mathrm{A}$ と $\mathrm{B}$ が隣り合わない並べ方のうち，$n$ 番目が $\mathrm{A}$ または $\mathrm{B}$ であるものを $g_n$ 通り，$n$ 番目が $\mathrm{C}$ であるものを $h_n$ 通りとする。このとき $g_{n+1}$，$h_{n+1}$ を $g_n$，$h_n$ を用いて表せ。

(2) 数列 $\{f_n\}$ に対して，$f_{n+2}$ を $f_{n+1}$ と $f_n$ を用いて表せ。

(3) $a_n = \dfrac{f_{n+1}}{f_n}$ により定まる数列 $\{a_n\}$ について，$a_n$ と $a_{n+1}$ の大小関係を調べよ。

## 答え

(1) $g_{n+1} = g_n + 2h_n$，$h_{n+1} = g_n + h_n$

(2) $f_{n+2} = 2f_{n+1} + f_n$

(3) $n$ が奇数のとき $a_n < a_{n+1}$，$n$ が偶数のとき $a_n > a_{n+1}$
