# 分数関数のくり返しの合成（京都大学 1989年度入試 後期 理系・理学部 第6問）

$F(x) = \dfrac{ax}{x + 1}$ とおく。ただし，$a$ は定数で $0 < a \leqq 1$ である。関数の列 $\{f_n(x)\}$ を次によって定める。

(i) $f_1(x) = F(x)$

(ii) $f_{n+1}(x) = F(f_n(x)) \quad (n = 1, 2, 3, \ldots)$

(1) $f_n(x)$ を $a$，$x$，$n$ の式で表せ。

(2) 次の条件をみたす数列 $\{b_n\}$ を一つ作れ。（$a$ の値によって，異なる数列であってもよい。）

〔条件〕 $c > 0$ ならば，数列 $\{b_n \cdot f_n(c)\}$ は正の数に収束する。

- [後期 理系 第6問](../../LateScience/Problem06/README.md)
- [後期 理学部 第6問](../../LateFacultyOfScience/Problem06/README.md)

## 答え

(1)

$$
  f_n(x) =
  \begin{cases}
    \dfrac{a^n(1 - a)x}{(1 - a^n)x + 1 - a} & (0 < a < 1) \\[2ex]
    \dfrac{x}{nx + 1} & (a = 1)
  \end{cases}
$$

(2) 例えば，$0 < a < 1$ のとき $b_n = \dfrac{1}{a^n}$，$a = 1$ のとき $b_n = n$
