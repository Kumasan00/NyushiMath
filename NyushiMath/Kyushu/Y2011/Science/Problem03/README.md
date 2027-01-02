# 九州大学 2011年度入試 理系 第3問

数列 $a_1$，$a_2$，$\ldots$，$a_n$，$\ldots$ は

$$
  a_{n+1} = \frac{2a_n}{1 - a_n^2}, \quad n = 1, 2, 3, \ldots
$$

をみたしているとする。このとき，以下の問いに答えよ。

(1) $a_1 = \dfrac{1}{\sqrt{3}}$ とするとき，一般項 $a_n$ を求めよ。

(2) $\tan\dfrac{\pi}{12}$ の値を求めよ。

(3) $a_1 = \tan\dfrac{\pi}{20}$ とするとき，

$$
  a_{n+k} = a_n, \quad n = 3, 4, 5, \ldots
$$

をみたす最小の自然数 $k$ を求めよ。

(2) が文系 第2問 (2) と共通。(1)(3) は理系のみの設問。[文系 第2問](../../Humanities/Problem02/README.md)・[共通の Lean ファイル](../../Common/TangentDoubling/Solution.lean)

## 答え

(1) $a_1 = \dfrac{1}{\sqrt{3}}$，$a_n = (-1)^n\sqrt{3}$ $(n \geqq 2)$

(2) $2 - \sqrt{3}$

(3) $k = 4$
