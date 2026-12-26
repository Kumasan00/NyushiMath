# 東京大学 2011年度入試 理科 第2問

実数 $x$ の小数部分を，$0 \leqq y < 1$ かつ $x - y$ が整数となる実数 $y$ のこととし，これを記号 $\langle x \rangle$ で表す。実数 $a$ に対して，無限数列 $\{a_n\}$ の各項 $a_n$ $(n = 1, 2, 3, \ldots)$ を次のように順次定める。

(i) $a_1 = \langle a \rangle$

(ii) $\begin{cases} a_n \neq 0 \text{ のとき，} a_{n+1} = \left\langle \dfrac{1}{a_n} \right\rangle \\ a_n = 0 \text{ のとき，} a_{n+1} = 0 \end{cases}$

(1) $a = \sqrt{2}$ のとき，数列 $\{a_n\}$ を求めよ。

(2) 任意の自然数 $n$ に対して $a_n = a$ となるような $\dfrac{1}{3}$ 以上の実数 $a$ をすべて求めよ。

(3) $a$ が有理数であるとする。$a$ を整数 $p$ と自然数 $q$ を用いて $a = \dfrac{p}{q}$ と表すとき，$q$ 以上のすべての自然数 $n$ に対して，$a_n = 0$ であることを示せ。

(1)(2) が文科 第2問 (1)(2) と共通。(3) は理科のみの設問。[文科 第2問](../../Humanities/Problem02/README.md)・[共通の Lean ファイル](../../Common/FractionalPartSequence/Solution.lean)

## 答え

(1) $a_n = \sqrt{2} - 1 \quad (n = 1, 2, 3, \ldots)$

(2) $a = \sqrt{2} - 1$，$\dfrac{\sqrt{5} - 1}{2}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
