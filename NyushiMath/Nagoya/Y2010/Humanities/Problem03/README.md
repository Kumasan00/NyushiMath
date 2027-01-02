# 名古屋大学 2010年度入試 文系 第3問

はじめに，$\mathrm{A}$ が赤玉を $1$ 個，$\mathrm{B}$ が白玉を $1$ 個，$\mathrm{C}$ が青玉を $1$ 個持っている。表裏の出る確率がそれぞれ $\dfrac{1}{2}$ の硬貨を投げ，表が出れば $\mathrm{A}$ と $\mathrm{B}$ の玉を交換し，裏が出れば $\mathrm{B}$ と $\mathrm{C}$ の玉を交換する，という操作を考える。この操作を $n$ 回 $(n = 1, 2, 3, \ldots)$ くり返した後に $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ が赤玉を持っている確率をそれぞれ $a_n$，$b_n$，$c_n$ とおく。

(1) $a_1$，$b_1$，$c_1$，$a_2$，$b_2$，$c_2$ を求めよ。

(2) $a_{n+1}$，$b_{n+1}$，$c_{n+1}$ を $a_n$，$b_n$，$c_n$ で表せ。

(3) $n$ が奇数ならば $a_n = b_n > c_n$ が成り立ち，$n$ が偶数ならば $a_n > b_n = c_n$ が成り立つことを示せ。

(4) $b_n$ を求めよ。

(1)(2) が理系 第3問 (1)(2) と共通。(3) は文系のみの設問。(4) は理系 第3問 (3) の一部と同じ。[理系 第3問](../../Science/Problem03/README.md)・[共通の Lean ファイル](../../Common/BallExchange/Solution.lean)

## 答え

(1) $a_1 = \dfrac{1}{2}$，$b_1 = \dfrac{1}{2}$，$c_1 = 0$，$a_2 = \dfrac{1}{2}$，$b_2 = \dfrac{1}{4}$，$c_2 = \dfrac{1}{4}$

(2) $a_{n+1} = \dfrac{a_n + b_n}{2}$，$b_{n+1} = \dfrac{a_n + c_n}{2}$，$c_{n+1} = \dfrac{b_n + c_n}{2}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $b_n = \dfrac{1}{3}\left\{1 - \left(-\dfrac{1}{2}\right)^n\right\}$
