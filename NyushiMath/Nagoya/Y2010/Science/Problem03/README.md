# 名古屋大学 2010年度入試 理系 第3問

はじめに，$\mathrm{A}$ が赤玉を $1$ 個，$\mathrm{B}$ が白玉を $1$ 個，$\mathrm{C}$ が青玉を $1$ 個持っている。表裏の出る確率がそれぞれ $\dfrac{1}{2}$ の硬貨を投げ，表が出れば $\mathrm{A}$ と $\mathrm{B}$ の玉を交換し，裏が出れば $\mathrm{B}$ と $\mathrm{C}$ の玉を交換する，という操作を考える。この操作を $n$ 回 $(n = 1, 2, 3, \ldots)$ くり返した後に $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ が赤玉を持っている確率をそれぞれ $a_n$，$b_n$，$c_n$ とおく。

(1) $a_1$，$b_1$，$c_1$，$a_2$，$b_2$，$c_2$ を求めよ。

(2) $a_{n+1}$，$b_{n+1}$，$c_{n+1}$ を $a_n$，$b_n$，$c_n$ で表せ。

(3) $a_n$，$b_n$，$c_n$ を求めよ。

(1)(2) が文系 第3問 (1)(2) と共通。(3) のうち $b_n$ を求める部分は文系 第3問 (4) と同じ。[文系 第3問](../../Humanities/Problem03/README.md)・[共通の Lean ファイル](../../Common/BallExchange/Solution.lean)

## 答え

(1) $a_1 = \dfrac{1}{2}$，$b_1 = \dfrac{1}{2}$，$c_1 = 0$，$a_2 = \dfrac{1}{2}$，$b_2 = \dfrac{1}{4}$，$c_2 = \dfrac{1}{4}$

(2) $a_{n+1} = \dfrac{a_n + b_n}{2}$，$b_{n+1} = \dfrac{a_n + c_n}{2}$，$c_{n+1} = \dfrac{b_n + c_n}{2}$

(3)

$$
  \begin{aligned}
    a_n &= \frac{1}{3} + \frac{1}{6}\left(-\frac{1}{2}\right)^n + \left(\frac{1}{2}\right)^{n+1} \\
    b_n &= \frac{1}{3} - \frac{1}{3}\left(-\frac{1}{2}\right)^n \\
    c_n &= \frac{1}{3} + \frac{1}{6}\left(-\frac{1}{2}\right)^n - \left(\frac{1}{2}\right)^{n+1}
  \end{aligned}
$$
