# 北海道大学 2025年度入試 文系 第3問

数列 $\{a_n\}$ を次の条件により定める。

$$
  \begin{gathered}
    a_1 = 1, \quad a_2 = 3, \\
    (n + 1)a_{n+2} - (2n + 3)a_{n+1} + (n + 2)a_n = 0 \quad (n = 1, 2, 3, \ldots)
  \end{gathered}
$$

(1) $b_n = a_{n+1} - a_n$ とおくと，

$$
  b_{n+1} = \frac{n + 2}{n + 1} b_n \quad (n = 1, 2, 3, \ldots)
$$

が成り立つことを示せ。

(2) 数列 $\{a_n\}$ の一般項を求めよ。

(3) $\displaystyle\sum_{n=1}^{225}\dfrac{1}{a_n}$ の値を求めよ。

出典は[北海道大学 2025年度一般選抜の試験問題](https://www.hokudai.ac.jp/admission/faculty/general/R7examanswer.html)。問題文の表記を整え，答えは NyushiMath が作成した。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $a_n = \dfrac{n(n + 1)}{2}$

(3) $\dfrac{225}{113}$
