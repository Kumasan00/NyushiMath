# 北海道大学 2025年度入試 後期 理系 第1問

$\left|\alpha - \dfrac{3}{5}\right| \leqq \dfrac{1}{16}$ を満たす実数 $\alpha$ と関数 $f(x) = \dfrac{5}{2}x(1 - x)$ に対して，数列 $\{a_n\}$ を

$$
  a_1 = \alpha, \quad a_{n+1} = f(a_n) \quad (n = 1, 2, 3, \ldots)
$$

と定める。

(1) 方程式 $f(x) = \dfrac{3}{5}$ を解け。

(2) すべての実数 $x$ について

$$
  \left|f(x) - \frac{3}{5}\right| \leqq \frac{5}{2}\left(\left|x - \frac{3}{5}\right| + \frac{1}{5}\right)\left|x - \frac{3}{5}\right|
$$

となることを示せ。

(3) すべての自然数 $n$ について

$$
  \left|a_n - \frac{3}{5}\right| \leqq \frac{1}{12}\left(\frac{3}{4}\right)^n
$$

となることを示せ。

出典は[北海道大学 2025年度一般選抜の試験問題](https://www.hokudai.ac.jp/admission/faculty/general/R7examanswer.html)。問題文の表記を整え，答えは NyushiMath が作成した。

## 答え

(1) $x = \dfrac{2}{5}$，$\dfrac{3}{5}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
