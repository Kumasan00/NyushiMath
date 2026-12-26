# 東京大学 1998年度入試 理科 第3問

$xy$ 平面に $2$ つの円

$$
  C_0 : x^2 + \left(y - \frac{1}{2}\right)^2 = \frac{1}{4}, \quad C_1 : (x - 1)^2 + \left(y - \frac{1}{2}\right)^2 = \frac{1}{4}
$$

をとり，$C_2$ を $x$ 軸と $C_0$，$C_1$ に接する円とする。さらに，$n = 2, 3, \ldots$ に対して $C_{n+1}$ を $x$ 軸と $C_{n-1}$，$C_n$ に接する円で $C_{n-2}$ とは異なるものとする。$C_n$ の半径を $r_n$，$C_n$ と $x$ 軸の接点を $(x_n, 0)$ として，

$$
  q_n = \frac{1}{\sqrt{2r_n}}, \quad p_n = q_n x_n
$$

とおく。

(1) $q_n$ は整数であることを示せ。

(2) $p_n$ も整数で，$p_n$ と $q_n$ は互いに素であることを示せ。

(3) $\alpha$ を $\alpha = \dfrac{1}{1 + \alpha}$ をみたす正の数として，不等式

$$
  |x_{n+1} - \alpha| < \frac{2}{3}|x_n - \alpha|
$$

を示し，極限 $\displaystyle\lim_{n \to \infty} x_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 不等式は証明問題（[Solution.lean](Solution.lean) の `part3`）。極限は $\displaystyle\lim_{n \to \infty} x_n = \alpha = \dfrac{\sqrt{5} - 1}{2}$
