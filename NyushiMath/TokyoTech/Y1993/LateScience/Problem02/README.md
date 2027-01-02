# 東京工業大学 1993年度入試 後期 理系 第2問

$A = \begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$ とし，正の整数 $n$ に対し

$$
  A^n = \begin{pmatrix}
    a_n & b_n \\
    c_n & d_n
  \end{pmatrix}
$$

とおく。

(1) $a_n$，$b_n$，$c_n$，$d_n$ を求めよ。

(2) $a_n$，$b_n$，$c_n$，$d_n$ を $3$ で割った余りを $\alpha_n$，$\beta_n$，$\gamma_n$，$\delta_n$ と書く。

$$
  \begin{pmatrix}
    \alpha_n & \beta_n \\
    \gamma_n & \delta_n
  \end{pmatrix} = \begin{pmatrix}
    1 & 0 \\
    0 & 1
  \end{pmatrix}
$$

となるための必要十分条件は $n$ が $6$ の倍数であることを示せ。

## 答え

(1) $a_n = 2^n$，$b_n = n \cdot 2^{n-1}$，$c_n = 0$，$d_n = 2^n$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
