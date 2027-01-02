# 一橋大学 1989年度入試 文系 第4問

$2$ つの行列

$$
  A =
  \begin{pmatrix}
    \frac{1}{2} & -\frac{\sqrt{3}}{2} \\
    \frac{\sqrt{3}}{2} & \frac{1}{2}
  \end{pmatrix}, \quad
  B =
  \begin{pmatrix}
    \frac{1}{\sqrt{2}} & -\frac{1}{\sqrt{2}} \\
    \frac{1}{\sqrt{2}} & \frac{1}{\sqrt{2}}
  \end{pmatrix}
$$

の表す $1$ 次変換を，それぞれ $f$，$g$ とする。

(1) 変換 $f$，$g$ を適当な順序で何回か繰り返せば点 $\mathrm{P}(2, 0)$ を点 $\mathrm{P}'(\sqrt{3}, 1)$ に移せることを示せ。また，点 $\mathrm{P}$ を点 $\mathrm{P}'$ に移すには，$f$，$g$ をあわせて少なくとも何回繰り返すことが必要であるか。

(2) 変換 $f$，$g$ をどのような順序で何回繰り返しても点 $\mathrm{Q}(5, 0)$ を点 $\mathrm{Q}'(4, 3)$ には移せないことを示せ。

## 答え

(1) 前半：証明問題（[Solution.lean](Solution.lean) の `part1`）。後半：少なくとも $7$ 回

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
