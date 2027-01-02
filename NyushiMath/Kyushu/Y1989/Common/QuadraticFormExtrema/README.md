# 2次形式の最大・最小と行列（九州大学 1989年度入試 理系・文系 第2問）

実数 $a$，$b$，$c$ に対して，関数 $f(x)$ および行列 $A$ を

$$
  f(x) = a\cos^2 x + 2b\cos x \sin x + c\sin^2 x, \quad A = \begin{pmatrix} a & b \\ b & c \end{pmatrix}
$$

とする。

(1) $\alpha$，$\beta$ は $2$ 次方程式 $t^2 - (a + c)t + ac - b^2 = 0$ の解で $\alpha \leqq \beta$ であるとすると，関数 $f(x)$ の最小値は $\alpha$ に等しく，最大値は $\beta$ に等しいことを示せ。

(2) 行列 $A$ は $A^2 = A$ を満たすとする。このとき関数 $f(x)$ の最小値と最大値を求めよ。

- [理系 第2問](../../Science/Problem02/README.md)
- [文系 第2問](../../Humanities/Problem02/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $A = \begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix}$ のとき，最小値 $0$，最大値 $0$。$A = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ のとき，最小値 $1$，最大値 $1$。それ以外のとき，最小値 $0$，最大値 $1$。
