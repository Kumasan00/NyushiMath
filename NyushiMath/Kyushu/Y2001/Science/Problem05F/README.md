# 九州大学 2001年度入試 理系 第5問 [F]

次の問 $\boxed{\text{D}}$，$\boxed{\text{E}}$，$\boxed{\text{F}}$ より $1$ 問を選択して解答しなさい。

$p$，$q$ を整数とし，$x$，$y$ を未知数とする連立 $1$ 次方程式

$$
  \begin{cases}
    4x + 9y = p \\
    2x + 6y = q
  \end{cases}
$$

を考える。

(1) この方程式を行列を用いて表し，係数行列の逆行列を求めよ。

(2) 上の連立方程式の解 $x$，$y$ が共に整数であるような組 $(p, q)$ をすべて求めよ。ただし

$$
  0 \leqq p \leqq 5, \quad 0 \leqq q \leqq 5
$$

とする。

(3) 正の整数 $d$ で，「$d$ のどんな倍数 $p$，$q$ に対しても上の連立方程式の解 $x$，$y$ が整数になる」ものが存在することを示せ。

(4) (3) における $d$ のうちで最小のものを求めよ。

ほかの選択問題は [第5問 [D]](../Problem05D/README.md)，[第5問 [E]](../Problem05E/README.md)。

## 答え

(1) $\begin{pmatrix} 4 & 9 \\ 2 & 6 \end{pmatrix}\begin{pmatrix} x \\ y \end{pmatrix} = \begin{pmatrix} p \\ q \end{pmatrix}$，逆行列は $\dfrac{1}{6}\begin{pmatrix} 6 & -9 \\ -2 & 4 \end{pmatrix}$

(2) $(p, q) = (0, 0)$，$(3, 0)$，$(1, 2)$，$(4, 2)$，$(2, 4)$，$(5, 4)$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $d = 6$
