# 九州大学 2000年度入試 理系 第5問 [F]

次の問 $\boxed{\text{D}}$，$\boxed{\text{E}}$，$\boxed{\text{F}}$ より $1$ 問を選択して解答しなさい。

$3$ 次単位行列 $E$ の第 $1$ 行の $-2$ 倍を第 $3$ 行に加えた行列を $P$ とする。

(1) $QP = E$ となる行列 $Q$ を求めよ。

(2) 行列

$$
  R =
  \begin{pmatrix}
    a_1 & a_2 & a_3 & a_4 \\
    b_1 & b_2 & b_3 & b_4 \\
    c_1 & c_2 & c_3 & c_4
  \end{pmatrix}
$$

について，$S = PR$ を求めよ。

(3) $3 \times 3$ 行列 $A$ と $3 \times 1$ 行列 $B$ が与えられているとき，$PAX = PB$ を満たす行列 $X$ は，また $AX = B$ を満たすことを示せ。

(4) $x$，$y$，$z$ を未知数とする連立 $1$ 次方程式

$$
  \begin{cases}
    3x - 2y + z = a \\
    -3x + 4y - 5z = b \\
    6x - 5y + 4z = c
  \end{cases}
$$

の係数が作る行列を $A$ として，この方程式を $AX = B$ で表すとき，この両辺に左から $P$ をかけた連立 $1$ 次方程式を書け。

(5) 上と同様の操作を繰り返すことにより，(4) で与えた連立 $1$ 次方程式が解を持つための条件を求め，解があるときはその解をすべて求めよ。

ほかの選択問題は [第5問 [D]](../Problem05D/README.md)，[第5問 [E]](../Problem05E/README.md)。

## 答え

(1) $Q = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \\ 2 & 0 & 1 \end{pmatrix}$

(2)

$$
  S =
  \begin{pmatrix}
    a_1 & a_2 & a_3 & a_4 \\
    b_1 & b_2 & b_3 & b_4 \\
    c_1 - 2a_1 & c_2 - 2a_2 & c_3 - 2a_3 & c_4 - 2a_4
  \end{pmatrix}
$$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4)

$$
  \begin{cases}
    3x - 2y + z = a \\
    -3x + 4y - 5z = b \\
    -y + 2z = c - 2a
  \end{cases}
$$

(5) 解を持つための条件は $3a = b + 2c$。このとき解は $x = t + \dfrac{5a - 2c}{3}$，$y = 2t + 2a - c$，$z = t$（$t$ は任意の数）。
