# 九州大学 1992年度入試 後期 理系 第3問

行列 $A(n) = \begin{pmatrix} a_n & -b_n \\ b_n & a_n \end{pmatrix}$ $(n > 0)$ で表される $1$ 次変換によって，任意の平面ベクトル $\overrightarrow{x}$ $(\overrightarrow{x} \neq \overrightarrow{0})$ は，大きさが $|\overrightarrow{x}|$ の $n$ 倍であるベクトルに移るとする。

(1) ${a_n}^2 + {b_n}^2$ の値を $n$ で表し，逆行列 $A(n)^{-1}$ を求めよ。

(2) $A(n)A(m) = A(m)A(n)$ を示せ。

(3) 任意のベクトル $\overrightarrow{x}$ にたいし，$A(1)^3\overrightarrow{x} = \overrightarrow{x}$ を満たす行列 $A(1)$ をすべて求めよ。

(4) $A(2)\begin{pmatrix} 1 \\ 0 \end{pmatrix} = \sqrt{2}\begin{pmatrix} 1 \\ 1 \end{pmatrix}$ のとき，$A(2)^7\begin{pmatrix} 1 \\ 0 \end{pmatrix}$ および $(A(2)^{-1})^{15}A(2)^8\begin{pmatrix} 1 \\ 0 \end{pmatrix}$ を求めよ。

## 答え

(1) ${a_n}^2 + {b_n}^2 = n^2$，$A(n)^{-1} = \dfrac{1}{n^2}\begin{pmatrix} a_n & b_n \\ -b_n & a_n \end{pmatrix}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$，$\dfrac{1}{2}\begin{pmatrix} -1 & -\sqrt{3} \\ \sqrt{3} & -1 \end{pmatrix}$，$\dfrac{1}{2}\begin{pmatrix} -1 & \sqrt{3} \\ -\sqrt{3} & -1 \end{pmatrix}$

(4) $A(2)^7\begin{pmatrix} 1 \\ 0 \end{pmatrix} = 64\sqrt{2}\begin{pmatrix} 1 \\ -1 \end{pmatrix}$，$(A(2)^{-1})^{15}A(2)^8\begin{pmatrix} 1 \\ 0 \end{pmatrix} = \dfrac{\sqrt{2}}{256}\begin{pmatrix} 1 \\ 1 \end{pmatrix}$
