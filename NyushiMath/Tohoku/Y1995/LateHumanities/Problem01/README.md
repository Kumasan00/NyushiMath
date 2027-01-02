# 東北大学 1995年度入試 後期 文系 第1問

行列 $A = \begin{pmatrix} 3 & 1 \\ 2 & 4 \end{pmatrix}$ およびベクトル $\vec{a} = \begin{pmatrix} 1 \\ 2 \end{pmatrix}$，$\vec{p} = \begin{pmatrix} 1 \\ t \end{pmatrix}$ について，次の問いに答えよ。ただし，$t > 0$ とする。

(i) $A\vec{p} = \begin{pmatrix} x \\ sx \end{pmatrix}$ とするとき，不等式

$$
  |s - 2| \leqq \frac{2}{3}|t - 2|
$$

を示せ。

(ii) $\dfrac{|A\vec{p}|}{|\vec{p}|} \leqq \dfrac{|A\vec{a}|}{|\vec{a}|}$ となる $t$ の範囲を求めよ。

## 答え

(i) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(ii) $0 < t \leqq \dfrac{3}{4}$，$t \geqq 2$
