# 大阪大学 1997年度入試 後期 理系 第3問

$\overrightarrow{x_1} = (1, 0)$，$\overrightarrow{x_2} = \left(-\dfrac{1}{2}, \dfrac{\sqrt{3}}{2}\right)$，$\overrightarrow{x_3} = \left(-\dfrac{1}{2}, -\dfrac{\sqrt{3}}{2}\right)$，$\vec{0} = (0, 0)$ とおく。

$3$ つのベクトル $\overrightarrow{x_1}$，$\overrightarrow{x_2}$，$\overrightarrow{x_3}$ の中から等確率 $\dfrac{1}{3}$ で $1$ つのベクトルを取り出す試行を $n$ 回繰り返す。ただし，各試行は互いに無関係に行われるものとする。このとき，ベクトル $\overrightarrow{x_1}$，$\overrightarrow{x_2}$，$\overrightarrow{x_3}$ が取り出された回数をそれぞれ $n_1$，$n_2$，$n_3$ とする（$n_1 + n_2 + n_3 = n$）。

次の問に答えよ。

(1) $a$，$b$，$c$ を実数とする。このとき，$a\overrightarrow{x_1} + b\overrightarrow{x_2} + c\overrightarrow{x_3} = \vec{0}$ となるための必要十分条件は $a = b = c$ であることを示せ。

(2) $n = 3m$ のとき，$n_1\overrightarrow{x_1} + n_2\overrightarrow{x_2} + n_3\overrightarrow{x_3} = \vec{0}$ となる確率を $P_m$ とする。

(イ) $P_1$ を求めよ。

(ロ) 一般に，自然数 $m$ に対して，$P_m$ を求めよ。

(3) $m > 1$ に対して，$P_m < \dfrac{m}{m + 1}P_{m-1}$ であることを示せ。さらに，$\displaystyle\lim_{m \to \infty} P_m = 0$ であることを示せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2)

(イ) $P_1 = \dfrac{2}{9}$

(ロ) $P_m = \dfrac{(3m)!}{3^{3m}(m!)^3}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
