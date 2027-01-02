# 九州大学 1996年度入試 文系 第2問

$x$ 軸の正の部分を始線として，角 $\theta$ の動径と，原点 $\mathrm{O}$ を中心とする半径 $1$ の円との交点を $\mathrm{P}$ とする。行列 $\begin{pmatrix} 2 & \sqrt{3} \\ \sqrt{3} & 0 \end{pmatrix}$ で表される一次変換を $f$ とするとき，次の問いに答えよ。

1\. ベクトル $f(\overrightarrow{\mathrm{OP}})$ とベクトル $\overrightarrow{\mathrm{OP}}$ の内積を $\theta$ の関数で表し，その関数の $0 \leqq \theta \leqq \pi$ における最大値と最小値を求めよ。

2\. 上で求めた関数の最大値を与える $\theta$ に対して，$f(\overrightarrow{\mathrm{OP}})$ と $\overrightarrow{\mathrm{OP}}$ は平行であることを示せ。

## 答え

1\. 内積は $2\sin\left(2\theta + \dfrac{\pi}{6}\right) + 1$，最大値 $3$（$\theta = \dfrac{\pi}{6}$ のとき），最小値 $-1$（$\theta = \dfrac{2}{3}\pi$ のとき）

2\. 証明問題（[Solution.lean](Solution.lean) の `part2`）
