# 東京大学 2002年度入試 理科 第3問

$xyz$ 空間内の原点 $\mathrm{O}(0, 0, 0)$ を中心とし，点 $\mathrm{A}(0, 0, -1)$ を通る球面を $S$ とする。$S$ の外側にある点 $\mathrm{P}(x, y, z)$ に対し，$\mathrm{OP}$ を直径とする球面と $S$ との交わりとして得られる円を含む平面を $L$ とする。点 $\mathrm{P}$ と点 $\mathrm{A}$ から平面 $L$ へ下した垂線の足をそれぞれ $\mathrm{Q}$，$\mathrm{R}$ とする。このとき，

$$
  \mathrm{PQ} \leqq \mathrm{AR}
$$

であるような点 $\mathrm{P}$ の動く範囲 $V$ を求め，$V$ の体積は $10$ より小さいことを示せ。

## 答え

$V$ は，連立不等式 $x^2 + y^2 + z^2 > 1$，$x^2 + y^2 + \left(z - \dfrac{1}{2}\right)^2 \leqq \dfrac{9}{4}$ の表す範囲，すなわち中心 $\left(0, 0, \dfrac{1}{2}\right)$，半径 $\dfrac{3}{2}$ の球（境界を含む）から，原点を中心とする半径 $1$ の球（境界を含む）を除いた部分

$V$ の体積（$\dfrac{19}{6}\pi$）が $10$ より小さいことは証明問題（[Solution.lean](Solution.lean) の `main`）
