# 京都大学 2000年度入試 後期 理系 第4問

直方体 $\mathrm{ABCD}$-$\mathrm{A'B'C'D'}$ において，四角形 $\mathrm{ABCD}$ と四角形 $\mathrm{A'B'C'D'}$ は向かい合った $1$ 組の面であり，$\mathrm{AA'}$，$\mathrm{BB'}$，$\mathrm{CC'}$，$\mathrm{DD'}$ はこの直方体の辺である。ここで $\mathrm{AA'} = 1$，$\mathrm{AB} = 1$，$\mathrm{AD} = \sqrt{2}$ とする。この直方体の内部を通る線分 $\mathrm{AC'}$ 上に点 $\mathrm{P}$ をとり，$\mathrm{P}$ を通り $\mathrm{AC'}$ に垂直な平面による直方体の切り口を考える。

(1) $\mathrm{P}$ が線分 $\mathrm{AC'}$ の中点であるとき，切り口は点 $\mathrm{B'}$，$\mathrm{D}$ を通ることを示せ。

(2) $\mathrm{AP} = x$ であるとき，切り口の面積 $S(x)$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2)

$$
  S(x) =
  \begin{cases}
    2\sqrt{2}\,x^2 & \left(0 < x \leqq \dfrac{1}{2}\right) \\[2ex]
    \sqrt{2}\,(-2x^2 + 4x - 1) & \left(\dfrac{1}{2} \leqq x \leqq \dfrac{3}{2}\right) \\[2ex]
    2\sqrt{2}\,(2 - x)^2 & \left(\dfrac{3}{2} \leqq x < 2\right)
  \end{cases}
$$
