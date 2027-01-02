# 大阪大学 2006年度入試 理系 第1問

曲線 $y = x\sin^2 x$ と直線 $y = x$ の共有点のうち，$x$ 座標が正のものを，$x$ 座標が小さいものから順に $\mathrm{A}_1$，$\mathrm{A}_2$，$\mathrm{A}_3$，$\ldots$ とし，第 $n$ 番目の点を $\mathrm{A}_n$ とする。以下の問いに答えよ。

(1) 点 $\mathrm{A}_n$ の $x$ 座標を求めよ。また，点 $\mathrm{A}_n$ において，曲線 $y = x\sin^2 x$ と直線 $y = x$ は接していることを示せ。

(2) 線分 $\mathrm{A}_n\mathrm{A}_{n+1}$ と曲線 $y = x\sin^2 x$ で囲まれる部分の面積を求めよ。

## 答え

(1) $\dfrac{2n - 1}{2}\pi$。接していることは証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{n\pi^2}{2}$
