# 東北大学 2002年度入試 後期 理系 第2問

$2$ つの複素数 $\alpha$，$\beta$ が

$$
  i\alpha\beta = 1, \quad \frac{1}{\alpha} + \frac{1}{\overline{\alpha}} = \beta + \overline{\beta}
$$

をみたすとする。ただし，$i = \sqrt{-1}$ とし，$\overline{\alpha}$ は $\alpha$ に共役な複素数とする。このとき，以下の問いに答えよ。

(1) 等式 $|\alpha - 1| = |\alpha\beta - \alpha|$ が成立することを示せ。

(2) $\alpha$ がさらに $|\alpha| = \dfrac{\sqrt{3} - 1}{\sqrt{2}}$，$\alpha + \overline{\alpha} < 0$ をみたすとき，$\alpha$ の値を求めよ。また，複素数平面上の $3$ 点 $1$，$\alpha$，$\alpha\beta$ を頂点とする三角形を求め，図示せよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\alpha = \dfrac{1 - \sqrt{3}}{2}(1 - i)$。三角形は，$3$ 点 $1$，$\alpha = \dfrac{1 - \sqrt{3}}{2} + \dfrac{\sqrt{3} - 1}{2}i$，$\alpha\beta = -i$ を頂点とする，$1$ 辺の長さが $\sqrt{2}$ の正三角形

![三角形の図](answer-2.svg)
