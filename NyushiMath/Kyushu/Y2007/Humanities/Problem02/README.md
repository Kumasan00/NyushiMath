# 九州大学 2007年度入試 文系 第2問

$t$ を $0 \leqq t \leqq 1$ を満たす数とし，空間内の $4$ 点 $\mathrm{A}(t, 0, 1)$，$\mathrm{B}(1, t, 0)$，$\mathrm{C}(0, 1, t)$，$\mathrm{P}\left(\dfrac{4}{9}t, \dfrac{4}{9}t, \dfrac{4}{9}t\right)$ を考える。このとき，次の問いに答えよ。

(1) $\triangle\mathrm{ABC}$ は正三角形であることを示し，その面積 $S(t)$ を求めよ。

(2) $\triangle\mathrm{ABC}$ の重心を $\mathrm{G}$ とする。$\overrightarrow{\mathrm{PG}}$ は $\overrightarrow{\mathrm{AB}}$，$\overrightarrow{\mathrm{AC}}$ の両方に垂直であることを示せ。

(3) 四面体 $\mathrm{PABC}$ の体積 $V(t)$ を求めよ。また $V(t)$ の最小値とその最小値を与える $t$ の値を求めよ。

## 答え

(1) 正三角形であることは証明問題（[Solution.lean](Solution.lean) の `part1`）。$S(t) = \dfrac{\sqrt{3}}{2}(t^2 - t + 1)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $V(t) = \dfrac{1}{18}(3 - t)(t^2 - t + 1)$，$t = \dfrac{2}{3}$ のとき最小値 $\dfrac{49}{486}$
