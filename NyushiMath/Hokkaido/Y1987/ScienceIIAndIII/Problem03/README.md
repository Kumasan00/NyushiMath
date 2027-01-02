# 北海道大学 1987年度入試 理II・III系 第3問

原点 $\mathrm{O}$ を中心とする単位円周上に，次の (i)，(ii) を満たす点列 $\mathrm{P}_0$，$\mathrm{P}_1$，$\mathrm{P}_2$，$\ldots$ がある。ただし，$\mathrm{P}_0$ の座標は $(1, 0)$ とする。

(i) $\angle\mathrm{P}_0\mathrm{OP}_n$ は $n$ とともに単調に増大し，$\displaystyle\lim_{n \to \infty} \angle\mathrm{P}_0\mathrm{OP}_n = 2\pi$ である。

(ii) 数列 $\{\angle\mathrm{P}_{n-1}\mathrm{OP}_n\}$ $(n = 1, 2, \ldots)$ は初項 $\theta$ $(\theta > 0)$，公比 $r$ $(r > 0)$ の等比数列である。

(1) $\theta$ と $r$ との関係式を求めよ。

(2) おうぎ形 $\mathrm{P}_{n-1}\mathrm{OP}_n$ の面積を $S_n$ とするとき，

$$
  \frac{4}{7}\pi = S_1 + S_4 + S_7 + \cdots + S_{3n-2} + \cdots
$$

を満たす $r$ を求めよ。

(1) が理I系 第3問 (1) と共通。(2) は級数と設問が理I系と異なる。[理I系 第3問](../../ScienceI/Problem03/README.md)・[共通の Lean ファイル](../../Common/CirclePointSequence/Solution.lean)

## 答え

(1) $\theta = 2\pi(1 - r)$（$0 < r < 1$）

(2) $r = \dfrac{1}{2}$
