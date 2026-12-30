# 京都大学 1993年度入試 後期 理系 第3問

原点 $\mathrm{O}$ を中心とする $1$ つの円周上に相異なる $4$ 点 $\mathrm{A}_0$，$\mathrm{B}_0$，$\mathrm{C}_0$，$\mathrm{D}_0$ をとる。$\mathrm{A}_0$，$\mathrm{B}_0$，$\mathrm{C}_0$，$\mathrm{D}_0$ の位置ベクトルをそれぞれ $\vec{a}$，$\vec{b}$，$\vec{c}$，$\vec{d}$ と書く。

(1) $\triangle\mathrm{B}_0\mathrm{C}_0\mathrm{D}_0$，$\triangle\mathrm{C}_0\mathrm{D}_0\mathrm{A}_0$，$\triangle\mathrm{D}_0\mathrm{A}_0\mathrm{B}_0$，$\triangle\mathrm{A}_0\mathrm{B}_0\mathrm{C}_0$ の重心をそれぞれ $\mathrm{A}_1$，$\mathrm{B}_1$，$\mathrm{C}_1$，$\mathrm{D}_1$ とする。このとき，この $4$ 点は同一円周上にあることを示し，その円の中心 $\mathrm{P}_1$ の位置ベクトル $\overrightarrow{\mathrm{OP}_1}$ を $\vec{a}$，$\vec{b}$，$\vec{c}$，$\vec{d}$ で表せ。

(2) $4$ 点 $\mathrm{A}_1$，$\mathrm{B}_1$，$\mathrm{C}_1$，$\mathrm{D}_1$ に対し上と同様に $\mathrm{A}_2$，$\mathrm{B}_2$，$\mathrm{C}_2$，$\mathrm{D}_2$ を定め，$\mathrm{A}_2$，$\mathrm{B}_2$，$\mathrm{C}_2$，$\mathrm{D}_2$ を通る円の中心を $\mathrm{P}_2$ とする。以下，同様に $\mathrm{P}_3$，$\mathrm{P}_4$，$\ldots$ を定める。$\overrightarrow{\mathrm{P}_n\mathrm{P}_{n+1}}$ を $\vec{a}$，$\vec{b}$，$\vec{c}$，$\vec{d}$ で表せ。

(3) $\displaystyle\lim_{n \to \infty} |\mathrm{P}_n\mathrm{Q}| = 0$ を満たす点 $\mathrm{Q}$ の位置ベクトルを $\vec{a}$，$\vec{b}$，$\vec{c}$，$\vec{d}$ で表せ。ただし，$|\mathrm{P}_n\mathrm{Q}|$ は線分 $\mathrm{P}_n\mathrm{Q}$ の長さである。

## 答え

(1) 前半は証明問題（[Solution.lean](Solution.lean) の `part1`），$\overrightarrow{\mathrm{OP}_1} = \dfrac{1}{3}(\vec{a} + \vec{b} + \vec{c} + \vec{d})$

(2) $\overrightarrow{\mathrm{P}_n\mathrm{P}_{n+1}} = \dfrac{1}{3}\left(-\dfrac{1}{3}\right)^n (\vec{a} + \vec{b} + \vec{c} + \vec{d})$

(3) $\overrightarrow{\mathrm{OQ}} = \dfrac{1}{4}(\vec{a} + \vec{b} + \vec{c} + \vec{d})$
