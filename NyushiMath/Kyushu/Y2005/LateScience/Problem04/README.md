# 九州大学 2005年度入試 後期 理系 第4問

原点 $\mathrm{O}$ を中心とする半径 $r$ の球面上に点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ を置き，$\overrightarrow{\mathrm{OA}} = \vec{a}$，$\overrightarrow{\mathrm{OB}} = \vec{b}$，$\overrightarrow{\mathrm{OC}} = \vec{c}$ とする。ベクトル $\vec{a}$，$\vec{b}$，$\vec{c}$ 間の内積に，$\vec{a} \cdot \vec{b} = 0$，$\vec{b} \cdot \vec{c} = kr^2$，$\vec{c} \cdot \vec{a} = 0$（ただし，$0 \leqq k < 1$）の関係がある場合について，次の問いに答えよ。

(1) 平面 $\mathrm{ABC}$ 上の点 $\mathrm{N}$ について，ベクトル $\overrightarrow{\mathrm{ON}} = \vec{n}$ を $\vec{n} = s\vec{a} + t\vec{b} + u\vec{c}$ で表すとき，$s + t + u = 1$ となることを示せ。

(2) (1)のベクトル $\overrightarrow{\mathrm{ON}}$ の大きさが最小となるような $s$，$t$，$u$ を，$k$ を用いて示せ。

(3) 点 $\mathrm{O}$，$\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ を頂点とする三角錐の体積 $V$ を，$k$ と $r$ を用いて示せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $s = \dfrac{k + 1}{k + 3}$，$t = u = \dfrac{1}{k + 3}$

(3) $V = \dfrac{r^3\sqrt{1 - k^2}}{6}$
