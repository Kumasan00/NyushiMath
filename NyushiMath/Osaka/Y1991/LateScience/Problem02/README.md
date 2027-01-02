# 大阪大学 1991年度入試 後期 理系 第2問

中心 $\mathrm{O}$，半径 $1$ の円周上に，反時計回りの順に $4$ 点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ が並んでいる。$\mathrm{D}$ を含む弧 $\overset{\frown}{\mathrm{CA}}$ の中点を $\mathrm{D}_1$，$\mathrm{C}$ を含む弧 $\overset{\frown}{\mathrm{B}\mathrm{D}_1}$ の中点を $\mathrm{C}_1$ とする。

(1) 四角形 $\mathrm{AB}\mathrm{C}_1 \mathrm{D}_1$ の面積は四角形 $\mathrm{ABCD}$ の面積より小さくないことを証明せよ。

(2) さらに，$\mathrm{D}_1$ を含む弧 $\overset{\frown}{\mathrm{C}_1 \mathrm{A}}$ の中点を $\mathrm{D}_2$，$\mathrm{C}_1$ を含む弧 $\overset{\frown}{\mathrm{B}\mathrm{D}_2}$ の中点を $\mathrm{C}_2$ とする。以下同様にくり返して，円周上の点列 $\{\mathrm{C}_n\}$，$\{\mathrm{D}_n\}$ をつくる。

$\alpha_n = \angle\mathrm{D}_n \mathrm{OA}$，$\beta_n = \angle\mathrm{BO}\mathrm{C}_n$ とおくとき，$\displaystyle\lim_{n \to \infty} \alpha_n$ と $\displaystyle\lim_{n \to \infty} \beta_n$ を $\theta = \angle\mathrm{AOB}$ を用いて表せ。ただし，円周上の $2$ 点 $\mathrm{P}$，$\mathrm{Q}$ に対して，$\angle\mathrm{POQ}$ は $\mathrm{P}$ から $\mathrm{Q}$ まで反時計回りにはかるものとする。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\displaystyle\lim_{n \to \infty} \alpha_n = \lim_{n \to \infty} \beta_n = \dfrac{2\pi - \theta}{3}$
