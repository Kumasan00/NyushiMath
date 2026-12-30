# 転置行列の表す1次変換（京都大学 1990年度入試 理系・文系 第3問）

行列 $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ で表わされる $1$ 次変換を $f$，$B = \begin{pmatrix} a & c \\ b & d \end{pmatrix}$ で表わされる $1$ 次変換を $g$ とする。

(1) どんなベクトル $\vec{u}$，$\vec{v}$ に対しても，内積の間に $f(\vec{u}) \cdot \vec{v} = \vec{u} \cdot g(\vec{v})$ の関係が成り立つことを示せ。

(2) $f$ が原点 $\mathrm{O}$ を通る直線 $l$ をそれ自身にうつすとする。$l$ 上に $\mathrm{O}$ と異なる点 $\mathrm{P}$ をとり，$\mathrm{P}$ の $f$ による像を $\mathrm{Q}$，$g$ による像を $\mathrm{R}$ とする。このとき，次の (イ)(ロ) のいずれかが成り立つことを示せ。

(イ) $\mathrm{Q} = \mathrm{R}$

(ロ) $3$ 点 $\mathrm{Q}$，$\mathrm{R}$，$\mathrm{O}$ は直角三角形の頂点となる。

- [理系 第3問](../../Science/Problem03/README.md)
- [文系 第3問](../../Humanities/Problem03/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
