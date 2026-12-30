# 京都大学 2000年度入試 文系 第3問

$\vec{a} = (1, 0, 0)$，$\vec{b} = (\cos 60^\circ, \sin 60^\circ, 0)$ とする。

(1) 長さ $1$ の空間ベクトル $\vec{c}$ に対し

$$
  \cos\alpha = \vec{a} \cdot \vec{c}, \quad \cos\beta = \vec{b} \cdot \vec{c}
$$

とおく。このとき次の不等式 $(\ast)$ が成り立つことを示せ。

$$
  (\ast) \quad \cos^2\alpha - \cos\alpha\cos\beta + \cos^2\beta \leqq \frac{3}{4}
$$

(2) 不等式 $(\ast)$ を満たす $(\alpha, \beta) \quad (0^\circ \leqq \alpha, \beta \leqq 180^\circ)$ の範囲を図示せよ。

問題全体が理系 第3問と共通（理系では角度がラジアンで書かれている）。[理系 第3問](../../Science/Problem03/README.md)・[共通の Lean ファイル](../../Common/CosineInequality/Solution.lean)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 連立不等式 $60^\circ \leqq \alpha + \beta \leqq 300^\circ$，$-60^\circ \leqq \alpha - \beta \leqq 60^\circ$ の表す領域。すなわち，$4$ 点 $(60^\circ, 0^\circ)$，$(180^\circ, 120^\circ)$，$(120^\circ, 180^\circ)$，$(0^\circ, 60^\circ)$ を頂点とする長方形の周および内部（境界を含む）。

![不等式を満たす範囲の図](answer-2.svg)
