# 京都大学 2000年度入試 理系 第3問

$\vec{a} = (1, 0, 0)$，$\vec{b} = \left(\cos\dfrac{\pi}{3}, \sin\dfrac{\pi}{3}, 0\right)$ とする。

(1) 長さ $1$ の空間ベクトル $\vec{c}$ に対し

$$
  \cos\alpha = \vec{a} \cdot \vec{c}, \quad \cos\beta = \vec{b} \cdot \vec{c}
$$

とおく。このとき次の不等式 $(\ast)$ が成り立つことを示せ。

$$
  (\ast) \quad \cos^2\alpha - \cos\alpha\cos\beta + \cos^2\beta \leqq \frac{3}{4}
$$

(2) 不等式 $(\ast)$ を満たす $(\alpha, \beta) \quad (0 \leqq \alpha, \beta \leqq \pi)$ の範囲を図示せよ。

問題全体が文系 第3問と共通（文系では角度が度で書かれている）。[文系 第3問](../../Humanities/Problem03/README.md)・[共通の Lean ファイル](../../Common/CosineInequality/Solution.lean)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 連立不等式 $\dfrac{\pi}{3} \leqq \alpha + \beta \leqq \dfrac{5}{3}\pi$，$-\dfrac{\pi}{3} \leqq \alpha - \beta \leqq \dfrac{\pi}{3}$ の表す領域。すなわち，$4$ 点 $\left(\dfrac{\pi}{3}, 0\right)$，$\left(\pi, \dfrac{2}{3}\pi\right)$，$\left(\dfrac{2}{3}\pi, \pi\right)$，$\left(0, \dfrac{\pi}{3}\right)$ を頂点とする長方形の周および内部（境界を含む）。

![不等式を満たす範囲の図](answer-2.svg)
