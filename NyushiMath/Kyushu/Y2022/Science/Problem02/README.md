# 九州大学 2022年度入試 理系 第2問

$n$ を $3$ 以上の自然数，$\alpha$，$\beta$ を相異なる実数とするとき，以下の問いに答えよ。

(1) 次をみたす実数 $A$，$B$，$C$ と整式 $Q(x)$ が存在することを示せ。

$$
  x^n = (x - \alpha)(x - \beta)^2 Q(x) + A(x - \alpha)(x - \beta) + B(x - \alpha) + C
$$

(2) (1) の $A$，$B$，$C$ を $n$，$\alpha$，$\beta$ を用いて表せ。

(3) (2) の $A$ について，$n$ と $\alpha$ を固定して，$\beta$ を $\alpha$ に近づけたときの極限 $\displaystyle\lim_{\beta \to \alpha} A$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $A = \dfrac{n\beta^{n-1}(\beta - \alpha) - \beta^n + \alpha^n}{(\beta - \alpha)^2}$，$B = \dfrac{\beta^n - \alpha^n}{\beta - \alpha}$，$C = \alpha^n$

(3) $\dfrac{n(n - 1)}{2}\alpha^{n-2}$
