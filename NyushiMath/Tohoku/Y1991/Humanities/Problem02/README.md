# 東北大学 1991年度入試 文系 第2問

(i) $\alpha < \beta$ のとき

$$
  \int_{\alpha}^{\beta} (x - \alpha)(x - \beta) \, dx = -\frac{1}{6}(\beta - \alpha)^3
$$

が成り立つことを証明せよ。

(ii) $2$ つの放物線 $C_1 : y = x^2$ と $C_2 : y = \dfrac{1}{2}(x + 1)^2$ の交点を $\mathrm{P}(\alpha, \alpha^2)$，$\mathrm{Q}(\beta, \beta^2)$（$\alpha < \beta$）とし，$C_2$ 上の点 $\mathrm{R}\left(t, \dfrac{1}{2}(t + 1)^2\right)$ を $\alpha < t < \beta$ となるようにとる。$C_2$ の $\mathrm{R}$ における接線と $C_1$ で囲まれる部分の面積が，$C_1$ と $C_2$ で囲まれる部分の面積の $\dfrac{1}{\sqrt{2}}$ 倍になるように $t$ の値を定めよ。

## 答え

(i) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(ii) $t = 1$
