# 北海道大学 2010年度入試 理系 第3問

正の実数 $r$ と $-\dfrac{\pi}{2} < \theta < \dfrac{\pi}{2}$ の範囲の実数 $\theta$ に対して

$$
  a_0 = r\cos\theta, \quad b_0 = r
$$

とおく。$a_n$，$b_n$ $(n = 1, 2, 3, \ldots)$ を漸化式

$$
  a_n = \frac{a_{n-1} + b_{n-1}}{2}, \quad b_n = \sqrt{a_n b_{n-1}}
$$

により定める。以下の問いに答えよ。

(1) $\dfrac{a_1}{b_1}$，$\dfrac{a_2}{b_2}$ を $\theta$ で表せ。

(2) $\dfrac{a_n}{b_n}$ を $n$ と $\theta$ で表せ。

(3) $\theta \neq 0$ のとき

$$
  \lim_{n \to \infty} a_n = \lim_{n \to \infty} b_n = \frac{r\sin\theta}{\theta}
$$

を示せ。

## 答え

(1) $\dfrac{a_1}{b_1} = \cos\dfrac{\theta}{2}$，$\dfrac{a_2}{b_2} = \cos\dfrac{\theta}{4}$

(2) $\dfrac{a_n}{b_n} = \cos\dfrac{\theta}{2^n}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
