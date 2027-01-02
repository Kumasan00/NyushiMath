# 東京工業大学 2000年度入試 理系 第2問

(1) 極座標表示された複素数 $z = r(\cos\theta + i\sin\theta)$ が $\left|z + \dfrac{1}{2}\right| < \dfrac{1}{2}$ をみたすための必要十分条件を $r$ と $\theta$ を用いて表せ。

(2) $n$ を自然数とするとき，$|1 + z + \cdots + z^n|^2$ を $r$，$\theta$，$n$ を用いて表せ。

(3) 複素数 $z$ が $\left|z + \dfrac{1}{2}\right| < \dfrac{1}{2}$ をみたすならば，すべての自然数 $n$ にたいし

$$
  |1 + z + \cdots + z^n| < 1
$$

が成り立つことを示せ。

## 答え

(1) $0 < r < -\cos\theta$

(2) $z \neq 1$ のとき $\dfrac{r^{2n+2} - 2r^{n+1}\cos(n + 1)\theta + 1}{r^2 - 2r\cos\theta + 1}$，$z = 1$ のとき $(n + 1)^2$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
