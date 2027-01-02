# 北海道大学 2017年度入試 後期 理系 第2問

$n$ を自然数とする。

(1) 二項定理を用いて $(z + z^{-1})^{2n}$ を展開せよ。ただし，$z$ は $0$ でない複素数とする。

(2) $z = \cos\theta + i\sin\theta$ とおき，(1) の展開式を用いて，等式

$$
  \begin{aligned}
    (2\cos\theta)^{2n} &= {}_{2n}\mathrm{C}_0\cos(2n\theta) + {}_{2n}\mathrm{C}_1\cos(2(n - 1)\theta) + \cdots \\
    &\quad \cdots + {}_{2n}\mathrm{C}_k\cos(2(n - k)\theta) + \cdots + {}_{2n}\mathrm{C}_{2n}\cos(-2n\theta)
  \end{aligned}
$$

が成り立つことを示せ。ただし，$i$ は虚数単位である。

(3) 次の等式を示せ。

$$
  \int_0^{\frac{\pi}{2}} (\cos\theta)^{2n} \, d\theta = \frac{(2n)! \, \pi}{2^{2n+1}(n!)^2}
$$

## 答え

(1) $(z + z^{-1})^{2n} = \displaystyle\sum_{k=0}^{2n} {}_{2n}\mathrm{C}_k z^{2(n-k)}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
