# 東北大学 1995年度入試 後期 文系 第3問

$0 \leqq c \leqq 1$ とする。数列 $\{a_n\}$ が帰納的に

$$
  a_1 = 1, \quad a_2 = 1 - \frac{c}{2}, \quad a_n = a_{n-1} - \frac{c}{4}a_{n-2} \quad (n \geqq 3)
$$

で定義されている。このとき，

$$
  a_n = \sin^{2n}\theta + \cos^{2n}\theta \quad (n = 1, 2, \ldots)
$$

を満たす $\theta$ $\left(0 \leqq \theta \leqq \dfrac{\pi}{4}\right)$ が存在することを示せ。

## 答え

証明問題（[Solution.lean](Solution.lean) の `main`）
