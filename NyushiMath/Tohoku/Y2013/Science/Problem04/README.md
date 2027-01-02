# 東北大学 2013年度入試 理系 第4問

数列 $\{a_n\}$，$\{b_n\}$ を

$$
  a_n = \int_{-\frac{\pi}{6}}^{\frac{\pi}{6}} e^{n\sin\theta} \, d\theta, \quad b_n = \int_{-\frac{\pi}{6}}^{\frac{\pi}{6}} e^{n\sin\theta}\cos\theta \, d\theta \quad (n = 1, 2, 3, \ldots)
$$

で定める。ただし，$e$ は自然対数の底とする。

(1) 一般項 $b_n$ を求めよ。

(2) すべての $n$ について，$b_n \leqq a_n \leqq \dfrac{2}{\sqrt{3}}b_n$ が成り立つことを示せ。

(3) $\displaystyle\lim_{n \to \infty} \frac{1}{n}\log(na_n)$ を求めよ。ただし，対数は自然対数とする。

## 答え

(1) $b_n = \dfrac{1}{n}\left(e^{\frac{n}{2}} - e^{-\frac{n}{2}}\right)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{1}{2}$
