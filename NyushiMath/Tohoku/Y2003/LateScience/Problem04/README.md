# 東北大学 2003年度入試 後期 理系 第4問

$2$ つの数列 $\{a_n\}$，$\{b_n\}$ を

$$
  a_n = \int_{-\frac{\pi}{4}}^{\frac{\pi}{4}} e^{n\sin\theta} \, d\theta, \quad
  b_n = \int_{-\frac{\pi}{4}}^{\frac{\pi}{4}} e^{n\sin\theta}\cos\theta \, d\theta \quad (n = 1, 2, 3, \ldots)
$$

で定める。

(1) 一般項 $b_n$ を求めよ。

(2) 各 $n$ に対して，次を示せ。

$$
  b_n \leqq a_n \leqq \sqrt{2}b_n
$$

(3) $\displaystyle\lim_{n \to \infty} \frac{1}{n}\log a_n$ を求めよ。ただし，対数は自然対数であり，$\displaystyle\lim_{x \to +0} x\log x = 0$ を用いてよい。

## 答え

(1) $b_n = \dfrac{1}{n}\left(e^{\frac{n}{\sqrt{2}}} - e^{-\frac{n}{\sqrt{2}}}\right)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{\sqrt{2}}{2}$
