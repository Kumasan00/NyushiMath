# 日本医科大学 2026年度入試 後期 医学部 第3問

$n$ を $0$ 以上の整数とし，$x$ を実数とする。数列 $\{C_n(x)\}$ を以下のように定める。

$$
  C_0(x)=\cos x, \quad C_n(x)=C_{n-1}(x)\cdot\cos\left(\frac{x}{2^n}\right) \quad (n=1,2,3,\ldots)
$$

(1) $0$ 以上の整数 $n$ に対して次が成り立つことを示せ。

$$
  C_n(x)=\frac{\sin 2x}{2^{n+1}\sin\left(\frac{x}{2^n}\right)}
  \quad (\text{ただし，整数 }l\text{ に対して，}x\ne 2^nl\pi)
$$

(2) 極限 $\displaystyle\lim_{n\to\infty}\left\{\sum_{k=0}^n\dfrac{1}{2^k}\tan\left(\dfrac{\pi}{2^{k+3}}\right)\right\}$ を求めよ。

(3) 極限 $\displaystyle\lim_{n\to\infty}\left\{\sum_{k=0}^n\dfrac{1}{4^k}\tan^2\left(\dfrac{\pi}{2^{k+3}}\right)\right\}$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{8}{\pi}-2$。

(3) $\dfrac{20}{3}-\dfrac{64}{\pi^2}$。
