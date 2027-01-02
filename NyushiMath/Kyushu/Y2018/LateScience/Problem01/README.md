# 九州大学 2018年度入試 後期 理系 第1問

次で定義される数列 $\{I_n\}$ を考える。

$$
  I_n = 2n\int_0^{\frac{\pi}{2}} x\sin x\cos^{2n-1} x \, dx \quad (n = 1, 2, 3, \ldots)
$$

以下の問いに答えよ。

(1) 次の等式が成り立つことを証明せよ。

$$
  \int_0^{\frac{\pi}{2}} \sin^n x \, dx = \int_0^{\frac{\pi}{2}} \cos^n x \, dx \quad (n = 1, 2, 3, \ldots)
$$

(2) 数列 $\{I_n\}$ が次の式を満たすことを証明せよ。

$$
  I_n = \int_0^{\frac{\pi}{2}} \sin^{2n} x \, dx \quad (n = 1, 2, 3, \ldots)
$$

(3) $\dfrac{d}{dx}\left(\cos x\sin^{n-1} x\right)$ を $\sin x$ と $n$ を用いて表せ。

(4) 数列 $\{I_n\}$ が次の漸化式を満たすことを証明せよ。

$$
  I_n = \frac{2n - 1}{2n}I_{n-1} \quad (n = 2, 3, 4, \ldots)
$$

(5) 数列 $\{I_n\}$ の一般項を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $(n - 1)\sin^{n-2} x - n\sin^n x$（$n = 1$ のときは $-\sin x$）

(4) 証明問題（[Solution.lean](Solution.lean) の `part4`）

(5) $I_n = \dfrac{\pi}{2} \cdot \dfrac{1 \cdot 3 \cdot 5 \cdots (2n - 1)}{2 \cdot 4 \cdot 6 \cdots 2n} = \dfrac{(2n)!}{2^{2n+1}(n!)^2}\pi$
