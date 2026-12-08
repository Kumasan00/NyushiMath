# 九州大学 2025年度入試 後期 理系 第5問

$\sqrt{3}(i - 1)z \ne -(7 + i)$ となる複素数 $z$ に対し，複素数 $f(z)$ を

$$
  f(z) = \frac{(5 + 3i)z + \sqrt{3}(i - 1)}{\sqrt{3}(i - 1)z + 7 + i}
$$

と定める。以下の問いに答えよ。

(1) $\sqrt{3}(i - 1)z \ne -(7 + i)$ となるすべての複素数 $z$ に対し，

$$
  f(z) = \frac{(1 + 3\lambda)z + \sqrt{3}(\lambda - 1)}{\sqrt{3}(\lambda - 1)z + 3 + \lambda}
$$

となる複素数 $\lambda$ を $\lambda_1$ と定める。$\lambda_1$ を求めよ。

(2) 複素数 $\lambda_1$ を (1) で定めたものとする。$|z| = |\lambda_1|$ となるすべての複素数 $z$ に対し $|3 + z^m| > |\sqrt{3}(z^m - 1)|$ が成立する最小の自然数 $m$ を求めよ。

(3) $|z| = 1$ となる複素数 $z$ に対し，複素数の列 $z_0$，$z_1$，$z_2$，$\ldots$ を次のように定める。$z_0 = z$ とし，自然数 $n$ に対し $z_{n-1}$ まで定まったとき $z_n = f(z_{n-1})$ とする。このとき，$z_2$ を $z$ を用いて表し $z_n$ を推測せよ。また，その結果を数学的帰納法で証明せよ。

(4) $|z| = 1$ となる複素数 $z$ に対し，複素数 $z_n$ を (3) で定めたものとする。$r_n$ を $z_n$ の実部とするとき，$\displaystyle\lim_{n \to \infty} r_n$ を求めよ。

## 答え

(1) $\lambda_1 = \dfrac{1 + i}{2}$

(2) $m = 3$

(3) $\lambda_1^2 = \dfrac{i}{2}$ として，

$$
  z_2 = \frac{(2 + 3i)z + \sqrt{3}(i - 2)}{\sqrt{3}(i - 2)z + 6 + i}, \quad
  z_n = \frac{(1 + 3\lambda_1^n)z + \sqrt{3}(\lambda_1^n - 1)}{\sqrt{3}(\lambda_1^n - 1)z + 3 + \lambda_1^n}
$$

数学的帰納法による証明問題（[Solution.lean](Solution.lean) の `part3`）。

(4) $-\dfrac{1}{\sqrt{3}}$
