# 名古屋大学 2005年度入試 後期 情報文化学部 自然情報学科 第3問 (a)

次の (a)，(b) のうちいずれか一方を選んで解答せよ。

実数 $x$ および自然数 $n$ に対して，

$$
  a_n = \cos\frac{x}{2}\cos\frac{x}{2^2} \cdots \cos\frac{x}{2^n}
$$

とする。以下の問いに答えよ。

(1) $x$ の値を決めると，$2^n a_n \sin\dfrac{x}{2^n}$ の値は，$n$ と無関係に一定であることを証明せよ。

(2) $\log|a_n|$ を $x$ で微分することにより

$$
  \sum_{n=2}^{\infty} \frac{1}{2^n}\tan\frac{\pi}{2^n} = \frac{1}{\pi}
$$

を証明せよ。

もう一方の選択問題は [第3問 (b)](../Problem03B/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
