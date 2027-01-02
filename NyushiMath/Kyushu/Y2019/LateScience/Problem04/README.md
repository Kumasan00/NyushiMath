# 九州大学 2019年度入試 後期 理系 第4問

$a$ を自然数とする。

(1) すべての自然数 $n$ について，次の等式を証明せよ。

$$
  \sum_{k=1}^{n} k(k + 1) \cdots (k + a - 1) = \frac{1}{a + 1} n(n + 1) \cdots (n + a)
$$

(2) $a \geqq 2$ のとき，次の等式が，すべての自然数 $n$ について成立するような定数 $b$ と $c$ を求めよ。

$$
  \frac{b}{n(n + 1) \cdots (n + a - 2)} + \frac{c}{(n + 1)(n + 2) \cdots (n + a - 1)} = \frac{a - 1}{n(n + 1) \cdots (n + a - 1)}
$$

(3) 級数の極限

$$
  \lim_{n \to \infty} \sum_{k=1}^{n} \frac{1}{k(k + 1) \cdots (k + a - 1)}
$$

について，収束するならばその極限値を求め，発散するならばこれを証明せよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $b = 1$，$c = -1$

(3) $a \geqq 2$ のとき収束し，極限値は $\dfrac{1}{(a - 1) \cdot (a - 1)!}$。$a = 1$ のとき正の無限大に発散する（発散することは証明問題（[Solution.lean](Solution.lean) の `part3`））。
