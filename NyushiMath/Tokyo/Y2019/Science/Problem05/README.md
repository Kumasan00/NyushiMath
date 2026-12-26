# 東京大学 2019年度入試 理科 第5問

以下の問いに答えよ。

(1) $n$ を $1$ 以上の整数とする。$x$ についての方程式

$$
  x^{2n-1} = \cos x
$$

は，ただ一つの実数解 $a_n$ をもつことを示せ。

(2) (1) で定まる $a_n$ に対し，$\cos a_n > \cos 1$ を示せ。

(3) (1) で定まる数列 $a_1$，$a_2$，$a_3$，$\ldots$，$a_n$，$\ldots$ に対し，

$$
  a = \lim_{n \to \infty} a_n, \quad b = \lim_{n \to \infty} a_n^n, \quad c = \lim_{n \to \infty} \frac{a_n^n - b}{a_n - a}
$$

を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $a = 1$，$b = \sqrt{\cos 1}$，$c = \dfrac{\cos 1 - \sin 1}{2\sqrt{\cos 1}}$
