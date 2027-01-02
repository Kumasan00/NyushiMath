# 九州大学 1999年度入試 理系 第4問 [A]

次の問 $\boxed{\text{A}}$，$\boxed{\text{B}}$，$\boxed{\text{C}}$ より $1$ 問を選択して解答しなさい。

関数 $f(x) = 1 - x^2$ について，次の問に答えよ。

(1) $f(a) = a$ をみたす正の実数 $a$ を求めよ。

(2) $a$ を (1) で求めた実数とする。

$x \geqq \dfrac{1}{2}$ ならば，

$$
  |f(x) - f(a)| \geqq \frac{\sqrt{5}}{2}|x - a|
$$

となることを示せ。

(3) $a$ を (1) で求めた実数とする。

$\dfrac{1}{2} \leqq x_1 \leqq 1$ として，

$$
  x_{n+1} = f(x_n), \quad n = 1, 2, 3, \ldots,
$$

で決まる数列 $\{x_n\}$ を考える。すべての $n$ に対して $\dfrac{1}{2} \leqq x_n \leqq 1$ がなりたつならば，$x_1 = a$ であることを示せ。

ほかの選択問題は [第4問 [B]](../Problem04B/README.md)，[第4問 [C]](../Problem04C/README.md)。

## 答え

(1) $a = \dfrac{\sqrt{5} - 1}{2}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
