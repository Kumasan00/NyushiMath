# 大阪大学 2014年度入試 文系 第2問

次の問いに答えよ。

(1) $\cos x + \cos y \neq 0$ を満たすすべての実数 $x$，$y$ に対して等式

$$
  \tan\frac{x + y}{2} = \frac{\sin x + \sin y}{\cos x + \cos y}
$$

が成り立つことを証明せよ。

(2) $\cos x + \cos y + \cos z \neq 0$ を満たすすべての実数 $x$，$y$，$z$ に対して等式

$$
  \tan\frac{x + y + z}{3} = \frac{\sin x + \sin y + \sin z}{\cos x + \cos y + \cos z}
$$

は成り立つか。成り立つときは証明し，成り立たないときは反例を挙げよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 成り立たない。反例は $x = y = 0$，$z = \pi$（左辺は $\sqrt{3}$，右辺は $0$）
