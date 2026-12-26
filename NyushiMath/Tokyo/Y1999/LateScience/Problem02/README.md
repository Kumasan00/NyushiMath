# 東京大学 1999年度入試 後期 理科 第2問

座標平面上の原点を $\mathrm{O}(0, 0)$ とする。また $x$ 座標および $y$ 座標がともに整数であるような点を格子点という。

(1) $t$ を正の実数とする。点 $\mathrm{P}(-1, 0)$ を通り，傾きが $t$ の直線と単位円 $x^2 + y^2 = 1$ との $\mathrm{P}$ 以外の交点を $\mathrm{Q}(t)$ とする。$\mathrm{Q}(t)$ の座標を求めよ。つぎに，$0 < s < t$ をみたす $2$ つの実数 $s$，$t$ に対し，線分 $\mathrm{Q}(s)\mathrm{Q}(t)$ の長さを求めよ。

(2) $\angle\mathrm{Q}(s)\mathrm{PO} = \alpha$，$\angle\mathrm{Q}(t)\mathrm{PO} = \beta$ とし

$$
  u = \tan\frac{\alpha}{2}, \quad v = \tan\frac{\beta}{2}
$$

とおく。もし $u$，$v$ がともに有理数ならば，線分 $\mathrm{Q}(s)\mathrm{Q}(t)$ の長さもまた有理数となることを示せ。

(3) 任意に与えられた $3$ 以上の整数 $n$ に対し，つぎの条件 $(\mathrm{C}1)$，$(\mathrm{C}2)$，$(\mathrm{C}3)$ をすべてみたす $n$ 個の異なる点 $\mathrm{A}_1, \mathrm{A}_2, \ldots, \mathrm{A}_n$ が，座標平面上に存在することを証明せよ。

$(\mathrm{C}1)$ $\mathrm{A}_1, \mathrm{A}_2, \ldots, \mathrm{A}_n$ はすべて格子点である。

$(\mathrm{C}2)$ $\mathrm{A}_1, \mathrm{A}_2, \ldots, \mathrm{A}_n$ のどの異なる $3$ 点も一直線上にない。

$(\mathrm{C}3)$ $\mathrm{A}_1, \mathrm{A}_2, \ldots, \mathrm{A}_n$ のどの異なる $2$ 点 $\mathrm{A}_i$，$\mathrm{A}_j$ に対しても，線分 $\mathrm{A}_i\mathrm{A}_j$ の長さは整数である。

## 答え

(1) $\mathrm{Q}(t)$ の座標は $\left(\dfrac{1 - t^2}{1 + t^2}, \ \dfrac{2t}{1 + t^2}\right)$，線分 $\mathrm{Q}(s)\mathrm{Q}(t)$ の長さは $\dfrac{2(t - s)}{\sqrt{(1 + s^2)(1 + t^2)}}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
