# 東京工業大学 2000年度入試 後期 理系 第2問

(1) $m \geqq 0$，$n \geqq 1$ である整数 $m$，$n$ にたいし $\displaystyle a_{m,n} = \int_0^\pi \theta^m \cos n\theta \, d\theta$，$\displaystyle b_{m,n} = \int_0^\pi \theta^m \sin n\theta \, d\theta$ とおくとき，次の式を示せ。

$$
  a_{m+1,n} = -\frac{m + 1}{n}b_{m,n}, \quad b_{m+1,n} = (-1)^{n+1}\frac{\pi^{m+1}}{n} + \frac{m + 1}{n}a_{m,n}
$$

(2) 半径 $1$ の球面上の定点を端点とする長さ $\pi$ のひもを考える。このひもが球の外側の空間を動くとき，ひもの通過しうる領域の体積を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{2}{3}\pi^4 + 3\pi^3 - 12\pi$
