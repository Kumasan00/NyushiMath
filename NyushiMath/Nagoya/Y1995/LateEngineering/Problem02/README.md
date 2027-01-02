# 名古屋大学 1995年度入試 後期 工学部 第2問

$a$ を正の定数とする。$f(x) = x^2 - a$ として，グラフ $y = f(x)$ 上の点 $(x_n, f(x_n))$ における接線が $x$ 軸と交わる点の $x$ 座標を $x_{n+1}$ とする。このようにして，$x_1$ から順に $x_2$，$x_3$，$x_4$，$\ldots$ を作るとき，次の問いに答えよ。ただし，$x_1 > \sqrt{a}$ とする。

(1) $x_{n+1}$ を $x_n$ を用いて表せ。

(2) $\sqrt{a} < x_{n+1} < x_n$ であることを示せ。

(3) $|x_{n+1} - \sqrt{a}| < \dfrac{1}{2}|x_n - \sqrt{a}|$ であることを示せ。

(4) $\displaystyle\lim_{n \to \infty} x_n$ を求めよ。

## 答え

(1) $x_{n+1} = \dfrac{1}{2}\left(x_n + \dfrac{a}{x_n}\right)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $\sqrt{a}$
