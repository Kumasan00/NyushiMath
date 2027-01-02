# 大阪大学 1998年度入試 後期 理系 第3問

$f_0(x) = x^2 e^x$ とし，関数 $f_1(x), f_2(x), \ldots, f_n(x), \ldots$ を

$$
  f_1(x) = f_0'(x), \quad f_2(x) = f_1'(x), \quad \ldots, \quad f_n(x) = f_{n-1}'(x), \quad \ldots
$$

と定義する。

(1) $n \geqq 1$ について，整数 $p_n$，$q_n$ を用いて

$$
  f_n(x) = (x^2 + p_n x + q_n)e^x
$$

の形に表せることを示せ。また，$p_n$，$q_n$ を求めよ。

(2) $n \geqq 1$ のとき，$y = f_n(x)$ の増減，凹凸を調べ，グラフの概形をかけ。

(3) $n \geqq 1$ のとき，$3$ 曲線

$$
  y = f_n(x), \quad y = f_{n+1}(x), \quad y = f_{n+2}(x)
$$

で囲まれた図形の面積 $S_n$ を $n$ で表せ。

(4) 無限級数 $S_1 + S_2 + \cdots + S_n + \cdots$ の和を求めよ。

## 答え

(1) この形に表せることは証明問題（[Solution.lean](Solution.lean) の `part1`）。$p_n = 2n$，$q_n = n(n - 1)$

(2) 増減：$x \leqq -(n + 1) - \sqrt{n + 1}$ と $x \geqq -(n + 1) + \sqrt{n + 1}$ で増加し，$-(n + 1) - \sqrt{n + 1} \leqq x \leqq -(n + 1) + \sqrt{n + 1}$ で減少する。$x = -(n + 1) - \sqrt{n + 1}$ で極大値 $2(1 + \sqrt{n + 1})e^{-(n+1)-\sqrt{n+1}}$，$x = -(n + 1) + \sqrt{n + 1}$ で極小値 $2(1 - \sqrt{n + 1})e^{-(n+1)+\sqrt{n+1}}$ をとる（極大値は正，極小値は負）。

凹凸：$x < -(n + 2) - \sqrt{n + 2}$ と $x > -(n + 2) + \sqrt{n + 2}$ で下に凸，$-(n + 2) - \sqrt{n + 2} < x < -(n + 2) + \sqrt{n + 2}$ で上に凸。変曲点の $x$ 座標は $x = -(n + 2) \pm \sqrt{n + 2}$ である。

グラフ：$x \to -\infty$ のとき $f_n(x) \to 0$（$x$ 軸が漸近線で，$x < -n - \sqrt{n}$ では $x$ 軸の上側にある），$x \to \infty$ のとき $f_n(x) \to \infty$。$x$ 軸とは $x = -n \pm \sqrt{n}$ の $2$ 点で，$y$ 軸とは点 $(0, n(n - 1))$ で交わる（$n = 1$ のときは原点を通る）。

![y = f_n(x) のグラフの概形（n = 2 の場合）](answer-2.svg)

（図は $n = 2$ の場合で，縦方向を拡大して描いた。黒い点は極大・極小の点，灰色の点は変曲点。）

(3) $S_n = 2\left(1 - \dfrac{1}{\sqrt{e}}\right)^2 e^{-n}$

(4) $\dfrac{2(\sqrt{e} - 1)}{e(\sqrt{e} + 1)}$
