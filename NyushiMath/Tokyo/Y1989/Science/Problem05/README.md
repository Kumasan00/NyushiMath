# 東京大学 1989年度入試 理科 第5問

$f(x) = \pi x^2 \sin \pi x^2$ とする。$y = f(x)$ のグラフの $0 \leqq x \leqq 1$ の部分と $x$ 軸とで囲まれた図形を $y$ 軸のまわりに回転させてできる立体の体積 $V$ は

$$
  V = 2\pi \int_0^1 x f(x) \, dx
$$

で与えられることを示し，この値を求めよ。

## 答え

前半は証明問題（[Solution.lean](Solution.lean) の `main`）。$V = \pi$
