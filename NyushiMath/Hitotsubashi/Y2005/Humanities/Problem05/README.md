# 一橋大学 2005年度入試 文系 第5問

$\mathrm{A}$ と $\mathrm{B}$ の $2$ 人があるゲームを繰り返し行う。$1$ 回ごとのゲームで $\mathrm{A}$ が $\mathrm{B}$ に勝つ確率は $p$，$\mathrm{B}$ が $\mathrm{A}$ に勝つ確率は $1 - p$ であるとする。$n$ 回目のゲームで初めて $\mathrm{A}$ と $\mathrm{B}$ の双方が $4$ 勝以上になる確率を $x_n$ とする。

(1) $x_n$ を $p$ と $n$ で表せ。

(2) $p = \dfrac{1}{2}$ のとき，$x_n$ を最大にする $n$ を求めよ。

## 答え

(1)

$$
  x_n =
  \begin{cases}
    0 & (n \leqq 7) \\[1ex]
    \dfrac{(n - 1)(n - 2)(n - 3)}{6}\left\{p^4(1 - p)^{n-4} + p^{n-4}(1 - p)^4\right\} & (n \geqq 8)
  \end{cases}
$$

(2) $n = 8$
