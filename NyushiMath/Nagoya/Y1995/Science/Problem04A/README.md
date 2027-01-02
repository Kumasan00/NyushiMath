# 名古屋大学 1995年度入試 理系 第4問 (a)

次の (a)，(b) のうちいずれか一方を選んで解答せよ。

右の図のように $4$ 地点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ が $4$ 本の道で結ばれている。

![4地点と4本の道](figure.svg)

（図：$\mathrm{A}$ と $\mathrm{B}$ は $1$ 本，$\mathrm{B}$ と $\mathrm{C}$ は $2$ 本，$\mathrm{C}$ と $\mathrm{D}$ は $1$ 本の道で結ばれている。）

動点 $\mathrm{X}$ が $\mathrm{A}$ を出発して，それら $4$ 地点間を次のルールで行き来するものとする。

(a) $\mathrm{X}$ が $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ のいずれかにあれば，次のステップで道の本数に応じて隣の地点に移動する。例えば $\mathrm{X}$ が $\mathrm{A}$ にあれば，次のステップでは $\mathrm{B}$ に移動する。$\mathrm{X}$ が $\mathrm{B}$ にあれば，確率 $\dfrac{1}{3}$ で $\mathrm{A}$ に，確率 $\dfrac{2}{3}$ で $\mathrm{C}$ に移動する。

(b) $\mathrm{X}$ がひとたび $\mathrm{D}$ に移動してきたら，以後 $\mathrm{D}$ にとどまり続け，他には移動しない。

$n$ ステップ後に動点が $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ にある確率をそれぞれ $a_n$，$b_n$，$c_n$，$d_n$ とする。次の問に答えよ。

(1) $b_1$，$b_2$，$b_3$，$b_4$ を求めよ。

(2) $n$ が偶数のとき $b_n = 0$ であることを示せ。

(3) $\displaystyle\lim_{n \to \infty} d_n$ を求めよ。

もう一方の選択問題は [第4問 (b)](../Problem04B/README.md)。

## 答え

(1) $b_1 = 1$，$b_2 = 0$，$b_3 = \dfrac{7}{9}$，$b_4 = 0$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $1$
