# 九州大学 1989年度入試 理系 第5問

ある公園に，同一地点 $\mathrm{P}$ を通る $1$ 周 $1$ km のジョギングコース $\mathrm{A}$ と $1$ 周 $2$ km のジョギングコース $\mathrm{B}$，$\mathrm{C}$ がある。

各コースはそれぞれ定められた方向にのみ走るものとして，$\mathrm{P}$ を出発点とし $\mathrm{P}$ をゴールとする $n$ km のコースを考え，$n$ km コースの総数を $f_n$ とする。

![地点 P を通る3つのジョギングコース A，B，C](figure.svg)

（図：$3$ つのコース $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ は，どれも地点 $\mathrm{P}$ から出て $\mathrm{P}$ に戻る輪で，$\mathrm{P}$ 以外に共有点をもたない。$\mathrm{B}$ は $\mathrm{P}$ の左側，$\mathrm{A}$ と $\mathrm{C}$ は $\mathrm{P}$ の右側にあり，$\mathrm{A}$ は $\mathrm{C}$ の内側にある。それぞれのコースに走る方向の矢印が付いていて，どのコースも，$\mathrm{P}$ から上側を通って出て，下側を通って $\mathrm{P}$ に戻る。）

(1) $2$ 次方程式 $t^2 - t - 2 = 0$ の $2$ つの解を $\alpha$，$\beta$ とし，$g_n = f_n - \alpha f_{n-1}$ とおくと，$n \geqq 2$ のとき $g_{n+1} = \beta g_n$ が成り立つことを示せ。

(2) $f_n$ を求めよ。

(3) $\displaystyle\lim_{n \to \infty} \frac{\log f_n}{n}$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $f_n = \dfrac{2^{n+1} + (-1)^n}{3}$

(3) $\log 2$
