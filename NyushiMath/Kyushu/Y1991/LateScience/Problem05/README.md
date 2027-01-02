# 九州大学 1991年度入試 後期 理系 第5問

$\mathrm{A}$，$\mathrm{B}$ の $2$ 人がそれぞれ $10$ 円硬貨を $n$ 回ずつ投げ，$\mathrm{A}$ は $X$ 回目に，$\mathrm{B}$ は $Y$ 回目に初めて表が出たとする。ただし，$n$ 回中に表が一度も出なければ，$X = n + 1$ または $Y = n + 1$ とおく。$X$ と $Y$ の大きいほうの数を $Z$ とする。

(1) 確率 $P(X \leqq k)$，$P(Y \leqq k)$，$P(Z \leqq k)$ $(k = 1, \ldots, n)$ を求めよ。

(2) 確率 $P(Z = k)$ $(k = 1, \ldots, n + 1)$ を求めよ。

(3) $Z$ の期待値を求めよ。

## 答え

(1) $P(X \leqq k) = P(Y \leqq k) = 1 - \dfrac{1}{2^k}$，$P(Z \leqq k) = \left(1 - \dfrac{1}{2^k}\right)^2$

(2) $k = 1, \ldots, n$ のとき $P(Z = k) = \dfrac{2}{2^k} - \dfrac{3}{4^k}$，$k = n + 1$ のとき $P(Z = n + 1) = \dfrac{2}{2^n} - \dfrac{1}{4^n}$

(3) $\dfrac{8}{3} - \dfrac{2}{2^n} + \dfrac{1}{3 \cdot 4^n}$
