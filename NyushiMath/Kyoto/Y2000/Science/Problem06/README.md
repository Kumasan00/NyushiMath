# 京都大学 2000年度入試 理系 第6問

$n$，$k$ は整数で，$n \geqq 2$，$0 \leqq k \leqq 4$ とする。サイコロを $n$ 回投げて出た目の和を $5$ で割ったときの余りが $k$ に等しくなる確率を $p_n(k)$ とする。

(1) $p_{n+1}(0)$，$\ldots$，$p_{n+1}(4)$ を $p_n(0)$，$\ldots$，$p_n(4)$ を用いて表せ。

(2) $p_n(0)$，$\ldots$，$p_n(4)$ の最大値を $M_n$，最小値を $m_n$ とするとき次の (イ)，(ロ) が成立することを示せ。

(イ) $m_n \leqq \dfrac{1}{5} \leqq M_n$。

(ロ) 任意の $k$，$l \quad (0 \leqq k, l \leqq 4)$ に対し $p_{n+1}(k) - p_{n+1}(l) \leqq \dfrac{1}{6}(M_n - m_n)$。

(3) $\displaystyle\lim_{n \to \infty} p_n(k)$ を求めよ。

## 答え

(1) $p_{n+1}(0) = \dfrac{1 + p_n(4)}{6}$，$p_{n+1}(1) = \dfrac{1 + p_n(0)}{6}$，$p_{n+1}(2) = \dfrac{1 + p_n(1)}{6}$，$p_{n+1}(3) = \dfrac{1 + p_n(2)}{6}$，$p_{n+1}(4) = \dfrac{1 + p_n(3)}{6}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\displaystyle\lim_{n \to \infty} p_n(k) = \dfrac{1}{5}$
