# 京都大学 1986年度入試 理系 第5問

$n$ 個のサイコロを同時にふり，出た目の数のうちの最大のものを $M_n$，最小のものを $m_n$ とする。

(1) $1 \leqq i \leqq j \leqq 6$ を満たす整数 $i$，$j$ に対して $M_n = j$ かつ $m_n = i$ となる確率 $P(M_n = j, m_n = i)$ を $n$，$i$，$j$ で表せ。

(2) $\displaystyle\lim_{n \to \infty} E\left(\dfrac{M_n}{m_n}\right)$ および $\displaystyle\lim_{n \to \infty} V\left(\dfrac{M_n}{m_n}\right)$ を求めよ。

（一般に確率変数 $X$ に対して $E(X)$ はその平均，$V(X)$ はその分散を表す。）

## 答え

(1)

$$
  P(M_n = j, m_n = i) =
  \begin{cases}
    \dfrac{1}{6^n} & (i = j) \\[2ex]
    \dfrac{(j - i + 1)^n - 2(j - i)^n + (j - i - 1)^n}{6^n} & (i < j)
  \end{cases}
$$

(2) $\displaystyle\lim_{n \to \infty} E\left(\dfrac{M_n}{m_n}\right) = 6$，$\displaystyle\lim_{n \to \infty} V\left(\dfrac{M_n}{m_n}\right) = 0$
