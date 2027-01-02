# 一橋大学 1992年度入試 後期 文系 第5問

「$1$ つのサイコロを振り，出た目が $4$ 以下ならば $\mathrm{A}$ に $1$ 点を与え，$5$ 以上ならば $\mathrm{B}$ に $1$ 点を与える」という試行を繰り返す。

(1) $\mathrm{A}$ と $\mathrm{B}$ の得点差が $2$ になったところでやめて得点の多いほうを勝ちとする。$n$ 回以下の試行で $\mathrm{A}$ が勝つ確率 $p_n$ を求めよ。

(2) $\mathrm{A}$ の得点が $\mathrm{B}$ の得点より $2$ 多くなるか，または $\mathrm{B}$ の得点が $\mathrm{A}$ の得点より $1$ 多くなったところでやめて，得点の多いほうを勝ちとする。$n$ 回以下の試行で $\mathrm{A}$ が勝つ確率 $q_n$ を求めよ。

## 答え

(1)

$$
  p_n =
  \begin{cases}
    \dfrac{4}{5}\left\{1 - \left(\dfrac{4}{9}\right)^{\frac{n}{2}}\right\} & (n \text{ が偶数}) \\[2ex]
    \dfrac{4}{5}\left\{1 - \left(\dfrac{4}{9}\right)^{\frac{n-1}{2}}\right\} & (n \text{ が奇数})
  \end{cases}
$$

(2)

$$
  q_n =
  \begin{cases}
    \dfrac{4}{7}\left\{1 - \left(\dfrac{2}{9}\right)^{\frac{n}{2}}\right\} & (n \text{ が偶数}) \\[2ex]
    \dfrac{4}{7}\left\{1 - \left(\dfrac{2}{9}\right)^{\frac{n-1}{2}}\right\} & (n \text{ が奇数})
  \end{cases}
$$
