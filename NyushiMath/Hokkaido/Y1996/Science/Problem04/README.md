# 北海道大学 1996年度入試 理系 第4問

次の問いに答えよ。

(1) 数学的帰納法により次の不等式を証明せよ。ただし，$n = 1, 2, 3, \ldots$ とする。

$$
  \sum_{k=1}^{2^n} \frac{1}{k} \geqq \frac{n}{2} + 1
$$

(2) 次の命題は真か偽か。真ならば証明し，偽ならばその例をあげ理由を説明せよ。

$\displaystyle\lim_{n \to \infty}(a_{n+1} - a_n) = 0$ ならば数列 $\{a_n\}$ は収束する。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 偽。反例は $a_n = \displaystyle\sum_{k=1}^{n} \dfrac{1}{k}$ など（$a_{n+1} - a_n = \dfrac{1}{n + 1} \to 0$ だが，(1) より $\{a_n\}$ は正の無限大に発散する）。
