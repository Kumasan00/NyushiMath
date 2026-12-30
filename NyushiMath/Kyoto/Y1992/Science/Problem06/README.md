# 京都大学 1992年度入試 理系 第6問

$a_1$，$b_1$，$c_1$ は正の整数で ${a_1}^2 + {b_1}^2 = {c_1}^2$ を満たしている。$n = 1, 2, \ldots$ について，$a_{n+1}$，$b_{n+1}$，$c_{n+1}$ を次式できめる。

$$
  \begin{aligned}
    a_{n+1} &= |2c_n - a_n - 2b_n| \\
    b_{n+1} &= |2c_n - 2a_n - b_n| \\
    c_{n+1} &= 3c_n - 2a_n - 2b_n
  \end{aligned}
$$

(1) ${a_n}^2 + {b_n}^2 = {c_n}^2$ を数学的帰納法により証明せよ。

(2) $c_n > 0$ および $c_n \geqq c_{n+1}$ を示せ。

(3) $c_m > c_{m+1} = c_{m+2}$ となったときの $m$ について，$a_m : b_m : c_m$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $a_m : b_m : c_m = 3 : 4 : 5$ または $4 : 3 : 5$
