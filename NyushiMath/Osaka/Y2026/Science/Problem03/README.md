# 大阪大学 2026年度入試 理系 第3問

$a$ を実数とし，複素数 $z$ に対して

$$
  f(z) = \frac{(1 - ai)z + (1 + ai)\overline{z}}{2}
$$

とする。ただし，$i$ は虚数単位，$\overline{z}$ は $z$ と共役な複素数である。

(1) $f(z)$ は実数であることを示せ。

(2) 実数 $a$ に対して，$|z| = 1$ かつ

$$
  f(z)\{f(z) - f(i) - 2\} = -2f(i)
$$

となるような複素数 $z$ の個数を $N(a)$ とする。$N(a)$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2)

$$
  N(a) =
  \begin{cases}
    2 & \left(|a| < \sqrt{3} \text{ または } a = 2\right) \\[1ex]
    3 & \left(a = \pm\sqrt{3}\right) \\[1ex]
    4 & \left(|a| > \sqrt{3},\ a \neq 2\right)
  \end{cases}
$$
