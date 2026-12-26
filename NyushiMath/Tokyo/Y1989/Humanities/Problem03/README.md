# 東京大学 1989年度入試 文科 第3問

虚部が正の複素数の全体を $H$ とする。すなわち，

$$
  H = \{z = x + iy \mid x, y \text{ は実数で } y > 0\}
$$

とする。以下 $z$ を $H$ に属する複素数とする。$q$ を正の実数とし，

$$
  f(z) = \frac{z + 1 - q}{z + 1}
$$

とおく。

(1) $f(z)$ もまた $H$ に属することを示せ。

(2) $f_1(z) = f(z)$ と書き，以下 $n = 2, 3, 4, \ldots$ に対して

$$
  f_2(z) = f(f_1(z)), \quad f_3(z) = f(f_2(z)), \quad \ldots, \quad f_n(z) = f(f_{n-1}(z)), \quad \ldots
$$

とおく。このとき，各 $n$ に対して

$$
  f_n(z) = \frac{r_n z + (1 - q)s_n}{s_n z + r_n}, \quad {r_n}^2 - (1 - q){s_n}^2 = q^n
$$

が成り立つような $z$ によらない実数 $r_n$，$s_n$ がとれることを示せ。

(1) が理科 第3問 (1) と共通。(2) は文科のみの設問。[理科 第3問](../../Science/Problem03/README.md)・[共通の Lean ファイル](../../Common/UpperHalfPlaneMap/Solution.lean)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
