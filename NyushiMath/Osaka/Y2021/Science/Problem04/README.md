# 大阪大学 2021年度入試 理系 第4問

整数 $a$，$b$，$c$ に関する次の条件 $(\ast)$ を考える。

$$
  \int_a^c (x^2 + bx)\, dx = \int_b^c (x^2 + ax)\, dx \quad \cdots\cdots \ (\ast)
$$

(1) 整数 $a$，$b$，$c$ が $(\ast)$ および $a \neq b$ をみたすとき，$c$ は $3$ の倍数であることを示せ。

(2) $c = 3600$ のとき，$(\ast)$ および $a < b$ をみたす整数の組 $(a, b)$ の個数を求めよ。

(1) が文系 第3問 (3) と共通。(2) は理系のみの設問。[文系 第3問](../../Humanities/Problem03/README.md)・[共通の Lean ファイル](../../Common/IntegralEqualityIntegers/Solution.lean)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $180$ 個
