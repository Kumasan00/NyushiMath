# 大阪大学 2021年度入試 文系 第3問

整数 $a$，$b$，$c$ に関する次の条件 $(\ast)$ を考える。

$$
  \int_a^c (x^2 + bx)\, dx = \int_b^c (x^2 + ax)\, dx \quad \cdots\cdots \ (\ast)
$$

(1) 整数 $a$，$b$，$c$ が $(\ast)$ および $a \neq b$ をみたすとき，$c^2$ を $a$，$b$ を用いて表せ。

(2) $c = 3$ のとき，$(\ast)$ および $a < b$ をみたす整数の組 $(a, b)$ をすべて求めよ。

(3) 整数 $a$，$b$，$c$ が $(\ast)$ および $a \neq b$ をみたすとき，$c$ は $3$ の倍数であることを示せ。

(3) が理系 第4問 (1) と共通。(1)(2) は文系のみの設問。[理系 第4問](../../Science/Problem04/README.md)・[共通の Lean ファイル](../../Common/IntegralEqualityIntegers/Solution.lean)

## 答え

(1) $c^2 = -\dfrac{(2a + b)(a + 2b)}{3}$

(2) $(a, b) = (-7, 5)$，$(-5, 7)$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
