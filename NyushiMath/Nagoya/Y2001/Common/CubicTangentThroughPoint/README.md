# 3次曲線の接線（名古屋大学 2001年度入試 文系・経済学部 第2問）

$a$，$b$，$c$ は定数とし，$a > 0$ とする。

(1) 曲線 $y = -ax^3 + bx + c$ の接線で点 $(0, t)$（$t$ は実数）を通るものがただ一本存在することを示せ。

(2) (1) の接線が正の傾きを持つための $t$ の範囲を求めよ。

- [文系 第2問](../../Humanities/Problem02/README.md)
- [経済学部 第2問](../../Economics/Problem02/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $b > 0$ のとき $c - \dfrac{2b}{3}\sqrt{\dfrac{b}{3a}} < t < c + \dfrac{2b}{3}\sqrt{\dfrac{b}{3a}}$。$b \leqq 0$ のとき，条件を満たす $t$ は存在しない。
