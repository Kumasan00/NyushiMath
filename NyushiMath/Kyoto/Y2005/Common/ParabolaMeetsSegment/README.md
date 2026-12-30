# 線分と共有点を持つ放物線（京都大学 2005年度入試 理系・文系 第1問）

$xy$ 平面上の原点と点 $(1, 2)$ を結ぶ線分（両端を含む）を $L$ とする。曲線 $y = x^2 + ax + b$ が $L$ と共有点を持つような実数の組 $(a, b)$ の集合を $ab$ 平面上に図示せよ。

- [理系 第1問](../../Science/Problem01/README.md)
- [文系 第1問](../../Humanities/Problem01/README.md)

## 答え

次の $4$ つを合わせた領域（境界を含む）。

- $a \leqq 0$ かつ $0 \leqq b \leqq 1 - a$ の部分
- $0 \leqq a \leqq 1$ かつ $0 \leqq b \leqq \dfrac{(a - 2)^2}{4}$ の部分
- $1 \leqq a \leqq 2$ かつ $1 - a \leqq b \leqq \dfrac{(a - 2)^2}{4}$ の部分
- $a \geqq 2$ かつ $1 - a \leqq b \leqq 0$ の部分

放物線 $b = \dfrac{(a - 2)^2}{4}$ は，点 $(0, 1)$ で直線 $a + b = 1$ に，点 $(2, 0)$ で直線 $b = 0$ に接する。$2$ 直線 $a + b = 1$，$b = 0$ は点 $(1, 0)$ で交わる。

![点 (a, b) の集合の図](answer.svg)
