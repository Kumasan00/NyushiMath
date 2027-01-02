# 大阪大学 2023年度入試 理系 第4問

$a$，$b$ を $a^2 + b^2 > 1$ かつ $b \neq 0$ をみたす実数の定数とする。座標空間の点 $\mathrm{A}(a, 0, b)$ と点 $\mathrm{P}(x, y, 0)$ をとる。点 $\mathrm{O}(0, 0, 0)$ を通り直線 $\mathrm{AP}$ と垂直な平面を $\alpha$ とし，平面 $\alpha$ と直線 $\mathrm{AP}$ との交点を $\mathrm{Q}$ とする。

(1) $(\overrightarrow{\mathrm{AP}} \cdot \overrightarrow{\mathrm{AO}})^2 = |\overrightarrow{\mathrm{AP}}|^2 |\overrightarrow{\mathrm{AQ}}|^2$ が成り立つことを示せ。

(2) $|\overrightarrow{\mathrm{OQ}}| = 1$ をみたすように点 $\mathrm{P}(x, y, 0)$ が $xy$ 平面上を動くとき，点 $\mathrm{P}$ の軌跡を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $xy$ 平面上の曲線 $(b^2 - 1)x^2 + 2ax + (a^2 + b^2 - 1)y^2 = a^2 + b^2$ の全体。すなわち，

- $b^2 = 1$ のとき，放物線 $x = -\dfrac{a}{2}y^2 + \dfrac{a^2 + 1}{2a}$
- $b^2 \neq 1$ のとき，$2$ 次曲線

$$
  \frac{(b^2 - 1)^2}{b^2(a^2 + b^2 - 1)}\left(x + \frac{a}{b^2 - 1}\right)^2 + \frac{b^2 - 1}{b^2}y^2 = 1
$$

（$b^2 > 1$ なら楕円（$a = 0$ のときは円），$0 < b^2 < 1$ なら双曲線）
