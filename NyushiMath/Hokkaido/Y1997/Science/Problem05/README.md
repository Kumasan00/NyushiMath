# 北海道大学 1997年度入試 理系 第5問

$5$，$6$ は選択問題である。いずれか一方のみ解答せよ。

複素数 $\alpha$，$\beta$（ただし，$\alpha\beta \neq 0$）が与えられている。$\alpha = a + bi$，$\beta = c + di$（$a$，$b$，$c$，$d$ は実数，$i = \sqrt{-1}$）とおく。

(1) 複素数 $z_0$ を，$\overline{\alpha} + \beta \neq 0$ の場合は $z_0 = (b - d) + (a + c)i$ と定め，$\overline{\alpha} + \beta = 0$ の場合は $z_0 = -a + bi$ と定める。$|\alpha| = |\beta|$ のとき，$z_0$ は $z$ の方程式 $\alpha z + \beta\overline{z} = 0$ の解であって，$z_0 \neq 0$ となることを示せ。

(2) $|\alpha| \neq |\beta|$ のとき，$z$ の方程式

$$
  \alpha z + \beta\overline{z} + 1 = 0 \quad \ldots\ldots ①
$$

の解の実部と虚部を $a$，$b$，$c$，$d$ で表せ。

(3) $|\alpha| = |\beta|$ かつ方程式 ① がある複素数 $z_1$ を解にもつとする。このとき，① は $z_1$ と異なる解をもつことを示せ。

もう一方の選択問題は [第6問](../Problem06/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 実部は $\dfrac{c - a}{a^2 + b^2 - c^2 - d^2}$，虚部は $\dfrac{b + d}{a^2 + b^2 - c^2 - d^2}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
