# 北海道大学 2024年度入試 後期 理系 第3問

$3$ つの複素数の組 $(z_1, z_2, z_3)$ が $z_1z_2z_3 \ne 0$ および次の ① から ③ をみたすとする。

$$
  z_1 = z_2 + \overline{z_3} \tag*{①}
$$

$$
  z_2 = \overline{z_1}z_3 \tag*{②}
$$

$$
  z_3 = \frac{z_1}{z_2} \tag*{③}
$$

ただし，$\overline{z_1}$，$\overline{z_3}$ はそれぞれ $z_1$，$z_3$ の共役複素数を表す。

(1) ② と ③ を用いて，$z_2$ が実数であることを示せ。

(2) $z_1$ が実数である $(z_1, z_2, z_3)$ の組をすべて求めよ。

(3) $z_1$ が実数でない $(z_1, z_2, z_3)$ の組をすべて求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $(z_1, z_2, z_3) = \left(-\dfrac{1}{2}, \dfrac{1}{2}, -1\right)$

(3) $(z_1, z_2, z_3) = \left(\dfrac{-1 + \sqrt{3}i}{2}, -1, \dfrac{1 - \sqrt{3}i}{2}\right)$，$\left(\dfrac{-1 - \sqrt{3}i}{2}, -1, \dfrac{1 + \sqrt{3}i}{2}\right)$
