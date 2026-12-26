# 東京大学 2019年度入試 文科 第4問

$\mathrm{O}$ を原点とする座標平面を考える。不等式

$$
  |x| + |y| \leqq 1
$$

が表す領域を $D$ とする。また，点 $\mathrm{P}$，$\mathrm{Q}$ が領域 $D$ を動くとき，$\overrightarrow{\mathrm{OR}} = \overrightarrow{\mathrm{OP}} - \overrightarrow{\mathrm{OQ}}$ をみたす点 $\mathrm{R}$ が動く範囲を $E$ とする。

(1) $D$，$E$ をそれぞれ図示せよ。

(2) $a$，$b$ を実数とし，不等式

$$
  |x - a| + |y - b| \leqq 1
$$

が表す領域を $F$ とする。また，点 $\mathrm{S}$，$\mathrm{T}$ が領域 $F$ を動くとき，$\overrightarrow{\mathrm{OU}} = \overrightarrow{\mathrm{OS}} - \overrightarrow{\mathrm{OT}}$ をみたす点 $\mathrm{U}$ が動く範囲を $G$ とする。$G$ は $E$ と一致することを示せ。

## 答え

(1) $D$ は $4$ 点 $(\pm 1, 0)$，$(0, \pm 1)$ を頂点とする正方形の周と内部。$E$ は不等式 $|x| + |y| \leqq 2$ の表す領域，すなわち $4$ 点 $(\pm 2, 0)$，$(0, \pm 2)$ を頂点とする正方形の周と内部。

![領域 D と範囲 E の図](answer-1.svg)

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
