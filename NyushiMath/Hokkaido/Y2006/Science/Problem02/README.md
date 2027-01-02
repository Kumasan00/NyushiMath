# 北海道大学 2006年度入試 理系 第2問

空間内に，$3$ 点 $\mathrm{A}_0(1, 0, 0)$，$\mathrm{A}_1(1, 1, 0)$，$\mathrm{A}_2(1, 0, 1)$ を通る平面 $\alpha$ と，$3$ 点 $\mathrm{B}_0(2, 0, 0)$，$\mathrm{B}_1(2, 1, 0)$，$\mathrm{B}_2\left(\dfrac{5}{2}, 0, \dfrac{\sqrt{3}}{2}\right)$ を通る平面 $\beta$ を考える。

(1) 空間の基本ベクトルを $\overrightarrow{e_1} = (1, 0, 0)$，$\overrightarrow{e_2} = (0, 1, 0)$，$\overrightarrow{e_3} = (0, 0, 1)$ とおくとき，ベクトル $\overrightarrow{\mathrm{O}\mathrm{A}_0}$，$\overrightarrow{\mathrm{A}_0\mathrm{A}_1}$，$\overrightarrow{\mathrm{A}_0\mathrm{A}_2}$，$\overrightarrow{\mathrm{O}\mathrm{B}_0}$，$\overrightarrow{\mathrm{B}_0\mathrm{B}_1}$，$\overrightarrow{\mathrm{B}_0\mathrm{B}_2}$ を $\overrightarrow{e_1}$，$\overrightarrow{e_2}$，$\overrightarrow{e_3}$ で表せ。ただし，$\mathrm{O}$ は空間の原点を表す。

(2) 原点 $\mathrm{O}$ と $\alpha$ 上の点 $\mathrm{P}$ を通る直線が $\beta$ 上の点 $\mathrm{P}'$ も通っているとする。

$$
  \overrightarrow{\mathrm{O}\mathrm{P}} = \overrightarrow{\mathrm{O}\mathrm{A}_0} + a\overrightarrow{\mathrm{A}_0\mathrm{A}_1} + b\overrightarrow{\mathrm{A}_0\mathrm{A}_2}
$$

$$
  \overrightarrow{\mathrm{O}\mathrm{P}'} = \overrightarrow{\mathrm{O}\mathrm{B}_0} + p\overrightarrow{\mathrm{B}_0\mathrm{B}_1} + q\overrightarrow{\mathrm{B}_0\mathrm{B}_2}
$$

とおくとき，$a$，$b$ を $p$，$q$ で表せ。

(3) 点 $\mathrm{P}$ が $\alpha$ 上の点 $\mathrm{A}_0$ を中心とする半径 $1$ の円 $C$ の円周上を動くとき，点 $\mathrm{P}'$ が動いてできる図形 $C'$ の方程式を (2) の $p$，$q$ で表し，$C'$ が楕円であることを示せ。

## 答え

(1) $\overrightarrow{\mathrm{O}\mathrm{A}_0} = \overrightarrow{e_1}$，$\overrightarrow{\mathrm{A}_0\mathrm{A}_1} = \overrightarrow{e_2}$，$\overrightarrow{\mathrm{A}_0\mathrm{A}_2} = \overrightarrow{e_3}$，$\overrightarrow{\mathrm{O}\mathrm{B}_0} = 2\overrightarrow{e_1}$，$\overrightarrow{\mathrm{B}_0\mathrm{B}_1} = \overrightarrow{e_2}$，$\overrightarrow{\mathrm{B}_0\mathrm{B}_2} = \dfrac{1}{2}\overrightarrow{e_1} + \dfrac{\sqrt{3}}{2}\overrightarrow{e_3}$

(2) $a = \dfrac{2p}{q + 4}$，$b = \dfrac{\sqrt{3}q}{q + 4}$

(3) $C'$ の方程式は $\dfrac{p^2}{6} + \dfrac{(q - 2)^2}{12} = 1$。楕円であることは証明問題（[Solution.lean](Solution.lean) の `part3`）
