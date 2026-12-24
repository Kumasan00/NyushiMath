# 慶應義塾大学 2025年度入試 理工学部 第2問

座標平面上の点 $\mathrm{P}(1,1)$ と点 $\mathrm{Q}(1,-1)$ および曲線

$$
  C\colon y=\frac{1}{x-4} \quad (x>4)
$$

を考える。

(1) 曲線 $C$ の接線で点 $\mathrm{Q}$ を通るものは存在しないことを証明しなさい。

(2) 曲線 $C$ の接線で点 $\mathrm{P}$ を通るものを $l$ とし，$C$ と $l$ の接点を $\mathrm{A}$ とする。このとき，$l$ の方程式は $y=\boxed{\text{(キ)}}$ であり，点 $\mathrm{A}$ の座標は $\boxed{\text{(ク)}}$ である。また，曲線 $C$ 上の点 $\mathrm{B}$ が

$$
  \overrightarrow{\mathrm{PB}}\cdot\overrightarrow{\mathrm{PA}}+
  \overrightarrow{\mathrm{PA}}\cdot\overrightarrow{\mathrm{AQ}}+
  \overrightarrow{\mathrm{AB}}\cdot\overrightarrow{\mathrm{AQ}}=-\frac{2}{3}
$$

を満たすとき，点 $\mathrm{B}$ の座標は $\boxed{\text{(ケ)}}$ である。

(3) $\mathrm{A}$，$\mathrm{B}$ を (2) で定めた点とする。正の数 $t$ に対し，曲線 $C$ 上の点 $\mathrm{R}\left(t+4,\dfrac{1}{t}\right)$ は点 $\mathrm{A}$ と異なるものとする。線分 $\mathrm{AR}$ を $2:1$ に内分する点を $\mathrm{S}$ とし，線分 $\mathrm{BS}$ を $3:2$ に内分する点を $\mathrm{T}(u,v)$ とするとき，$u$ を $t$ の式で表すと $u=\boxed{\text{(コ)}}$ である。また，$uv$ の値は $t=\boxed{\text{(サ)}}$ のとき最小となる。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) (キ) $-\dfrac{1}{9}x+\dfrac{10}{9}$，(ク) $\left(7,\dfrac{1}{3}\right)$，(ケ) $\left(\dfrac{19}{4},\dfrac{4}{3}\right)$。

(3) (コ) $\dfrac{2}{5}t+\dfrac{49}{10}$，(サ) $\dfrac{7\sqrt{6}}{6}$。
