# 名古屋大学 2024年度入試 理系 第3問

座標空間の $3$ 点 $\mathrm{A}(3, 1, 3)$，$\mathrm{B}(4, 2, 2)$，$\mathrm{C}(4, 0, 1)$ の定める平面を $H$ とする。また，

$$
  \overrightarrow{\mathrm{AP}} = s\overrightarrow{\mathrm{AB}} + t\overrightarrow{\mathrm{AC}} \quad (s, t \text{ は非負の実数})
$$

を満たすすべての点 $\mathrm{P}$ からなる領域を $K$ とする。

(1) 内積 $\overrightarrow{\mathrm{AB}} \cdot \overrightarrow{\mathrm{AB}}$，$\overrightarrow{\mathrm{AC}} \cdot \overrightarrow{\mathrm{AC}}$，$\overrightarrow{\mathrm{AB}} \cdot \overrightarrow{\mathrm{AC}}$ を求めよ。

(2) 原点 $\mathrm{O}(0, 0, 0)$ から平面 $H$ に下ろした垂線の足を $\mathrm{Q}$ とする。$\overrightarrow{\mathrm{AQ}}$ を $\overrightarrow{\mathrm{AB}}$ と $\overrightarrow{\mathrm{AC}}$ で表せ。

(3) 領域 $K$ 上の点 $\mathrm{P}$ に対して，線分 $\mathrm{QP}$ 上の点で $\overrightarrow{\mathrm{AR}} = r\overrightarrow{\mathrm{AC}}$（$r$ は非負の実数）を満たす点 $\mathrm{R}$ が存在することを示せ。

(4) 領域 $K$ において原点 $\mathrm{O}$ からの距離が最小となる点 $\mathrm{S}$ の座標を求めよ。

## 答え

(1) $\overrightarrow{\mathrm{AB}} \cdot \overrightarrow{\mathrm{AB}} = 3$，$\overrightarrow{\mathrm{AC}} \cdot \overrightarrow{\mathrm{AC}} = 6$，$\overrightarrow{\mathrm{AB}} \cdot \overrightarrow{\mathrm{AC}} = 2$

(2) $\overrightarrow{\mathrm{AQ}} = -\overrightarrow{\mathrm{AB}} + \overrightarrow{\mathrm{AC}}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $\mathrm{S}\left(\dfrac{11}{3}, \dfrac{1}{3}, \dfrac{5}{3}\right)$
