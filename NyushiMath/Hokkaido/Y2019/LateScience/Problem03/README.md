# 北海道大学 2019年度入試 後期 理系 第3問

$r$ を正の実数とする。複素数平面上に，点 $\alpha$ を中心とする半径 $r$ の円 $C$ がある。ただし，$C$ は原点を通らないものとする。点 $z$ が円 $C$ 上を動くとき，点 $w = \dfrac{1}{z}$ の描く図形を $C'$ とする。

(1) $C'$ は円であることを示せ。さらに，$C'$ の中心と半径を $\alpha$ と $r$ で表せ。

(2) $C$ と $C'$ が一致するとき，$C$ の中心 $\alpha$ は実軸上または虚軸上にあることを示せ。

## 答え

(1) 前半：証明問題（[Solution.lean](Solution.lean) の `part1`）。後半：中心 $\dfrac{\overline{\alpha}}{|\alpha|^2 - r^2}$，半径 $\dfrac{r}{\left||\alpha|^2 - r^2\right|}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
