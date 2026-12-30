# 京都大学 2000年度入試 後期 理系 第1問

$\alpha$，$\beta$，$\gamma$ は互いに相異なる複素数とする。

(1) 複素数平面上で $\dfrac{z - \beta}{z - \alpha}$ の虚数部分が正となる $z$ の存在する範囲を図示せよ。

(2) 複素数 $z$ が

$$
  (z - \alpha)(z - \beta) + (z - \beta)(z - \gamma) + (z - \gamma)(z - \alpha) = 0
$$

を満たしているとき，$z$ は $\alpha$，$\beta$，$\gamma$ を頂点とする三角形の内部に存在することを示せ。ただし，$\alpha$，$\beta$，$\gamma$ は同一直線上にはないものとする。

## 答え

(1) $2$ 点 $\alpha$，$\beta$ を通る直線で分けられる $2$ つの半平面のうち，$\alpha$ から $\beta$ に向かって左側にあるもの（$\alpha$ を中心に，$\alpha$ から $\beta$ に向かう向きを正の向きに $0$ より大きく $\pi$ より小さい角だけ回転した方向にある点の全体）。境界の直線は含まない（点 $\alpha$，$\beta$ も含まない）。

![z の存在する範囲の図](answer-1.svg)

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
