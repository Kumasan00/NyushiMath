# 九州大学 2001年度入試 理系 第2問

$3$ 次関数 $y = x^3 + ax^2 + bx + c$ のグラフを $G$ とする。

(1) $xy$ 平面上の点 $(p, q)$ に関する，点 $(X, Y)$ に対称な点の座標を求めよ。

(2) $G$ はこの上のある点に関して点対称であることを示せ。

(3) 直線

$$
  mx + ny = 0
$$

に関する，点 $(X, Y)$ に対称な点の座標を求めよ。ただし $m$，$n$ は共には $0$ でないとする。

(4) $G$ は原点を通るどんな直線に関しても線対称でないことを示せ。

(1)(2) が文系 第2問 (1)(2) と共通。(3)(4) は理系のみの設問。[文系 第2問](../../Humanities/Problem02/README.md)・[共通の Lean ファイル](../../Common/CubicPointSymmetry/Solution.lean)

## 答え

(1) $(2p - X, 2q - Y)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\left(\dfrac{(n^2 - m^2)X - 2mnY}{m^2 + n^2}, \dfrac{-2mnX + (m^2 - n^2)Y}{m^2 + n^2}\right)$

(4) 証明問題（[Solution.lean](Solution.lean) の `part4`）
