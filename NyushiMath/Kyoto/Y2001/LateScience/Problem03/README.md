# 京都大学 2001年度入試 後期 理系 第3問

複素数平面上の単位円に内接する正五角形で，$1$ がその頂点の $1$ つとなっているものを考える。この正五角形の辺を延長してできる直線の交点のうち，もとの正五角形の頂点以外のもので，実部，虚部がともに正であるものを $z$ とする。

(1) $\alpha = \cos \dfrac{2\pi}{5} + i\sin \dfrac{2\pi}{5}$ とするとき，$\alpha$ を用いて $z$ を表せ。ただし，$i$ は虚数単位を表す。

(2) $3$ 点 $1$，$\alpha^2$，$z$ を通る円は，原点を通ることを示せ。

(1)(2) が後期 文系 第4問 (1)(2) と共通（(1) の $\alpha$ の角は，文系では度数法で $72^\circ$ と書かれている）。[後期 文系 第4問](../../LateHumanities/Problem04/README.md)・[共通の Lean ファイル](../../Common/PentagonSideIntersection/Solution.lean)

## 答え

(1) $z = 1 + \alpha - \alpha^3$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
