# 京都大学 2012年度入試 理系 第5問

次の命題 (p)，(q) のそれぞれについて，正しいかどうか答えよ。正しければ証明し，正しくなければ反例を挙げて正しくないことを説明せよ。

(p) 正 $n$ 角形の頂点から $3$ 点を選んで内角の $1$ つが $60^\circ$ である三角形を作ることができるならば，$n$ は $3$ の倍数である。

(q) $\triangle\mathrm{ABC}$ と $\triangle\mathrm{ABD}$ において，$\mathrm{AC} < \mathrm{AD}$ かつ $\mathrm{BC} < \mathrm{BD}$ ならば，$\angle\mathrm{C} > \angle\mathrm{D}$ である。

(p) が文系 第4問 (p) と共通。(q) は理系のみの設問。[文系 第4問](../../Humanities/Problem04/README.md)・[共通の Lean ファイル](../../Common/RegularPolygonAngle60/Solution.lean)

## 答え

(p) 正しい。証明は [Solution.lean](Solution.lean) の `part1`。

(q) 正しくない。反例は，座標平面上の $\mathrm{A}(0, 0)$，$\mathrm{B}(1, 0)$，$\mathrm{C}(3, 1)$，$\mathrm{D}(0, 4)$（$\mathrm{AC} = \sqrt{10} < 4 = \mathrm{AD}$，$\mathrm{BC} = \sqrt{5} < \sqrt{17} = \mathrm{BD}$ であるが，$\tan\angle\mathrm{C} = \dfrac{1}{7}$，$\tan\angle\mathrm{D} = \dfrac{1}{4}$ より $\angle\mathrm{C} < \angle\mathrm{D}$）など。
