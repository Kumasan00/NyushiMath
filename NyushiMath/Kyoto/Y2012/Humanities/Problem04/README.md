# 京都大学 2012年度入試 文系 第4問

次の命題 (p)，(q) のそれぞれについて，正しいかどうか答えよ。正しければ証明し，正しくなければ反例を挙げて正しくないことを説明せよ。

(p) 正 $n$ 角形の頂点から $3$ 点を選んで内角の $1$ つが $60^\circ$ である三角形を作ることができるならば，$n$ は $3$ の倍数である。

(q) $\triangle\mathrm{ABC}$ と $\triangle\mathrm{A'B'C'}$ において，$\mathrm{AB} = \mathrm{A'B'}$，$\mathrm{BC} = \mathrm{B'C'}$，$\angle\mathrm{A} = \angle\mathrm{A'}$ ならば，これら $2$ つの三角形は合同である。

(p) が理系 第5問 (p) と共通。(q) は文系のみの設問。[理系 第5問](../../Science/Problem05/README.md)・[共通の Lean ファイル](../../Common/RegularPolygonAngle60/Solution.lean)

## 答え

(p) 正しい。証明は [Solution.lean](Solution.lean) の `part1`。

(q) 正しくない。反例は，$\mathrm{AB} = \mathrm{A'B'} = \sqrt{3}$，$\mathrm{BC} = \mathrm{B'C'} = 1$，$\angle\mathrm{A} = \angle\mathrm{A'} = 30^\circ$，$\mathrm{CA} = 1$，$\mathrm{C'A'} = 2$ である $2$ つの三角形など。
