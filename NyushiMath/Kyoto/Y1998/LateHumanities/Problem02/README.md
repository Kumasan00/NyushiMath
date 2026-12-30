# 京都大学 1998年度入試 後期 文系 第2問

$xy$ 平面上に放物線 $y = x^2$ と点 $\mathrm{B}(0, b)$ を考える。ただし $b > 0$ とする。

(1) 点 $\mathrm{X}(t, t^2)$ がこの放物線上を動くとき，線分 $\mathrm{BX}$ の長さの最小値を求めよ。

(2) (1) で求めた最小値が $1$ となるように $b$ をとる。このとき点 $\mathrm{B}(0, b)$ を中心とする半径 $1$ の円と放物線 $y = x^2$ とは相異なる $2$ 点 $\mathrm{P}$，$\mathrm{Q}$ でそれぞれ共通の接線を持つことを示し，角 $\mathrm{PBQ}$ の大きさ（ただし $0^\circ < \angle\mathrm{PBQ} < 180^\circ$ とする）を求めよ。さらに角 $\mathrm{PBQ}$ に対応する円弧 $\mathrm{PQ}$ と放物線で囲まれた図形の面積を求めよ。

## 答え

(1) $0 < b \leqq \dfrac{1}{2}$ のとき $b$，$b > \dfrac{1}{2}$ のとき $\sqrt{b - \dfrac{1}{4}}$

(2) 共通の接線を持つことは証明問題（[Solution.lean](Solution.lean) の `part2`）。$\angle\mathrm{PBQ} = 120^\circ$，面積は $\dfrac{3\sqrt{3}}{4} - \dfrac{\pi}{3}$
