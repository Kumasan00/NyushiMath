# 名古屋大学 2007年度入試 理系 第4問 (a)

問題 $\boxed{4}$ は選択問題である。つぎの $\boxed{4}$ (a) または別紙の $\boxed{4}$ (b) のいずれか一方を選んで解答せよ。

原点 $\mathrm{O}(0, 0)$ を中心とする半径 $1$ の円に，円外の点 $\mathrm{P}(x_0, y_0)$ から $2$ 本の接線を引く。

(1) $2$ つの接点の中点を $\mathrm{Q}$ とするとき，点 $\mathrm{Q}$ の座標 $(x_1, y_1)$ を点 $\mathrm{P}$ の座標 $(x_0, y_0)$ を用いて表せ。また $\mathrm{OP} \cdot \mathrm{OQ} = 1$ であることを示せ。

(2) 点 $\mathrm{P}$ が直線 $x + y = 2$ 上を動くとき，点 $\mathrm{Q}$ の軌跡を求めよ。

もう一方の選択問題は [第4問 (b)](../Problem04B/README.md)。

## 答え

(1) $(x_1, y_1) = \left(\dfrac{x_0}{x_0^2 + y_0^2}, \dfrac{y_0}{x_0^2 + y_0^2}\right)$。$\mathrm{OP} \cdot \mathrm{OQ} = 1$ は証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 円 $\left(x - \dfrac{1}{4}\right)^2 + \left(y - \dfrac{1}{4}\right)^2 = \dfrac{1}{8}$ から原点を除いたもの
