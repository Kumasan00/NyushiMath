# 九州大学 1985年度入試 理系 第3問

次の(1)，(2)に答えよ。

(1) 半径 $1$ の円 $\mathrm{O}$ の周上に相異なる $2$ 定点 $\mathrm{A}$，$\mathrm{B}$ がある。その円周上に動点 $\mathrm{P}$ をとり，$a$，$b$ を $\mathrm{AP} + \mathrm{PB} = a$，$\mathrm{AP} - \mathrm{PB} = b$ によって定める。動点 $\mathrm{P}$ が円周上を動くとき，座標平面上の点 $(a, b)$ の表す図形をかけ。また，$a$ が最大となるのは $\mathrm{P}$ がどの位置にあるときかを述べよ。

(2) 円の周上に相異なる $n$ 個の点がある。そのうちの任意にとった点を $\mathrm{P}_1$ とし，そこから時計の針の回る方向に順次 $\mathrm{P}_2, \mathrm{P}_3, \ldots, \mathrm{P}_n$ とする。そのとき，$\mathrm{P}_1\mathrm{P}_2 + \mathrm{P}_2\mathrm{P}_3 + \cdots + \mathrm{P}_{n-1}\mathrm{P}_n + \mathrm{P}_n\mathrm{P}_1$ が最大となるのは $\mathrm{P}_1, \mathrm{P}_2, \ldots, \mathrm{P}_n$ がどのように配列されているときかを示し，証明せよ。

## 答え

(1) $\mathrm{AB} = c$（$0 < c \leqq 2$）とおくと，図形は，$2$ つの楕円

$$
  \frac{a^2}{8 + 4\sqrt{4 - c^2}} + \frac{b^2}{8 - 4\sqrt{4 - c^2}} = 1, \quad \frac{a^2}{8 - 4\sqrt{4 - c^2}} + \frac{b^2}{8 + 4\sqrt{4 - c^2}} = 1
$$

の $a \geqq c$，$-c \leqq b \leqq c$ の部分をあわせたものである。どちらも $2$ 点 $(c, c)$，$(c, -c)$ を両端（端点を含む）とする弧で，$a$ 軸とそれぞれ $a_1 = \sqrt{8 + 4\sqrt{4 - c^2}}$，$a_2 = \sqrt{8 - 4\sqrt{4 - c^2}}$ で交わる。前者は $\mathrm{P}$ が $\mathrm{AB}$ の長いほうの弧の上を，後者は短いほうの弧の上を動くときのものである。$\mathrm{AB}$ が直径（$c = 2$）のときは，$2$ つの弧は一致して円 $a^2 + b^2 = 8$ の $a \geqq 2$ の部分になる。

![点 (a, b) の表す図形（c = √3 の場合）](answer-1.svg)

$a$ が最大となるのは，$\mathrm{P}$ が $\mathrm{AB}$ の長いほうの弧の中点にあるとき（$\mathrm{AB}$ が直径のときは，$2$ つの半円の弧のどちらかの中点にあるとき）。

(2) $\mathrm{P}_1, \mathrm{P}_2, \ldots, \mathrm{P}_n$ が円周を $n$ 等分するように配列されているとき（$n \geqq 3$ なら，正 $n$ 角形の頂点となるとき）。証明問題（[Solution.lean](Solution.lean) の `part2`）
