# 三角形の辺のベクトルの内積（東北大学 1985年度入試 理系・文系 第1問）

三角形 $\triangle\mathrm{ABC}$ において，$\overrightarrow{\mathrm{CA}} \cdot \overrightarrow{\mathrm{AB}} = a$，$\overrightarrow{\mathrm{AB}} \cdot \overrightarrow{\mathrm{BC}} = b$，$\overrightarrow{\mathrm{BC}} \cdot \overrightarrow{\mathrm{CA}} = c$ とおく。ここで $\cdot$ はベクトルの内積を表す。このとき，次の問に答えよ。

(1) $abc = 0$ のとき，$\triangle\mathrm{ABC}$ はどのような三角形となるか。

(2) $(a - b)(b - c)(c - a) = 0$ のとき，$\triangle\mathrm{ABC}$ はどのような三角形となるか。

(3) $\triangle\mathrm{ABC}$ の面積は $\dfrac{1}{2}\sqrt{ab + bc + ca}$ であることを証明せよ。

- [理系 第1問](../../Science/Problem01/README.md)
- [文系 第1問](../../Humanities/Problem01/README.md)

## 答え

(1) 直角三角形（$a = 0$ なら $\angle\mathrm{A}$，$b = 0$ なら $\angle\mathrm{B}$，$c = 0$ なら $\angle\mathrm{C}$ が直角）

(2) 二等辺三角形（$a = b$ なら $\mathrm{CA} = \mathrm{CB}$，$b = c$ なら $\mathrm{AB} = \mathrm{AC}$，$c = a$ なら $\mathrm{BA} = \mathrm{BC}$）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
