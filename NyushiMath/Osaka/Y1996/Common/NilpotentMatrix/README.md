# べき零行列と成分のならべかえ（大阪大学 1996年度入試 後期 理学部・理系 第1問）

行列 $A = \begin{pmatrix} a & b \\ c & 4 \end{pmatrix}$ について以下の問いに答えよ。ただし，$O$ は零行列を表わす。

(1) $A^{500} = O$ のとき $A^2 = O$ が成り立つことを示せ。

(2) $A^2 = O$ であり，$A$ の成分をならべかえて得られる行列がどれも逆行列をもたないとする。このような条件をみたす $a$，$b$，$c$ の組をすべて求めよ。

- [後期 理学部 第1問](../../LateFacultyOfScience/Problem01/README.md)
- [後期 理系 第1問](../../LateScience/Problem01/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $(a, b, c) = (-4, 4, -4)$，$(-4, -4, 4)$
