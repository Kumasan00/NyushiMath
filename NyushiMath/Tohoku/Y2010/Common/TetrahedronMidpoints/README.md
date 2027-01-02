# 四面体の対辺の中点とベクトルの等式（東北大学 2010年度入試 理系・文系 第4問）

四面体 $\mathrm{ABCD}$ において，辺 $\mathrm{AB}$ の中点を $\mathrm{M}$，辺 $\mathrm{CD}$ の中点を $\mathrm{N}$ とする。以下の問いに答えよ。

(1) 等式

$$
  \overrightarrow{\mathrm{PA}} + \overrightarrow{\mathrm{PB}} = \overrightarrow{\mathrm{PC}} + \overrightarrow{\mathrm{PD}}
$$

を満たす点 $\mathrm{P}$ は存在するか。証明をつけて答えよ。

(2) 点 $\mathrm{Q}$ が等式

$$
  |\overrightarrow{\mathrm{QA}} + \overrightarrow{\mathrm{QB}}| = |\overrightarrow{\mathrm{QC}} + \overrightarrow{\mathrm{QD}}|
$$

を満たしながら動くとき，点 $\mathrm{Q}$ が描く図形を求めよ。

(3) 点 $\mathrm{R}$ が等式

$$
  |\overrightarrow{\mathrm{RA}}|^2 + |\overrightarrow{\mathrm{RB}}|^2 = |\overrightarrow{\mathrm{RC}}|^2 + |\overrightarrow{\mathrm{RD}}|^2
$$

を満たしながら動くとき，内積 $\overrightarrow{\mathrm{MN}} \cdot \overrightarrow{\mathrm{MR}}$ は $\mathrm{R}$ のとり方によらず一定であることを示せ。

(4) (2) の点 $\mathrm{Q}$ が描く図形と (3) の点 $\mathrm{R}$ が描く図形が一致するための必要十分条件は $|\overrightarrow{\mathrm{AB}}| = |\overrightarrow{\mathrm{CD}}|$ であることを示せ。

- [理系 第4問](../../Science/Problem04/README.md)
- [文系 第4問](../../Humanities/Problem04/README.md)

## 答え

(1) 存在しない。証明は [Solution.lean](Solution.lean) の `part1`。

(2) 線分 $\mathrm{MN}$ の中点を通り，線分 $\mathrm{MN}$ に垂直な平面（線分 $\mathrm{MN}$ の垂直二等分面）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) 証明問題（[Solution.lean](Solution.lean) の `part4`）
