# 正射影で定まる1次変換との可換性（京都大学 1986年度入試 理系・文系 第3問）

座標平面の原点を $\mathrm{O}$ とし，$\overrightarrow{\mathrm{OA}} = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$，$\overrightarrow{\mathrm{OB}} = \begin{pmatrix} 1 \\ -1 \end{pmatrix}$ とする。また $\alpha$，$\beta$ は $2$ つの実数とする。任意の点 $\mathrm{P}$ に対しベクトル $\overrightarrow{\mathrm{OP}}$ の $\overrightarrow{\mathrm{OA}}$ への正射影を $\overrightarrow{\mathrm{OP}_1}$（すなわち点 $\mathrm{P}_1$ は $\mathrm{P}$ から $\mathrm{O}$ と $\mathrm{A}$ を通る直線へおろした垂線の足），$\overrightarrow{\mathrm{OP}}$ の $\overrightarrow{\mathrm{OB}}$ への正射影を $\overrightarrow{\mathrm{OP}_2}$ とし，一次変換 $f_{\alpha, \beta}$ を $f_{\alpha, \beta}(\overrightarrow{\mathrm{OP}}) = \alpha\overrightarrow{\mathrm{OP}_1} + \beta\overrightarrow{\mathrm{OP}_2}$ によって定める。

一次変換 $g$ がどのような $\alpha$，$\beta$ に対しても $f_{\alpha, \beta} \circ g = g \circ f_{\alpha, \beta}$（$\circ$ は変換の合成を表す）となるための必要十分条件は，ある $\alpha'$，$\beta'$ に対して $g = f_{\alpha', \beta'}$ となることである。これを証明せよ。

- [理系 第3問](../../Science/Problem03/README.md)
- [文系 第3問](../../Humanities/Problem03/README.md)

## 答え

証明問題（[Solution.lean](Solution.lean) の `main`）
