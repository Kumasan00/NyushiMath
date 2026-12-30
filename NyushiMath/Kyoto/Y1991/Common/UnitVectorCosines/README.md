# 単位ベクトルのなす角の余弦の不等式（京都大学 1991年度入試 後期 理系・理学部 第3問）

空間に原点を始点とする長さ $1$ のベクトル $\vec{a}$，$\vec{b}$，$\vec{c}$ がある。$\vec{a}$，$\vec{b}$ のなす角を $\gamma$，$\vec{b}$，$\vec{c}$ のなす角を $\alpha$，$\vec{c}$，$\vec{a}$ のなす角を $\beta$ とするとき，つぎの関係の成立することを示せ。またここで等号の成立するのはどのような場合か。

$$
  0 \leqq \cos^2\alpha + \cos^2\beta + \cos^2\gamma - 2\cos\alpha\cos\beta\cos\gamma \leqq 1
$$

- [後期 理系 第3問](../../LateScience/Problem03/README.md)
- [後期 理学部 第3問](../../LateFacultyOfScience/Problem03/README.md)

## 答え

不等式は証明問題（[Solution.lean](Solution.lean) の `main`）

左側の等号が成立するのは，$\vec{a}$，$\vec{b}$，$\vec{c}$ がどの $2$ つも互いに垂直な場合（$\alpha = \beta = \gamma = \dfrac{\pi}{2}$）

右側の等号が成立するのは，$\vec{a}$，$\vec{b}$，$\vec{c}$ が同一平面上にある場合
