# tan で定まる行列が表す回転（北海道大学 1986年度入試 理II・III系 第4問・文系 第2問）

$\theta$ は $-\dfrac{\pi}{2} < \theta < \dfrac{\pi}{2}$ を満たす定数とし，$X = \begin{pmatrix} 0 & -\tan\theta \\ \tan\theta & 0 \end{pmatrix}$，$E = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ とする。このとき，$(E + X)(E - X)^{-1}$ で表される $1$ 次変換は，原点を中心とする回転であることを示せ。また，その回転角を，$\theta$ を用いて表せ。

- [理II・III系 第4問](../../ScienceIIAndIII/Problem04/README.md)
- [文系 第2問](../../Humanities/Problem02/README.md)

## 答え

回転であることは証明問題（[Solution.lean](Solution.lean) の `main`）。回転角は $2\theta$。
