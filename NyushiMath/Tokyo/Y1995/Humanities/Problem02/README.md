# 東京大学 1995年度入試 文科 第2問

自然数 $k$ に対し，$xy$ 平面上のベクトル

$$
  \vec{v}_k = \left(\cos\frac{k\pi}{4}, \sin\frac{k\pi}{4}\right)
$$

を考える。$a$，$b$ を正の数とし，平面上の点 $\mathrm{P}_0$，$\mathrm{P}_1$，$\ldots$，$\mathrm{P}_8$ を

$$
  \begin{aligned}
    & \mathrm{P}_0 = (0, 0) \\
    & \overrightarrow{\mathrm{P}_{2n}\mathrm{P}_{2n+1}} = a\vec{v}_{2n+1}, \quad n = 0, 1, 2, 3 \\
    & \overrightarrow{\mathrm{P}_{2n+1}\mathrm{P}_{2n+2}} = b\vec{v}_{2n+2}, \quad n = 0, 1, 2, 3
  \end{aligned}
$$

により定める。このとき以下の問に答えよ。

(1) $\mathrm{P}_8 = \mathrm{P}_0$ であることを示せ。

(2) $\mathrm{P}_0$，$\mathrm{P}_1$，$\ldots$，$\mathrm{P}_8$ を順に結んで得られる $8$ 角形の面積 $S$ を $a$，$b$ を用いて表せ。

(3) 面積 $S$ が $7$，線分 $\mathrm{P}_0\mathrm{P}_4$ の長さが $\sqrt{10}$ のとき，$a$，$b$ の値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $S = a^2 + 2\sqrt{2}ab + b^2$

(3) $(a, b) = (1, \sqrt{2}), (\sqrt{2}, 1)$
