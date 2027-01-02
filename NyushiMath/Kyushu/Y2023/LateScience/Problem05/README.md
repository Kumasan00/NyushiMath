# 九州大学 2023年度入試 後期 理系 第5問

$n$ を $3$ 以上の自然数，$i$ を虚数単位として，複素数 $z_k$ は以下の式を満たすとする。

$$
  z_k = \cos\left(\frac{2\pi}{n}k\right) + i\sin\left(\frac{2\pi}{n}k\right) \quad (k = 0, 1, 2, \ldots, n - 1)
$$

また，$n$ 以下の自然数 $l$ に対して，複素数平面上の点 $\mathrm{P}_l(a_l)$ があり，複素数 $a_l$ は次の式を満たすとする。

$$
  a_l = z_0 + z_1 + z_2 + \cdots + z_{l-1}
$$

以下の問いに答えよ。

(1) $a_l = \dfrac{z_l - 1}{z_1 - 1}$ となることを示せ。

(2) $l \geqq 3$ のとき三角形 $\mathrm{P}_l\mathrm{P}_{l-1}\mathrm{P}_{l-2}$ の面積を求めよ。

(3) $\mathrm{P}_1$，$\mathrm{P}_2$，$\ldots$，$\mathrm{P}_n$ を頂点とする $n$ 角形に外接する円の方程式と $n$ 角形の面積を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{1}{2}\sin\dfrac{2\pi}{n}$

(3) 円の方程式は $\left|z - \left(\dfrac{1}{2} + \dfrac{i}{2\tan\frac{\pi}{n}}\right)\right| = \dfrac{1}{2\sin\frac{\pi}{n}}$，$n$ 角形の面積は $\dfrac{n}{4\tan\frac{\pi}{n}}$
