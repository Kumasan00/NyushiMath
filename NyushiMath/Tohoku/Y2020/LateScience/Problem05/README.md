# 東北大学 2020年度入試 後期 理系 第5問

複素数平面上の原点を通らない異なる $2$ 直線 $\ell$，$m$ に関して，原点と対称な点をそれぞれ $\alpha$，$\beta$ とする。

(1) 直線 $\ell$ 上の点 $z$ は常に，$\overline{\alpha}z + \alpha\overline{z} = |\alpha|^2$ を満たすことを示せ。

(2) $\overline{\alpha}\beta$ が実数でないことが，$\ell$ と $m$ が交点をもつための必要十分条件であることを示せ。また，$\ell$ と $m$ が交点をもつとき，交点を $\alpha$，$\beta$ を用いて表せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 交点は $\dfrac{\alpha\beta(\overline{\alpha} - \overline{\beta})}{\overline{\alpha}\beta - \alpha\overline{\beta}}$（必要十分条件であることの証明は [Solution.lean](Solution.lean) の `part2`）
