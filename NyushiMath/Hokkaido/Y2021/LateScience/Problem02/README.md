# 北海道大学 2021年度入試 後期 理系 第2問

$\theta$ を $0 < \theta < \dfrac{\pi}{2}$ を満たす実数とし，平面上の点 $\mathrm{P}$ と点 $\mathrm{Q}$ を

$$
  \mathrm{P}\left(\frac{1}{2}\{1 - \cos\theta - \sqrt{3}(\tan\theta - \sin\theta)\}, \frac{1}{2}\{\sqrt{3}(1 - \cos\theta) + \tan\theta - \sin\theta\}\right)
$$

$$
  \mathrm{Q}\left(\frac{1}{2}\{1 + \cos\theta - \sqrt{3}(\tan\theta + \sin\theta)\}, \frac{1}{2}\{\sqrt{3}(1 + \cos\theta) + \tan\theta + \sin\theta\}\right)
$$

で定める。$\mathrm{M}$ を線分 $\mathrm{PQ}$ の中点とし，$\mathrm{O}$ を原点 $(0, 0)$ とする。

(1) $\overrightarrow{\mathrm{PQ}}$ と $\overrightarrow{\mathrm{OM}}$ を求めよ。

(2) $3$ 点 $\mathrm{O}$，$\mathrm{P}$，$\mathrm{Q}$ は同一直線上にあることを示せ。

(3) $|\overrightarrow{\mathrm{OP}}| = |\overrightarrow{\mathrm{PM}}|$ となるような $\theta$ の値を求めよ。

## 答え

(1) $\overrightarrow{\mathrm{PQ}} = (\cos\theta - \sqrt{3}\sin\theta, \sqrt{3}\cos\theta + \sin\theta)$，$\overrightarrow{\mathrm{OM}} = \left(\dfrac{1 - \sqrt{3}\tan\theta}{2}, \dfrac{\sqrt{3} + \tan\theta}{2}\right)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\theta = \dfrac{\pi}{3}$
