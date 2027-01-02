# 東北大学 2012年度入試 後期 理系 第6問

$\mathrm{AB} = 1$，$\mathrm{AC} = \sqrt{3}$，$\angle\mathrm{BAC} = \dfrac{\pi}{2}$ である直角三角形 $\mathrm{ABC}$ を考える。$n$ を $2$ 以上の自然数とし，辺 $\mathrm{AB}$ を $n$ 等分して得られる点を $\mathrm{A}$ に近い方から順に $\mathrm{P}_1, \mathrm{P}_2, \ldots, \mathrm{P}_{n-1}$ とする。$\mathrm{A}$ を $\mathrm{P}_0$，$\mathrm{B}$ を $\mathrm{P}_n$ とおくとき，以下の問いに答えよ。

(1) 三角形 $\mathrm{P}_k\mathrm{C}\mathrm{P}_{k+1}$（$0 \leqq k \leqq n - 1$）の内接円の半径を求めよ。

(2) 三角形 $\mathrm{P}_k\mathrm{C}\mathrm{P}_{k+1}$（$0 \leqq k \leqq n - 1$）の内接円の面積の総和を $S_n$ とする。

$$
  I_n = \frac{1}{n}\sum_{k=0}^{n-1} \frac{1}{3 + \left(\frac{k}{n}\right)^2}
$$

とおくと，$nS_n \leqq \dfrac{3\pi}{4}I_n$ となることを示せ。また，極限 $\displaystyle\lim_{n \to \infty} I_n$ を求めよ。

(3) 極限 $\displaystyle\lim_{n \to \infty} nS_n$ を求めよ。

## 答え

(1) $\dfrac{\sqrt{3}}{1 + \sqrt{3n^2 + k^2} + \sqrt{3n^2 + (k + 1)^2}}$

(2) $\displaystyle\lim_{n \to \infty} I_n = \frac{\sqrt{3}\pi}{18}$（$nS_n \leqq \dfrac{3\pi}{4}I_n$ の証明は [Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{\sqrt{3}\pi^2}{24}$
