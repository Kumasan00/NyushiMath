# 東京大学 1998年度入試 理科 第5問

$\theta$ は $0 \leqq \theta < 2\pi$ をみたす実数とする。$xy$ 平面にベクトル

$$
  \vec{a} = (\cos\theta, \sin\theta), \quad \vec{b} = \left(\frac{\sqrt{3}}{2}, \frac{1}{2}\right)
$$

をとり，点 $\mathrm{P}_n$，$\mathrm{Q}_n$，$n = 1, 2, \ldots$ を

$$
  \begin{cases}
    \overrightarrow{\mathrm{OP}_1} = (1, 0) \\
    \overrightarrow{\mathrm{OQ}_n} = \overrightarrow{\mathrm{OP}_n} - (\vec{a} \cdot \overrightarrow{\mathrm{OP}_n})\vec{a} \\
    \overrightarrow{\mathrm{OP}_{n+1}} = 4\{\overrightarrow{\mathrm{OQ}_n} - (\vec{b} \cdot \overrightarrow{\mathrm{OQ}_n})\vec{b}\}
  \end{cases}
$$

で定める。ただし，$\mathrm{O}$ は原点で，$\vec{a} \cdot \overrightarrow{\mathrm{OP}_n}$ および $\vec{b} \cdot \overrightarrow{\mathrm{OQ}_n}$ はベクトルの内積を表す。$\overrightarrow{\mathrm{OP}_n} = (x_n, y_n)$ とおく。数列 $\{x_n\}$，$\{y_n\}$ がともに収束する $\theta$ の範囲を求めよ。さらに，このような $\theta$ に対して，極限値

$$
  \lim_{n \to \infty} x_n, \quad \lim_{n \to \infty} y_n
$$

を求めよ。

## 答え

$\theta$ の範囲は $\theta = 0$，$\theta = \pi$，$\dfrac{\pi}{2} \leqq \theta \leqq \dfrac{5}{6}\pi$，$\dfrac{3}{2}\pi \leqq \theta \leqq \dfrac{11}{6}\pi$

極限値は次のとおり。

- $\theta = 0$，$\theta = \pi$，$\dfrac{\pi}{2} < \theta < \dfrac{5}{6}\pi$，$\dfrac{3}{2}\pi < \theta < \dfrac{11}{6}\pi$ のとき $\displaystyle\lim_{n \to \infty} x_n = 0$，$\displaystyle\lim_{n \to \infty} y_n = 0$
- $\theta = \dfrac{\pi}{2}$，$\dfrac{3}{2}\pi$ のとき $\displaystyle\lim_{n \to \infty} x_n = 1$，$\displaystyle\lim_{n \to \infty} y_n = -\sqrt{3}$
- $\theta = \dfrac{5}{6}\pi$，$\dfrac{11}{6}\pi$ のとき $\displaystyle\lim_{n \to \infty} x_n = -\dfrac{1}{2}$，$\displaystyle\lim_{n \to \infty} y_n = \dfrac{\sqrt{3}}{2}$
