# 名古屋大学 2009年度入試 理系 第2問

関数 $f(x)$ と $g(\theta)$ を

$$
  f(x) = \int_{-1}^{x} \sqrt{1 - t^2}\, dt \quad (-1 \leqq x \leqq 1)
$$

$$
  g(\theta) = f(\cos\theta) - f(\sin\theta) \quad (0 \leqq \theta \leqq 2\pi)
$$

で定める。

(1) 導関数 $g'(\theta)$ を求めよ。

(2) $g(\theta)$ を求めよ。

(3) $y = g(\theta)$ のグラフをかけ。

## 答え

(1)

$$
  g'(\theta) =
  \begin{cases}
    -1 & \left(0 \leqq \theta \leqq \dfrac{\pi}{2}\right) \\
    \cos 2\theta & \left(\dfrac{\pi}{2} \leqq \theta \leqq \pi\right) \\
    1 & \left(\pi \leqq \theta \leqq \dfrac{3}{2}\pi\right) \\
    -\cos 2\theta & \left(\dfrac{3}{2}\pi \leqq \theta \leqq 2\pi\right)
  \end{cases}
$$

(2)

$$
  g(\theta) =
  \begin{cases}
    -\theta + \dfrac{\pi}{4} & \left(0 \leqq \theta \leqq \dfrac{\pi}{2}\right) \\
    \dfrac{1}{2}\sin 2\theta - \dfrac{\pi}{4} & \left(\dfrac{\pi}{2} \leqq \theta \leqq \pi\right) \\
    \theta - \dfrac{5}{4}\pi & \left(\pi \leqq \theta \leqq \dfrac{3}{2}\pi\right) \\
    -\dfrac{1}{2}\sin 2\theta + \dfrac{\pi}{4} & \left(\dfrac{3}{2}\pi \leqq \theta \leqq 2\pi\right)
  \end{cases}
$$

(3) 両端の点は $\left(0, \dfrac{\pi}{4}\right)$，$\left(2\pi, \dfrac{\pi}{4}\right)$（ともに含む）。$0 \leqq \theta \leqq \dfrac{\pi}{2}$ では傾き $-1$ の線分で，$\theta$ 軸と $\theta = \dfrac{\pi}{4}$ で交わり，点 $\left(\dfrac{\pi}{2}, -\dfrac{\pi}{4}\right)$ に至る。$\dfrac{\pi}{2} \leqq \theta \leqq \pi$ では下に凸で，$\theta = \dfrac{3}{4}\pi$ で最小値 $-\dfrac{\pi}{4} - \dfrac{1}{2}$ をとり，点 $\left(\pi, -\dfrac{\pi}{4}\right)$ に至る。$\pi \leqq \theta \leqq \dfrac{3}{2}\pi$ では傾き $1$ の線分で，$\theta$ 軸と $\theta = \dfrac{5}{4}\pi$ で交わり，点 $\left(\dfrac{3}{2}\pi, \dfrac{\pi}{4}\right)$ に至る。$\dfrac{3}{2}\pi \leqq \theta \leqq 2\pi$ では上に凸で，$\theta = \dfrac{7}{4}\pi$ で最大値 $\dfrac{\pi}{4} + \dfrac{1}{2}$ をとる。線分と曲線のつなぎ目はなめらかである。

![y = g(θ) のグラフ](answer-3.svg)
