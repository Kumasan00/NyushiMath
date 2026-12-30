# 京都大学 1998年度入試 後期 理系 第6問

自然数 $n$ にたいし，$\displaystyle I_n = \int_0^{\frac{\pi}{4}} \cos^n 2\theta \sin^3 \theta \, d\theta$ とする。

(1) $I_2$ の値を求めよ。

(2) $xy$ 平面上で原点 $\mathrm{O}$ から点 $\mathrm{P}(x, y)$ への距離を $r$，$x$ 軸の正の方向と半直線 $\mathrm{OP}$ のなす（弧度法による）角を $\theta$ とする。方程式 $r = \sin 2\theta$，$\left(0 \leqq \theta \leqq \dfrac{\pi}{2}\right)$ で表される曲線を，直線 $y = x$ の周りに回転して得られる曲面が囲む立体の体積を $V$ とするとき，$V = 3\pi I_3 + 2\pi I_2$ と表されることを示せ。

## 答え

(1) $I_2 = \dfrac{38 - 26\sqrt{2}}{105}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
