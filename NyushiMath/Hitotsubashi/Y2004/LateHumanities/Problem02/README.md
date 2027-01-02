# 一橋大学 2004年度入試 後期 文系 第2問

複素数の数列 $\{z_n\}$ は $z_1 = 1$，$z_{n+1} = \sqrt{2}(1 + i){z_n}^2 \quad (n = 1, 2, \ldots)$ をみたす。

(1) $|z_n|$ を求めよ。

(2) $z_n$ を求めよ。

## 答え

(1) $|z_n| = 2^{2^{n-1} - 1}$

(2) $z_n = 2^{2^{n-1} - 1}\left\{\cos(45^\circ \times (2^{n-1} - 1)) + i\sin(45^\circ \times (2^{n-1} - 1))\right\}$，すなわち

$$
  z_1 = 1, \quad z_2 = \sqrt{2}(1 + i), \quad z_3 = 4\sqrt{2}(-1 + i), \quad z_n = 2^{2^{n-1} - 1} \cdot \frac{1 - i}{\sqrt{2}} \quad (n \geqq 4)
$$
