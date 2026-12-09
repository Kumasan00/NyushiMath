# 奈良県立医科大学 2026年度入試 後期 医学部 第3問

実数 $a$ に対し，$xy$ 平面上の双曲線 $C\colon x^2-y^2=a^2$ を考える。

(1) $a=1$ とする。実数 $\alpha$，$\beta$（$\alpha>0$）に対し，$x=\alpha\lvert y\rvert+\beta$ で定まる図形を $\ell$ としたとき，$\ell$ と $C$ が $4$ 個の共有点を持つための必要十分条件を求めよ。

(2) $b$，$c$ は実数で $b>a\geqq 2$，$c>1$ とする。$C$ の $a\leqq x\leqq b$ の部分を $C'$ とおくと，$C'$ は点の集合として

$$
  S=\left\{\left(\frac{a(c^t+c^{-t})}{2},\frac{a(c^t-c^{-t})}{2}\right)\;\middle|\;\lvert t\rvert<\log_c b\right\}
$$

の部分集合であること，すなわち $C'$ 上の点はすべて $S$ に属することを証明せよ。

## 答え

(1) $0<\alpha<1$ かつ $\sqrt{1-\alpha^2}<\beta<1$，または $\alpha>1$ かつ $\beta<-1$。

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
