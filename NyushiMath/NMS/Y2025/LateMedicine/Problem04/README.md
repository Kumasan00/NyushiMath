# 日本医科大学 2025年度入試 後期 医学部 第4問

$i$ を虚数単位とし，複素数 $z$ に対して，$z$ と共役な複素数を $\overline{z}$ で表す。$\mathrm{O}$ を原点とする複素数平面において，$z$ を $|z|=1$，かつ $\dfrac{z-\overline{z}}{2i}>0$ を満たす複素数とし，$1$ 以上の整数 $n$ に対して，次の規則 $(R_n[z])$ により複素数 $w_n$ を定める。

$(R_n[z])$：「$3$ 点 $\mathrm{A}(\alpha_n)$，$\mathrm{B}(\beta_n)$，$\mathrm{C}(\gamma_n)$ を

$$
  \alpha_n=z^{4n}, \quad \beta_n=|z+1|^2z^{4n+1}, \quad \gamma_n=z^{4n+2}
$$

により定め，三角形 $\mathrm{ABC}$ の重心を $\mathrm{G}(w_n)$ とおく。」

ここで，複素数 $w_n$ が次の $2$ つの条件

$$
  \text{(i)} \quad w_n+\overline{w_n}=0, \qquad
  \text{(ii)} \quad \frac{w_n-\overline{w_n}}{2i}>\frac{2}{3}
$$

を共に満たす複素数 $z$ の個数を $N_n$ とし，それら $N_n$ 個の複素数を次のように表す。

$$
  z_{n,k}=\cos(\theta_{n,k})+i\sin(\theta_{n,k})
  \quad (k=1,2,\ldots,N_n,\ 0<\theta_{n,1}<\theta_{n,2}<\cdots<\theta_{n,N_n}<\pi)
$$

また，$z=z_{n,k}$ に対して，規則 $(R_n[z_{n,k}])$ により定まる三角形 $\mathrm{ABC}$ の重心を表す複素数を $w_{n,k}$ とおく。このとき，以下の各問いに答えよ。

(1) $N_n$ と $\theta_{n,k}$ を求めよ。

(2) $(z_{n,k})^{4n+1}$ を求めよ。答えのみでよい。

(3) 次の不等式が成り立つことを示せ。

$$
  \frac{k-1}{2N_n}\pi\leqq\theta_{n,k}\leqq\frac{k}{2N_n}\pi \quad (k=1,2,\ldots,N_n)
$$

(4) 次の極限を求めよ。

$$
  \lim_{n\to\infty}\frac{1}{N_n}\sum_{k=1}^{N_n}\frac{w_{n,k}}{i}
$$

## 答え

(1) $N_n=n$，$\theta_{n,k}=\dfrac{4k-3}{2(4n+1)}\pi$（$k=1,2,\ldots,n$）。

(2) $i$。

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $\dfrac{2}{3}\left(1+\dfrac{4}{\pi}\right)$。
