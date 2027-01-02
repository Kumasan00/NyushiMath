# 名古屋大学 2003年度入試 後期 情報文化学部 自然情報学科 第3問 (b)

次の (a)，(b) のうちいずれか一方を選んで解答せよ。

(1) $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ の文字がそれぞれ $2$ 面に書かれたサイコロを，$\mathrm{A}$ の面が $2$ 回出るまで繰り返し投げる。ちょうど $n$ 回投げたところで，$2$ 回目の $\mathrm{A}$ の面が出る確率 $p_n$ を求めよ。

(2) (1) のサイコロを $\mathrm{A}$ 君と $\mathrm{B}$ 君が交互に投げ，$\mathrm{A}$ 君は $\mathrm{A}$ の面を，$\mathrm{B}$ 君は $\mathrm{B}$ の面を，先に $2$ 回出した方が勝ちとする。サイコロは $\mathrm{A}$ 君が先に投げるものとする。$\mathrm{A}$ 君がサイコロをちょうど $n$ 回投げたときに $\mathrm{A}$ 君の勝ちが決まる確率 $q_n$，および $\mathrm{B}$ 君がサイコロをちょうど $n$ 回投げたときに $\mathrm{B}$ 君の勝ちが決まる確率 $r_n$ を求めよ。

(3) $\displaystyle\lim_{n \to \infty} \frac{r_n}{q_n}$ を求めよ。

(1)(2) が社会システム情報学科 第3問 (1)(2) と共通。(3) は自然情報学科のみの設問。[社会システム情報学科 第3問](../../LateSocialSystemInformatics/Problem03/README.md)・[共通の Lean ファイル](../../Common/FirstToTwoFaces/Solution.lean)

もう一方の選択問題は [第3問 (a)](../Problem03A/README.md)。

## 答え

(1) $p_n = \dfrac{(n - 1) \cdot 2^{n-2}}{3^n}$

(2) $q_n = \dfrac{(n - 1)(n + 1) \cdot 2^{2n-4}}{3^{2n-1}}$，$r_n = \dfrac{(n - 1)(n + 2) \cdot 2^{2n-3}}{3^{2n}}$

(3) $\dfrac{2}{3}$
