# 九州大学 2001年度入試 文系 第3問 [C]

次の問 $\boxed{\text{A}}$，$\boxed{\text{B}}$，$\boxed{\text{C}}$ より $1$ 問を選択して解答しなさい。

$r$ を $1$ より小さい正の定数とする。平面上の点 $\mathrm{A}$ を端点とする半直線 $\ell$ 上の点で $\mathrm{A}$ からの距離が $1 - r$，$1$，$1 + r$ となるものをそれぞれ $\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ とする。$\mathrm{BD}$ を直径とする円を描き，$\mathrm{A}$ を端点としその円に接する半直線のひとつを $m$ とする。$m$ 上の点で $\mathrm{A}$ からの距離が $1 - r$，$1$，$1 + r$ となるものをそれぞれ $\mathrm{E}$，$\mathrm{F}$，$\mathrm{G}$ とする。$\mathrm{E}$，$\mathrm{F}$ を通り $\ell$ に接する円を描きその接点を $\mathrm{P}$ とする。また $\mathrm{F}$，$\mathrm{G}$ を通り $\ell$ に接する円を描きその接点を $\mathrm{Q}$ とする。

(1) $\mathrm{A}$ と $\mathrm{P}$ との間の距離 $\mathrm{AP}$ を $r$ で表せ。

(2) $\mathrm{CF}$ を $r$ で表せ。

(3) $\mathrm{PQ} = \mathrm{CF}$ を示せ。

ほかの選択問題は [第3問 [A]](../Problem03A/README.md)，[第3問 [B]](../Problem03B/README.md)。

## 答え

(1) $\mathrm{AP} = \sqrt{1 - r}$

(2) $\mathrm{CF} = \sqrt{2 - 2\sqrt{1 - r^2}}$（$= \sqrt{1 + r} - \sqrt{1 - r}$）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
