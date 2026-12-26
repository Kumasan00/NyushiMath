module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.ParametricCurve
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Vector

/-!
# 体積

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 回転体の体積 V = π∫_a^b (f(x)² - g(x)²) dx。y 軸のまわりの回転体 V = π∫_a^b (f(y)² - g(y)²) dy も
  （x 座標と y 座標を入れ替えても体積は変わらないことから）置く。
- x 軸のまわりの回転体は x 軸からの距離で表せる：図形 D の点 (x, y) を x 軸のまわりに角 θ だけ
  回した点 (x, y cos θ, y sin θ) 全体は，D の x における断面のある点 (x, t) について
  y² + z² = t² となる点全体。D が a ≤ x ≤ b で2曲線 y = u(x), y = v(x)（u ≤ v）の間なら，
  x 軸からの距離が max(0, u, -v) 以上 max(v, -u) 以下の点全体（D が x 軸をまたがなければ
  中空の回転体，またげば中身の詰まった回転体。上下を決めない `uIcc` の形も置く）。とくに 0 ≤ g ≤ f のときは g(x) 以上 f(x) 以下，
  D が x 軸と y = g(x) の間なら |g(x)| 以下。
- 斜めの軸のまわりの回転体の体積：軸 l 上の座標 t ごとに l からの距離が g(t) 以上 f(t) 以下の
  立体の体積 V = π∫_a^b (f(t)² - g(t)²) dt。曲線上の点 P から l へ下ろした垂線の足を H として
  V = π∫ PH² d(OH)（斜回転体の公式）。
- 傘型分割：曲線 y = f(x) と直線 l: y = mx + k の間の a ≤ x ≤ b の部分を l のまわりに1回転してできる
  立体の体積 V = π cos θ ∫_a^b (f(x) - (mx + k))² dx（θ は l と x 軸のなす角）。
- 平面図形を，その平面上の斜めの軸のまわりに回転した立体を，軸上の座標と軸からの距離で表す：点 X を
  軸のまわりに1回転すると，X から軸に下ろした垂線の足を中心とし，軸に垂直な平面上にある円周になる。
  xy 平面上の図形の点を，垂線の足のまわりに角 θ だけ回した点の全体で書いた立体を，上の体積の公式が
  使える形に言い換える。
- 三角形を1辺を含む直線のまわりに1回転してできる立体の体積 V = πh²·(辺の長さ)/3（h は残りの頂点と
  軸の距離）。垂線の足が辺の内部・端点・延長上のどこにあっても成り立つ。立体を軸上の座標と軸からの
  距離で表す形も置く。
- 体積 = 断面積の積分 V = ∫_a^b S(x) dx。平面 x = t，y = t，z = t で切る形のほか，
  任意の直線に垂直な平面で切る形も置く
  （切り口の面積は 2 次元のユークリッド Hausdorff 測度 `μHE[2]`）。
  座標空間 `EuclideanSpace ℝ (Fin 3)` の立体に使うため，`ℝ × ℝ × ℝ` との同一視で体積が変わらないこと
  （多面体の凸包の形も）を示す。
- バウムクーヘン積分 V = 2π∫_a^b x(f(x) - g(x)) dx。
- y 軸に平行な直線 x = c のまわりの回転体：所属条件（軸からの距離で表す），2曲線 x = u(y), x = v(y) の
  間の図形を回した立体，体積 π∫_a^b (f(y)² - g(y)²) dy とバウムクーヘン積分（y 軸のまわりの場合を
  x 軸方向に平行移動する）。
- 錐体の体積 = 底面積 × 高さ ÷ 3。底面は平面上の点集合の凸包（多角形，円板など），底面積は `μHE[2]`，
  高さは頂点と底面を含む平面の距離 `Metric.infDist` で表す。
- 平面の体積は 0（立体を平面で分けて体積を足すとき，境界の重なりを無視するのに使う）。
- 平面で切り分けた立体の体積は，分けた部分の体積の和（共通部分が座標空間の平面 ax + by + cz = d，
  3点を通る平面に含まれるとき）。一般形は `NyushiMath/Lib/Area.lean` にある。
- 四角錐の体積は，底面の対角線を含む平面で分けた2つの四面体の体積の和。
- 立体を平面で切り分けた部分：凸な（一般に，ある点に関して星形の）立体 K を平面で切ると，切り口を
  除いた K の連結成分（の閉包）は，K と半空間の共通部分（「平面で切った2つの立体」をそれぞれ
  不等式で書いてよいこと）。平面と空間によらない形（超平面 φ(x) = d）で置く。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set Real RealInnerProductSpace

/-- x 軸のまわりの回転体（x 軸からの距離が g(x) 以上 f(x) 以下の点全体）は，f，g が a ≤ x ≤ b で
連続なら可測（閉集合）。 -/
private theorem measurableSet_solid_of_revolution {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ∈ Icc a b ∧
      g q.1 ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ f q.1 ^ 2} := by
  have hc : IsClosed {q : ℝ × ℝ × ℝ | q.1 ∈ Icc a b} := isClosed_Icc.preimage continuous_fst
  have hs : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2 + q.2.2 ^ 2) {q | q.1 ∈ Icc a b} := by
    fun_prop
  have h₁ := hc.isClosed_le ((hg.comp continuousOn_fst fun _ h ↦ h).pow 2) hs
  have h₂ := hc.isClosed_le hs ((hf.comp continuousOn_fst fun _ h ↦ h).pow 2)
  convert (h₁.inter h₂).measurableSet using 1
  ext q
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2.2⟩⟩

/-- 回転体の体積：a ≤ b で，f，g が a ≤ x ≤ b で連続で 0 ≤ g(x) ≤ f(x) のとき，
a ≤ x ≤ b で x 軸からの距離が g(x) 以上 f(x) 以下の点全体（2曲線 y = f(x), y = g(x) の間を
x 軸のまわりに1回転してできる立体）の体積は π∫_a^b (f(x)² - g(x)²) dx。 -/
theorem volume_solid_of_revolution {f g : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) (hg₀ : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hgf : ∀ x ∈ Icc a b, g x ≤ f x) :
    (volume {q : ℝ × ℝ × ℝ | q.1 ∈ Icc a b ∧
        g q.1 ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ f q.1 ^ 2}).toReal =
      π * ∫ x in a..b, (f x ^ 2 - g x ^ 2) := by
  set F : ℝ → ℝ := fun x ↦ π * (f x ^ 2 - g x ^ 2)
  have hF : ContinuousOn F (Icc a b) := ((hf.pow 2).sub (hg.pow 2)).const_mul π
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] F :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
      mul_nonneg pi_pos.le (sub_nonneg.2 (pow_le_pow_left₀ (hg₀ x hx) (hgf x hx) 2))
  have hvol : volume {q : ℝ × ℝ × ℝ | q.1 ∈ Icc a b ∧
      g q.1 ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ f q.1 ^ 2} =
      ∫⁻ x in Icc a b, ENNReal.ofReal (F x) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_solid_of_revolution hf hg),
      ← lintegral_indicator measurableSet_Icc]
    congr 1
    funext x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, ← volume_annulus (hg₀ x hx) (hgf x hx)]
      congr 1
      ext w
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    · rw [indicator_of_notMem hx]
      convert measure_empty (μ := (volume : Measure (ℝ × ℝ)))
      ext w
      exact ⟨fun h ↦ absurd h.1 hx, fun h ↦ h.elim⟩
  rw [hvol, ← ofReal_integral_eq_lintegral_ofReal hF.integrableOn_Icc hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]

/-- x 軸のまわりの回転体の点：図形 D を x 軸のまわりに1回転してできる立体（D の点 (x, y) を
x 軸のまわりに角 θ だけ回した点 (x, y cos θ, y sin θ) 全体）の点 (x, y, z) は，D 上のある点 (x, t)
について y² + z² = t² となる点（x 軸からの距離が |t|）。 -/
theorem mem_solid_of_revolution_iff (D : Set (ℝ × ℝ)) (q : ℝ × ℝ × ℝ) :
    q ∈ {q : ℝ × ℝ × ℝ | ∃ p ∈ D, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)} ↔
      ∃ t, (q.1, t) ∈ D ∧ q.2.1 ^ 2 + q.2.2 ^ 2 = t ^ 2 := by
  constructor
  · rintro ⟨p, hp, θ, rfl⟩
    exact ⟨p.2, hp, by rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]⟩
  · rintro ⟨t, ht, hs⟩
    obtain ⟨θ, h₁, h₂⟩ := exists_polar hs
    exact ⟨(q.1, t), ht, θ, by ext <;> simp [h₁, h₂]⟩

/-- 回転体の内半径と外半径：u ≤ v のとき，u ≤ y ≤ v の範囲の点の x 軸からの距離の最小値
max(0, u, -v)（内半径）と最大値 max(v, -u)（外半径）について 0 ≤ 内半径 ≤ 外半径
（`solid_of_revolution_Icc_eq` の立体に `volume_solid_of_revolution` を使うときの条件）。 -/
theorem radius_le_of_le {u v : ℝ} (huv : u ≤ v) :
    0 ≤ max 0 (max u (-v)) ∧ max 0 (max u (-v)) ≤ max v (-u) := by
  refine ⟨le_max_left _ _, max_le ?_ (max_le ?_ ?_)⟩
  · rcases le_total 0 v with h | h
    · exact h.trans (le_max_left _ _)
    · exact (by linarith : (0 : ℝ) ≤ -u).trans (le_max_right _ _)
  · exact huv.trans (le_max_left _ _)
  · exact (neg_le_neg huv).trans (le_max_right _ _)

/-- u ≤ v，s ≥ 0 のとき，t が u ≤ t ≤ v を動くときの t² の値域は
max(0, u, -v)² ≤ s ≤ max(v, -u)²（`solid_of_revolution_Icc_eq` で使う）。 -/
private theorem exists_mem_Icc_sq_eq_iff {u v s : ℝ} (huv : u ≤ v) (hs : 0 ≤ s) :
    (∃ t ∈ Icc u v, s = t ^ 2) ↔ max 0 (max u (-v)) ^ 2 ≤ s ∧ s ≤ max v (-u) ^ 2 := by
  obtain ⟨h₀, h₁⟩ := radius_le_of_le huv
  constructor
  · rintro ⟨t, ⟨htu, htv⟩, rfl⟩
    constructor
    · rw [← sq_abs t]
      refine pow_le_pow_left₀ h₀ (max_le (abs_nonneg t) (max_le ?_ ?_)) 2
      · exact htu.trans (le_abs_self t)
      · exact (neg_le_neg htv).trans (neg_le_abs t)
    · refine sq_le_sq' ?_ ?_
      · exact (neg_le_neg (le_max_right v (-u))).trans (by linarith)
      · exact htv.trans (le_max_left _ _)
  · rintro ⟨hl, hr⟩
    have hsq := Real.sq_sqrt hs
    have hl' : max 0 (max u (-v)) ≤ √s := (Real.le_sqrt h₀ hs).2 hl
    have hr' : √s ≤ max v (-u) := Real.sqrt_le_iff.2 ⟨h₀.trans h₁, hr⟩
    have hu : u ≤ √s := (le_max_left _ _).trans ((le_max_right _ _).trans hl')
    have hv : -v ≤ √s := (le_max_right _ _).trans ((le_max_right _ _).trans hl')
    rcases le_or_gt √s v with h | h
    · exact ⟨√s, ⟨hu, h⟩, hsq.symm⟩
    · have : √s ≤ -u := by
        rcases max_choice v (-u) with h' | h' <;> rw [h'] at hr' <;> linarith
      exact ⟨-√s, ⟨by linarith, by linarith⟩, by rw [neg_sq, hsq]⟩

/-- 2曲線の間の図形を x 軸のまわりに回した立体：a ≤ x ≤ b で u(x) ≤ v(x) のとき，
a ≤ x ≤ b で2曲線 y = u(x), y = v(x) の間にある図形を x 軸のまわりに1回転してできる立体は，
a ≤ x ≤ b で x 軸からの距離が max(0, u(x), -v(x)) 以上 max(v(x), -u(x)) 以下の点全体
（x 軸をまたがない断面では中空，またぐ断面では中身が詰まる）。 -/
theorem solid_of_revolution_Icc_eq {u v : ℝ → ℝ} {a b : ℝ} (huv : ∀ x ∈ Icc a b, u x ≤ v x) :
    {q : ℝ × ℝ × ℝ | ∃ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (u p.1) (v p.1)},
        ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)} =
      {q | q.1 ∈ Icc a b ∧ max 0 (max (u q.1) (-v q.1)) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧
        q.2.1 ^ 2 + q.2.2 ^ 2 ≤ max (v q.1) (-u q.1) ^ 2} := by
  ext q
  rw [mem_solid_of_revolution_iff, mem_ofPred_eq]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨hx, ht⟩, hs⟩
    exact ⟨hx, (exists_mem_Icc_sq_eq_iff (huv _ hx) (by positivity)).1 ⟨t, ht, hs⟩⟩
  · rintro ⟨hx, h⟩
    obtain ⟨t, ht, hs⟩ := (exists_mem_Icc_sq_eq_iff (huv _ hx) (by positivity)).2 h
    exact ⟨t, ⟨hx, ht⟩, hs⟩

/-- 2曲線の間の図形を x 軸のまわりに回した立体（上下を決めない形）：a ≤ x ≤ b で2曲線
y = u(x), y = v(x) の間にある図形を x 軸のまわりに1回転してできる立体は，m(x) = min(u(x), v(x))，
M(x) = max(u(x), v(x)) とおくと，a ≤ x ≤ b で x 軸からの距離が max(0, m(x), -M(x)) 以上
max(M(x), -m(x)) 以下の点全体。`solid_of_revolution_Icc_eq` で下側が m，上側が M の場合。 -/
theorem solid_of_revolution_uIcc_eq (u v : ℝ → ℝ) (a b : ℝ) :
    {q : ℝ × ℝ × ℝ | ∃ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ uIcc (u p.1) (v p.1)},
        ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)} =
      {q | q.1 ∈ Icc a b ∧
        max 0 (max (min (u q.1) (v q.1)) (-max (u q.1) (v q.1))) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧
        q.2.1 ^ 2 + q.2.2 ^ 2 ≤ max (max (u q.1) (v q.1)) (-min (u q.1) (v q.1)) ^ 2} :=
  -- uIcc u v = Icc (min u v) (max u v)
  solid_of_revolution_Icc_eq (u := fun x ↦ min (u x) (v x)) (v := fun x ↦ max (u x) (v x))
    fun _ _ ↦ min_le_max

/-- 回転体を x 軸からの距離で表す（中空の回転体）：a ≤ x ≤ b で 0 ≤ g(x) ≤ f(x) のとき，
a ≤ x ≤ b で2曲線 y = g(x), y = f(x) の間にある図形を x 軸のまわりに1回転してできる立体は，
a ≤ x ≤ b で x 軸からの距離が g(x) 以上 f(x) 以下の点全体（`volume_solid_of_revolution` の形）。
`solid_of_revolution_Icc_eq` で図形が x 軸より上にある場合。 -/
theorem solid_of_revolution_Icc_eq_of_nonneg {f g : ℝ → ℝ} {a b : ℝ}
    (hg₀ : ∀ x ∈ Icc a b, 0 ≤ g x) (hgf : ∀ x ∈ Icc a b, g x ≤ f x) :
    {q : ℝ × ℝ × ℝ | ∃ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (g p.1) (f p.1)},
        ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)} =
      {q | q.1 ∈ Icc a b ∧ g q.1 ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧
        q.2.1 ^ 2 + q.2.2 ^ 2 ≤ f q.1 ^ 2} := by
  rw [solid_of_revolution_Icc_eq hgf]
  ext q
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hx ↦ ?_
  have h₀ := hg₀ _ hx
  have h₁ := hgf _ hx
  rw [max_eq_left (by linarith : -f q.1 ≤ g q.1), max_eq_right h₀,
    max_eq_left (by linarith : -g q.1 ≤ f q.1)]

/-- 回転体を x 軸からの距離で表す（受験での「π∫ y² dx」の形）：a ≤ x ≤ b で x 軸と曲線 y = g(x) の
間にある図形を x 軸のまわりに1回転してできる立体は，a ≤ x ≤ b で x 軸からの距離が |g(x)| 以下の
点全体。`solid_of_revolution_uIcc_eq` で2曲線が y = 0, y = g(x) の場合。 -/
theorem solid_of_revolution_uIcc_zero_eq (g : ℝ → ℝ) (a b : ℝ) :
    {q : ℝ × ℝ × ℝ | ∃ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ uIcc 0 (g p.1)},
        ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)} =
      {q | q.1 ∈ Icc a b ∧ (0 : ℝ) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧
        q.2.1 ^ 2 + q.2.2 ^ 2 ≤ |g q.1| ^ 2} := by
  refine (solid_of_revolution_uIcc_eq (fun _ ↦ 0) g a b).trans ?_
  ext q
  simp only [mem_ofPred_eq]
  -- 内半径は 0，外半径は |g(x)|
  have e₁ : max 0 (max (min 0 (g q.1)) (-max 0 (g q.1))) = 0 :=
    max_eq_left (max_le (min_le_left _ _) (neg_nonpos.2 (le_max_left _ _)))
  have e₂ : max (max 0 (g q.1)) (-min 0 (g q.1)) = |g q.1| := by
    rcases le_total 0 (g q.1) with h | h
    · rw [max_eq_right h, min_eq_left h, neg_zero, max_eq_left h, abs_of_nonneg h]
    · rw [max_eq_left h, min_eq_right h, max_eq_right (neg_nonneg.2 h), abs_of_nonpos h]
  rw [e₁, e₂]

/-- 座標空間で x 座標と y 座標を入れ替えても体積は変わらない（y 軸のまわりの回転体を x 軸のまわりの
回転体に帰着するのに使う）。 -/
theorem volume_preserving_swap_xy :
    MeasurePreserving (fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.1, q.2.2)) volume volume :=
  ((volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).comp
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).prod
      (MeasurePreserving.id (volume : Measure ℝ)))).comp
    (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm

/-- y 軸のまわりの回転体の体積：a ≤ b で，f，g が a ≤ y ≤ b で連続で 0 ≤ g(y) ≤ f(y) のとき，
a ≤ y ≤ b で y 軸からの距離が g(y) 以上 f(y) 以下の点全体（2曲線 x = f(y), x = g(y) の間を
y 軸のまわりに1回転してできる立体）の体積は π∫_a^b (f(y)² - g(y)²) dy
（`volume_solid_of_revolution` で x 座標と y 座標を入れ替えた場合）。 -/
theorem volume_solid_of_revolution_y {f g : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) (hg₀ : ∀ y ∈ Icc a b, 0 ≤ g y)
    (hgf : ∀ y ∈ Icc a b, g y ≤ f y) :
    (volume {q : ℝ × ℝ × ℝ | q.2.1 ∈ Icc a b ∧
        g q.2.1 ^ 2 ≤ q.1 ^ 2 + q.2.2 ^ 2 ∧ q.1 ^ 2 + q.2.2 ^ 2 ≤ f q.2.1 ^ 2}).toReal =
      π * ∫ y in a..b, (f y ^ 2 - g y ^ 2) := by
  rw [← volume_solid_of_revolution hf hg hab hg₀ hgf,
    ← volume_preserving_swap_xy.measure_preimage
      (measurableSet_solid_of_revolution hf hg).nullMeasurableSet]
  rfl

/-- 体積 = 断面積の積分：有界な立体 S が a ≤ x ≤ b の範囲にあるとき，S の体積は
平面 x = t による断面 {(y, z) | (t, y, z) ∈ S} の面積 S(t) の積分 ∫_a^b S(t) dt。 -/
theorem volume_eq_integral_slice {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S)
    (hSb : Bornology.IsBounded S) {a b : ℝ} (hab : a ≤ b) (hSx : ∀ q ∈ S, q.1 ∈ Icc a b) :
    (volume S).toReal = ∫ x in a..b, (volume {w : ℝ × ℝ | (x, w) ∈ S}).toReal := by
  have hm : Measurable fun x : ℝ ↦ volume {w : ℝ × ℝ | (x, w) ∈ S} :=
    measurable_measure_prodMk_left hS
  have hsupp : Function.support (fun x : ℝ ↦ volume {w : ℝ × ℝ | (x, w) ∈ S}) ⊆ Icc a b := by
    intro x hx
    obtain ⟨w, hw⟩ := nonempty_of_measure_ne_zero hx
    exact hSx _ hw
  have hvol : volume S = ∫⁻ x in Icc a b, volume {w : ℝ × ℝ | (x, w) ∈ S} := by
    rw [setLIntegral_eq_of_support_subset hsupp, Measure.volume_eq_prod, Measure.prod_apply hS]
    rfl
  have hfin : ∀ᵐ x ∂(volume.restrict (Icc a b)), volume {w : ℝ × ℝ | (x, w) ∈ S} < ⊤ :=
    ae_lt_top hm (by rw [← hvol]; exact hSb.measure_lt_top.ne)
  rw [hvol, ← integral_toReal hm.aemeasurable hfin, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- 体積 = 断面積の積分（平面 y = t で切る）：有界な立体 S が a ≤ y ≤ b の範囲にあるとき，S の体積は
平面 y = t による断面 {(x, z) | (x, t, z) ∈ S} の面積 S(t) の積分 ∫_a^b S(t) dt。
`volume_eq_integral_slice_axis`（任意の直線に垂直な平面で切る）で直線を y 軸とし，切り口の面積を
座標平面の `volume` で書いた場合。x 座標と y 座標を入れ替えて `volume_eq_integral_slice`
（平面 x = t で切る）に帰着する。 -/
theorem volume_eq_integral_slice_y {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S)
    (hSb : Bornology.IsBounded S) {a b : ℝ} (hab : a ≤ b) (hSy : ∀ q ∈ S, q.2.1 ∈ Icc a b) :
    (volume S).toReal = ∫ t in a..b, (volume {w : ℝ × ℝ | (w.1, t, w.2) ∈ S}).toReal := by
  -- T は S の x 座標と y 座標を入れ替えた立体
  set T : Set (ℝ × ℝ × ℝ) := (fun q ↦ (q.2.1, q.1, q.2.2)) ⁻¹' S
  have hTb : Bornology.IsBounded T := by
    obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hSb
    refine isBounded_iff_forall_norm_le.2 ⟨r, fun q hq ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := norm_prod_le_iff.1 (hr _ hq)
    obtain ⟨h₂, h₃⟩ := norm_prod_le_iff.1 h₂
    exact norm_prod_le_iff.2 ⟨h₂, norm_prod_le_iff.2 ⟨h₁, h₃⟩⟩
  rw [← volume_preserving_swap_xy.measure_preimage hS.nullMeasurableSet]
  exact volume_eq_integral_slice (hS.preimage (by fun_prop)) hTb hab fun q hq ↦ hSy _ hq

/-- 座標空間の点 (x, y, z) を `ℝ × ℝ × ℝ` の元 (x, (y, z)) と同一視しても体積は変わらない
（平面 x = t で切る）。 -/
theorem volume_preimage_toLp_fin_three (S : Set (EuclideanSpace ℝ (Fin 3))) :
    volume ((fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹' S) =
      volume S := by
  let e : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow.symm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have he : MeasurePreserving e := by
    refine ((PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm)).comp ?_
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm
  have hfun : (e : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) = fun q ↦ !₂[q.1, q.2.1, q.2.2] := by
    funext q
    ext i
    fin_cases i <;> rfl
  rw [← hfun]
  exact he.measure_preimage_equiv S

/-- 座標空間の点 (x, y, z) を `ℝ × ℝ × ℝ` の元 (z, (x, y)) と同一視しても体積は変わらない
（平面 z = t で切る）。 -/
theorem volume_preimage_toLp_fin_three_rotate (S : Set (EuclideanSpace ℝ (Fin 3))) :
    volume ((fun q : ℝ × ℝ × ℝ ↦ (!₂[q.2.1, q.2.2, q.1] : EuclideanSpace ℝ (Fin 3))) ⁻¹' S) =
      volume S := by
  let e : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow.symm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have he : MeasurePreserving e := by
    refine ((PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm)).comp ?_
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm
  have hfun : (e : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) = fun q ↦ !₂[q.2.1, q.2.2, q.1] := by
    funext q
    ext i
    fin_cases i <;> rfl
  rw [← hfun]
  exact he.measure_preimage_equiv S

/-- 体積 = 断面積の積分（平面 z = t で切る）：有界な立体 S が a ≤ z ≤ b の範囲にあるとき，S の体積は
平面 z = t による断面 {(x, y) | (x, y, t) ∈ S} の面積 S(t) の積分 ∫_a^b S(t) dt。
`volume_eq_integral_slice_axis`（任意の直線に垂直な平面で切る）で直線を z 軸とし，切り口の面積を
座標平面の `volume` で書いた場合。z を第1座標に回して `volume_eq_integral_slice`（平面 x = t で切る）
に帰着する。 -/
theorem volume_eq_integral_slice_z {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S)
    (hSb : Bornology.IsBounded S) {a b : ℝ} (hab : a ≤ b) (hSz : ∀ q ∈ S, q.2.2 ∈ Icc a b) :
    (volume S).toReal = ∫ t in a..b, (volume {w : ℝ × ℝ | (w.1, w.2, t) ∈ S}).toReal := by
  -- z を第1座標にした立体
  set T : Set (ℝ × ℝ × ℝ) := {q | (q.2.1, q.2.2, q.1) ∈ S}
  have hvol : volume T = volume S := by
    set U : Set (EuclideanSpace ℝ (Fin 3)) := {p | (p 0, p 1, p 2) ∈ S}
    exact (volume_preimage_toLp_fin_three_rotate U).trans (volume_preimage_toLp_fin_three U).symm
  have hTm : MeasurableSet T := hS.preimage (by fun_prop)
  have hTb : Bornology.IsBounded T := by
    obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hSb
    refine isBounded_iff_forall_norm_le.2 ⟨r, fun q hq ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := norm_prod_le_iff.1 (hr _ hq)
    obtain ⟨h₂, h₃⟩ := norm_prod_le_iff.1 h₂
    exact norm_prod_le_iff.2 ⟨h₃, norm_prod_le_iff.2 ⟨h₁, h₂⟩⟩
  rw [← hvol, volume_eq_integral_slice hTm hTb hab fun q hq ↦ hSz _ hq]
  rfl

/-- 体積 = 断面積の積分（座標空間で平面 z = t で切る）：座標空間の有界な立体 S が a ≤ z ≤ b の範囲に
あるとき，S の体積は平面 z = t による断面 {(x, y) | (x, y, t) ∈ S} の面積 S(t) の積分 ∫_a^b S(t) dt。
`volume_eq_integral_slice_axis`（任意の直線に垂直な平面で切る）で直線を z 軸とし，切り口の面積を
座標平面の `volume` で書いた場合。`volume_eq_integral_slice_z` を `volume_preimage_toLp_fin_three` で
座標空間に移して示す。 -/
theorem volume_eq_integral_slice_z_fin_three {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) {a b : ℝ} (hab : a ≤ b)
    (hSz : ∀ q ∈ S, q 2 ∈ Icc a b) :
    (volume S).toReal = ∫ t in a..b,
      (volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : EuclideanSpace ℝ (Fin 3)) ∈ S}).toReal := by
  set T := (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹' S
  have hTm : MeasurableSet T := hS.preimage (by fun_prop)
  have hTb : Bornology.IsBounded T := by
    obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hSb
    refine isBounded_iff_forall_norm_le.2 ⟨r, fun q hq ↦ ?_⟩
    have h := hr _ hq
    have h0 := (PiLp.norm_apply_le (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)) 0).trans h
    have h1 := (PiLp.norm_apply_le (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)) 1).trans h
    have h2 := (PiLp.norm_apply_le (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)) 2).trans h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    exact norm_prod_le_iff.2 ⟨h0, norm_prod_le_iff.2 ⟨h1, h2⟩⟩
  rw [← volume_preimage_toLp_fin_three S,
    volume_eq_integral_slice_z hTm hTb hab fun q hq ↦ hSz _ hq]
  rfl

/-- 体積 = 断面積の積分（任意の直線に垂直な平面で切る）：点 O を通り単位ベクトル u の向きの直線を
l とし，点 q の l 上の座標を ⟪u, q - O⟫ とする。有界な立体 S が a ≤ ⟪u, q - O⟫ ≤ b の範囲にあるとき，
S の体積は，点 O + t u で l と垂直に交わる平面による S の切り口の面積 A(t)
（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）の積分 ∫_a^b A(t) dt。
u を第1ベクトルとする正規直交基底で座標をとり直し，`volume_eq_integral_slice` に帰着する。
切り口の面積は `euclideanHausdorffMeasure_two_eq_volume_coord` で座標の面積に直す。 -/
theorem volume_eq_integral_slice_axis {O u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : MeasurableSet S) (hSb : Bornology.IsBounded S)
    {a b : ℝ} (hab : a ≤ b) (hSx : ∀ q ∈ S, ⟪u, q - O⟫ ∈ Icc a b) :
    (volume S).toReal =
      ∫ t in a..b, (μHE[2] (S ∩ AffineSubspace.mk' (O + t • u) (ℝ ∙ u)ᗮ)).toReal := by
  -- u を第1ベクトルとする正規直交基底 e をとる（x 軸の向きの単位ベクトルを u に移す鏡映の像）。
  obtain ⟨e, he0⟩ : ∃ e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), e 0 = u := by
    set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = ‖u‖ := by simp [e₀, hu]
    refine ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).map (Submodule.reflection (ℝ ∙ (e₀ - u))ᗮ), ?_⟩
    simpa [e₀] using Submodule.reflection_sub he₀
  -- 座標 (x, y, z) の点 O + x e₀ + y e₁ + z e₂。
  set ψ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ O + e.repr.symm !₂[q.1, q.2.1, q.2.2] with hψ_def
  have hψ (q : ℝ × ℝ × ℝ) : ψ q = O + (q.1 • u + q.2.1 • e 1 + q.2.2 • e 2) := by
    simp only [hψ_def]
    rw [← e.sum_repr_symm, Fin.sum_univ_three, he0]
    simp
  have hinner (q : ℝ × ℝ × ℝ) : ⟪u, ψ q - O⟫ = q.1 := by
    rw [hψ, add_sub_cancel_left, ← he0]
    simp [inner_add_right, inner_smul_right, e.orthonormal.inner_eq_zero]
  set T := ψ ⁻¹' S with hT
  have hvol : volume T = volume S := by
    rw [hT, show ψ ⁻¹' S = (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)))
      ⁻¹' (e.repr.symm ⁻¹' ((O + ·) ⁻¹' S)) from rfl, volume_preimage_toLp_fin_three,
      e.measurePreserving_repr_symm.measure_preimage_emb
        e.repr.symm.toHomeomorph.measurableEmbedding, measure_preimage_add]
  have hTm : MeasurableSet T := hS.preimage (by fun_prop)
  have hTb : Bornology.IsBounded T := by
    obtain ⟨r, hr⟩ := hSb.subset_closedBall O
    refine isBounded_iff_forall_norm_le.2 ⟨r, fun q hq ↦ ?_⟩
    have h : ‖(!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))‖ ≤ r := by
      have := hr hq
      rwa [Metric.mem_closedBall, dist_eq_norm, hψ_def, add_sub_cancel_left,
        LinearIsometryEquiv.norm_map] at this
    have h0 := (PiLp.norm_apply_le (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)) 0).trans h
    have h1 := (PiLp.norm_apply_le (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)) 1).trans h
    have h2 := (PiLp.norm_apply_le (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)) 2).trans h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    exact norm_prod_le_iff.2 ⟨h0, norm_prod_le_iff.2 ⟨h1, h2⟩⟩
  have hTx : ∀ q ∈ T, q.1 ∈ Icc a b := fun q hq ↦ hinner q ▸ hSx _ hq
  -- e₁, e₂ は正規直交で，l に垂直な平面の方向を張る。
  have hon : Orthonormal ℝ ![e 1, e 2] := by
    have := e.orthonormal.comp ![1, 2] (by decide)
    convert this using 1
    funext i
    fin_cases i <;> rfl
  rw [← hvol, volume_eq_integral_slice hTm hTb hab hTx]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hK : S ∩ AffineSubspace.mk' (O + t • u) (ℝ ∙ u)ᗮ ⊆
      (AffineSubspace.mk' (O + t • u) (Submodule.span ℝ {e 1, e 2}) : Set _) := by
    rintro X ⟨-, hX⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_orthogonal_singleton_iff_inner_right] at hX
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      ← e.sum_repr' (X - (O + t • u)), Fin.sum_univ_three, he0, hX, zero_smul, zero_add]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rw [euclideanHausdorffMeasure_two_eq_volume_coord hon hK]
  congr 2
  ext w
  have hw : O + t • u + w.1 • e 1 + w.2 • e 2 = ψ (t, w) := by rw [hψ]; abel
  simp only [mem_ofPred_eq, mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_right, hw, hT, mem_preimage]
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  rw [show ψ (t, w) - (O + t • u) = ψ (t, w) - O - t • u by abel, inner_sub_right, hinner,
    inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

/-- バウムクーヘン積分：0 ≤ a ≤ b で，f，g が a ≤ x ≤ b で連続で g(x) ≤ f(x) のとき，
領域 a ≤ x ≤ b，g(x) ≤ y ≤ f(x) を y 軸のまわりに1回転してできる立体（y 軸からの距離
r = √(x² + z²) が a ≤ r ≤ b で，g(r) ≤ y ≤ f(r) である点 (x, y, z) 全体）の体積は
2π∫_a^b x(f(x) - g(x)) dx。 -/
theorem volume_shell {f g : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (ha : 0 ≤ a) (hab : a ≤ b) (hgf : ∀ x ∈ Icc a b, g x ≤ f x) :
    (volume {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc a b ∧
        q.2.1 ∈ Icc (g √(q.1 ^ 2 + q.2.2 ^ 2)) (f √(q.1 ^ 2 + q.2.2 ^ 2))}).toReal =
      2 * π * ∫ x in a..b, x * (f x - g x) := by
  set S := {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc a b ∧
    q.2.1 ∈ Icc (g √(q.1 ^ 2 + q.2.2 ^ 2)) (f √(q.1 ^ 2 + q.2.2 ^ 2))} with hSdef
  -- 軸からの距離が r の円筒面上での高さ f(r) - g(r)（a ≤ r ≤ b の外では 0）
  set H : ℝ → ENNReal := (Icc a b).indicator fun r ↦ ENNReal.ofReal (f r - g r) with hH
  have hHm : Measurable H := by
    rw [hH, ← piecewise_eq_indicator]
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hf.sub hg)).measurable_piecewise
      continuousOn_const measurableSet_Icc
  have hr : Continuous fun p : ℝ × ℝ ↦ √(p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have hS : MeasurableSet S := by
    have hr₃ : Continuous fun q : ℝ × ℝ × ℝ ↦ √(q.1 ^ 2 + q.2.2 ^ 2) := by fun_prop
    have hc : IsClosed {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc a b} :=
      isClosed_Icc.preimage hr₃
    have hy : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1) {q | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc a b} := by
      fun_prop
    have h₁ := hc.isClosed_le (hg.comp hr₃.continuousOn fun _ h ↦ h) hy
    have h₂ := hc.isClosed_le hy (hf.comp hr₃.continuousOn fun _ h ↦ h)
    convert (h₁.inter h₂).measurableSet using 1
    ext q
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2.2⟩⟩
  -- (x, z) を固定したときの y 方向の断面は区間 [g(r), f(r)]
  have hslice (x z : ℝ) : volume {y : ℝ | (x, y, z) ∈ S} = H √(x ^ 2 + z ^ 2) := by
    by_cases hx : √(x ^ 2 + z ^ 2) ∈ Icc a b
    · rw [hH, indicator_of_mem hx, ← Real.volume_Icc]
      congr 1
      ext y
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    · have he : {y : ℝ | (x, y, z) ∈ S} = ∅ :=
        eq_empty_of_forall_notMem fun y (h : (x, y, z) ∈ S) ↦ hx h.1
      rw [hH, indicator_of_notMem hx, he, measure_empty]
  have hvol : volume S = ∫⁻ p : ℝ × ℝ, H √(p.1 ^ 2 + p.2 ^ 2) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ), Measure.prod_apply hS,
      Measure.volume_eq_prod (α := ℝ) (β := ℝ),
      lintegral_prod (fun p : ℝ × ℝ ↦ H √(p.1 ^ 2 + p.2 ^ 2)) (hHm.comp hr.measurable).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [Measure.prod_apply_symm (measurable_prodMk_left hS)]
    exact lintegral_congr fun z ↦ hslice x z
  -- 極座標に変換
  have hpt (p : ℝ × ℝ) : ENNReal.ofReal p.1 •
      H √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
      ENNReal.ofReal p.1 * H p.1 * 1 := by
    have e : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * sin_sq_add_cos_sq p.2
    rw [polarCoord_symm_apply, smul_eq_mul, mul_one, e, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 p.1 with h | h
    · rw [abs_of_nonneg h]
    · rw [ENNReal.ofReal_of_nonpos h.le, zero_mul, zero_mul]
  have hpolar : ∫⁻ p : ℝ × ℝ, H √(p.1 ^ 2 + p.2 ^ 2) =
      (∫⁻ r in Ioi 0, ENNReal.ofReal r * H r) * ENNReal.ofReal (2 * π) := by
    calc ∫⁻ p : ℝ × ℝ, H √(p.1 ^ 2 + p.2 ^ 2)
        = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
            H √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) :=
          (lintegral_comp_polarCoord_symm _).symm
      _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 * H p.1 * 1
            ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π))) := by
          rw [polarCoord_target, Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact lintegral_congr hpt
      _ = (∫⁻ r in Ioi 0, ENNReal.ofReal r * H r) * ∫⁻ _ in Ioo (-π) π, 1 :=
          lintegral_prod_mul (measurable_id.ennreal_ofReal.mul hHm).aemeasurable
            aemeasurable_const
      _ = _ := by
          rw [setLIntegral_one, Real.volume_Ioo]
          ring_nf
  -- 動径方向の積分
  have hrad : ∫⁻ r in Ioi 0, ENNReal.ofReal r * H r =
      ∫⁻ r in Icc a b, ENNReal.ofReal (r * (f r - g r)) := by
    have hpt' (r : ℝ) : ENNReal.ofReal r * H r =
        (Icc a b).indicator (fun r ↦ ENNReal.ofReal (r * (f r - g r))) r := by
      by_cases hr : r ∈ Icc a b
      · rw [hH, indicator_of_mem hr, indicator_of_mem hr, ENNReal.ofReal_mul (ha.trans hr.1)]
      · rw [hH, indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]
    rw [setLIntegral_congr Ioi_ae_eq_Ici, lintegral_congr hpt',
      setLIntegral_indicator measurableSet_Icc,
      inter_eq_left.2 fun r (hr : r ∈ Icc a b) ↦ mem_Ici.2 (ha.trans hr.1)]
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun r ↦ r * (f r - g r) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
      mul_nonneg (ha.trans hr.1) (sub_nonneg.2 (hgf r hr))
  have hint : IntegrableOn (fun r ↦ r * (f r - g r)) (Icc a b) :=
    (continuousOn_id.mul (hf.sub hg)).integrableOn_Icc
  rw [hvol, hpolar, hrad, ← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ENNReal.toReal_ofReal (by positivity),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  ring

/-! ### y 軸に平行な直線 x = c のまわりの回転体 -/

/-- 座標空間で立体を x 軸方向に平行移動しても体積は変わらない（直線 x = c（z = 0）のまわりの
回転体を y 軸のまわりの回転体に帰着するのに使う）。 -/
private theorem volume_preimage_sub_fst (c : ℝ) (S : Set (ℝ × ℝ × ℝ)) :
    volume ((fun q : ℝ × ℝ × ℝ ↦ (q.1 - c, q.2)) ⁻¹' S) = volume S := by
  have h : (fun q : ℝ × ℝ × ℝ ↦ (q.1 - c, q.2)) = fun q ↦ ((-c, 0) : ℝ × ℝ × ℝ) + q := by
    funext q
    ext <;> simp [sub_eq_neg_add]
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ))
  rw [h, measure_preimage_add]

/-- 直線 x = c のまわりの回転体の点：座標平面を座標空間の平面 z = 0 とみなし，図形 D を直線 x = c
（z = 0）のまわりに1回転してできる立体（D の点 (x, y) を角 θ だけ回した点
(c + (x - c) cos θ, y, (x - c) sin θ) 全体）の点 (x, y, z) は，D 上のある点 (c + t, y) について
(x - c)² + z² = t² となる点（軸からの距離が |t|）。 -/
theorem mem_solid_of_revolution_x_eq_iff (c : ℝ) (D : Set (ℝ × ℝ)) (q : ℝ × ℝ × ℝ) :
    q ∈ {q : ℝ × ℝ × ℝ | ∃ p ∈ D, ∃ θ : ℝ,
        q = (c + (p.1 - c) * cos θ, p.2, (p.1 - c) * sin θ)} ↔
      ∃ t, (c + t, q.2.1) ∈ D ∧ (q.1 - c) ^ 2 + q.2.2 ^ 2 = t ^ 2 := by
  constructor
  · rintro ⟨p, hp, θ, rfl⟩
    refine ⟨p.1 - c, by simpa using hp, ?_⟩
    linear_combination (p.1 - c) ^ 2 * sin_sq_add_cos_sq θ
  · rintro ⟨t, ht, hs⟩
    obtain ⟨θ, h₁, h₂⟩ := exists_polar hs
    exact ⟨(c + t, q.2.1), ht, θ, by ext <;> simp [h₂, ← h₁]⟩

/-- y 軸のまわりの回転体の点：図形 D を y 軸のまわりに1回転してできる立体（D の点 (x, y) を角 θ だけ
回した点 (x cos θ, y, x sin θ) 全体）の点 (x, y, z) は，D 上のある点 (t, y) について x² + z² = t² と
なる点。`mem_solid_of_revolution_x_eq_iff` で c = 0 の場合。 -/
theorem mem_solid_of_revolution_y_iff (D : Set (ℝ × ℝ)) (q : ℝ × ℝ × ℝ) :
    q ∈ {q : ℝ × ℝ × ℝ | ∃ p ∈ D, ∃ θ : ℝ, q = (p.1 * cos θ, p.2, p.1 * sin θ)} ↔
      ∃ t, (t, q.2.1) ∈ D ∧ q.1 ^ 2 + q.2.2 ^ 2 = t ^ 2 := by
  have h := mem_solid_of_revolution_x_eq_iff 0 D q
  simp only [zero_add, sub_zero] at h
  exact h

/-- 2曲線の間の図形を直線 x = c のまわりに回した立体：a ≤ y ≤ b で u(y) ≤ v(y) のとき，
a ≤ y ≤ b で2曲線 x = u(y), x = v(y) の間にある図形を直線 x = c（z = 0）のまわりに1回転してできる
立体は，a ≤ y ≤ b で軸からの距離が max(0, u(y) - c, c - v(y)) 以上 max(v(y) - c, c - u(y)) 以下の
点全体（軸をまたがない断面では中空，またぐ断面では中身が詰まる）。x 軸のまわりの
`solid_of_revolution_Icc_eq` と同じ形。 -/
theorem solid_of_revolution_x_eq_Icc_eq {u v : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (huv : ∀ y ∈ Icc a b, u y ≤ v y) :
    {q : ℝ × ℝ × ℝ | ∃ p ∈ {p : ℝ × ℝ | p.2 ∈ Icc a b ∧ p.1 ∈ Icc (u p.2) (v p.2)},
        ∃ θ : ℝ, q = (c + (p.1 - c) * cos θ, p.2, (p.1 - c) * sin θ)} =
      {q | q.2.1 ∈ Icc a b ∧
        max 0 (max (u q.2.1 - c) (c - v q.2.1)) ^ 2 ≤ (q.1 - c) ^ 2 + q.2.2 ^ 2 ∧
        (q.1 - c) ^ 2 + q.2.2 ^ 2 ≤ max (v q.2.1 - c) (c - u q.2.1) ^ 2} := by
  ext q
  rw [mem_solid_of_revolution_x_eq_iff]
  simp only [mem_ofPred_eq]
  -- 軸からの符号つき距離 t = x - c の範囲は u(y) - c ≤ t ≤ v(y) - c
  have key (y : ℝ) (hy : y ∈ Icc a b) :
      (∃ t ∈ Icc (u y - c) (v y - c), (q.1 - c) ^ 2 + q.2.2 ^ 2 = t ^ 2) ↔
        max 0 (max (u y - c) (c - v y)) ^ 2 ≤ (q.1 - c) ^ 2 + q.2.2 ^ 2 ∧
          (q.1 - c) ^ 2 + q.2.2 ^ 2 ≤ max (v y - c) (c - u y) ^ 2 := by
    have := exists_mem_Icc_sq_eq_iff (by linarith [huv y hy] : u y - c ≤ v y - c)
      (by positivity : 0 ≤ (q.1 - c) ^ 2 + q.2.2 ^ 2)
    rwa [neg_sub, neg_sub] at this
  constructor
  · rintro ⟨t, ⟨hy, ht⟩, hs⟩
    exact ⟨hy, (key _ hy).1 ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hs⟩⟩
  · rintro ⟨hy, h⟩
    obtain ⟨t, ht, hs⟩ := (key _ hy).2 h
    exact ⟨t, ⟨hy, by linarith [ht.1], by linarith [ht.2]⟩, hs⟩

/-- 直線 x = c のまわりの回転体の体積：a ≤ b で，f，g が a ≤ y ≤ b で連続で 0 ≤ g(y) ≤ f(y) のとき，
a ≤ y ≤ b で直線 x = c（z = 0）からの距離が g(y) 以上 f(y) 以下の点全体の体積は
π∫_a^b (f(y)² - g(y)²) dy（`volume_solid_of_revolution_y` を x 軸方向に平行移動したもの）。 -/
theorem volume_solid_of_revolution_x_eq {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (c : ℝ)
    (hab : a ≤ b) (hg₀ : ∀ y ∈ Icc a b, 0 ≤ g y) (hgf : ∀ y ∈ Icc a b, g y ≤ f y) :
    (volume {q : ℝ × ℝ × ℝ | q.2.1 ∈ Icc a b ∧
        g q.2.1 ^ 2 ≤ (q.1 - c) ^ 2 + q.2.2 ^ 2 ∧ (q.1 - c) ^ 2 + q.2.2 ^ 2 ≤ f q.2.1 ^ 2}).toReal =
      π * ∫ y in a..b, (f y ^ 2 - g y ^ 2) :=
  (congrArg ENNReal.toReal (volume_preimage_sub_fst c _)).trans
    (volume_solid_of_revolution_y hf hg hab hg₀ hgf)

/-- 直線 x = c のまわりのバウムクーヘン積分：0 ≤ a ≤ b で，f，g が a ≤ r ≤ b で連続で
g(r) ≤ f(r) のとき，直線 x = c（z = 0）からの距離 r = √((x - c)² + z²) が a ≤ r ≤ b で，
g(r) ≤ y ≤ f(r) である点 (x, y, z) 全体の体積は 2π∫_a^b r(f(r) - g(r)) dr（`volume_shell` を x 軸方向に平行移動したもの）。 -/
theorem volume_shell_x_eq {f g : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hgf : ∀ x ∈ Icc a b, g x ≤ f x) :
    (volume {q : ℝ × ℝ × ℝ | √((q.1 - c) ^ 2 + q.2.2 ^ 2) ∈ Icc a b ∧
        q.2.1 ∈ Icc (g √((q.1 - c) ^ 2 + q.2.2 ^ 2)) (f √((q.1 - c) ^ 2 + q.2.2 ^ 2))}).toReal =
      2 * π * ∫ x in a..b, x * (f x - g x) :=
  (congrArg ENNReal.toReal (volume_preimage_sub_fst c _)).trans (volume_shell hf hg ha hab hgf)

/-- 軸のまわりに対称な立体の体積は，軸を x 軸に移して計算してよい：点 O を通り単位ベクトル u の向きの
直線を軸とし，点 q の軸上の座標と軸からの距離の組が D に入る点全体の体積は，x 軸を軸として同じ条件で
定まる立体の体積に等しい。 -/
theorem volume_axis_eq {O u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (D : Set (ℝ × ℝ)) :
    volume {q : EuclideanSpace ℝ (Fin 3) |
        (⟪u, q - O⟫, dist q (O + ⟪u, q - O⟫ • u)) ∈ D} =
      volume {q : ℝ × ℝ × ℝ | (q.1, √(q.2.1 ^ 2 + q.2.2 ^ 2)) ∈ D} := by
  -- x 軸の向きの単位ベクトル e₀ を u に移す鏡映 R。
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = ‖u‖ := by simp [e₀, hu]
  set R := Submodule.reflection (ℝ ∙ (e₀ - u))ᗮ
  have hRe : R e₀ = u := Submodule.reflection_sub he₀
  have ht (p : EuclideanSpace ℝ (Fin 3)) : ⟪u, O + R p - O⟫ = p 0 := by
    rw [add_sub_cancel_left, ← hRe, LinearIsometryEquiv.inner_map_map,
      EuclideanSpace.inner_single_left]
    simp
  have hd (p : EuclideanSpace ℝ (Fin 3)) : dist (O + R p) (O + p 0 • u) = ‖p - p 0 • e₀‖ := by
    rw [dist_add_left, dist_eq_norm, ← hRe, ← LinearIsometryEquiv.map_smul,
      ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  -- 平行移動と鏡映で軸を x 軸に移す。
  set T := {q : EuclideanSpace ℝ (Fin 3) | (⟪u, q - O⟫, dist q (O + ⟪u, q - O⟫ • u)) ∈ D}
  have hpre : (fun p ↦ R p) ⁻¹' ((fun p ↦ O + p) ⁻¹' T) = {p | (p 0, ‖p - p 0 • e₀‖) ∈ D} := by
    ext p
    simp only [T, mem_preimage, mem_ofPred_eq, ht, hd]
  rw [← measure_preimage_add volume O T,
    ← (R.measurePreserving).measure_preimage_emb R.toHomeomorph.measurableEmbedding, hpre,
    ← volume_preimage_toLp_fin_three]
  congr 1
  ext q
  have hn : ‖(!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)) - q.1 • e₀‖ =
      √(q.2.1 ^ 2 + q.2.2 ^ 2) := by
    rw [norm_eq_fin_three]
    simp [e₀]
  simp only [mem_preimage, mem_ofPred_eq, Matrix.cons_val_zero, hn]

/-- 斜めの軸のまわりの回転体の体積：点 O を通り単位ベクトル u の向きの直線を軸 l とし，
点 q から l へ下ろした垂線の足を H = O + t u（t = ⟪u, q - O⟫ は l 上の座標 OH）とする。
a ≤ b で，f，g が a ≤ t ≤ b で連続で 0 ≤ g(t) ≤ f(t) のとき，a ≤ t ≤ b で l からの距離 qH が g(t) 以上
f(t) 以下の点全体（l を含む平面上で l からの距離が g(t) 以上 f(t) 以下の領域を l のまわりに
1回転してできる立体）の体積は π∫_a^b (f(t)² - g(t)²) dt。 -/
theorem volume_solid_of_revolution_axis {O u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    {f g : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hab : a ≤ b) (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t) (hgf : ∀ t ∈ Icc a b, g t ≤ f t) :
    (volume {q : EuclideanSpace ℝ (Fin 3) | ⟪u, q - O⟫ ∈ Icc a b ∧
        g ⟪u, q - O⟫ ≤ dist q (O + ⟪u, q - O⟫ • u) ∧
        dist q (O + ⟪u, q - O⟫ • u) ≤ f ⟪u, q - O⟫}).toReal =
      π * ∫ t in a..b, (f t ^ 2 - g t ^ 2) := by
  -- 軸を x 軸に移すと `volume_solid_of_revolution` の形になる。
  rw [← volume_solid_of_revolution hf hg hab hg₀ hgf]
  refine congrArg ENNReal.toReal
    ((volume_axis_eq hu {p | p.1 ∈ Icc a b ∧ g p.1 ≤ p.2 ∧ p.2 ≤ f p.1}).trans ?_)
  congr 1
  ext q
  refine and_congr_right fun hq ↦ ?_
  have hs : 0 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 := by positivity
  exact and_congr (le_sqrt (hg₀ _ hq) hs) (sqrt_le_left ((hg₀ _ hq).trans (hgf _ hq)))

/-- 斜回転体の公式：点 O を通り単位ベクトル u の向きの直線を軸 l とする。曲線上の点 P(x)
（a ≤ x ≤ b）から l へ下ろした垂線の足を H(x) とし，OH = φ(x)（l 上の座標），PH = r(x) とする。
φ が狭義単調増加で微分可能，r ≥ 0 のとき，曲線と l の間の部分（線分 PH の全体）を l のまわりに
1回転してできる立体（l 上の座標が φ(x) で l からの距離が r(x) 以下の点全体）の体積は
π∫_a^b r(x)² φ'(x) dx（π∫ PH² d(OH)）。
斜めの軸のまわりの回転体の体積（`volume_solid_of_revolution_axis`）で g = 0 とし，
t = φ(x) と置換した場合。 -/
theorem volume_solid_of_revolution_axis_param {O u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    {φ φ' r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hφ' : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x) (hφ'c : ContinuousOn φ' (Icc a b))
    (hmono : StrictMonoOn φ (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hr₀ : ∀ x ∈ Icc a b, 0 ≤ r x) :
    (volume {q : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ Icc a b, ⟪u, q - O⟫ = φ x ∧
        dist q (O + ⟪u, q - O⟫ • u) ≤ r x}).toReal =
      π * ∫ x in a..b, r x ^ 2 * φ' x := by
  -- 曲線を l 上の座標 t の関数 F で表す：F(φ(x)) = r(x)。
  obtain ⟨F, hFc, hF⟩ := exists_continuous_comp_eq_of_strictMonoOn hab hr hφ hmono
  -- l 上の座標 t は φ(a) から φ(b) までを動く（中間値の定理）。
  have himg (t : ℝ) : t ∈ Icc (φ a) (φ b) ↔ ∃ x ∈ Icc a b, φ x = t := by
    constructor
    · intro ht
      exact intermediate_value_Icc hab hφ ht
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hmono.monotoneOn ⟨le_rfl, hab⟩ hx hx.1, hmono.monotoneOn hx ⟨hab, le_rfl⟩ hx.2⟩
  have hF₀ : ∀ t ∈ Icc (φ a) (φ b), (0 : ℝ) ≤ F t := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := (himg t).1 ht
    rw [hF x hx]
    exact hr₀ x hx
  have hset : {q : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ Icc a b, ⟪u, q - O⟫ = φ x ∧
      dist q (O + ⟪u, q - O⟫ • u) ≤ r x} =
      {q | ⟪u, q - O⟫ ∈ Icc (φ a) (φ b) ∧
        (fun _ ↦ (0 : ℝ)) ⟪u, q - O⟫ ≤ dist q (O + ⟪u, q - O⟫ • u) ∧
        dist q (O + ⟪u, q - O⟫ • u) ≤ F ⟪u, q - O⟫} := by
    ext q
    constructor
    · rintro ⟨x, hx, ht, hd⟩
      exact ⟨(himg _).2 ⟨x, hx, ht.symm⟩, dist_nonneg, hd.trans_eq (by rw [ht, hF x hx])⟩
    · rintro ⟨ht, -, hd⟩
      obtain ⟨x, hx, hxt⟩ := (himg _).1 ht
      refine ⟨x, hx, hxt.symm, ?_⟩
      rw [← hF x hx, hxt]
      exact hd
  have hφab : φ a ≤ φ b := hmono.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  rw [hset, volume_solid_of_revolution_axis hu hFc.continuousOn continuousOn_const hφab
    (fun _ _ ↦ le_rfl) hF₀]
  congr 1
  -- t = φ(x) と置換する。
  rw [← intervalIntegral.integral_comp_mul_deriv'' (f := φ) (f' := φ')
    (g := fun t ↦ F t ^ 2 - (0 : ℝ) ^ 2)]
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    simp only [Function.comp_apply, hF x hx]
    ring
  · rwa [uIcc_of_le hab]
  · intro x hx
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact (hφ' x hx).hasDerivWithinAt
  · rwa [uIcc_of_le hab]
  · exact (by fun_prop : Continuous fun t ↦ F t ^ 2 - (0 : ℝ) ^ 2).continuousOn

/-! ### 斜めの軸のまわりの回転 -/

/-- 点を軸のまわりに1回転してできる円：点 X から軸（向き u の直線）に下ろした垂線の足を H とし，n を
軸にも XH にも垂直な単位ベクトルとする。X を軸のまわりに角 θ だけ回転した点
H + cos θ · HX→ + sin θ · |HX| n の全体は，H を通り軸に垂直な平面上の，H を中心とし X を通る円周。 -/
theorem exists_rotate_eq_iff {u n H X q : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hn : ‖n‖ = 1)
    (hnu : ⟪n, u⟫ = 0) (hXu : ⟪X - H, u⟫ = 0) (hXn : ⟪X - H, n⟫ = 0) :
    (∃ θ : ℝ, q = H + cos θ • (X - H) + (sin θ * dist X H) • n) ↔
      ⟪q - H, u⟫ = 0 ∧ dist q H = dist X H := by
  constructor
  · rintro ⟨θ, rfl⟩
    have hq : H + cos θ • (X - H) + (sin θ * dist X H) • n - H =
        cos θ • (X - H) + (sin θ * dist X H) • n := by abel
    refine ⟨?_, ?_⟩
    · rw [hq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hXu, hnu]
      ring
    · -- HX→ ⊥ n より，回転した点と H の距離の2乗は |HX|²(cos²θ + sin²θ)
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm _ H, hq, norm_add_sq_real,
        real_inner_smul_left, real_inner_smul_right, hXn, norm_smul, norm_smul, hn, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_one, sq_abs, ← dist_eq_norm]
      linear_combination dist X H ^ 2 * sin_sq_add_cos_sq θ
  · rintro ⟨hqu, hd⟩
    rcases eq_or_ne X H with rfl | hXH
    · -- X が軸上にあるとき，回転しても動かない
      rw [dist_self, dist_eq_zero] at hd
      exact ⟨0, by simp [hd]⟩
    set r := dist X H with hr
    have hr₀ : 0 < r := dist_pos.2 hXH
    have hr' : ‖X - H‖ = r := (dist_eq_norm X H).symm
    have hu₀ : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    -- HX→，n，u の向きの単位ベクトルは正規直交基底
    have ho : Orthonormal ℝ ![r⁻¹ • (X - H), n, ‖u‖⁻¹ • u] := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i
        · simp [norm_smul, hr', hr₀.ne', abs_of_pos hr₀]
        · exact hn
        · simp [norm_smul, hu₀]
      · fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | simp [real_inner_smul_left, real_inner_smul_right, hXn, hXu, hnu,
              real_inner_comm (X - H), real_inner_comm n u]
    let b := (basisOfOrthonormalOfCardEqFinrank ho (by simp)).toOrthonormalBasis (by simpa using ho)
    have hb : ⇑b = ![r⁻¹ • (X - H), n, ‖u‖⁻¹ • u] := by simp [b]
    -- Hq→ ⊥ u だから Hq→ = x (HX→/|HX|) + y n，x² + y² = |Hq|² = |HX|²
    have hqs := b.sum_repr' (q - H)
    have hqn := b.sum_sq_inner_right (q - H)
    have hqu' : ⟪‖u‖⁻¹ • u, q - H⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_comm, hqu, mul_zero]
    rw [Fin.sum_univ_three, hb] at hqs hqn
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hqu', zero_smul,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hqs hqn
    rw [← dist_eq_norm, hd] at hqn
    obtain ⟨θ, hx, hy⟩ := exists_polar hqn
    refine ⟨θ, ?_⟩
    rw [hx, hy, smul_smul, show r * cos θ * r⁻¹ = cos θ by field_simp, mul_comm r] at hqs
    rw [add_assoc, hqs, add_sub_cancel]

/-- 斜軸回転体の点の言い換え：xy 平面上で，点 O を通り単位ベクトル (a, b) の向きの直線を軸 L とする。
xy 平面上の図形 D を L のまわりに1回転してできる立体（D の点 p から L に下ろした垂線の足を H とし，p を
L のまわりに角 θ だけ回転した点 H + cos θ · Hp→ + sin θ · |Hp| (0, 0, 1) の全体）は，O を原点とする L 上の
座標を t，L からの距離を d として，L 上の座標が t で L からの符号つきの距離が w の平面の点
O + t(a, b) + w(-b, a) が D に入り，d = |w| となる w がある点の全体。体積は，これを
`volume_solid_of_revolution_axis`・`volume_solid_of_revolution_axis_param` の形に直して求める。
D の各点に `exists_rotate_eq_iff` を使ったもの（u = (a, b, 0)，n = (0, 0, 1) の場合）。 -/
theorem rotate_plane_eq {O : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : ∀ X, X ∈ L ↔ b * (X 0 - O 0) = a * (X 1 - O 1))
    (D : Set (EuclideanSpace ℝ (Fin 2))) :
    {q : EuclideanSpace ℝ (Fin 3) | ∃ p ∈ D, ∃ H, (H ∈ L ∧ ∀ Y ∈ L, ⟪p - H, Y - H⟫ = 0) ∧ ∃ θ : ℝ,
      q = !₂[H 0, H 1, 0] + cos θ • (!₂[p 0, p 1, 0] - !₂[H 0, H 1, 0]) +
        (sin θ * dist p H) • !₂[0, 0, 1]} =
      {q | ∃ w : ℝ, !₂[O 0 + ⟪!₂[a, b, 0], q - !₂[O 0, O 1, 0]⟫ * a - w * b,
          O 1 + ⟪!₂[a, b, 0], q - !₂[O 0, O 1, 0]⟫ * b + w * a] ∈ D ∧
        dist q (!₂[O 0, O 1, 0] + ⟪!₂[a, b, 0], q - !₂[O 0, O 1, 0]⟫ • !₂[a, b, 0]) = |w|} := by
  have hu : (!₂[a, b, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have h₀ : a = 0 := by simpa using congrArg (· 0) h
    have h₁ : b = 0 := by simpa using congrArg (· 1) h
    simp [h₀, h₁] at hab
  -- Hp→ ⊥ (a, b) のとき，p を L のまわりに回転した点の全体は，H を中心とし L に垂直な円周
  have hrot (p H : EuclideanSpace ℝ (Fin 2)) (h : (p 0 - H 0) * a + (p 1 - H 1) * b = 0)
      (q : EuclideanSpace ℝ (Fin 3)) :
      (∃ θ : ℝ, q = !₂[H 0, H 1, 0] + cos θ • (!₂[p 0, p 1, 0] - !₂[H 0, H 1, 0]) +
        (sin θ * dist p H) • !₂[0, 0, 1]) ↔
        ⟪q - !₂[H 0, H 1, 0], !₂[a, b, 0]⟫ = 0 ∧ dist q !₂[H 0, H 1, 0] = dist p H := by
    have hd : dist p H =
        dist (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[H 0, H 1, 0] := by
      rw [vec_dist_fin_three, sub_self, zero_pow two_ne_zero, add_zero, ← dist_sq_eq_fin_two,
        sqrt_sq dist_nonneg]
    rw [hd]
    refine exists_rotate_eq_iff hu (by simp [norm_eq_fin_three]) (by simp [inner_eq_fin_three]) ?_
      (by simp [inner_eq_fin_three])
    simpa [inner_eq_fin_three] using h
  ext q
  constructor
  · rintro ⟨p, hp, H, ⟨hH, hperp⟩, hq⟩
    -- L 上の点 H + (a, b) をとると，(p - H)·(a, b) = 0
    have h := hperp (H + !₂[a, b]) ((hL _).2 (by
      have := (hL H).1 hH
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination this))
    simp only [inner_eq_fin_two, add_sub_cancel_left, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    rw [hL] at hH
    obtain ⟨hq₁, hq₂⟩ := (hrot p H h q).1 hq
    -- q の L 上の座標 t は H の座標に等しい
    have ht : ⟪!₂[a, b, 0], q - !₂[O 0, O 1, 0]⟫ = (H 0 - O 0) * a + (H 1 - O 1) * b := by
      simp only [inner_eq_fin_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hq₁ ⊢
      linear_combination hq₁
    have h₀ : O 0 + ((H 0 - O 0) * a + (H 1 - O 1) * b) * a = H 0 := by
      linear_combination (H 0 - O 0) * hab - b * hH
    have h₁ : O 1 + ((H 0 - O 0) * a + (H 1 - O 1) * b) * b = H 1 := by
      linear_combination (H 1 - O 1) * hab + a * hH
    refine ⟨(p 1 - H 1) * a - (p 0 - H 0) * b, ?_, ?_⟩
    · rw [ht, h₀, h₁]
      convert hp using 1
      refine (eq_vec_iff_fin_two.2 ⟨?_, ?_⟩).symm
      · linear_combination a * h - (p 0 - H 0) * hab
      · linear_combination b * h - (p 1 - H 1) * hab
    · rw [ht, vec_smul_fin_three, vec_add_fin_three, h₀, h₁, mul_zero, add_zero, hq₂,
        ← sq_eq_sq₀ dist_nonneg (abs_nonneg _), sq_abs, dist_sq_eq_fin_two]
      linear_combination ((p 0 - H 0) * a + (p 1 - H 1) * b) * h -
        ((p 0 - H 0) ^ 2 + (p 1 - H 1) ^ 2) * hab
  · rintro ⟨w, hw, hd⟩
    set t := ⟪!₂[a, b, 0], q - !₂[O 0, O 1, 0]⟫ with ht
    -- 回転する前の点 p = O + t(a, b) + w(-b, a)，垂線の足 H = O + t(a, b)
    refine ⟨_, hw, !₂[O 0 + t * a, O 1 + t * b], ⟨(hL _).2 ?_, fun Y hY ↦ ?_⟩, (hrot _ _ ?_ q).2 ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · rw [hL] at hY
      simp only [inner_eq_fin_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination -w * hY
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · constructor
      · simp only [inner_eq_fin_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Matrix.cons_val_fin_one] at ht ⊢
        linear_combination -ht - t * hab
      · rw [vec_smul_fin_three, vec_add_fin_three, mul_zero, add_zero] at hd
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hd, vec_dist_fin_two, ← sqrt_sq_eq_abs]
        congr 1
        linear_combination -w ^ 2 * hab

/-! ### 三角形の回転体 -/

/-- 円錐の側面（傘）を軸に垂直な円板に直しても体積は変わらない：各点を軸（x 軸）の向きに，軸からの
距離の c 倍だけずらす変換 (t, y, z) ↦ (t + c√(y² + z²), y, z) は体積を保つ（傘型分割
`volume_umbrella` で使う）。 -/
private theorem volume_preserving_flatten (c : ℝ) :
    MeasurePreserving
      (fun q : ℝ × ℝ × ℝ ↦ (q.1 + c * √(q.2.1 ^ 2 + q.2.2 ^ 2), q.2)) volume volume := by
  have h : MeasurePreserving
      (fun p : (ℝ × ℝ) × ℝ ↦ (p.1, p.2 + c * √(p.1.1 ^ 2 + p.1.2 ^ 2)))
      ((volume : Measure (ℝ × ℝ)).prod volume) ((volume : Measure (ℝ × ℝ)).prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun (w : ℝ × ℝ) t ↦ t + c * √(w.1 ^ 2 + w.2 ^ 2))
      (Continuous.measurable (by fun_prop))
      (Filter.Eventually.of_forall fun w ↦ map_add_right_eq_self volume _)
  exact (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap

/-- 傘型分割：直線 l: y = mx + k と x 軸のなす角を θ（cos θ = 1/√(1 + m²)）とする。a ≤ x ≤ b で曲線
y = f(x) が l の片側にある（共有点をもってもよい）とき，a ≤ x ≤ b で曲線と l の間にある図形を l の
まわりに1回転してできる立体の体積は π cos θ ∫_a^b (f(x) - (mx + k))² dx。
図形を y 軸に平行な線分に分けると，長さ h の線分を l のまわりに回転した図形は，母線の長さが h，底面の
半径が h cos θ の円錐の側面（傘）で，面積は πh² cos θ であることによる。
立体は，図形の点 p から l へ下ろした垂線の足を H とし，p を l のまわりに回転した点の全体で表す
（`rotate_plane_eq` の形）。 -/
theorem volume_umbrella {f : ℝ → ℝ} {a b m k : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : (∀ x ∈ Icc a b, m * x + k ≤ f x) ∨ ∀ x ∈ Icc a b, f x ≤ m * x + k)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : L = {X | X 1 = m * X 0 + k}) :
    (volume {q : EuclideanSpace ℝ (Fin 3) |
      ∃ p ∈ {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a b ∧ p 1 ∈ uIcc (m * p 0 + k) (f (p 0))},
      ∃ H, (H ∈ L ∧ ∀ Y ∈ L, ⟪p - H, Y - H⟫ = 0) ∧ ∃ θ : ℝ,
        q = !₂[H 0, H 1, 0] + cos θ • (!₂[p 0, p 1, 0] - !₂[H 0, H 1, 0]) +
          (sin θ * dist p H) • !₂[0, 0, 1]}).toReal =
      π * (1 / √(1 + m ^ 2)) * ∫ x in a..b, (f x - (m * x + k)) ^ 2 := by
  set s := √(1 + m ^ 2) with hs_def
  have hs₀ : 0 < s := by positivity
  have hs : s ^ 2 = 1 + m ^ 2 := sq_sqrt (by positivity)
  -- 曲線が l の上側なら ε = 1，下側なら ε = -1 とすると，縦の差は ε(f(x) - (mx + k)) ≥ 0
  obtain ⟨ε, hε, hg₀⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x ∈ Icc a b, 0 ≤ ε * (f x - (m * x + k)) := by
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, fun x hx ↦ by linarith [h x hx]⟩
    · exact ⟨-1, Or.inr rfl, fun x hx ↦ by linarith [h x hx]⟩
  have hε₂ : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  set g : ℝ → ℝ := fun x ↦ ε * (f x - (m * x + k)) with hg
  -- l 上の座標が t，l からの符号つきの距離が w の点は x = (t - mw)/s で，縦の差は sw
  have hmem (t w : ℝ) : (!₂[0 + t * (1 / s) - w * (m / s), k + t * (m / s) + w * (1 / s)] :
      EuclideanSpace ℝ (Fin 2)) ∈ {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Icc a b ∧ p 1 ∈ uIcc (m * p 0 + k) (f (p 0))} ↔
      (t - m * w) / s ∈ Icc a b ∧ 0 ≤ ε * w ∧ ε * w * s ≤ g ((t - m * w) / s) := by
    have hx : 0 + t * (1 / s) - w * (m / s) = (t - m * w) / s := by ring
    have hy : k + t * (m / s) + w * (1 / s) = m * ((t - m * w) / s) + k + w * s := by
      field_simp
      linear_combination -w * hs
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hx, hy]
    refine and_congr_right fun hxab ↦ ?_
    have h₀ := hg₀ _ hxab
    set x := (t - m * w) / s
    rcases hε with rfl | rfl
    · rw [uIcc_of_le (by linarith), mem_Icc, one_mul, hg]
      exact and_congr (by rw [le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_right hs₀])
        (by constructor <;> intro <;> linarith)
    · rw [uIcc_of_ge (by linarith), mem_Icc, and_comm, hg]
      have hw : w * s ≤ 0 ↔ w ≤ 0 := ⟨fun h ↦ nonpos_of_mul_nonpos_left h hs₀,
        fun h ↦ mul_nonpos_of_nonpos_of_nonneg h hs₀.le⟩
      exact and_congr (by rw [add_le_iff_nonpos_right, neg_one_mul, neg_nonneg, hw])
        (by constructor <;> intro <;> linarith)
  -- 立体は，x = (t - εmd)/s が a ≤ x ≤ b にあって sd ≤ g(x) となる点（d は l からの距離）の全体
  have hsolid := rotate_plane_eq (O := !₂[0, k]) (a := 1 / s) (b := m / s) (L := L)
    (by rw [div_pow, div_pow, hs]; field_simp) (fun X ↦ by
      simp only [hL, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_zero, div_mul_eq_mul_div, div_left_inj₀ hs₀.ne', one_mul]
      constructor <;> intro <;> linarith)
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a b ∧ p 1 ∈ uIcc (m * p 0 + k) (f (p 0))}
  have hset (t d : ℝ) (hd : 0 ≤ d) : (∃ w : ℝ,
      ((t - m * w) / s ∈ Icc a b ∧ 0 ≤ ε * w ∧ ε * w * s ≤ g ((t - m * w) / s)) ∧ d = |w|) ↔
      (t + -(ε * m) * d) / s ∈ Icc a b ∧ d * s ≤ g ((t + -(ε * m) * d) / s) := by
    have e : t - m * (ε * d) = t + -(ε * m) * d := by ring
    have e' : ε * (ε * d) = d := by rw [← mul_assoc, ← sq, hε₂, one_mul]
    constructor
    · rintro ⟨w, ⟨hx, hw, hle⟩, hdw⟩
      obtain rfl : w = ε * d := by
        rw [hdw]
        rcases hε with rfl | rfl
        · rw [abs_of_nonneg (by linarith), one_mul]
        · rw [abs_of_nonpos (by linarith)]
          ring
      rw [e] at hx hle
      rw [e'] at hle
      exact ⟨hx, hle⟩
    · rintro ⟨hx, hle⟩
      refine ⟨ε * d, ?_, ?_⟩
      · rw [e, e']
        exact ⟨hx, hd, hle⟩
      · rw [abs_mul, abs_of_nonneg hd]
        rcases hε with rfl | rfl <;> simp
  have hu : ‖(!₂[1 / s, m / s, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm_eq_fin_three, sqrt_eq_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow, hs]
    field_simp
    ring
  set F : ℝ → ℝ := fun T ↦ g (T / s) / s with hF
  have hmaps {T : ℝ} : T / s ∈ Icc a b ↔ T ∈ Icc (a * s) (b * s) := by
    rw [mem_Icc, mem_Icc, le_div_iff₀ hs₀, div_le_iff₀ hs₀]
  have hgc : ContinuousOn g (Icc a b) := by fun_prop
  have hFc : ContinuousOn F (Icc (a * s) (b * s)) :=
    (hgc.comp (by fun_prop) fun T hT ↦ hmaps.2 hT).div_const s
  have hF₀ : ∀ T ∈ Icc (a * s) (b * s), 0 ≤ F T := fun T hT ↦
    div_nonneg (hg₀ _ (hmaps.2 hT)) hs₀.le
  -- 傘を軸に垂直な円板に直すと，半径 g(T/s)/s の円板を重ねた回転体になる
  have hvol : volume {q : EuclideanSpace ℝ (Fin 3) |
      ∃ p ∈ {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a b ∧ p 1 ∈ uIcc (m * p 0 + k) (f (p 0))},
      ∃ H, (H ∈ L ∧ ∀ Y ∈ L, ⟪p - H, Y - H⟫ = 0) ∧ ∃ θ : ℝ,
        q = !₂[H 0, H 1, 0] + cos θ • (!₂[p 0, p 1, 0] - !₂[H 0, H 1, 0]) +
          (sin θ * dist p H) • !₂[0, 0, 1]} =
      volume {q : ℝ × ℝ × ℝ | q.1 ∈ Icc (a * s) (b * s) ∧
        (fun _ ↦ (0 : ℝ)) q.1 ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧
          q.2.1 ^ 2 + q.2.2 ^ 2 ≤ F q.1 ^ 2} := by
    rw [hsolid, ← (volume_preserving_flatten (-(ε * m))).measure_preimage
      (measurableSet_solid_of_revolution hFc continuousOn_const).nullMeasurableSet]
    refine Eq.trans ?_ ((volume_axis_eq (O := !₂[0, k, 0]) hu
      {p | (p.1 + -(ε * m) * p.2) / s ∈ Icc a b ∧
        p.2 * s ≤ g ((p.1 + -(ε * m) * p.2) / s)}).trans ?_)
    · congr 1
      ext q
      exact (exists_congr fun w ↦ and_congr_left fun _ ↦ hmem _ w).trans (hset _ _ dist_nonneg)
    · congr 1
      ext q
      simp only [mem_preimage, mem_ofPred_eq, hmaps]
      refine and_congr_right fun hT ↦ ?_
      rw [← sqrt_le_left (hF₀ _ hT), hF, le_div_iff₀ hs₀]
      exact ⟨fun h ↦ ⟨(zero_pow two_ne_zero).trans_le (by positivity), h⟩, fun h ↦ h.2⟩
  rw [hvol, volume_solid_of_revolution hFc continuousOn_const
    (mul_le_mul_of_nonneg_right hab hs₀.le) (fun _ _ ↦ le_rfl) hF₀]
  -- T = sx と置換する
  have hint (T : ℝ) : F T ^ 2 - (0 : ℝ) ^ 2 =
      (fun x ↦ 1 / s ^ 2 * (f x - (m * x + k)) ^ 2) (T / s) := by
    simp only [hF, hg]
    rw [div_pow, mul_pow, hε₂]
    ring
  simp only [hint]
  rw [intervalIntegral.integral_comp_div (fun x ↦ 1 / s ^ 2 * (f x - (m * x + k)) ^ 2) hs₀.ne',
    mul_div_cancel_right₀ _ hs₀.ne', mul_div_cancel_right₀ _ hs₀.ne',
    intervalIntegral.integral_const_mul, smul_eq_mul]
  field_simp

/-- 三角形 ABP を1辺 BP を含む直線のまわりに1回転してできる立体を，軸上の座標と軸からの距離で表す：
直線 BP 上に B を原点とし P の座標が p となる座標 x をとり（u は P の向きの単位ベクトル），A から直線
BP に下ろした垂線の足の座標を m，垂線の長さを h とする。座標 x の平面による三角形の断面は，直線 BP
からの距離 d が dm ≤ hx，d(p - m) ≤ h(p - x) を満たす部分（直線 AB と直線 AP の間）だから，立体は
直線 BP からの距離がこれを満たす点全体。 -/
theorem triangle_revolution_eq {A B P u : EuclideanSpace ℝ (Fin 3)} {m h p : ℝ} (hu : ‖u‖ = 1)
    (hh : 0 < h) (hp : 0 < p) (hP : P - B = p • u) (hm : inner ℝ u (A - B) = m)
    (hd : ‖A - B - m • u‖ = h) :
    {Q | ∃ X ∈ convexHull ℝ {A, B, P}, ∃ H ∈ line[ℝ, B, P],
      inner ℝ (X - H) (P - B) = 0 ∧ inner ℝ (Q - H) (P - B) = 0 ∧ dist Q H = dist X H} =
      {Q | dist Q (B + inner ℝ u (Q - B) • u) * m ≤ h * inner ℝ u (Q - B) ∧
        dist Q (B + inner ℝ u (Q - B) • u) * (p - m) ≤ h * (p - inner ℝ u (Q - B))} := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  -- 直線 BC 上の点 H が X から下ろした垂線の足 ⟺ H = B + ⟨u, X - B⟩u。
  have hfoot (X H : EuclideanSpace ℝ (Fin 3)) (hH : H ∈ line[ℝ, B, P])
      (hX : inner ℝ (X - H) (P - B) = 0) :
      H = B + inner ℝ u (X - B) • u := by
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hH
    rw [AffineMap.lineMap_apply_module', hP, real_inner_smul_right, mul_eq_zero,
      or_iff_right hp.ne', real_inner_comm,
      show X - (r • p • u + B) = X - B - (r * p) • u by module, inner_sub_right,
      real_inner_smul_right, huu, mul_one, sub_eq_zero] at hX
    rw [AffineMap.lineMap_apply_module', hP, hX]
    module
  have hperp (X : EuclideanSpace ℝ (Fin 3)) :
      inner ℝ (X - (B + inner ℝ u (X - B) • u)) (P - B) = 0 := by
    rw [hP, real_inner_smul_right, real_inner_comm,
      show X - (B + inner ℝ u (X - B) • u) = X - B - inner ℝ u (X - B) • u by module,
      inner_sub_right, real_inner_smul_right, huu, mul_one, sub_self, mul_zero]
  have hline (x : ℝ) : B + x • u ∈ line[ℝ, B, P] := by
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨x / p, ?_⟩
    rw [AffineMap.lineMap_apply_module', hP, smul_smul, div_mul_cancel₀ _ hp.ne', add_comm]
  -- △ABP の点 X = B + α BA→ + β BP→ の座標は αm + βp，直線 BP からの距離は αh。
  have hx (α β : ℝ) : inner ℝ u (B + α • (A - B) + β • (P - B) - B) = α * m + β * p := by
    rw [hP, show B + α • (A - B) + β • p • u - B = α • (A - B) + (β * p) • u by module,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hm, huu, mul_one]
  have hdist {α : ℝ} (β : ℝ) (hα : 0 ≤ α) :
      dist (B + α • (A - B) + β • (P - B)) (B + (α * m + β * p) • u) = α * h := by
    rw [dist_eq_norm, hP, show B + α • (A - B) + β • p • u - (B + (α * m + β * p) • u) =
      α • (A - B - m • u) by module, norm_smul, hd, Real.norm_of_nonneg hα]
  ext Q
  simp only [mem_ofPred_eq, insert_comm A B {P}, mem_convexHull_triangle_iff]
  set x := inner ℝ u (Q - B) with hxQ
  constructor
  · rintro ⟨X, ⟨α, β, hα, hβ, hαβ, rfl⟩, H, hH, hXH, hQH, hQX⟩
    have hH1 := hfoot _ _ hH hXH
    have hH2 := hfoot _ _ hH hQH
    have hxx := hx α β
    rw [hx] at hH1
    have hxe : x = α * m + β * p := by
      have h1 : (x - (α * m + β * p)) • u = 0 := by
        linear_combination (norm := module) hH1 - hH2
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp at hu
      exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hu0)
    rw [← hH2, hQX, hH1, hdist β hα, hxe]
    have h1 : 0 ≤ h * (β * p) := by positivity
    have h2 : 0 ≤ h * ((1 - α - β) * p) := by
      have : 0 ≤ 1 - α - β := by linarith
      positivity
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    set d := dist Q (B + x • u) with hdQ
    have hαm : d / h * m + (x - d / h * m) / p * p = x := by
      rw [div_mul_cancel₀ _ hp.ne']
      ring
    have hd0 : 0 ≤ d / h := div_nonneg dist_nonneg hh.le
    refine ⟨B + (d / h) • (A - B) + ((x - d / h * m) / p) • (P - B),
      ⟨d / h, (x - d / h * m) / p, hd0, ?_, ?_, rfl⟩, B + x • u, hline x, ?_, hperp Q, ?_⟩
    · refine div_nonneg ?_ hp.le
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hh, mul_comm x]
      exact h1
    · rw [← le_sub_iff_add_le', div_le_iff₀ hp, ← sub_nonneg]
      have : (1 - d / h) * p - (x - d / h * m) = (h * (p - x) - d * (p - m)) / h := by
        field_simp
        ring
      rw [this]
      exact div_nonneg (by linarith) hh.le
    · have := hperp (B + (d / h) • (A - B) + ((x - d / h * m) / p) • (P - B))
      rwa [hx, hαm] at this
    · have := hdist ((x - d / h * m) / p) hd0
      rw [hαm, div_mul_cancel₀ _ hh.ne'] at this
      exact this.symm

/-- 三角形を1辺のまわりに1回転してできる立体の体積（軸上の座標による形）：軸からの距離 d と軸上の
座標 x が dm ≤ hx，d(p - m) ≤ h(p - x) を満たす点全体の体積は πh²p/3。軸からの距離が r（0 ≤ r ≤ h）の
円筒面による切り口の，軸に平行な長さは，垂線の足の座標 m によらず p(1 - r/h) だから，体積は
2π∫_0^h r·p(1 - r/h) dr（バウムクーヘン積分）。 -/
private theorem volume_triangle_revolution_axis {B u : EuclideanSpace ℝ (Fin 3)} {m h p : ℝ}
    (hu : ‖u‖ = 1) (hh : 0 < h) (hp : 0 < p) :
    (volume {Q | dist Q (B + inner ℝ u (Q - B) • u) * m ≤ h * inner ℝ u (Q - B) ∧
      dist Q (B + inner ℝ u (Q - B) • u) * (p - m) ≤ h * (p - inner ℝ u (Q - B))}).toReal =
      π * h ^ 2 * p / 3 := by
  set S := {Q | dist Q (B + inner ℝ u (Q - B) • u) * m ≤ h * inner ℝ u (Q - B) ∧
    dist Q (B + inner ℝ u (Q - B) • u) * (p - m) ≤ h * (p - inner ℝ u (Q - B))}
  -- 平行移動と鏡映で直線 BP を y 軸に移す。
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he : ‖e‖ = ‖u‖ := by simp [e, hu]
  set R := Submodule.reflection (ℝ ∙ (e - u))ᗮ
  have hRe : R e = u := Submodule.reflection_sub he
  have hx (q : EuclideanSpace ℝ (Fin 3)) : inner ℝ u (B + R q - B) = q 1 := by
    rw [add_sub_cancel_left, ← hRe, LinearIsometryEquiv.inner_map_map,
      EuclideanSpace.inner_single_left]
    simp
  have hd (q : EuclideanSpace ℝ (Fin 3)) : dist (B + R q) (B + q 1 • u) = √(q 0 ^ 2 + q 2 ^ 2) := by
    rw [dist_add_left, dist_eq_norm, ← hRe, ← LinearIsometryEquiv.map_smul,
      ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    simp [e]
  have hvol : volume S = volume
      ((fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
      ((fun q ↦ R q) ⁻¹' ((fun q ↦ B + q) ⁻¹' S))) := by
    rw [volume_preimage_toLp_fin_three,
      R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding,
      measure_preimage_add]
  have hset : (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
      ((fun q ↦ R q) ⁻¹' ((fun q ↦ B + q) ⁻¹' S)) =
      {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc 0 h ∧
        q.2.1 ∈ Icc ((fun r ↦ r * m / h) √(q.1 ^ 2 + q.2.2 ^ 2))
          ((fun r ↦ p - r * (p - m) / h) √(q.1 ^ 2 + q.2.2 ^ 2))} := by
    ext q
    have hdq := hd !₂[q.1, q.2.1, q.2.2]
    simp only [Matrix.cons_val] at hdq
    simp only [S, mem_preimage, mem_ofPred_eq, hx, mem_Icc, Matrix.cons_val, hdq]
    set r := √(q.1 ^ 2 + q.2.2 ^ 2)
    have hr : 0 ≤ r := sqrt_nonneg _
    rw [div_le_iff₀ hh, le_sub_comm, div_le_iff₀ hh, mul_comm q.2.1, mul_comm (p - q.2.1)]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hr, ?_⟩, h1, h2⟩, fun h ↦ h.2⟩
    exact le_of_mul_le_mul_right (by linarith : r * p ≤ h * p) hp
  rw [hvol, hset, volume_shell (f := fun r ↦ p - r * (p - m) / h)
    (g := fun r ↦ r * m / h) (by fun_prop) (by fun_prop) le_rfl hh.le]
  · have : ∀ r : ℝ, r * (p - r * (p - m) / h - r * m / h) = p * r - p / h * r ^ 2 := by
      intro r
      field_simp
      ring
    simp only [this]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    field_simp
    norm_num
    ring
  · intro r hr
    have : p - r * (p - m) / h - r * m / h = p * (h - r) / h := by
      field_simp
      ring
    rw [← sub_nonneg, this]
    exact div_nonneg (mul_nonneg hp.le (by linarith [hr.2])) hh.le

/-- 三角形を1辺のまわりに1回転してできる立体の体積：三角形 ABP を直線 BP のまわりに1回転して
できる立体（三角形の点 X から直線 BP に下ろした垂線の足 H を中心とし，X を通る，直線 BP に垂直な円周上の
点 Q 全体）の体積は，A から直線 BP までの距離を h として πh²·BP/3。A から下ろした垂線の足が線分 BP の
内部・端点・延長上のどこにあっても（2つの円錐の和・1つの円錐・2つの円錐の差のどれでも）成り立つ。 -/
theorem volume_triangle_revolution {A B P : EuclideanSpace ℝ (Fin 3)} (hBP : B ≠ P) :
    volume {Q | ∃ X ∈ convexHull ℝ {A, B, P}, ∃ H ∈ line[ℝ, B, P],
      inner ℝ (X - H) (P - B) = 0 ∧ inner ℝ (Q - H) (P - B) = 0 ∧ dist Q H = dist X H} =
      ENNReal.ofReal (π * Metric.infDist A line[ℝ, B, P] ^ 2 * dist B P / 3) := by
  have hp : 0 < dist B P := dist_pos.2 hBP
  have hB := left_mem_affineSpan_pair ℝ B P
  rcases (Metric.infDist_nonneg (x := A)
    (s := (line[ℝ, B, P] : Set (EuclideanSpace ℝ (Fin 3))))).eq_or_lt with h₀ | hh
  · -- A が直線 BP 上にあれば，立体は直線 BP に含まれ，体積は 0。
    have hA : A ∈ line[ℝ, B, P] :=
      ((AffineSubspace.isClosed_of_finiteDimensional _).mem_iff_infDist_zero ⟨B, hB⟩).2 h₀.symm
    have hsub : convexHull ℝ {A, B, P} ⊆ (line[ℝ, B, P] : Set (EuclideanSpace ℝ (Fin 3))) :=
      convexHull_min (by
        rintro X (rfl | rfl | rfl)
        exacts [hA, hB, right_mem_affineSpan_pair ℝ B X]) (AffineSubspace.convex _)
    rw [← h₀, zero_pow two_ne_zero, mul_zero, zero_mul, zero_div, ENNReal.ofReal_zero]
    refine measure_mono_null (t := (line[ℝ, B, P] : Set (EuclideanSpace ℝ (Fin 3)))) ?_
      (Measure.addHaar_affineSubspace _ _ fun htop ↦ ?_)
    · rintro Q ⟨X, hX, H, hH, hXH, -, hQX⟩
      -- X と H は直線 BP 上にあり XH ⊥ BP なので X = H。
      have hdist : Metric.infDist X (line[ℝ, B, P] : Set _) = dist X H :=
        infDist_line_eq_dist hH hXH
      rw [Metric.infDist_zero_of_mem (hsub hX)] at hdist
      rw [← hdist, dist_eq_zero] at hQX
      exact hQX ▸ hH
    · have h1 := (collinear_iff_finrank_le_one (k := ℝ)).1 (collinear_pair ℝ B P)
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
        finrank_euclideanSpace_fin] at h1
      omega
  · -- B を原点とし P の向きを正とする座標を直線 BP 上にとる。
    set u := (dist B P)⁻¹ • (P - B) with hudef
    have hu : ‖u‖ = 1 := by
      rw [hudef, norm_smul, ← dist_eq_norm, dist_comm P, norm_inv, Real.norm_of_nonneg hp.le,
        inv_mul_cancel₀ hp.ne']
    have hP : P - B = dist B P • u := by rw [hudef, smul_inv_smul₀ hp.ne']
    set m := inner ℝ u (A - B) with hm
    have hfoot : B + m • u ∈ line[ℝ, B, P] := by
      refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨m * (dist B P)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply_module', mul_smul, ← hudef, add_comm]
    have hd : ‖A - B - m • u‖ = Metric.infDist A (line[ℝ, B, P] : Set _) := by
      rw [infDist_line_eq_dist hfoot, dist_eq_norm, sub_sub]
      rw [hP, real_inner_smul_right, real_inner_comm, ← sub_sub, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu, ← hm]
      ring
    have hV := volume_triangle_revolution_axis (B := B) (m := m) hu hh hp
    rw [triangle_revolution_eq hu hh hp hP hm.symm hd, ← hV, ENNReal.ofReal_toReal]
    intro htop
    rw [htop, ENNReal.toReal_top] at hV
    have : 0 < π * Metric.infDist A (line[ℝ, B, P] : Set _) ^ 2 * dist B P / 3 := by positivity
    exact this.ne hV

/-! ### 錐体・立体の切り分け -/

/-- 座標空間の多面体の体積は，点を `ℝ × ℝ × ℝ` とみても `EuclideanSpace ℝ (Fin 3)` とみても同じ：
`ℝ × ℝ × ℝ` の点集合 s の凸包の体積は，s の点を空間の点とみた凸包の体積に等しい。 -/
theorem volume_convexHull_toLp_fin_three (s : Set (ℝ × ℝ × ℝ)) :
    volume (convexHull ℝ s) =
      volume (convexHull ℝ ((fun q : ℝ × ℝ × ℝ ↦
        (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) '' s)) := by
  let φ : ℝ × ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun q ↦ !₂[q.1, q.2.1, q.2.2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp }
  have hφ : Function.Injective φ := fun p q h ↦ by
    have h₀ : p.1 = q.1 := by simpa [φ] using congrArg (· 0) h
    have h₁ : p.2.1 = q.2.1 := by simpa [φ] using congrArg (· 1) h
    have h₂ : p.2.2 = q.2.2 := by simpa [φ] using congrArg (· 2) h
    exact Prod.ext h₀ (Prod.ext h₁ h₂)
  change volume (convexHull ℝ s) = volume (convexHull ℝ (φ '' s))
  rw [← LinearMap.image_convexHull, ← volume_preimage_toLp_fin_three]
  change volume (convexHull ℝ s) = volume (φ ⁻¹' (φ '' convexHull ℝ s))
  rw [hφ.preimage_image]

/-- 平面の体積は 0：座標空間の平面 ax + by + cz = d（(a, b, c) ≠ (0, 0, 0)）の体積は 0。
`addHaar_setOf_linear_eq` で f(x, y, z) = ax + by + cz の場合。 -/
theorem volume_plane {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (d : ℝ) :
    volume {q : ℝ × ℝ × ℝ | a * q.1 + b * q.2.1 + c * q.2.2 = d} = 0 := by
  -- ℝ × ℝ × ℝ の体積は Haar 測度（インスタンス探索が届かないので明示する）
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let f : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ :=
    a • LinearMap.fst ℝ ℝ (ℝ × ℝ) +
      b • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      c • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hf : f ≠ 0 := fun hf ↦ by
    have h₁ := LinearMap.congr_fun hf (1, 0, 0)
    have h₂ := LinearMap.congr_fun hf (0, 1, 0)
    have h₃ := LinearMap.congr_fun hf (0, 0, 1)
    simp [f] at h₁ h₂ h₃
    rcases h with h | h | h <;> contradiction
  simpa [f] using addHaar_setOf_linear_eq volume hf d

/-- 平面で切り分けた立体の体積は，分けた部分の体積の和：2つのコンパクトな立体 S, T の共通部分が
座標空間の平面 ax + by + cz = d（(a, b, c) ≠ (0, 0, 0)）に含まれるとき，S ∪ T の体積は S, T の
体積の和。`volume_union_of_inter_subset_hyperplane` で f(x, y, z) = ax + by + cz の場合。 -/
theorem volume_union_of_inter_subset_plane {S T : Set (ℝ × ℝ × ℝ)} (hS : IsCompact S)
    (hT : IsCompact T) {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (d : ℝ)
    (hST : S ∩ T ⊆ {q | a * q.1 + b * q.2.1 + c * q.2.2 = d}) :
    (volume (S ∪ T)).toReal = (volume S).toReal + (volume T).toReal := by
  -- ℝ × ℝ × ℝ の体積は Haar 測度（インスタンス探索が届かないので明示する）
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let f : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ :=
    a • LinearMap.fst ℝ ℝ (ℝ × ℝ) +
      b • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      c • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hf : f ≠ 0 := fun hf ↦ by
    have h₁ := LinearMap.congr_fun hf (1, 0, 0)
    have h₂ := LinearMap.congr_fun hf (0, 1, 0)
    have h₃ := LinearMap.congr_fun hf (0, 0, 1)
    simp [f] at h₁ h₂ h₃
    rcases h with h | h | h <;> contradiction
  exact volume_union_of_inter_subset_hyperplane volume hS hT hf d fun q hq ↦ by
    simpa [f] using hST hq

/-- 平面で切り分けた立体の体積は，分けた部分の体積の和：空間（3 次元の実ノルム空間）の
2つのコンパクトな立体 S, T の共通部分が3点 P, Q, R を通る平面に含まれるとき，S ∪ T の体積は
S, T の体積の和（四角錐を平面で2つの四面体に分けるときなど）。
`volume_union_of_inter_subset_affineSubspace` で H が平面 PQR の場合（3点が一直線上にあってもよい）。 -/
theorem volume_union_of_inter_subset_affineSpan_triple {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 3) (μ : Measure E) [μ.IsAddHaarMeasure] {S T : Set E}
    (hS : IsCompact S) (hT : IsCompact T) {P Q R : E} (hST : S ∩ T ⊆ affineSpan ℝ {P, Q, R}) :
    (μ (S ∪ T)).toReal = (μ S).toReal + (μ T).toReal := by
  refine volume_union_of_inter_subset_affineSubspace μ hS hT (fun htop ↦ ?_) hST
  have h2 := coplanar_iff_finrank_le_two.1 (coplanar_triple ℝ P Q R)
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top, hE] at h2
  omega

/-- 四角錐を底面の対角線で分けた2つの四面体の重なり：底面 ABCD の対角線 AC と BD（線分）が交わるとき，
四面体 PABC と PACD の共通部分は平面 PAC に含まれる。 -/
private theorem convexHull_pyramid_inter_subset_affineSpan {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P A B C D : E}
    (h : (segment ℝ A C ∩ segment ℝ B D).Nonempty) :
    convexHull ℝ {P, A, B, C} ∩ convexHull ℝ {P, A, C, D} ⊆ (affineSpan ℝ {P, A, C} : Set E) := by
  obtain ⟨X, ⟨a, c, -, -, hac, hX⟩, ⟨b, d, hb, hd, hbd, hX'⟩⟩ := h
  rintro p ⟨h₁, h₂⟩
  obtain ⟨x, y, z, -, hy, -, -, h₁⟩ := mem_convexHull_tetrahedron_iff.1 h₁
  obtain ⟨x', y', z', -, -, hz', -, h₂⟩ := mem_convexHull_tetrahedron_iff.1 h₂
  obtain rfl : a = 1 - c := by linarith
  have hBD : b • (B - P) + d • (D - P) = (1 - c) • (A - P) + c • (C - P) := by
    obtain rfl : b = 1 - d := by linarith
    linear_combination (norm := module) hX' - hX
  rw [SetLike.mem_coe, mem_affineSpan_iff_exists_vsub_eq]
  simp only [vsub_eq_sub]
  have e : y • (B - P) - z' • (D - P) = (x' - x) • (A - P) + (y' - z) • (C - P) := by
    linear_combination (norm := module) h₂ - h₁
  -- BD→ 上の交点 X の2通りの表し方を使って，D を消去する
  have hk : 0 ≤ y * d + z' * b := by positivity
  rcases hk.eq_or_lt with hk | hk
  · have h1 : y * d = 0 := by nlinarith [mul_nonneg hy hd, mul_nonneg hz' hb]
    have h2 : z' * b = 0 := by nlinarith [mul_nonneg hy hd, mul_nonneg hz' hb]
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact ⟨x, z, by rw [h₁, h0]; module⟩
    · have hb1 : b = 1 := by linarith
      rw [hb1, mul_one] at h2
      exact ⟨x', y', by rw [h₂, h2]; module⟩
  · set k := y * d + z' * b with hkdef
    refine ⟨x + y * (d * (x' - x) + z' * (1 - c)) / k, z + y * (d * (y' - z) + z' * c) / k, ?_⟩
    have hB : k • (B - P) = (d * (x' - x) + z' * (1 - c)) • (A - P) +
        (d * (y' - z) + z' * c) • (C - P) := by
      rw [hkdef]
      linear_combination (norm := module) d • e + z' • hBD
    have hB' : B - P = k⁻¹ • ((d * (x' - x) + z' * (1 - c)) • (A - P) +
        (d * (y' - z) + z' * c) • (C - P)) := by rw [← hB, inv_smul_smul₀ hk.ne']
    rw [h₁]
    have : p - P = x • (A - P) + y • (B - P) + z • (C - P) := by rw [h₁]; module
    rw [← h₁, this, hB']
    module

/-- 四角錐の体積は，対角線で分けた2つの四面体の体積の和：底面 ABCD の対角線 AC と BD（線分）が
交わるとき，四角錐 P-ABCD（5点の凸包）の体積は，四面体 PABC，PACD の体積の和。
和集合になること（`convexHull_pyramid_eq_union`）と，重なりが平面 PAC に含まれること
（`convexHull_pyramid_inter_subset_affineSpan`）から，
`volume_union_of_inter_subset_affineSpan_triple` を使う。 -/
theorem volume_convexHull_pyramid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3)
    (μ : Measure E) [μ.IsAddHaarMeasure] {P A B C D : E}
    (h : (segment ℝ A C ∩ segment ℝ B D).Nonempty) :
    (μ (convexHull ℝ {P, A, B, C, D})).toReal =
      (μ (convexHull ℝ {P, A, B, C})).toReal + (μ (convexHull ℝ {P, A, C, D})).toReal := by
  rw [convexHull_pyramid_eq_union h]
  exact volume_union_of_inter_subset_affineSpan_triple hE μ
    ((Set.toFinite _).isCompact_convexHull ℝ) ((Set.toFinite _).isCompact_convexHull ℝ)
    (convexHull_pyramid_inter_subset_affineSpan h)

/-! ### 錐体の体積 -/

open EuclideanGeometry in
/-- 錐体の体積 = 底面積 × 高さ ÷ 3：空間の平面 H（2 次元のアフィン部分空間）上の点集合 s の凸包
（多角形，円板など）を底面，点 P を頂点とする錐体（P と s の凸包）の体積は，底面積 S
（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）と，P と平面 H の距離 h を用いて (1/3)Sh。
P からの距離が t の平面による断面は底面を t/h 倍に縮小したもので，面積は (t/h)²S。これを 0 から h まで
積分する（`volume_eq_integral_slice_axis`）。P が H 上にある場合（体積 0）も含む。 -/
theorem volume_convexHull_insert_eq_area_mul_infDist {P : EuclideanSpace ℝ (Fin 3)}
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : IsCompact (convexHull ℝ s))
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hH : Module.finrank ℝ H.direction = 2)
    (hsH : s ⊆ H) :
    (volume (convexHull ℝ (insert P s))).toReal =
      1 / 3 * (μHE[2] (convexHull ℝ s)).toReal * Metric.infDist P H := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hKH : convexHull ℝ s ⊆ H := convexHull_min hsH H.convex
  have : Nonempty H := ⟨⟨_, hsH hne.some_mem⟩⟩
  set Q : EuclideanSpace ℝ (Fin 3) := (orthogonalProjection H P : EuclideanSpace ℝ (Fin 3))
  have hQ : Q ∈ H := orthogonalProjection_mem P
  have hd : Metric.infDist P H = ‖Q - P‖ := by
    rw [← dist_orthogonalProjection_eq_infDist, dist_comm, dist_eq_norm]
  rw [hd]
  rcases eq_or_ne Q P with hQP | hQP
  -- P が平面 H 上にあれば，錐体は H に含まれて体積 0
  · have htop : H ≠ ⊤ := by
      rintro rfl
      rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hH
      omega
    have h0 : volume (convexHull ℝ (insert P s)) = 0 :=
      measure_mono_null (convexHull_min (insert_subset (hQP ▸ hQ) hsH) H.convex)
        (Measure.addHaar_affineSubspace volume H htop)
    simp [h0, hQP]
  set h := ‖Q - P‖ with hh
  have hpos : 0 < h := norm_pos_iff.2 (sub_ne_zero.2 hQP)
  -- u は P から H に下ろした垂線の向きの単位ベクトルで，H の点 q は ⟪u, q - P⟫ = h
  set u := h⁻¹ • (Q - P) with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, ← hh, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
  have hinner {q} (hq : q ∈ H) : ⟪u, q - P⟫ = h := by
    have h0 : ⟪Q - P, q - Q⟫ = 0 := by
      have := vsub_orthogonalProjection_mem_direction_orthogonal H P
      have := (Submodule.mem_orthogonal' _ _).1 this _ (AffineSubspace.vsub_mem_direction hq hQ)
      rw [← neg_sub, inner_neg_left]
      simpa using this
    rw [show q - P = (q - Q) + (Q - P) by abel, hu_def, real_inner_smul_left, inner_add_right, h0,
      real_inner_self_eq_norm_sq, ← hh]
    field_simp
    ring
  -- 錐体の点は P + r(q - P)（q は底面の点，0 ≤ r ≤ 1）
  have hmem (p) : p ∈ convexHull ℝ (insert P s) ↔
      ∃ q ∈ convexHull ℝ s, ∃ r ∈ Icc (0 : ℝ) 1, AffineMap.homothety P r q = p := by
    rw [convexHull_insert hne, convexJoin_singleton_left]
    simp only [mem_iUnion, segment_eq_image_lineMap, mem_image, exists_prop,
      AffineMap.homothety_eq_lineMap]
  have hhom (r : ℝ) (q) : AffineMap.homothety P r q - P = r • (q - P) := by
    simp [AffineMap.homothety_apply]
  -- 錐体は [0, 1] × (底面) の連続写像 (r, q) ↦ P + r(q - P) による像なのでコンパクト
  have hcpt : IsCompact (convexHull ℝ (insert P s)) := by
    have hc : Continuous fun x : ℝ × EuclideanSpace ℝ (Fin 3) ↦ AffineMap.homothety P x.1 x.2 := by
      simp only [AffineMap.homothety_apply]
      fun_prop
    have himg : convexHull ℝ (insert P s) =
        (fun x : ℝ × EuclideanSpace ℝ (Fin 3) ↦ AffineMap.homothety P x.1 x.2) ''
          (Icc 0 1 ×ˢ convexHull ℝ s) := by
      ext p
      rw [hmem]
      simp only [mem_image, mem_prod, Prod.exists]
      tauto
    exact himg ▸ (isCompact_Icc.prod hs).image hc
  rw [volume_eq_integral_slice_axis (O := P) hu hcpt.measurableSet hcpt.isBounded hpos.le ?_]
  swap
  · intro p hp
    obtain ⟨q, hq, r, hr, rfl⟩ := (hmem p).1 hp
    rw [hhom, inner_smul_right, hinner (hKH hq)]
    exact ⟨mul_nonneg hr.1 hpos.le, mul_le_of_le_one_left hpos.le hr.2⟩
  -- P からの距離が t の断面は，底面を P を中心に t/h 倍に縮小したもの
  have hslice : ∀ t ∈ Ioc 0 h,
      (μHE[2] (convexHull ℝ (insert P s) ∩ AffineSubspace.mk' (P + t • u) (ℝ ∙ u)ᗮ)).toReal =
        (μHE[2] (convexHull ℝ s)).toReal / h ^ 2 * t ^ 2 := by
    intro t ht
    have hset : convexHull ℝ (insert P s) ∩ AffineSubspace.mk' (P + t • u) (ℝ ∙ u)ᗮ =
        AffineMap.homothety P (t / h) '' convexHull ℝ s := by
      ext p
      have hpl : p ∈ AffineSubspace.mk' (P + t • u) (ℝ ∙ u)ᗮ ↔ ⟪u, p - P⟫ = t := by
        rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right,
          ← sub_sub, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
          mul_one, sub_eq_zero]
      rw [mem_inter_iff, hmem, SetLike.mem_coe, hpl]
      constructor
      · rintro ⟨⟨q, hq, r, -, rfl⟩, hp⟩
        rw [hhom, inner_smul_right, hinner (hKH hq)] at hp
        exact ⟨q, hq, by rw [← hp, mul_div_cancel_right₀ _ hpos.ne']⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨⟨q, hq, t / h, ⟨div_nonneg ht.1.le hpos.le, (div_le_one hpos).2 ht.2⟩, rfl⟩, ?_⟩
        rw [hhom, inner_smul_right, hinner (hKH hq), div_mul_cancel₀ _ hpos.ne']
    rw [hset, euclideanHausdorffMeasure_homothety_image 2 P (div_pos ht.1 hpos).ne']
    simp [ENNReal.smul_def, div_pow]
    ring
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦
    hslice t (uIoc_of_le hpos.le ▸ ht)), intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  norm_num

/-! ### 平面で切り分けた立体 -/

section Hyperplane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 立体を平面で切り分けた部分：x₀ に関して星形（x₀ と K の各点を結ぶ線分が K に入る。凸なら
よい）の立体 K を超平面 φ(x) = d（φ は連続線形写像）で切ると，切り口を除いた K の x₀ を含む
連結成分は，K のうち φ(x) < d の部分（x₀ の側の開半空間との共通部分）。φ(x) < d の部分は
x₀ に関して星形なので連結で，φ(x) < d と φ(x) > d の2つの開集合で分かれる。 -/
theorem connectedComponentIn_diff_hyperplane {K : Set E} {x₀ : E} (hK : StarConvex ℝ x₀ K)
    (hx₀ : x₀ ∈ K) (φ : E →L[ℝ] ℝ) {d : ℝ} (hφ : φ x₀ < d) :
    connectedComponentIn (K \ {x | φ x = d}) x₀ = K ∩ {x | φ x < d} := by
  have hsub : K ∩ {x | φ x < d} ⊆ K \ {x | φ x = d} := fun x hx ↦ ⟨hx.1, hx.2.ne⟩
  refine Set.Subset.antisymm (fun x hx ↦ ⟨(connectedComponentIn_subset _ _ hx).1, ?_⟩)
    ((StarConvex.isPathConnected (hK.inter
      ((convex_halfSpace_lt φ.toLinearMap.isLinear d).starConvex hφ))
        ⟨hx₀, hφ⟩).isConnected.isPreconnected.subset_connectedComponentIn ⟨hx₀, hφ⟩ hsub)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_lt φ.continuous continuous_const) (isOpen_lt continuous_const φ.continuous)
    (Set.disjoint_left.2 fun y (h₁ : φ y < d) (h₂ : d < φ y) ↦ lt_asymm h₁ h₂)
    (fun y hy ↦ Ne.lt_or_gt (connectedComponentIn_subset (K \ {x | φ x = d}) x₀ hy).2)
    ⟨x₀, mem_connectedComponentIn (hsub ⟨hx₀, hφ⟩), hφ⟩ hx

/-- 立体を平面で切り分けた部分（切り口を含む）：x₀ に関して星形（凸ならよい）な閉集合 K を超平面
φ(x) = d（φ は連続線形写像）で切ると，切り口を除いた K の x₀ を含む連結成分の閉包は，K と
閉半空間 φ(x) ≤ d の共通部分（「平面で切った2つの立体」の x₀ の側）。
`connectedComponentIn_diff_hyperplane` で求めた φ(x) < d の部分の閉包をとる。 -/
theorem closure_connectedComponentIn_diff_hyperplane {K : Set E} {x₀ : E}
    (hK : StarConvex ℝ x₀ K) (hKc : IsClosed K) (hx₀ : x₀ ∈ K) (φ : E →L[ℝ] ℝ) {d : ℝ}
    (hφ : φ x₀ < d) :
    closure (connectedComponentIn (K \ {x | φ x = d}) x₀) = K ∩ {x | φ x ≤ d} := by
  rw [connectedComponentIn_diff_hyperplane hK hx₀ φ hφ]
  refine Set.Subset.antisymm (closure_minimal
    (fun x (hx : x ∈ K ∩ {x | φ x < d}) ↦ ⟨hx.1, (show φ x < d from hx.2).le⟩)
    (hKc.inter (isClosed_le φ.continuous continuous_const))) fun x ⟨hx, hxd⟩ ↦ ?_
  -- x₀ から x へ向かう線分上の点 (1 - θ)x₀ + θx（0 < θ < 1）は K の φ(x) < d の部分にあり，
  -- θ → 1 で x に近づく
  refine mem_closure_of_tendsto (f := fun θ : ℝ ↦ (1 - θ) • x₀ + θ • x)
    (b := nhdsWithin 1 (Set.Iio 1)) ?_ ?_
  · have : Continuous fun θ : ℝ ↦ (1 - θ) • x₀ + θ • x := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
    refine ⟨hK hx (by linarith [hθ.2]) hθ.1.le (by ring), ?_⟩
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    nlinarith [mul_lt_mul_of_pos_left hφ (sub_pos.2 hθ.2), mul_le_mul_of_nonneg_left hxd hθ.1.le]

end Hyperplane

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 柱体は母線の和集合：O を通り v（≠ 0）に垂直な平面上の図形 D（底面）の各点 X と，X を v だけ
平行移動した点を結ぶ線分（母線）の和集合（底面 D の柱体）に点 P が属することは，P の軸方向の座標
t = ⟪P - O, v⟫ が 0 ≤ t ≤ |v|² を満たし，P を底面に正射影した点 P - (t/|v|²)v が D に属することと
同値（直円柱を「軸からの距離が半径以下で，軸方向の座標が底面と上面の間にある点」とみることの
一般形）。 -/
theorem exists_mem_segment_add_iff {O v : E} (hv : v ≠ 0) {D : Set E}
    (hD : ∀ X ∈ D, ⟪X - O, v⟫ = 0) (P : E) :
    (∃ X ∈ D, P ∈ segment ℝ X (X + v)) ↔
      0 ≤ ⟪P - O, v⟫ ∧ ⟪P - O, v⟫ ≤ ‖v‖ ^ 2 ∧ P - (⟪P - O, v⟫ / ‖v‖ ^ 2) • v ∈ D := by
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  constructor
  · rintro ⟨X, hX, hP⟩
    rw [segment_eq_image'] at hP
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hP
    have hi : ⟪X + t • (X + v - X) - O, v⟫ = t * ‖v‖ ^ 2 := by
      rw [show X + t • (X + v - X) - O = (X - O) + t • v by abel_nf, inner_add_left, hD X hX,
        real_inner_smul_left, real_inner_self_eq_norm_sq, zero_add]
    rw [hi, mul_div_cancel_right₀ _ hv2.ne', show X + t • (X + v - X) - t • v = X by abel_nf]
    exact ⟨by positivity, by nlinarith, hX⟩
  · rintro ⟨h0, h1, hD'⟩
    refine ⟨_, hD', ?_⟩
    rw [segment_eq_image']
    refine ⟨⟪P - O, v⟫ / ‖v‖ ^ 2, ⟨div_nonneg h0 hv2.le, (div_le_one hv2).2 h1⟩, ?_⟩
    simp only [add_sub_cancel_left, sub_add_cancel]

/-- 直円柱は軸からの距離が半径以下の点（座標空間で軸が z 軸に平行な場合）：平面 z = C₂ 上の，
中心 C(C₀, C₁, C₂)，半径 r の円板の各点 X と，X を z 軸の正の向きに h（> 0）だけ平行移動した点を
結ぶ線分の和集合（直円柱）に点 P が属することは，(P₀ - C₀)² + (P₁ - C₁)² ≤ r²，
C₂ ≤ P₂ ≤ C₂ + h と同値。`exists_mem_segment_add_iff` で底面が円板，v = (0, 0, h) の場合。 -/
theorem mem_cylinder_iff_fin_three {C : EuclideanSpace ℝ (Fin 3)} {r h : ℝ} (hr : 0 ≤ r)
    (hh : 0 < h) (P : EuclideanSpace ℝ (Fin 3)) :
    (∃ X ∈ {X : EuclideanSpace ℝ (Fin 3) | X 2 = C 2 ∧ dist X C ≤ r},
        P ∈ segment ℝ X (X + !₂[0, 0, h])) ↔
      (P 0 - C 0) ^ 2 + (P 1 - C 1) ^ 2 ≤ r ^ 2 ∧ C 2 ≤ P 2 ∧ P 2 ≤ C 2 + h := by
  have hinner (X : EuclideanSpace ℝ (Fin 3)) : ⟪X - C, !₂[0, 0, h]⟫ = h * (X 2 - C 2) := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hnorm : ‖(!₂[0, 0, h] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = h ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rw [exists_mem_segment_add_iff (O := C) (by simpa using hh.ne')
    (fun X hX ↦ by rw [hinner, hX.1, sub_self, mul_zero]), hinner, hnorm]
  simp only [Set.mem_ofPred_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  simp only [Real.sqrt_le_left hr, Real.dist_eq, sq_abs, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
    sub_zero]
  have key : h * (P 2 - C 2) / h ^ 2 * h = P 2 - C 2 := by field_simp
  rw [key, show P 2 - (P 2 - C 2) = C 2 by ring, sub_self]
  constructor
  · rintro ⟨h0, h1, -, h2⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h2, h0, h1⟩
    exact ⟨by nlinarith, by nlinarith, rfl, by nlinarith⟩

/-- 直円柱の側面は軸からの距離が半径に等しい点（座標空間で軸が z 軸に平行な場合）：平面 z = C₂ 上の，
中心 C(C₀, C₁, C₂)，半径 r の円の各点 X と，X を z 軸の正の向きに h（> 0）だけ平行移動した点を
結ぶ線分（母線）の和集合（直円柱の側面）に点 P が属することは，(P₀ - C₀)² + (P₁ - C₁)² = r²，
C₂ ≤ P₂ ≤ C₂ + h と同値。`exists_mem_segment_add_iff` で底面が円，v = (0, 0, h) の場合。 -/
theorem mem_cylinderSide_iff_fin_three {C : EuclideanSpace ℝ (Fin 3)} {r h : ℝ} (hr : 0 ≤ r)
    (hh : 0 < h) (P : EuclideanSpace ℝ (Fin 3)) :
    (∃ X ∈ {X : EuclideanSpace ℝ (Fin 3) | X 2 = C 2 ∧ dist X C = r},
        P ∈ segment ℝ X (X + !₂[0, 0, h])) ↔
      (P 0 - C 0) ^ 2 + (P 1 - C 1) ^ 2 = r ^ 2 ∧ C 2 ≤ P 2 ∧ P 2 ≤ C 2 + h := by
  have hinner (X : EuclideanSpace ℝ (Fin 3)) : ⟪X - C, !₂[0, 0, h]⟫ = h * (X 2 - C 2) := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hnorm : ‖(!₂[0, 0, h] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = h ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rw [exists_mem_segment_add_iff (O := C) (by simpa using hh.ne')
    (fun X hX ↦ by rw [hinner, hX.1, sub_self, mul_zero]), hinner, hnorm]
  simp only [Set.mem_ofPred_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  simp only [Real.dist_eq, sq_abs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero]
  have key : h * (P 2 - C 2) / h ^ 2 * h = P 2 - C 2 := by field_simp
  rw [key, show P 2 - (P 2 - C 2) = C 2 by ring, sub_self, zero_pow two_ne_zero, add_zero,
    Real.sqrt_eq_iff_eq_sq (by positivity) hr]
  constructor
  · rintro ⟨h0, h1, -, h2⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h2, h0, h1⟩
    exact ⟨by nlinarith, by nlinarith, rfl, by nlinarith⟩

end Cylinder

end NyushiMath
