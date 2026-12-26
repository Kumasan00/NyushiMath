module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Integral
import NyushiMath.Lib.ParametricCurve
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Trigonometric

/-!
# 面積

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 2曲線で挟まれた図形（境界を含む縦線集合）の面積は「上 - 下」の定積分。y で積分する
  「右 - 左」の形も置く。2曲線で囲まれた図形（囲まれた部分の閉包）の面積は，2曲線が区間の一部で
  重なっていても「上 - 下」の定積分。
- 面積の1/6公式：差が k(x - a)(b - x) の2曲線で挟まれた a ≤ x ≤ b の部分の面積は k(b - a)³/6。
  一般にはベータ積分の公式の面積版（差が k(x - a)^m (b - x)^n）。縦線集合の形と，2つのグラフで
  囲まれた部分の形を置く。
- 曲線 y = g(x) の面積は 0，直線の面積は 0（図形を曲線・直線で分けて面積を足すとき，境界の
  重なりを無視するのに使う）。直線は一般に超平面の測度は 0 の形で示し，平面の体積が 0 であることは
  `NyushiMath/Lib/Volume.lean` に置く。
- 直線・平面で切り分けた図形の面積・体積は，分けた部分の和（共通部分が超平面・全体でないアフィン
  部分空間に含まれるとき）。一般形は次元によらない形でここに置き，座標平面の直線 ax + by = c，
  2点を通る直線の場合も置く。平面の場合は `NyushiMath/Lib/Volume.lean` に置く。
- 対称な図形の面積・体積は，対称の軸・平面（中心を通る直線・平面）で切った半分の2倍。一般形は次元に
  よらない形で置き，点に関する対称と，座標平面で直線 y = x・x 軸・y 軸に関する対称の場合も置く。
- 媒介変数表示の曲線 x = x(t), y = y(t)（x は増加，y ≥ 0）と x 軸で挟まれた図形の面積は
  ∫ y dx = ∫_a^b y(t) x'(t) dt。
- 円環（円板）の面積 π(r₂² - r₁²)（Mathlib の `ℝ × ℝ` の `Metric.ball` は max ノルムの球）。
  中心 (a, b) の円板 (x - a)² + (y - b)² ≤ r²（境界を含まないものも）の面積 πr²。
- 楕円 (x - x₀)²/a² + (y - y₀)²/b² ≤ 1 の面積 πab。
- 極方程式の面積の公式 ∫_a^b ½r² dθ（2曲線 r = ρ₁(θ)，r = ρ₂(θ) の間の部分の形も）。
- 扇形環の面積 ½(r₂² - r₁²)(β - α)，扇形の面積 ½r²(β - α)（中心が原点の場合と一般の点 c の場合）。
  中心角が π 以下の扇形は，円板と2つの半平面の共通部分。半円（円板と，中心を通る直線の片側の
  共通部分）の面積 πr²/2。
- 弓形の面積：半径 r の円板のうち，中心からの距離が r cos φ の弦で切り取られる部分（中心角 2φ）の面積
  r²(φ - sin φ cos φ)（0 ≤ φ ≤ π）。
- 空間内の平面図形の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は，その平面に直交座標を
  とって測った面積。
- 正射影の面積 S' = S cos φ（平面図形を，角 φ をなす別の平面に正射影すると，面積は cos φ 倍になる）。
  座標空間の平面 ax + by + cz = d 上の図形の面積を，xy 平面への正射影の面積から求める形も置く。

図形は `ℝ × ℝ` の点集合，面積はその `volume` で表す。
座標平面 `EuclideanSpace ℝ (Fin 2)` の図形に使うため，`ℝ × ℝ` との同一視で面積が変わらないこと
（多角形の凸包の形も）を示す。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set Real

/-- 縦線集合 {(x, y) | x ∈ s, f(x) ≤ y ≤ g(x)} の面積は ∫_s max(g(x) - f(x), 0) dx。 -/
theorem volume_between_cc {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {s : Set ℝ}
    (hs : MeasurableSet s) :
    volume {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} =
      ∫⁻ x in s, ENNReal.ofReal (g x - f x) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_region_between_cc hf hg hs),
    ← lintegral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s
  · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} = Icc (f x) (g x) := by
      ext y
      simp [hx]
    rw [this, Real.volume_Icc, indicator_of_mem hx]
  · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} = ∅ := by
      ext y
      simp [hx]
    rw [this, measure_empty, indicator_of_notMem hx]

/-- 曲線の面積は 0：x ∈ s の範囲の曲線 y = g(x)（g は可測）の面積は 0。
縦線集合の面積 `volume_between_cc` で f = g の場合。 -/
theorem volume_graph_on {g : ℝ → ℝ} (hg : Measurable g) {s : Set ℝ} (hs : MeasurableSet s) :
    volume {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 = g p.1} = 0 := by
  have h := volume_between_cc hg hg hs
  simp only [Icc_self, mem_singleton_iff, sub_self, ENNReal.ofReal_zero, lintegral_const,
    zero_mul] at h
  exact h

/-- 曲線の面積は 0：曲線 y = g(x)（g は可測）の面積は 0。`volume_graph_on` で s = ℝ の場合。 -/
theorem volume_graph {g : ℝ → ℝ} (hg : Measurable g) : volume {p : ℝ × ℝ | p.2 = g p.1} = 0 := by
  simpa using volume_graph_on hg MeasurableSet.univ

/-- x 軸 y = 0 の面積は 0。`volume_graph` で g = 0 の場合。 -/
theorem volume_xAxis : volume {p : ℝ × ℝ | p.2 = 0} = 0 :=
  volume_graph (g := fun _ ↦ 0) measurable_const

/-- 直線の面積・平面の体積は 0：有限次元の実ノルム空間の加法的 Haar 測度 μ と 0 でない線形写像
f : E → ℝ について，f(x) = d の部分（超平面）の測度は 0。f(x₀) = d の点 x₀ だけ平行移動すると，
全体でない部分空間 ker f になる。 -/
theorem addHaar_setOf_linear_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) (d : ℝ) : μ {x | f x = d} = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have hpre : {x | f x = d} = (fun x ↦ x + -((d / f v) • v)) ⁻¹' (LinearMap.ker f : Set E) := by
    ext x
    simp [hv, ← sub_eq_add_neg, sub_eq_zero]
  rw [hpre, measure_preimage_add_right]
  exact Measure.addHaar_submodule μ _ fun h ↦ hf (LinearMap.ker_eq_top.1 h)

/-- 直線の面積は 0：座標平面の直線 ax + by = c（(a, b) ≠ (0, 0)）の面積は 0。
`addHaar_setOf_linear_eq` で f(x, y) = ax + by の場合。 -/
theorem volume_line {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  have hf : a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ ≠ 0 := fun hf ↦ by
    have h₁ := LinearMap.congr_fun hf (1, 0)
    have h₂ := LinearMap.congr_fun hf (0, 1)
    simp at h₁ h₂
    rcases h with h | h <;> contradiction
  simpa using addHaar_setOf_linear_eq volume hf c

/-- 直線・平面で切り分けた図形の面積・体積は，分けた部分の和：有限次元の実ノルム空間の加法的
Haar 測度 μ について，2つのコンパクトな図形 S, T の共通部分が超平面 f(x) = c（f は 0 でない
線形写像）に含まれるとき，μ(S ∪ T) = μ(S) + μ(T)。超平面の測度は 0（`addHaar_setOf_linear_eq`）
なので，重なりは無視できる。 -/
theorem volume_union_of_inter_subset_hyperplane {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {S T : Set E} (hS : IsCompact S) (hT : IsCompact T) {f : E →ₗ[ℝ] ℝ}
    (hf : f ≠ 0) (c : ℝ) (hST : S ∩ T ⊆ {x | f x = c}) :
    (μ (S ∪ T)).toReal = (μ S).toReal + (μ T).toReal := by
  rw [measure_union₀ hT.measurableSet.nullMeasurableSet
      (measure_mono_null hST (addHaar_setOf_linear_eq μ hf c)),
    ENNReal.toReal_add hS.measure_lt_top.ne hT.measure_lt_top.ne]

/-- 直線・平面で切り分けた図形の面積・体積は，分けた部分の和：有限次元の実ノルム空間の加法的
Haar 測度 μ について，2つのコンパクトな図形 S, T の共通部分が全体でないアフィン部分空間 H
（平面図形なら直線，立体なら平面）に含まれるとき，μ(S ∪ T) = μ(S) + μ(T)。
H の測度は 0（`Measure.addHaar_affineSubspace`）なので，重なりは無視できる。 -/
theorem volume_union_of_inter_subset_affineSubspace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {S T : Set E} (hS : IsCompact S) (hT : IsCompact T)
    {H : AffineSubspace ℝ E} (hH : H ≠ ⊤) (hST : S ∩ T ⊆ H) :
    (μ (S ∪ T)).toReal = (μ S).toReal + (μ T).toReal := by
  rw [measure_union₀ hT.measurableSet.nullMeasurableSet
      (measure_mono_null hST (Measure.addHaar_affineSubspace μ H hH)),
    ENNReal.toReal_add hS.measure_lt_top.ne hT.measure_lt_top.ne]

/-- 直線で切り分けた図形の面積は，分けた部分の面積の和：2つのコンパクトな図形 S, T の共通部分が
座標平面の直線 ax + by = c（(a, b) ≠ (0, 0)）に含まれるとき，S ∪ T の面積は S, T の面積の和。
`volume_union_of_inter_subset_hyperplane` で f(x, y) = ax + by の場合。 -/
theorem volume_union_of_inter_subset_line {S T : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hT : IsCompact T) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (c : ℝ)
    (hST : S ∩ T ⊆ {p | a * p.1 + b * p.2 = c}) :
    (volume (S ∪ T)).toReal = (volume S).toReal + (volume T).toReal := by
  have hf : a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ ≠ 0 := fun hf ↦ by
    have h₁ := LinearMap.congr_fun hf (1, 0)
    have h₂ := LinearMap.congr_fun hf (0, 1)
    simp at h₁ h₂
    rcases h with h | h <;> contradiction
  exact volume_union_of_inter_subset_hyperplane volume hS hT hf c fun p hp ↦ by simpa using hST hp

/-- 直線で切り分けた図形の面積は，分けた部分の面積の和：平面（2 次元の実ノルム空間）の
2つのコンパクトな図形 S, T の共通部分が2点 P, Q を通る直線に含まれるとき，S ∪ T の面積は
S, T の面積の和（四角形を対角線で2つの三角形に分けるときなど）。
`volume_union_of_inter_subset_affineSubspace` で H が直線 PQ の場合（P = Q でもよい）。 -/
theorem volume_union_of_inter_subset_affineSpan_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) (μ : Measure E) [μ.IsAddHaarMeasure] {S T : Set E}
    (hS : IsCompact S) (hT : IsCompact T) {P Q : E} (hST : S ∩ T ⊆ line[ℝ, P, Q]) :
    (μ (S ∪ T)).toReal = (μ S).toReal + (μ T).toReal := by
  refine volume_union_of_inter_subset_affineSubspace μ hS hT (fun htop ↦ ?_) hST
  have h1 := collinear_iff_finrank_le_one.1 (collinear_pair ℝ P Q)
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top, hE] at h1
  omega

/-- 曲線で切り分けた図形の面積は，分けた部分の面積の和：2つのコンパクトな図形 S, T の共通部分が
曲線 y = g(x)（x ∈ s，g は可測）に含まれるとき，S ∪ T の面積は S, T の面積の和。
曲線の面積は 0（`volume_graph_on`）なので，重なりは無視できる。 -/
theorem volume_union_of_inter_subset_graph {S T : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hT : IsCompact T) {g : ℝ → ℝ} (hg : Measurable g) {s : Set ℝ} (hs : MeasurableSet s)
    (hST : S ∩ T ⊆ {p | p.1 ∈ s ∧ p.2 = g p.1}) :
    (volume (S ∪ T)).toReal = (volume S).toReal + (volume T).toReal := by
  rw [measure_union₀ hT.measurableSet.nullMeasurableSet
      (measure_mono_null hST (volume_graph_on hg hs)),
    ENNReal.toReal_add hS.measure_lt_top.ne hT.measure_lt_top.ne]

/-- 有限個の直線・平面で切り分けた図形の面積・体積は，分けた部分の和：有限次元の実ノルム空間の
加法的 Haar 測度 μ について，有限個のコンパクトな図形 S i のどの2つの共通部分も，有限個（可算個で
よい）の超平面 f k (x) = c k（f k は 0 でない線形写像）の和集合に含まれるとき，
μ(⋃ S i) = Σ μ(S i)。超平面の測度は 0（`addHaar_setOf_linear_eq`）なので，重なりは無視できる。
2つの図形の場合は `volume_union_of_inter_subset_hyperplane`。 -/
theorem volume_iUnion_of_inter_subset_hyperplanes {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] {S : ι → Set E} (hS : ∀ i, IsCompact (S i))
    {κ : Type*} [Countable κ] {f : κ → E →ₗ[ℝ] ℝ} (hf : ∀ k, f k ≠ 0) (c : κ → ℝ)
    (hST : Pairwise fun i j ↦ S i ∩ S j ⊆ ⋃ k, {x | f k x = c k}) :
    (μ (⋃ i, S i)).toReal = ∑ i, (μ (S i)).toReal := by
  rw [measure_iUnion₀ (fun i j hij ↦ measure_mono_null (hST hij)
      (measure_iUnion_null fun k ↦ addHaar_setOf_linear_eq μ (hf k) (c k)))
      fun i ↦ (hS i).measurableSet.nullMeasurableSet,
    tsum_fintype, ENNReal.toReal_sum fun i _ ↦ (hS i).measure_lt_top.ne]

/-- 対称な図形の面積・体積は，対称の軸・平面（中心を通る直線・平面）で切った半分の2倍：有限次元の
実ノルム空間の加法的 Haar 測度 μ について，σ を測度を変えない対称移動（2回行うともとに戻る），
f(x) = c（f は 0 でない線形写像）を σ が両側を入れ替える超平面（f(σ(x)) = 2c - f(x)）とする。
図形 S（null 可測）が σ で S に移るとき，S の測度は S のうち f(x) ≥ c の部分の測度の2倍。
f(x) ≤ c の部分は f(x) ≥ c の部分を σ で移したもので，両者の重なりは超平面上にあって測度 0
（`addHaar_setOf_linear_eq`）。 -/
theorem volume_eq_two_mul_of_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {S : Set E} {σ : E → E} (hσ : MeasurePreserving σ μ μ)
    (hinv : Function.Involutive σ) (hS : ∀ p ∈ S, σ p ∈ S) (hm : NullMeasurableSet S μ)
    {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) {c : ℝ} (hfσ : ∀ p, f (σ p) = 2 * c - f p) :
    μ S = 2 * μ (S ∩ {p | c ≤ f p}) := by
  have hH : NullMeasurableSet (S ∩ {p | c ≤ f p}) μ :=
    hm.inter (measurableSet_le measurable_const
      f.continuous_of_finiteDimensional.measurable).nullMeasurableSet
  have hunion : S = (S ∩ {p | c ≤ f p}) ∪ σ ⁻¹' (S ∩ {p | c ≤ f p}) := by
    ext p
    constructor
    · intro hp
      rcases le_total c (f p) with h | h
      · exact Or.inl ⟨hp, h⟩
      · refine Or.inr ⟨hS p hp, ?_⟩
        rw [mem_ofPred_eq, hfσ]
        linarith
    · rintro (h | h)
      · exact h.1
      · exact hinv p ▸ hS _ h.1
  have hdisj : AEDisjoint μ (S ∩ {p | c ≤ f p}) (σ ⁻¹' (S ∩ {p | c ≤ f p})) := by
    refine measure_mono_null (fun p hp ↦ ?_) (addHaar_setOf_linear_eq μ hf c)
    have h₁ : c ≤ f p := hp.1.2
    have h₂ : c ≤ f (σ p) := hp.2.2
    rw [hfσ] at h₂
    exact le_antisymm (by linarith) h₁
  calc μ S = μ ((S ∩ {p | c ≤ f p}) ∪ σ ⁻¹' (S ∩ {p | c ≤ f p})) := congrArg μ hunion
    _ = _ := by
      rw [measure_union₀ (hH.preimage hσ.quasiMeasurePreserving) hdisj, hσ.measure_preimage hH,
        two_mul]

/-- 点対称な図形の面積・体積は，対称の中心を通る直線・平面で切った半分の2倍：図形 S（null 可測）が
点 c に関する対称移動 p ↦ 2c - p で S に移るとき，S の測度は S のうち f(p) ≥ f(c)（f は 0 でない
線形写像）の部分の測度の2倍。`volume_eq_two_mul_of_symm` で σ(p) = 2c - p の場合。 -/
theorem volume_eq_two_mul_of_symm_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {S : Set E} {c : E} (hS : ∀ p ∈ S, (2 : ℝ) • c - p ∈ S)
    (hm : NullMeasurableSet S μ) {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    μ S = 2 * μ (S ∩ {p | f c ≤ f p}) :=
  volume_eq_two_mul_of_symm μ (Measure.measurePreserving_sub_left μ ((2 : ℝ) • c))
    (sub_sub_cancel _) hS hm hf fun p ↦ by simp

/-- 直線 y = x について対称な図形の面積は，y ≤ x の部分の面積の2倍：図形 S（null 可測）が x と y を
入れ替える対称移動で S に移るとき，S の面積は S のうち y ≤ x の部分の面積の2倍。
`volume_eq_two_mul_of_symm` で σ(x, y) = (y, x)，f(x, y) = x - y，c = 0 の場合。 -/
theorem volume_eq_two_mul_of_symm_swap {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, p.swap ∈ S)
    (hm : NullMeasurableSet S) : volume S = 2 * volume (S ∩ {p | p.2 ≤ p.1}) := by
  have hf : LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ ≠ 0 := fun h ↦ by
    simpa using LinearMap.congr_fun h (1, 0)
  simpa using volume_eq_two_mul_of_symm volume Measure.measurePreserving_swap Prod.swap_swap hS hm
    hf (c := 0) fun p ↦ by simp

/-- 直線 y = x について対称な図形の面積は，x ≤ y の部分の面積の2倍：
`volume_eq_two_mul_of_symm` で σ(x, y) = (y, x)，f(x, y) = y - x，c = 0 の場合。 -/
theorem volume_eq_two_mul_of_symm_swap' {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, p.swap ∈ S)
    (hm : NullMeasurableSet S) : volume S = 2 * volume (S ∩ {p | p.1 ≤ p.2}) := by
  have hf : LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ ≠ 0 := fun h ↦ by
    simpa using LinearMap.congr_fun h (0, 1)
  simpa using volume_eq_two_mul_of_symm volume Measure.measurePreserving_swap Prod.swap_swap hS hm
    hf (c := 0) fun p ↦ by simp

/-- x 軸について対称な図形の面積は，x 軸より下の部分の面積の2倍：図形 S（null 可測）が x 軸に
関する対称移動 (x, y) ↦ (x, -y) で S に移るとき，S の面積は S のうち y ≤ 0 の部分の面積の2倍。
`volume_eq_two_mul_of_symm` で σ(x, y) = (x, -y)，f(x, y) = -y，c = 0 の場合。 -/
theorem volume_eq_two_mul_of_symm_xAxis {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, (p.1, -p.2) ∈ S)
    (hm : NullMeasurableSet S) : volume S = 2 * volume (S ∩ {p | p.2 ≤ 0}) := by
  have hf : -LinearMap.snd ℝ ℝ ℝ ≠ 0 := fun h ↦ by simpa using LinearMap.congr_fun h (0, 1)
  simpa using volume_eq_two_mul_of_symm volume
    ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume))
    (fun p ↦ by simp) hS hm hf (c := 0) fun p ↦ by simp

/-- x 軸について対称な図形の面積は，x 軸より上の部分の面積の2倍：
`volume_eq_two_mul_of_symm` で σ(x, y) = (x, -y)，f(x, y) = y，c = 0 の場合。 -/
theorem volume_eq_two_mul_of_symm_xAxis' {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, (p.1, -p.2) ∈ S)
    (hm : NullMeasurableSet S) : volume S = 2 * volume (S ∩ {p | 0 ≤ p.2}) := by
  have hf : LinearMap.snd ℝ ℝ ℝ ≠ 0 := fun h ↦ by simpa using LinearMap.congr_fun h (0, 1)
  simpa using volume_eq_two_mul_of_symm volume
    ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume))
    (fun p ↦ by simp) hS hm hf (c := 0) fun p ↦ by simp

/-- y 軸について対称な図形の面積は，y 軸より右の部分の面積の2倍：図形 S（null 可測）が y 軸に
関する対称移動 (x, y) ↦ (-x, y) で S に移るとき，S の面積は S のうち x ≥ 0 の部分の面積の2倍。
`volume_eq_two_mul_of_symm` で σ(x, y) = (-x, y)，f(x, y) = x，c = 0 の場合。 -/
theorem volume_eq_two_mul_of_symm_yAxis {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, (-p.1, p.2) ∈ S)
    (hm : NullMeasurableSet S) : volume S = 2 * volume (S ∩ {p | 0 ≤ p.1}) := by
  have hf : LinearMap.fst ℝ ℝ ℝ ≠ 0 := fun h ↦ by simpa using LinearMap.congr_fun h (1, 0)
  simpa using volume_eq_two_mul_of_symm volume
    ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume))
    (fun p ↦ by simp) hS hm hf (c := 0) fun p ↦ by simp

/-- a ≤ b で，f，g が a ≤ x ≤ b で積分可能で f(x) ≤ g(x) のとき，2曲線 y = f(x), y = g(x) と
2直線 x = a, x = b で囲まれた図形の面積は ∫_a^b (g(x) - f(x)) dx。
縦線集合の面積 `volume_between_cc` で s = [a, b] の場合。 -/
theorem area_between {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hfi : IntegrableOn f (Icc a b)) (hgi : IntegrableOn g (Icc a b))
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    (volume {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (f p.1) (g p.1)}).toReal =
      ∫ x in a..b, (g x - f x) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun x ↦ g x - f x :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ sub_nonneg.2 (hfg x hx)
  -- f，g を，a ≤ x ≤ b でほとんど至るところ等しい可測関数 f'，g' に取り替える
  obtain ⟨f', hf', hff'⟩ := hfi.aemeasurable
  obtain ⟨g', hg', hgg'⟩ := hgi.aemeasurable
  have hset : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (f p.1) (g p.1)} =ᵐ[volume]
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (f' p.1) (g' p.1)} := by
    have h := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) |>.ae
        (((ae_restrict_iff' measurableSet_Icc).1 hff').and
          ((ae_restrict_iff' measurableSet_Icc).1 hgg'))
    filter_upwards [h] with p hp
    exact and_congr_right fun hx ↦ by rw [hp.1 hx, hp.2 hx]
  have hint : ∫⁻ x in Icc a b, ENNReal.ofReal (g' x - f' x) =
      ∫⁻ x in Icc a b, ENNReal.ofReal (g x - f x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hff', hgg'] with x h₁ h₂
    rw [h₁, h₂]
  rw [measure_congr hset, volume_between_cc hf' hg' measurableSet_Icc, hint,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ g x - f x) (hgi.sub hfi) hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- c ≤ d で，f，g が c ≤ y ≤ d で積分可能で f(y) ≤ g(y) のとき，2曲線 x = f(y), x = g(y) と
2直線 y = c, y = d で囲まれた図形の面積は ∫_c^d (g(y) - f(y)) dy（y で積分する面積）。
`area_between` で x と y を入れ替えた場合。 -/
theorem area_between_y {f g : ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hfi : IntegrableOn f (Icc c d)) (hgi : IntegrableOn g (Icc c d))
    (hfg : ∀ y ∈ Icc c d, f y ≤ g y) :
    (volume {p : ℝ × ℝ | p.2 ∈ Icc c d ∧ p.1 ∈ Icc (f p.2) (g p.2)}).toReal =
      ∫ y in c..d, (g y - f y) := by
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) :=
    Measure.measurePreserving_swap
  rw [← area_between hcd hfi hgi hfg, ← hswap.measure_preimage_equiv]
  rfl

/-- 2曲線で挟まれた図形の面積（上下を決めない形）：a ≤ b で，u，v が a ≤ x ≤ b で連続のとき，
2曲線 y = u(x)，y = v(x) と2直線 x = a，x = b で囲まれた図形（a ≤ x ≤ b で y が u(x) と v(x) の
間にある部分）の面積は ∫_a^b |u(x) - v(x)| dx（`ENNReal` の形）。 -/
theorem volume_between_uIcc {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ uIcc (u p.1) (v p.1)} =
      ENNReal.ofReal (∫ x in a..b, |u x - v x|) := by
  -- u，v を [a, b] の外へ端の値で延ばし，ℝ 全体で連続な関数にする
  set c : ℝ → ℝ := fun x ↦ max a (min b x)
  have hc : ∀ x, c x ∈ Icc a b := fun x ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hc' : ∀ x ∈ Icc a b, c x = x := fun x hx ↦ by simp [c, hx.1, hx.2]
  have hcc : Continuous c := by fun_prop
  have hu' : Continuous (u ∘ c) := hu.comp_continuous hcc hc
  have hv' : Continuous (v ∘ c) := hv.comp_continuous hcc hc
  have hset : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ uIcc (u p.1) (v p.1)} =
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (min ((u ∘ c) p.1) ((v ∘ c) p.1))
        (max ((u ∘ c) p.1) ((v ∘ c) p.1))} := by
    ext p
    exact and_congr_right fun hp ↦ by simp only [Function.comp_apply, hc' _ hp, uIcc]
  rw [hset, volume_between_cc (hu'.min hv').measurable (hu'.max hv').measurable measurableSet_Icc,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ |u x - v x|)
      ((hu.sub hv).abs.integrableOn_Icc) (ae_of_all _ fun _ ↦ abs_nonneg _)]
  refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  simp only [Function.comp_apply, hc' x hx, max_sub_min_eq_abs']

/-- 2曲線で挟まれた図形の面積（上下を決めない形）：a ≤ b で，u，v が a ≤ x ≤ b で連続のとき，
2曲線 y = u(x)，y = v(x) と2直線 x = a，x = b で囲まれた図形の面積は ∫_a^b |u(x) - v(x)| dx。
`volume_between_uIcc` を実数の値で書いたもの。a ≤ x ≤ b で u ≤ v なら `area_between`。 -/
theorem area_between_uIcc {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    (volume {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ uIcc (u p.1) (v p.1)}).toReal =
      ∫ x in a..b, |u x - v x| := by
  rw [volume_between_uIcc hab hu hv,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _)]

/-- 囲まれた図形の面積（2曲線が区間の一部で重なってもよい形）：a ≤ b で，u，v が a ≤ x ≤ b で連続で
u(x) ≤ v(x) のとき，S で囲まれた部分（境界を含む）の面積は ∫_a^b (v(x) - u(x)) dx。ただし
a < x < b，u(x) < y < v(x) の部分 R は S と交わらず，R に境界を加えた部分のうち R に入らない点は
すべて S 上にあり，R の外の S 上にない点を含む連結成分は有界でないとする。u(x) = v(x) となる区間では
2曲線の重なった部分が囲まれた図形に入るとは限らず，`closure_enclosed_eq_between` のような図形の
等式は成り立つとは限らないが，重なった部分の面積は 0 なので，面積の等式は成り立つ。 -/
theorem area_closure_enclosed {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) (hab : a ≤ b)
    (huv : ∀ x ∈ Icc a b, u x ≤ v x) (hRS : regionBetween u v (Ioo a b) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Icc a b → q.2 ∈ Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Ioo a b))
    (hout : ∀ p, p ∉ S → p ∉ regionBetween u v (Ioo a b) →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    (volume (closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)})).toReal =
      ∫ x in a..b, (v x - u x) := by
  have hsub : regionBetween u v (Ioo a b) ⊆
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (u p.1) (v p.1)} :=
    fun q hq ↦ ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  have hfin := (isCompact_between hu hv).measure_lt_top (μ := volume)
  have hle := measure_mono (μ := volume) (closure_minimal hsub (isClosed_between hu hv))
  rw [enclosed_eq_regionBetween hu hv hRS hKS hout]
  -- 閉包は R と，R に境界をすべて加えた縦線集合の間にあり，両者の面積はどちらも ∫ (v - u)
  refine le_antisymm ?_ ?_
  · rw [← area_between hab hu.integrableOn_Icc hv.integrableOn_Icc huv]
    exact ENNReal.toReal_mono hfin.ne hle
  · have hR : (volume (regionBetween u v (Ioo a b))).toReal = ∫ x in a..b, (v x - u x) := by
      rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral
          (hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (hv.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
          fun x hx ↦ huv x (Ioo_subset_Icc_self hx)]
      simp only [Pi.sub_apply]
      rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x hx ↦
          sub_nonneg.2 (huv x (Ioo_subset_Icc_self hx))),
        intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    rw [← hR]
    exact ENNReal.toReal_mono (hle.trans_lt hfin).ne (measure_mono subset_closure)

/-- ベータ積分の公式の面積版：a ≤ b，k ≥ 0，u，v が a ≤ x ≤ b で連続で，a ≤ x ≤ b において
v(x) - u(x) = k(x - a)^m (b - x)^n のとき，2曲線 y = u(x)，y = v(x) と2直線 x = a，x = b で
囲まれた図形（a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の部分）の面積は
k · m! n!/(m + n + 1)! · (b - a)^(m + n + 1)。 -/
theorem area_between_sub_pow_mul_sub_pow {u v : ℝ → ℝ} {k a b : ℝ} {m n : ℕ} (hk : 0 ≤ k)
    (hab : a ≤ b) (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h : ∀ x ∈ Icc a b, v x - u x = k * (x - a) ^ m * (b - x) ^ n) :
    (volume {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (u p.1) (v p.1)}).toReal =
      k * (m.factorial * n.factorial / (m + n + 1).factorial * (b - a) ^ (m + n + 1)) := by
  have hg0 : 0 ≤ᵐ[volume.restrict (Icc a b)] fun x ↦ k * ((x - a) ^ m * (b - x) ^ n) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
      mul_nonneg hk
        (mul_nonneg (pow_nonneg (sub_nonneg.2 hx.1) m) (pow_nonneg (sub_nonneg.2 hx.2) n))
  -- 直線 x = x₀ での切り口は u(x₀) ≤ y ≤ v(x₀) で，長さは v(x₀) - u(x₀) = k(x₀ - a)^m (b - x₀)^n。
  have hvol : volume {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (u p.1) (v p.1)} =
      ∫⁻ x in Icc a b, ENNReal.ofReal (k * ((x - a) ^ m * (b - x) ^ n)) := by
    rw [Measure.volume_eq_prod,
      Measure.prod_apply (NyushiMath.isClosed_between hu hv).measurableSet,
      ← lintegral_indicator measurableSet_Icc]
    congr 1
    funext x
    by_cases hx : x ∈ Icc a b
    · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (u p.1) (v p.1)} =
          Icc (u x) (v x) := by
        ext y
        simp only [mem_preimage, mem_ofPred_eq, hx, true_and]
      rw [this, Real.volume_Icc, indicator_of_mem hx, h x hx, mul_assoc]
    · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (u p.1) (v p.1)} = ∅ := by
        ext y
        simp only [mem_preimage, mem_ofPred_eq, hx, false_and, mem_empty_iff_false]
      rw [this, measure_empty, indicator_of_notMem hx]
  rw [hvol, ← ofReal_integral_eq_lintegral_ofReal (by fun_prop : Continuous fun x : ℝ ↦
      k * ((x - a) ^ m * (b - x) ^ n)).integrableOn_Icc hg0,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg0), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    NyushiMath.integral_sub_pow_mul_sub_pow]

/-- 面積の1/6公式：a ≤ b，k ≥ 0，u，v が a ≤ x ≤ b で連続で，a ≤ x ≤ b において
v(x) - u(x) = k(x - a)(b - x) のとき，2曲線 y = u(x)，y = v(x) と2直線 x = a，x = b で囲まれた図形
（a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の部分）の面積は k(b - a)³/6。
`area_between_sub_pow_mul_sub_pow` で m = n = 1 の場合。 -/
theorem area_between_sub_mul_sub {u v : ℝ → ℝ} {k a b : ℝ} (hk : 0 ≤ k) (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h : ∀ x ∈ Icc a b, v x - u x = k * (x - a) * (b - x)) :
    (volume {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (u p.1) (v p.1)}).toReal =
      k * (b - a) ^ 3 / 6 := by
  rw [area_between_sub_pow_mul_sub_pow (m := 1) (n := 1) hk hab hu hv fun x hx ↦ by
    rw [h x hx, pow_one, pow_one]]
  simp [Nat.factorial]
  ring

/-- ベータ積分の公式の面積版（2つのグラフで囲まれた部分）：u，v が連続で，
v(x) - u(x) = k(x - a)^m (b - x)^n（k > 0，a < b，m，n ≥ 1）のとき，2つのグラフ y = u(x)，
y = v(x) の和集合 S で囲まれた部分（境界を含む）の面積は k · m! n!/(m + n + 1)! · (b - a)^(m + n + 1)
（3次関数のグラフと接線で囲まれた部分の 1/12公式など）。囲まれた部分は a ≤ x ≤ b，
u(x) ≤ y ≤ v(x) の部分（`closure_enclosed_graph_union_graph`）で，その面積は
`area_between_sub_pow_mul_sub_pow`。 -/
theorem area_closure_enclosed_sub_pow_mul_sub_pow {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hS : ∀ q, q ∈ S ↔ q.2 = u q.1 ∨ q.2 = v q.1)
    {k a b : ℝ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : 0 < k) (hab : a < b)
    (h : ∀ x, v x - u x = k * (x - a) ^ m * (b - x) ^ n) :
    (volume (closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)})).toReal =
      k * (m.factorial * n.factorial / (m + n + 1).factorial * (b - a) ^ (m + n + 1)) := by
  -- a < x < b では v(x) - u(x) > 0
  have huv (x : ℝ) (hx : x ∈ Ioo a b) : u x < v x := by
    have := mul_pos (mul_pos hk (pow_pos (sub_pos.2 hx.1) m)) (pow_pos (sub_pos.2 hx.2) n)
    linarith [h x]
  -- x = a，b では v(x) - u(x) = 0
  have ha : u a = v a := by
    linarith [h a, show k * (a - a) ^ m * (b - a) ^ n = 0 by simp [zero_pow hm]]
  have hb : u b = v b := by
    linarith [h b, show k * (b - a) ^ m * (b - b) ^ n = 0 by simp [zero_pow hn]]
  -- x < a，x > b では v(x) - u(x) ≠ 0
  have hne (x : ℝ) (hx : x ∉ Icc a b) : u x ≠ v x := by
    have hxa : x - a ≠ 0 := sub_ne_zero.2 fun h ↦ hx (by rw [h]; exact ⟨le_rfl, hab.le⟩)
    have hbx : b - x ≠ 0 := sub_ne_zero.2 fun h ↦ hx (by rw [← h]; exact ⟨hab.le, le_rfl⟩)
    intro he
    have := h x
    rw [he, sub_self] at this
    exact mul_ne_zero (mul_ne_zero hk.ne' (pow_ne_zero m hxa)) (pow_ne_zero n hbx) this.symm
  rw [NyushiMath.closure_enclosed_graph_union_graph hu hv hS hab huv ha hb hne]
  exact area_between_sub_pow_mul_sub_pow hk.le hab.le hu.continuousOn hv.continuousOn fun x _ ↦ h x

/-- 面積の1/6公式（2つのグラフで囲まれた部分）：u，v が連続で，v(x) - u(x) = k(x - a)(b - x)
（k > 0，a < b）のとき，2つのグラフ y = u(x)，y = v(x) の和集合 S で囲まれた部分（境界を含む）の
面積は k(b - a)³/6（放物線と直線，2つの放物線で囲まれた部分など）。
`area_closure_enclosed_sub_pow_mul_sub_pow` で m = n = 1 の場合。 -/
theorem area_closure_enclosed_sub_mul_sub {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hS : ∀ q, q ∈ S ↔ q.2 = u q.1 ∨ q.2 = v q.1)
    {k a b : ℝ} (hk : 0 < k) (hab : a < b) (h : ∀ x, v x - u x = k * (x - a) * (b - x)) :
    (volume (closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)})).toReal =
      k * (b - a) ^ 3 / 6 := by
  rw [area_closure_enclosed_sub_pow_mul_sub_pow hu hv hS one_ne_zero one_ne_zero hk hab
    fun x ↦ by rw [h x, pow_one, pow_one]]
  simp [Nat.factorial]
  ring

/-- 媒介変数表示の曲線の下の面積：a ≤ b，x(t) は [a, b] で連続で a < t < b で x'(t) > 0，
y(t) は [a, b] で連続かつ 0 以上のとき，曲線 (x(t), y(t))（a ≤ t ≤ b）と x 軸で挟まれた図形
（各 t について点 (x(t), v)，0 ≤ v ≤ y(t) の全体）の面積は ∫ y dx = ∫_a^b y(t) x'(t) dt。 -/
theorem area_param {x x' y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Icc a b))
    (hx' : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < x' t)
    (hy : ContinuousOn y (Icc a b)) (hy0 : ∀ t ∈ Icc a b, 0 ≤ y t) :
    (volume {p : ℝ × ℝ | ∃ t ∈ Icc a b, p.1 = x t ∧ 0 ≤ p.2 ∧ p.2 ≤ y t}).toReal =
      ∫ t in a..b, y t * x' t := by
  -- x は [a, b] で狭義単調増加で，[a, b] を [x(a), x(b)] の上へうつす。
  have hmono : StrictMonoOn x (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b) hx
    (by
      rw [interior_Icc]
      intro t ht
      rw [(hx' t ht).deriv]
      exact hpos t ht)
  have hX : x a ≤ x b := hmono.monotoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hsurj (u : ℝ) (hu : u ∈ Icc (x a) (x b)) : ∃ t ∈ Icc a b, x t = u :=
    intermediate_value_Icc hab hx hu
  have hxmem (t : ℝ) (ht : t ∈ Icc a b) : x t ∈ Icc (x a) (x b) :=
    ⟨hmono.monotoneOn (left_mem_Icc.2 hab) ht ht.1,
      hmono.monotoneOn ht (right_mem_Icc.2 hab) ht.2⟩
  -- 曲線は連続関数 g のグラフ v = g(u)（g(x(t)) = y(t)）になる。
  obtain ⟨g, hg, hgx⟩ := NyushiMath.exists_continuous_comp_eq_of_strictMonoOn hab hy hx hmono
  have hg0 (u : ℝ) (hu : u ∈ Icc (x a) (x b)) : 0 ≤ g u := by
    obtain ⟨t, ht, rfl⟩ := hsurj u hu
    rw [hgx t ht]
    exact hy0 t ht
  -- 図形は x(a) ≤ u ≤ x(b)，0 ≤ v ≤ g(u) と表せる。
  have hregion : {p : ℝ × ℝ | ∃ t ∈ Icc a b, p.1 = x t ∧ 0 ≤ p.2 ∧ p.2 ≤ y t} =
      {p : ℝ × ℝ | p.1 ∈ Icc (x a) (x b) ∧ p.2 ∈ Icc ((fun _ ↦ (0 : ℝ)) p.1) (g p.1)} := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨t, ht, rfl, h₀, h₁⟩
      exact ⟨hxmem t ht, h₀, by rwa [hgx t ht]⟩
    · rintro ⟨hu, h₀, h₁⟩
      obtain ⟨t, ht, rfl⟩ := hsurj u hu
      exact ⟨t, ht, rfl, h₀, by rwa [← hgx t ht]⟩
  rw [hregion, area_between hX continuous_const.integrableOn_Icc
    hg.integrableOn_Icc hg0]
  simp only [sub_zero]
  -- 置換積分 u = x(t)。
  rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    (hx.mono (by rw [uIcc_of_le hab])) (by simpa [min_eq_left hab, max_eq_right hab] using hx')
    (by simpa [min_eq_left hab, max_eq_right hab] using fun t ht ↦ (hpos t ht).le)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  simp only [Function.comp_apply, hgx t ht]

/-- 0 ≤ r₁ ≤ r₂ のとき，円環 r₁² ≤ y² + z² ≤ r₂² の面積は π(r₂² - r₁²)。 -/
theorem volume_annulus {r₁ r₂ : ℝ} (h₀ : 0 ≤ r₁) (h₁ : r₁ ≤ r₂) :
    volume {w : ℝ × ℝ | r₁ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 ≤ r₂ ^ 2} =
      ENNReal.ofReal (π * (r₂ ^ 2 - r₁ ^ 2)) := by
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  have hset : Complex.measurableEquivRealProd ⁻¹'
      {w : ℝ × ℝ | r₁ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 ≤ r₂ ^ 2} =
      Metric.closedBall 0 r₂ \ Metric.ball 0 r₁ := by
    ext z
    have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_ofPred_eq, mem_sdiff,
      Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt, hz]
    rw [sq_le_sq₀ h₀ (norm_nonneg z), sq_le_sq₀ (norm_nonneg z) (h₀.trans h₁), and_comm]
  rw [hset, measure_sdiff
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall h₁))
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Complex.volume_closedBall, Complex.volume_ball, ← ENNReal.ofReal_pow (h₀.trans h₁),
    ← ENNReal.ofReal_pow h₀, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  ring

/-- 円の面積：r ≥ 0 のとき，中心 (a, b)，半径 r の円板 (x - a)² + (y - b)² ≤ r² の面積は πr²。
平行移動して `volume_annulus` で r₁ = 0 の場合にする。 -/
theorem volume_closedDisk (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume {p : ℝ × ℝ | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 ≤ r ^ 2} = ENNReal.ofReal (π * r ^ 2) := by
  have e : {p : ℝ × ℝ | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 ≤ r ^ 2} = (fun p : ℝ × ℝ ↦ p + (-a, -b)) ⁻¹'
      {w : ℝ × ℝ | (0 : ℝ) ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, Prod.fst_add, Prod.snd_add, ← sub_eq_add_neg]
    exact ⟨fun h ↦ ⟨by rw [zero_pow two_ne_zero]; positivity, h⟩, fun h ↦ h.2⟩
  rw [e, measure_preimage_add_right, volume_annulus le_rfl hr]
  congr 1
  ring

/-- 円の面積（境界を含まない）：r ≥ 0 のとき，中心 (a, b)，半径 r の開円板
(x - a)² + (y - b)² < r² の面積は πr²。 -/
theorem volume_openDisk (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume {p : ℝ × ℝ | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 < r ^ 2} = ENNReal.ofReal (π * r ^ 2) := by
  have e : {p : ℝ × ℝ | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 < r ^ 2} = (fun p : ℝ × ℝ ↦ p + (-a, -b)) ⁻¹'
      {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, Prod.fst_add, Prod.snd_add, ← sub_eq_add_neg]
  rw [e, measure_preimage_add_right,
    ← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  have hset : Complex.measurableEquivRealProd ⁻¹' {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} =
      Metric.ball 0 r := by
    ext z
    have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_ofPred_eq,
      Metric.mem_ball, dist_zero_right, hz]
    exact sq_lt_sq₀ (norm_nonneg z) hr
  rw [hset, Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- 楕円の面積：a, b > 0 のとき，(x - x₀)²/a² + (y - y₀)²/b² ≤ 1 の表す図形の面積は πab
（半径 1 の円板 `volume_closedDisk` を x 軸方向に a 倍，y 軸方向に b 倍に拡大したもの）。
楕円で囲まれた部分は `closure_enclosed_ellipse` でこの図形に言い換える。 -/
theorem volume_ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ : ℝ) :
    volume {p : ℝ × ℝ | (p.1 - x₀) ^ 2 / a ^ 2 + (p.2 - y₀) ^ 2 / b ^ 2 ≤ 1} =
      ENNReal.ofReal (π * a * b) := by
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prodMap (a⁻¹ • LinearMap.id) (b⁻¹ • LinearMap.id) with hL
  have hdet : LinearMap.det L = (a * b)⁻¹ := by
    simp [hL, LinearMap.det_prodMap, mul_inv_rev, mul_comm]
  have hset : {p : ℝ × ℝ | (p.1 - x₀) ^ 2 / a ^ 2 + (p.2 - y₀) ^ 2 / b ^ 2 ≤ 1} =
      L ⁻¹' {p | (p.1 - x₀ / a) ^ 2 + (p.2 - y₀ / b) ^ 2 ≤ 1 ^ 2} := by
    ext p
    simp only [hL, mem_ofPred_eq, mem_preimage, LinearMap.prodMap_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]
    rw [show (a⁻¹ * p.1 - x₀ / a) ^ 2 + (b⁻¹ * p.2 - y₀ / b) ^ 2 =
      (p.1 - x₀) ^ 2 / a ^ 2 + (p.2 - y₀) ^ 2 / b ^ 2 by ring, one_pow]
  rw [hset, Measure.addHaar_preimage_linearMap _ (by rw [hdet]; positivity), hdet, inv_inv,
    abs_of_pos (by positivity), volume_closedDisk _ _ zero_le_one,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `volume_polar_between` で使う特別な場合：-π ≤ a ≤ b ≤ π のとき。
偏角がほぼ極座標 `polarCoord` の範囲 -π < θ < π に収まるので，極座標で積分する。 -/
private theorem volume_polar_between_neg_pi_pi {ρ₁ ρ₂ : ℝ → ℝ} {a b : ℝ} (ha : -π ≤ a) (hab : a ≤ b)
    (hb : b ≤ π) (hρ₁ : ContinuousOn ρ₁ (Icc a b)) (hρ₂ : ContinuousOn ρ₂ (Icc a b))
    (h₀ : ∀ θ ∈ Icc a b, 0 ≤ ρ₁ θ) (h₁ : ∀ θ ∈ Icc a b, ρ₁ θ ≤ ρ₂ θ) :
    volume {p : ℝ × ℝ | ∃ θ ∈ Icc a b, ∃ r ∈ Icc (ρ₁ θ) (ρ₂ θ), p = (r * cos θ, r * sin θ)} =
      ENNReal.ofReal (∫ θ in a..b, 1 / 2 * (ρ₂ θ ^ 2 - ρ₁ θ ^ 2)) := by
  set S := {p : ℝ × ℝ | ∃ θ ∈ Icc a b, ∃ r ∈ Icc (ρ₁ θ) (ρ₂ θ), p = (r * cos θ, r * sin θ)}
  set K : Set (ℝ × ℝ) := {p | p.2 ∈ Icc a b ∧ p.1 ∈ Icc (ρ₁ p.2) (ρ₂ p.2)}
  -- S は rθ 平面の縦線集合 K の極座標による像で，コンパクトなので可測。
  have hKc : IsCompact K := by
    have : K = Prod.swap '' {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (ρ₁ p.1) (ρ₂ p.1)} := by
      rw [image_swap_eq_preimage_swap]
      rfl
    rw [this]
    exact (isCompact_between hρ₁ hρ₂).image continuous_swap
  have hK : MeasurableSet K := hKc.isClosed.measurableSet
  have hSK : S = (fun q : ℝ × ℝ ↦ (q.1 * cos q.2, q.1 * sin q.2)) '' K := by
    ext p
    constructor
    · rintro ⟨θ, hθ, r, hr, rfl⟩
      exact ⟨(r, θ), ⟨hθ, hr⟩, rfl⟩
    · rintro ⟨⟨r, θ⟩, ⟨hθ, hr⟩, rfl⟩
      exact ⟨θ, hθ, r, hr, rfl⟩
  have hS : MeasurableSet S := by
    rw [hSK]
    exact (hKc.image (by fun_prop)).isClosed.measurableSet
  -- 極座標の範囲（r > 0，-π < θ < π）では，(r cos θ, r sin θ) ∈ S ⇔ (r, θ) ∈ K。
  have hmem : ∀ p ∈ polarCoord.target, polarCoord.symm p ∈ S ↔ p ∈ K := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ioi] at hr
    simp only [mem_Ioo] at hθ
    change (r * cos θ, r * sin θ) ∈ S ↔ _
    constructor
    · rintro ⟨θ', hθ', r', hr', heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hc, hs⟩ := heq
      have hrr : r = r' := by
        have e (r t : ℝ) : r ^ 2 = (r * cos t) ^ 2 + (r * sin t) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
        have h2 : r ^ 2 = r' ^ 2 := by rw [e r θ, e r' θ', hc, hs]
        exact (pow_left_inj₀ hr.le ((h₀ θ' hθ').trans hr'.1) two_ne_zero).1 h2
      subst hrr
      have hcos : cos θ = cos θ' := mul_left_cancel₀ hr.ne' hc
      have hsin : sin θ = sin θ' := mul_left_cancel₀ hr.ne' hs
      obtain rfl : θ = θ' := eq_of_cos_eq_of_sin_eq
        (abs_sub_lt_iff.2 ⟨by linarith [hθ.2, hθ'.1], by linarith [hθ.1, hθ'.2]⟩) hcos hsin
      exact ⟨hθ', hr'⟩
    · rintro ⟨hθ', hr'⟩
      exact ⟨θ, hθ', r, hr', rfl⟩
  -- θ を止めて r で積分すると ∫ r dr = ½(ρ₂(θ)² - ρ₁(θ)²)。
  have hin (θ : ℝ) : ∫⁻ r in Ioi 0, K.indicator (fun p ↦ ENNReal.ofReal p.1) (r, θ) =
      (Icc a b).indicator (fun θ ↦ ENNReal.ofReal (1 / 2 * (ρ₂ θ ^ 2 - ρ₁ θ ^ 2))) θ := by
    by_cases hθ : θ ∈ Icc a b
    · have : (fun r ↦ K.indicator (fun p ↦ ENNReal.ofReal p.1) (r, θ)) =
          (Icc (ρ₁ θ) (ρ₂ θ)).indicator fun r ↦ ENNReal.ofReal r := by
        ext r
        by_cases hr : r ∈ Icc (ρ₁ θ) (ρ₂ θ)
        · rw [indicator_of_mem hr, indicator_of_mem (show (r, θ) ∈ K from ⟨hθ, hr⟩)]
        · rw [indicator_of_notMem hr, indicator_of_notMem fun h : (r, θ) ∈ K ↦ hr h.2]
      rw [this, setLIntegral_congr Ioi_ae_eq_Ici, setLIntegral_indicator measurableSet_Icc,
        inter_eq_left.2 (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 (h₀ θ hθ))),
        indicator_of_mem hθ,
        ← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ ↦ x) continuous_id.integrableOn_Icc
          (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ (h₀ θ hθ).trans hx.1),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (h₁ θ hθ), integral_id]
      congr 1
      ring
    · rw [indicator_of_notMem hθ]
      simp only [indicator_of_notMem fun h : (_, θ) ∈ K ↦ hθ h.1, lintegral_zero]
  have hcongr : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • S.indicator 1 (polarCoord.symm p) =
      ∫⁻ p in polarCoord.target, K.indicator (fun p ↦ ENNReal.ofReal p.1) p := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
    by_cases h : p ∈ K
    · rw [indicator_of_mem ((hmem p hp).2 h), indicator_of_mem h]
      simp
    · rw [indicator_of_notMem (fun h' ↦ h ((hmem p hp).1 h')), indicator_of_notMem h]
      simp
  rw [← lintegral_indicator_one hS, ← lintegral_comp_polarCoord_symm, hcongr, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ (Measurable.indicator (by fun_prop) hK).aemeasurable]
  simp only [hin]
  rw [setLIntegral_congr Ioo_ae_eq_Icc, setLIntegral_indicator measurableSet_Icc,
    inter_eq_left.2 (Icc_subset_Icc ha hb), intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  refine (ofReal_integral_eq_lintegral_ofReal
    (((hρ₂.pow 2).sub (hρ₁.pow 2)).integrableOn_Icc.const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ ↦ ?_)).symm
  exact mul_nonneg (by norm_num) (sub_nonneg.2 (pow_le_pow_left₀ (h₀ θ hθ) (h₁ θ hθ) 2))

/-- 極方程式の面積の公式（2曲線の間）：a ≤ b ≤ a + 2π で ρ₁，ρ₂ が連続，0 ≤ ρ₁(θ) ≤ ρ₂(θ) の
とき，2曲線 r = ρ₁(θ)，r = ρ₂(θ) の間の a ≤ θ ≤ b の部分（ρ₁(θ) ≤ r ≤ ρ₂(θ) を満たす点
(r cos θ, r sin θ) の全体）の面積は ∫_a^b ½(ρ₂(θ)² - ρ₁(θ)²) dθ。
b = a + 2π（曲線が原点を1周する）でもよい。 -/
theorem volume_polar_between {ρ₁ ρ₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + 2 * π)
    (hρ₁ : ContinuousOn ρ₁ (Icc a b)) (hρ₂ : ContinuousOn ρ₂ (Icc a b))
    (h₀ : ∀ θ ∈ Icc a b, 0 ≤ ρ₁ θ) (h₁ : ∀ θ ∈ Icc a b, ρ₁ θ ≤ ρ₂ θ) :
    volume {p : ℝ × ℝ | ∃ θ ∈ Icc a b, ∃ r ∈ Icc (ρ₁ θ) (ρ₂ θ), p = (r * cos θ, r * sin θ)} =
      ENNReal.ofReal (∫ θ in a..b, 1 / 2 * (ρ₂ θ ^ 2 - ρ₁ θ ^ 2)) := by
  -- 原点のまわりの角 t = a + π の回転 L で，偏角 -π ～ b - t の図形からうつる。
  set t := a + π with ht
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (cos t, sin t) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (-sin t, cos t) with hL
  have hdet : LinearMap.det L = 1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL]
    nlinarith [sin_sq_add_cos_sq t]
  have hrot (r θ : ℝ) : L (r * cos θ, r * sin θ) = (r * cos (θ + t), r * sin (θ + t)) := by
    simp only [hL, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, cos_add, sin_add]
    congr 1 <;> ring
  have hmaps : MapsTo (· + t) (Icc (-π) (b - t)) (Icc a b) := fun θ hθ ↦
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have himage : {p : ℝ × ℝ | ∃ θ ∈ Icc a b, ∃ r ∈ Icc (ρ₁ θ) (ρ₂ θ),
      p = (r * cos θ, r * sin θ)} =
      L '' {p : ℝ × ℝ | ∃ θ ∈ Icc (-π) (b - t), ∃ r ∈ Icc (ρ₁ (θ + t)) (ρ₂ (θ + t)),
        p = (r * cos θ, r * sin θ)} := by
    ext p
    constructor
    · rintro ⟨θ, hθ, r, hr, rfl⟩
      refine ⟨(r * cos (θ - t), r * sin (θ - t)), ⟨θ - t, ⟨?_, ?_⟩, r, ?_, rfl⟩, ?_⟩
      · linarith [hθ.1]
      · linarith [hθ.2]
      · rwa [sub_add_cancel]
      · rw [hrot, sub_add_cancel]
    · rintro ⟨_, ⟨θ, hθ, r, hr, rfl⟩, rfl⟩
      exact ⟨θ + t, hmaps hθ, r, hr, hrot r θ⟩
  rw [himage, Measure.addHaar_image_linearMap, hdet, abs_one, ENNReal.ofReal_one, one_mul,
    volume_polar_between_neg_pi_pi (ρ₁ := fun θ ↦ ρ₁ (θ + t)) (ρ₂ := fun θ ↦ ρ₂ (θ + t)) le_rfl
      (by linarith) (by linarith) (hρ₁.comp (by fun_prop) hmaps) (hρ₂.comp (by fun_prop) hmaps)
      (fun θ hθ ↦ h₀ _ (hmaps hθ)) fun θ hθ ↦ h₁ _ (hmaps hθ),
    intervalIntegral.integral_comp_add_right (fun θ ↦ 1 / 2 * (ρ₂ θ ^ 2 - ρ₁ θ ^ 2)),
    sub_add_cancel, ht, neg_add_cancel_comm_assoc]

/-- 極方程式の面積の公式 S = ∫_a^b ½r² dθ：a ≤ b ≤ a + 2π で ρ が連続，ρ(θ) ≥ 0 のとき，
曲線 r = ρ(θ)（a ≤ θ ≤ b）と2つの半直線 θ = a，θ = b で囲まれた図形（0 ≤ r ≤ ρ(θ) を満たす点
(r cos θ, r sin θ) の全体）の面積は ∫_a^b ½ρ(θ)² dθ。
`volume_polar_between` で ρ₁ = 0 の場合。 -/
theorem area_polar {ρ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + 2 * π)
    (hρ : ContinuousOn ρ (Icc a b)) (hρ₀ : ∀ θ ∈ Icc a b, 0 ≤ ρ θ) :
    (volume {p : ℝ × ℝ | ∃ θ ∈ Icc a b, ∃ r ∈ Icc 0 (ρ θ),
      p = (r * cos θ, r * sin θ)}).toReal = ∫ θ in a..b, 1 / 2 * ρ θ ^ 2 := by
  rw [volume_polar_between (ρ₁ := fun _ ↦ 0) hab hb continuousOn_const hρ (fun _ _ ↦ le_rfl) hρ₀]
  simp only [zero_pow two_ne_zero, sub_zero]
  exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun θ _ ↦ by positivity)

/-- 扇形環の面積：0 ≤ r₁ ≤ r₂，α ≤ β ≤ α + 2π のとき，点 c からの距離が r₁ 以上 r₂ 以下で
c から見た偏角が α 以上 β 以下の点全体の面積は ½(r₂² - r₁²)(β - α)。
c を原点に平行移動すると，`volume_polar_between` で ρ₁，ρ₂ が定数の場合になる。 -/
theorem volume_annularSector_center (c : ℝ × ℝ) {r₁ r₂ α β : ℝ} (h₀ : 0 ≤ r₁) (h₁ : r₁ ≤ r₂)
    (hαβ : α ≤ β) (hβ : β ≤ α + 2 * π) :
    volume {p : ℝ × ℝ | ∃ ρ ∈ Icc r₁ r₂, ∃ θ ∈ Icc α β,
      p = (c.1 + ρ * cos θ, c.2 + ρ * sin θ)} =
      ENNReal.ofReal ((r₂ ^ 2 - r₁ ^ 2) * (β - α) / 2) := by
  have htr : {p : ℝ × ℝ | ∃ ρ ∈ Icc r₁ r₂, ∃ θ ∈ Icc α β,
      p = (c.1 + ρ * cos θ, c.2 + ρ * sin θ)} = (fun p ↦ p + -c) ⁻¹'
      {p : ℝ × ℝ | ∃ θ ∈ Icc α β, ∃ ρ ∈ Icc r₁ r₂, p = (ρ * cos θ, ρ * sin θ)} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, Prod.ext_iff, ← sub_eq_add_neg, Prod.fst_sub,
      Prod.snd_sub, sub_eq_iff_eq_add']
    exact ⟨fun ⟨ρ, hρ, θ, hθ, h⟩ ↦ ⟨θ, hθ, ρ, hρ, h⟩, fun ⟨θ, hθ, ρ, hρ, h⟩ ↦ ⟨ρ, hρ, θ, hθ, h⟩⟩
  rw [htr, measure_preimage_add_right, volume_polar_between hαβ hβ continuousOn_const
    continuousOn_const (fun _ _ ↦ h₀) fun _ _ ↦ h₁, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  ring

/-- 扇形環の面積：0 ≤ r₁ ≤ r₂，α ≤ β ≤ α + 2π のとき，原点からの距離が r₁ 以上 r₂ 以下で
偏角が α 以上 β 以下の点全体の面積は ½(r₂² - r₁²)(β - α)。
`volume_annularSector_center` で c が原点の場合。 -/
theorem volume_annularSector {r₁ r₂ α β : ℝ} (h₀ : 0 ≤ r₁) (h₁ : r₁ ≤ r₂) (hαβ : α ≤ β)
    (hβ : β ≤ α + 2 * π) :
    volume {p : ℝ × ℝ | ∃ ρ ∈ Icc r₁ r₂, ∃ θ ∈ Icc α β, p = (ρ * cos θ, ρ * sin θ)} =
      ENNReal.ofReal ((r₂ ^ 2 - r₁ ^ 2) * (β - α) / 2) := by
  simpa using volume_annularSector_center 0 h₀ h₁ hαβ hβ

/-- 扇形の面積：0 ≤ r，α ≤ β ≤ α + 2π のとき，原点を中心とする半径 r，中心角 β - α の扇形
（原点からの距離が r 以下で偏角が α 以上 β 以下の点全体）の面積は ½r²(β - α)。
扇形環の面積で r₁ = 0 の場合。 -/
theorem volume_sector {r α β : ℝ} (hr : 0 ≤ r) (hαβ : α ≤ β) (hβ : β ≤ α + 2 * π) :
    volume {p : ℝ × ℝ | ∃ ρ ∈ Icc 0 r, ∃ θ ∈ Icc α β, p = (ρ * cos θ, ρ * sin θ)} =
      ENNReal.ofReal (r ^ 2 * (β - α) / 2) := by
  rw [volume_annularSector le_rfl hr hαβ hβ]
  congr 1
  ring

/-- 扇形の面積：0 ≤ r，α ≤ β ≤ α + 2π のとき，点 c を中心とする半径 r，中心角 β - α の扇形
（c からの距離が r 以下で c から見た偏角が α 以上 β 以下の点全体）の面積は ½r²(β - α)。
`volume_annularSector_center` で r₁ = 0 の場合。 -/
theorem volume_sector_center (c : ℝ × ℝ) {r α β : ℝ} (hr : 0 ≤ r) (hαβ : α ≤ β)
    (hβ : β ≤ α + 2 * π) :
    volume {p : ℝ × ℝ | ∃ ρ ∈ Icc 0 r, ∃ θ ∈ Icc α β, p = (c.1 + ρ * cos θ, c.2 + ρ * sin θ)} =
      ENNReal.ofReal (r ^ 2 * (β - α) / 2) := by
  rw [volume_annularSector_center c le_rfl hr hαβ hβ]
  congr 1
  ring

/-- 扇形は円板と2つの半平面の共通部分：0 ≤ r，α < β ≤ α + π のとき，点 c を中心とする半径 r，
中心角 β - α の扇形（c からの距離が r 以下で c から見た偏角が α 以上 β 以下の点全体）は，
円板 (x - c₁)² + (y - c₂)² ≤ r² のうち，c から偏角 α の向きにのびる半直線の左側（境界を含む）
かつ偏角 β の向きにのびる半直線の右側（境界を含む）にある部分。 -/
theorem sector_eq_disk_inter_halfPlanes (c : ℝ × ℝ) {r α β : ℝ} (hr : 0 ≤ r) (hαβ : α < β)
    (hβ : β ≤ α + π) :
    {p : ℝ × ℝ | ∃ ρ ∈ Icc 0 r, ∃ θ ∈ Icc α β, p = (c.1 + ρ * cos θ, c.2 + ρ * sin θ)} =
      {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 ∧
        0 ≤ (p.2 - c.2) * cos α - (p.1 - c.1) * sin α ∧
        0 ≤ (p.1 - c.1) * sin β - (p.2 - c.2) * cos β} := by
  ext p
  -- c からの変位 (x, y) = (p.1 - c.1, p.2 - c.2) で考える。
  obtain ⟨x, hx⟩ : ∃ x, p.1 = c.1 + x := ⟨p.1 - c.1, by ring⟩
  obtain ⟨y, hy⟩ : ∃ y, p.2 = c.2 + y := ⟨p.2 - c.2, by ring⟩
  have hp (ρ θ : ℝ) : p = (c.1 + ρ * cos θ, c.2 + ρ * sin θ) ↔
      x = ρ * cos θ ∧ y = ρ * sin θ := by
    rw [Prod.ext_iff, hx, hy, add_right_inj, add_right_inj]
  simp only [mem_ofPred_eq, mem_Icc, hp, hx, hy, add_sub_cancel_left]
  constructor
  · rintro ⟨ρ, ⟨hρ0, hρr⟩, θ, ⟨hθ1, hθ2⟩, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have : (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2 := by
        linear_combination ρ ^ 2 * cos_sq_add_sin_sq θ
      rw [this]
      exact pow_le_pow_left₀ hρ0 hρr 2
    · -- (ρ sin θ) cos α - (ρ cos θ) sin α = ρ sin(θ - α) ≥ 0（0 ≤ θ - α ≤ π）
      have : ρ * sin θ * cos α - ρ * cos θ * sin α = ρ * sin (θ - α) := by
        rw [sin_sub]; ring
      rw [this]
      exact mul_nonneg hρ0 (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · -- (ρ cos θ) sin β - (ρ sin θ) cos β = ρ sin(β - θ) ≥ 0（0 ≤ β - θ ≤ π）
      have : ρ * cos θ * sin β - ρ * sin θ * cos β = ρ * sin (β - θ) := by
        rw [sin_sub]; ring
      rw [this]
      exact mul_nonneg hρ0 (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · rintro ⟨h1, h2, h3⟩
    -- c からの距離 ρ = √(x² + y²)。
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(x ^ 2 + y ^ 2) := ⟨_, rfl⟩
    have hρ2 : ρ ^ 2 = x ^ 2 + y ^ 2 := by rw [hρ]; exact sq_sqrt (by positivity)
    have hρ0 : 0 ≤ ρ := by rw [hρ]; exact sqrt_nonneg _
    have hρr : ρ ≤ r := by rw [hρ]; exact (sqrt_le_left hr).2 h1
    rcases hρ0.eq_or_lt with h0 | h0
    · -- ρ = 0 なら p = c で，偏角は α にとればよい。
      have hx0 : x = 0 := by nlinarith
      have hy0 : y = 0 := by nlinarith
      exact ⟨0, ⟨le_rfl, hr⟩, α, ⟨le_rfl, hαβ.le⟩, by simp [hx0], by simp [hy0]⟩
    -- 偏角 α の向きから測った偏角 φ（0 ≤ φ ≤ π）を，単位円周上の点 (c', s')（s' ≥ 0）の偏角にとる。
    obtain ⟨c', hc'⟩ : ∃ c', c' = (x * cos α + y * sin α) / ρ := ⟨_, rfl⟩
    obtain ⟨s', hs'⟩ : ∃ s', s' = (y * cos α - x * sin α) / ρ := ⟨_, rfl⟩
    have hρc : ρ * c' = x * cos α + y * sin α := by rw [hc']; exact mul_div_cancel₀ _ h0.ne'
    have hρs : ρ * s' = y * cos α - x * sin α := by rw [hs']; exact mul_div_cancel₀ _ h0.ne'
    have hs0 : 0 ≤ s' := by rw [hs']; exact div_nonneg h2 hρ0
    have hcs : c' ^ 2 + s' ^ 2 = 1 := by
      have : ρ ^ 2 * (c' ^ 2 + s' ^ 2) = ρ ^ 2 * 1 := by
        linear_combination (ρ * c' + x * cos α + y * sin α) * hρc +
          (ρ * s' + y * cos α - x * sin α) * hρs + (x ^ 2 + y ^ 2) * sin_sq_add_cos_sq α - hρ2
      exact mul_left_cancel₀ (by positivity) this
    obtain ⟨φ, ⟨hφ0, hφπ⟩, hcosφ, hsinφ⟩ := exists_cos_sin_mem_Icc (α := 0) (β := π) hcs hs0
      le_rfl pi_pos.le le_rfl (by rw [cos_pi]; nlinarith) (by rw [cos_zero]; nlinarith)
    have hxe : x = ρ * cos (α + φ) := by
      rw [cos_add, ← hcosφ, ← hsinφ]
      linear_combination (-cos α) * hρc + sin α * hρs - x * sin_sq_add_cos_sq α
    have hye : y = ρ * sin (α + φ) := by
      rw [sin_add, ← hcosφ, ← hsinφ]
      linear_combination (-sin α) * hρc - cos α * hρs - y * sin_sq_add_cos_sq α
    refine ⟨ρ, ⟨hρ0, hρr⟩, α + φ, ⟨by linarith, ?_⟩, hxe, hye⟩
    -- β < α + φ なら x sin β - y cos β = ρ sin(β - (α + φ)) < 0 となり矛盾。
    by_contra hlt
    push Not at hlt
    have hneg : sin (β - (α + φ)) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have h3' : x * sin β - y * cos β = ρ * sin (β - (α + φ)) := by
      rw [sin_sub]
      linear_combination sin β * hxe - cos β * hye
    rw [h3'] at h3
    exact absurd h3 (not_le.2 (mul_neg_of_pos_of_neg h0 hneg))

/-- 扇形の面積（円板と2つの半平面の共通部分の形）：0 ≤ r，α < β ≤ α + π のとき，
円板 (x - c₁)² + (y - c₂)² ≤ r² のうち，c から偏角 α の向きにのびる半直線の左側（境界を含む）
かつ偏角 β の向きにのびる半直線の右側（境界を含む）にある部分の面積は ½r²(β - α)。
`sector_eq_disk_inter_halfPlanes` で `volume_sector_center` の扇形に言い換える。 -/
theorem volume_disk_inter_halfPlanes (c : ℝ × ℝ) {r α β : ℝ} (hr : 0 ≤ r) (hαβ : α < β)
    (hβ : β ≤ α + π) :
    volume {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 ∧
      0 ≤ (p.2 - c.2) * cos α - (p.1 - c.1) * sin α ∧
      0 ≤ (p.1 - c.1) * sin β - (p.2 - c.2) * cos β} = ENNReal.ofReal (r ^ 2 * (β - α) / 2) := by
  rw [← sector_eq_disk_inter_halfPlanes c hr hαβ hβ,
    volume_sector_center c hr hαβ.le (by linarith [pi_pos])]

/-- 半円の面積：0 ≤ r，(a, b) ≠ (0, 0) のとき，中心 c，半径 r の円板 (x - c₁)² + (y - c₂)² ≤ r² の
うち，c を通る直線 a(x - c₁) + b(y - c₂) = 0 の片側 a(x - c₁) + b(y - c₂) ≤ 0（境界を含む）にある
部分の面積は πr²/2。`volume_disk_inter_halfPlanes` で α を (-b, a) の偏角，β = α + π とした場合。 -/
theorem volume_halfDisk (c : ℝ × ℝ) {r a b : ℝ} (hr : 0 ≤ r) (h : a ≠ 0 ∨ b ≠ 0) :
    volume {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 ∧
      a * (p.1 - c.1) + b * (p.2 - c.2) ≤ 0} = ENNReal.ofReal (π * r ^ 2 / 2) := by
  -- 偏角 α を (-b, a) の偏角にとると，半平面は偏角 α から α + π までの部分。
  set z : ℂ := ⟨-b, a⟩
  have hz : z ≠ 0 := fun hz ↦ by
    have h₁ : -b = 0 := congrArg Complex.re hz
    have h₂ : a = 0 := congrArg Complex.im hz
    rcases h with h | h
    · exact h h₂
    · exact h (neg_eq_zero.1 h₁)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hcos : cos z.arg = -b / ‖z‖ := Complex.cos_arg hz
  have hsin : sin z.arg = a / ‖z‖ := Complex.sin_arg z
  have key (x y : ℝ) : 0 ≤ y * cos z.arg - x * sin z.arg ↔ a * x + b * y ≤ 0 := by
    rw [hcos, hsin, show y * (-b / ‖z‖) - x * (a / ‖z‖) = -(a * x + b * y) / ‖z‖ by ring,
      le_div_iff₀ hn, zero_mul, neg_nonneg]
  have key' (x y : ℝ) : 0 ≤ x * sin (z.arg + π) - y * cos (z.arg + π) ↔ a * x + b * y ≤ 0 := by
    rw [sin_add_pi, cos_add_pi, show x * -sin z.arg - y * -cos z.arg =
      y * cos z.arg - x * sin z.arg by ring, key]
  have hset : {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 ∧
      a * (p.1 - c.1) + b * (p.2 - c.2) ≤ 0} =
      {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 ∧
        0 ≤ (p.2 - c.2) * cos z.arg - (p.1 - c.1) * sin z.arg ∧
        0 ≤ (p.1 - c.1) * sin (z.arg + π) - (p.2 - c.2) * cos (z.arg + π)} := by
    ext p
    simp only [mem_ofPred_eq, key, key', and_self]
  rw [hset, volume_disk_inter_halfPlanes c hr (by linarith [pi_pos]) le_rfl]
  congr 1
  ring

/-- 弓形の面積（中心が原点，弦が x 軸に垂直な場合）：0 ≤ r，0 ≤ φ ≤ π のとき，円板 x² + y² ≤ r² の
x ≥ r cos φ の部分の面積は r²(φ - sin φ cos φ)。2曲線 y = ±√(r² - x²) の間の面積
∫_{r cos φ}^r 2√(r² - x²) dx（`integral_sqrt_sq_sub_sq_cos`）。一般の中心・向きの場合
`volume_circularSegment` はこの形に帰着する。 -/
theorem volume_circularSegment_origin {r φ : ℝ} (hr : 0 ≤ r) (hφ : φ ∈ Icc 0 π) :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ r * cos φ ≤ p.1} =
      ENNReal.ofReal (r ^ 2 * (φ - sin φ * cos φ)) := by
  have hset : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ r * cos φ ≤ p.1} =
      {p | p.1 ∈ Icc (r * cos φ) r ∧ p.2 ∈ Icc (-√(r ^ 2 - p.1 ^ 2)) √(r ^ 2 - p.1 ^ 2)} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨⟨hx, by nlinarith [sq_nonneg y]⟩, abs_le.1 (abs_le_sqrt (by linarith))⟩
    · rintro ⟨⟨hx, hxr⟩, h⟩
      have h0 : 0 ≤ r ^ 2 - x ^ 2 := by
        have : -r ≤ x := le_trans (by nlinarith [neg_one_le_cos φ]) hx
        nlinarith
      have := (Real.sq_le h0).2 h
      exact ⟨by linarith, hx⟩
  have hc : r * cos φ ≤ r := by nlinarith [cos_le_one φ]
  have hcont : Continuous fun x : ℝ ↦ √(r ^ 2 - x ^ 2) := by fun_prop
  have h := area_between (f := fun x ↦ -√(r ^ 2 - x ^ 2)) (g := fun x ↦ √(r ^ 2 - x ^ 2))
    hc hcont.neg.integrableOn_Icc hcont.integrableOn_Icc
    (fun x _ ↦ by linarith [sqrt_nonneg (r ^ 2 - x ^ 2)])
  have hfin : volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ r * cos φ ≤ p.1} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (show _ ⊆
      {p : ℝ × ℝ | (p.1 - 0) ^ 2 + (p.2 - 0) ^ 2 ≤ r ^ 2} from fun p hp ↦ by
        simpa using hp.1))
    have := volume_closedDisk 0 0 hr
    rw [this]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hfin, hset, h, ← integral_sqrt_sq_sub_sq_cos hr hφ]
  congr 2
  funext x; ring

/-- 弓形の面積：0 ≤ r，0 ≤ φ ≤ π のとき，中心 c，半径 r の円板のうち，c から偏角 t の向きに測った
（符号つきの）距離が r cos φ 以上の部分（中心角 2φ の弓形）の面積は r²(φ - sin φ cos φ)
（扇形 r²φ - 三角形 r² sin φ cos φ）。c を原点に，偏角 t の向きを x 軸の正の向きに移すと
`volume_circularSegment_origin` になる。 -/
theorem volume_circularSegment (c : ℝ × ℝ) {r φ : ℝ} (t : ℝ) (hr : 0 ≤ r) (hφ : φ ∈ Icc 0 π) :
    volume {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 ∧
      r * cos φ ≤ (p.1 - c.1) * cos t + (p.2 - c.2) * sin t} =
      ENNReal.ofReal (r ^ 2 * (φ - sin φ * cos φ)) := by
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (cos t • LinearMap.fst ℝ ℝ ℝ + sin t • LinearMap.snd ℝ ℝ ℝ).prod
      (-sin t • LinearMap.fst ℝ ℝ ℝ + cos t • LinearMap.snd ℝ ℝ ℝ) with hL
  have hdet : LinearMap.det L = 1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL]
    nlinarith [sin_sq_add_cos_sq t]
  have h := Measure.addHaar_preimage_linearMap (volume : Measure (ℝ × ℝ)) (f := L)
    (by rw [hdet]; norm_num) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ r * cos φ ≤ p.1}
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_mul, volume_circularSegment_origin hr hφ] at h
  rw [← h, ← measure_preimage_add_right volume (-c) (L ⁻¹' _)]
  congr 1
  ext p
  simp only [mem_ofPred_eq, mem_preimage, hL, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    smul_eq_mul, ← sub_eq_add_neg, Prod.fst_sub, Prod.snd_sub]
  refine and_congr ?_ ?_
  · rw [show (cos t * (p.1 - c.1) + sin t * (p.2 - c.2)) ^ 2 +
      (-sin t * (p.1 - c.1) + cos t * (p.2 - c.2)) ^ 2 = (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 by
        linear_combination ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) * sin_sq_add_cos_sq t]
  · rw [mul_comm (cos t), mul_comm (sin t)]

/-- 座標平面の点 (x, y) を `ℝ × ℝ` の元と同一視しても面積は変わらない。 -/
theorem volume_preimage_toLp_fin_two (S : Set (EuclideanSpace ℝ (Fin 2))) :
    volume ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ⁻¹' S) = volume S := by
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  exact he.measure_preimage_equiv S

/-- 座標平面の多角形の面積は，点を `ℝ × ℝ` とみても `EuclideanSpace ℝ (Fin 2)` とみても同じ：
`ℝ × ℝ` の点集合 s の凸包の面積は，s の点を平面の点とみた凸包の面積に等しい。 -/
theorem volume_convexHull_toLp_fin_two (s : Set (ℝ × ℝ)) :
    volume (convexHull ℝ s) =
      volume (convexHull ℝ ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) '' s)) := by
  let φ : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ !₂[p.1, p.2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp }
  have hφ : Function.Injective φ := fun p q h ↦ by
    have h₀ : p.1 = q.1 := by simpa [φ] using congrArg (· 0) h
    have h₁ : p.2 = q.2 := by simpa [φ] using congrArg (· 1) h
    exact Prod.ext h₀ h₁
  change volume (convexHull ℝ s) = volume (convexHull ℝ (φ '' s))
  rw [← LinearMap.image_convexHull, ← volume_preimage_toLp_fin_two]
  change volume (convexHull ℝ s) = volume (φ ⁻¹' (φ '' convexHull ℝ s))
  rw [hφ.preimage_image]

/-- 座標平面の三角形の面積は，点を `ℝ × ℝ` とみても `EuclideanSpace ℝ (Fin 2)` とみても同じ。
`volume_convexHull_toLp_fin_two` で s が3点の場合。 -/
theorem volume_convexHull_triangle_toLp_fin_two (A B C : ℝ × ℝ) :
    volume (convexHull ℝ {A, B, C}) =
      volume (convexHull ℝ {(!₂[A.1, A.2] : EuclideanSpace ℝ (Fin 2)), !₂[B.1, B.2],
        !₂[C.1, C.2]}) := by
  rw [volume_convexHull_toLp_fin_two]
  simp [image_insert_eq]

section HausdorffMeasure

open RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- 平面上の図形の面積は，その平面に直交座標をとって測った面積：点 E と正規直交なベクトル
e₁, …, e_k をとり，E を通り e₁, …, e_k の張る k 次元の平面を P とする。P 上の図形 K の k 次元の
面積（ユークリッド Hausdorff 測度 `μHE[k]`）は，K の点を E + ∑ wᵢ eᵢ と表したときの
座標 (w₁, …, w_k) の集合の体積に等しい。w ↦ E + ∑ wᵢ eᵢ は距離を保つ。 -/
theorem euclideanHausdorffMeasure_eq_volume_coord {k : ℕ} {E : V} {e : Fin k → V}
    (he : Orthonormal ℝ e) {K : Set V}
    (hK : K ⊆ (AffineSubspace.mk' E (Submodule.span ℝ (range e)) : Set V)) :
    μHE[k] K = volume {w : EuclideanSpace ℝ (Fin k) | E + ∑ i, w i • e i ∈ K} := by
  set φ : EuclideanSpace ℝ (Fin k) → V := fun w ↦ E + ∑ i, w i • e i with hφ_def
  -- φ は距離を保つ：|∑ (wᵢ - wᵢ') eᵢ|² = ∑ (wᵢ - wᵢ')²。
  have hφ : Isometry φ := by
    refine Isometry.of_dist_eq fun w w' ↦ ?_
    have h : φ w - φ w' = ∑ i, (w i - w' i) • e i := by
      simp [hφ_def, sub_smul, Finset.sum_sub_distrib]
    rw [dist_eq_norm, h, norm_eq_sqrt_real_inner, he.inner_sum, EuclideanSpace.dist_eq]
    simp [Real.dist_eq, pow_two]
  -- K の点 X は X - E ∈ span{e₁, …, e_k} なので，φ の像に入る。
  have hK' : φ '' (φ ⁻¹' K) = K := by
    refine image_preimage_eq_of_subset fun X hX ↦ ?_
    have := hK hX
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_span_range_iff_exists_fun] at this
    obtain ⟨c, hc⟩ := this
    exact ⟨WithLp.toLp 2 c, by simp [hφ_def, hc]⟩
  conv_lhs => rw [← hK', hφ.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  rfl

/-- 空間内の平面図形の面積：点 E と正規直交な2つのベクトル e₁, e₂ をとり，E を通り e₁, e₂ の
張る平面を P とする。P 上の図形 K の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は，
K の点を E + x e₁ + y e₂ と表したときの (x, y) の集合の面積に等しい。
`euclideanHausdorffMeasure_eq_volume_coord` で k = 2 の場合。 -/
theorem euclideanHausdorffMeasure_two_eq_volume_coord {E e₁ e₂ : V}
    (he : Orthonormal ℝ ![e₁, e₂]) {K : Set V}
    (hK : K ⊆ (AffineSubspace.mk' E (Submodule.span ℝ {e₁, e₂}) : Set V)) :
    μHE[2] K = volume {w : ℝ × ℝ | E + w.1 • e₁ + w.2 • e₂ ∈ K} := by
  have hr : range ![e₁, e₂] = {e₁, e₂} := by simp [Set.pair_comm]
  rw [euclideanHausdorffMeasure_eq_volume_coord he (hr ▸ hK), ← volume_preimage_toLp_fin_two]
  congr 1
  ext w
  simp [Fin.sum_univ_two, add_assoc]

/-- 正射影の面積 S' = S cos φ：単位ベクトル n に垂直な平面 ⟪n, p⟫ = c 上の図形 K を，単位ベクトル m に
垂直な平面 ⟪m, p⟫ = 0 に正射影した図形（点 p の正射影は p - ⟪m, p⟫ m）の面積は，K の面積の |⟪m, n⟫| 倍
（2平面のなす角を φ とすると cos φ = |⟪m, n⟫|）。φ = 90° なら，正射影は1直線上にあって面積は 0。
2平面の交線の方向の長さは変わらず，それに垂直な方向の長さは cos φ 倍になることによる。 -/
theorem euclideanHausdorffMeasure_orthogonalProjection_plane
    [Fact (Module.finrank ℝ V = 3)] {m n : V} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) {c : ℝ} {K : Set V}
    (hK : K ⊆ {p | ⟪n, p⟫ = c}) :
    μHE[2] ((fun p ↦ p - ⟪m, p⟫ • m) '' K) = ENNReal.ofReal |⟪m, n⟫| * μHE[2] K := by
  have hdim : Module.finrank ℝ V = 3 := Fact.out
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  -- 2つのベクトルの両方に垂直な単位ベクトルがとれる
  have hex (x y : V) : ∃ e : V, ‖e‖ = 1 ∧ ⟪x, e⟫ = 0 ∧ ⟪y, e⟫ = 0 := by
    have h₁ := (Submodule.span ℝ {x, y}).finrank_add_finrank_orthogonal
    have h₂ : Module.finrank ℝ (Submodule.span ℝ {x, y}) ≤ 2 := by
      classical
      have h := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset V)
      rw [Finset.coe_pair] at h
      exact h.trans Finset.card_le_two
    have : Nontrivial (Submodule.span ℝ {x, y})ᗮ :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by lia)
    obtain ⟨⟨e, he⟩, he₁⟩ := exists_norm_eq (Submodule.span ℝ {x, y})ᗮ zero_le_one
    exact ⟨e, he₁, he x (Submodule.subset_span (by simp)), he y (Submodule.subset_span (by simp))⟩
  -- e₁ は2平面の交線の方向，e₂ は K を含む平面上で e₁ に垂直な方向
  obtain ⟨e₁, h₁, hm₁, hn₁⟩ := hex m n
  obtain ⟨e₂, h₂, h₁₂, hn₂⟩ := hex e₁ n
  have honb : Orthonormal ℝ ![e₁, e₂, n] := by
    simp [orthonormal_vecCons_iff, Fin.forall_fin_two, h₁, h₂, hn, h₁₂, real_inner_comm n, hn₁, hn₂]
  have hexp (v : V) : v = ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ + ⟪n, v⟫ • n := by
    have h := (OrthonormalBasis.mk honb
      (honb.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hdim])).ge).sum_repr v
    simpa [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply] using h.symm
  -- m = α e₂ + β n（α² + β² = 1，β = ⟪m, n⟫）
  set α := ⟪e₂, m⟫ with hα
  set β := ⟪m, n⟫ with hβ
  have hmαβ : m = α • e₂ + β • n := by
    have h := hexp m
    rwa [real_inner_comm m e₁, hm₁, zero_smul, zero_add, real_inner_comm m n, ← hβ] at h
  have e₂₂ : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have enn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hn₂' : ⟪e₂, n⟫ = 0 := by rw [real_inner_comm, hn₂]
  have hn₁' : ⟪e₁, n⟫ = 0 := by rw [real_inner_comm, hn₁]
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have h : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
    rw [hmαβ] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e₂₂,
      enn, hn₂, hn₂'] at h
    linarith
  -- 正射影は e₁ を e₁ に，e₂ を β f₂ に移す（f₂ = β e₂ - α n は m，e₁ に垂直な単位ベクトル）
  set f₂ := β • e₂ - α • n with hf₂
  have hf : Orthonormal ℝ ![e₁, f₂] := by
    have h : ‖f₂‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hf₂]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, e₂₂,
        enn, hn₂, hn₂']
      linarith
    have h' : ⟪e₁, f₂⟫ = 0 := by
      rw [hf₂, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h₁₂, hn₁']
      ring
    simp [orthonormal_vecCons_iff, h₁, h, h']
  have he : Orthonormal ℝ ![e₁, e₂] := by simp [orthonormal_vecCons_iff, h₁, h₂, h₁₂]
  set E := c • n - ⟪m, c • n⟫ • m with hE
  have hproj (u v : ℝ) : (c • n + u • e₁ + v • e₂) - ⟪m, c • n + u • e₁ + v • e₂⟫ • m =
      E + u • e₁ + (β * v) • f₂ := by
    have h : ⟪m, c • n + u • e₁ + v • e₂⟫ = ⟪m, c • n⟫ + v * α := by
      rw [inner_add_right, inner_add_right, real_inner_smul_right _ e₁, real_inner_smul_right _ e₂,
        hm₁, real_inner_comm e₂ m]
      ring
    have h' : e₂ - α • m = β • f₂ := by
      rw [hf₂, hmαβ]
      linear_combination (norm := module) (-hαβ) • e₂
    rw [h, mul_comm β, mul_smul, ← h', hE]
    module
  have hK' (p : V) (hp : p ∈ K) : p = c • n + ⟪e₁, p⟫ • e₁ + ⟪e₂, p⟫ • e₂ := by
    have h : ⟪n, p⟫ = c := hK hp
    conv_lhs => rw [hexp p, h]
    abel
  have hsub : K ⊆ (AffineSubspace.mk' (c • n) (Submodule.span ℝ {e₁, e₂}) : Set V) := by
    intro p hp
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
    exact ⟨_, _, by rw [sub_eq_of_eq_add']; rw [← add_assoc]; exact hK' p hp⟩
  have hsub' : (fun p ↦ p - ⟪m, p⟫ • m) '' K ⊆
      (AffineSubspace.mk' E (Submodule.span ℝ {e₁, f₂}) : Set V) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
    refine ⟨⟪e₁, p⟫, β * ⟪e₂, p⟫, ?_⟩
    beta_reduce
    conv_rhs => rw [hK' p hp, hproj]
    abel
  -- 座標でみると，正射影は1次変換 (u, v) ↦ (u, βv)
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap LinearMap.id (β • LinearMap.id)
  have hL : LinearMap.det L = β := by simp [L, LinearMap.det_prodMap]
  have hset : {w : ℝ × ℝ | E + w.1 • e₁ + w.2 • f₂ ∈ (fun p ↦ p - ⟪m, p⟫ • m) '' K} =
      L '' {w | c • n + w.1 • e₁ + w.2 • e₂ ∈ K} := by
    have hinj {u v u' v' : ℝ} (h : E + u • e₁ + v • f₂ = E + u' • e₁ + v' • f₂) :
        u = u' ∧ v = v' := by
      rw [add_assoc, add_assoc, add_right_inj] at h
      exact hf.linearIndependent.eq_of_pair h
    ext w
    constructor
    · rintro ⟨p, hp, h⟩
      beta_reduce at h
      have hp' := hK' p hp
      rw [hp', hproj] at h
      obtain ⟨h₃, h₄⟩ := hinj h
      exact ⟨(⟪e₁, p⟫, ⟪e₂, p⟫), by rw [mem_ofPred_eq, ← hp']; exact hp, Prod.ext h₃ h₄⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hw, hproj _ _⟩
  rw [euclideanHausdorffMeasure_two_eq_volume_coord hf hsub',
    euclideanHausdorffMeasure_two_eq_volume_coord he hsub, hset, Measure.addHaar_image_linearMap,
    hL]

/-- 平面の切り口の面積を正射影から求める公式：座標空間の平面 ax + by + cz = d（c ≠ 0）上の，xy 平面への
正射影が D である図形の面積 S は，D の面積 S' の √(a² + b² + c²)/|c| 倍（平面と xy 平面のなす角を φ とすると
S' = S cos φ，cos φ = |c|/√(a² + b² + c²)）。
`euclideanHausdorffMeasure_orthogonalProjection_plane` で m = (0, 0, 1)，n が (a, b, c) の向きの
単位ベクトルの場合。 -/
theorem euclideanHausdorffMeasure_plane_section_eq {a b c d : ℝ} (hc : c ≠ 0) (D : Set (ℝ × ℝ)) :
    μHE[2] {p : EuclideanSpace ℝ (Fin 3) | a * p 0 + b * p 1 + c * p 2 = d ∧ (p 0, p 1) ∈ D} =
      ENNReal.ofReal (√(a ^ 2 + b ^ 2 + c ^ 2) / |c|) * volume D := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨by simp⟩
  set N := √(a ^ 2 + b ^ 2 + c ^ 2) with hN
  have hN₀ : 0 < N := by positivity
  have hN₂ : N ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := sq_sqrt (by positivity)
  set K := {p : EuclideanSpace ℝ (Fin 3) | a * p 0 + b * p 1 + c * p 2 = d ∧ (p 0, p 1) ∈ D}
  set m : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  set n : EuclideanSpace ℝ (Fin 3) := !₂[a / N, b / N, c / N]
  have hm : ‖m‖ = 1 := by simp [m, norm_eq_fin_three]
  have hn : ‖n‖ = 1 := by
    rw [norm_eq_fin_three, sqrt_eq_one]
    simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    exact hN₂.symm
  have hmn : ⟪m, n⟫ = c / N := by simp [inner_eq_fin_three, m, n]
  have hK : K ⊆ {p | ⟪n, p⟫ = d / N} := by
    rintro p ⟨hp, -⟩
    simp only [mem_ofPred_eq, inner_eq_fin_three, n, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← hp]
    ring
  -- 正射影 {(x, y, 0) | (x, y) ∈ D} の面積は D の面積
  have himg : (fun p ↦ p - ⟪m, p⟫ • m) '' K = {p | p 2 = 0 ∧ (p 0, p 1) ∈ D} := by
    ext p
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      simpa [inner_eq_fin_three, m] using hp
    · rintro ⟨hp₂, hp⟩
      refine ⟨!₂[p 0, p 1, (d - a * p 0 - b * p 1) / c], ⟨?_, by simpa using hp⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp
        ring
      · ext i
        fin_cases i <;> simp [inner_eq_fin_three, m, hp₂]
  have hS' : μHE[2] {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0 ∧ (p 0, p 1) ∈ D} = volume D := by
    have he : Orthonormal ℝ ![(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 0]] := by
      simp [orthonormal_vecCons_iff, norm_eq_fin_three, inner_eq_fin_three]
    rw [euclideanHausdorffMeasure_two_eq_volume_coord (E := 0) he]
    · simp
    · rintro p ⟨hp, -⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
      refine ⟨p 0, p 1, ?_⟩
      ext i
      fin_cases i <;> simp [hp]
  have h := euclideanHausdorffMeasure_orthogonalProjection_plane hm hn hK
  rw [himg, hS', hmn, abs_div, abs_of_pos hN₀] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    div_mul_div_cancel₀ (abs_ne_zero.2 hc), div_self hN₀.ne', ENNReal.ofReal_one, one_mul]

end HausdorffMeasure

end NyushiMath
