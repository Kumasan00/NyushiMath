module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Polygon
import NyushiMath.Lib.Vector

/-!
# 慶應義塾大学 2026年度入試 理工学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/SciEng/Problem04/README.md)

複素数平面を `ℂ` で表し，点とそれを表す複素数を区別しない。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.SciEng.Problem04

open Complex MeasureTheory

/-! ### 設定 -/

/-- 問題の設定：A(α)，B(β)，C(γ) は異なる3点，p は正の数で，(p + i)α - 2pβ + (p - i)γ = 0。 -/
def Setting (p : ℝ) (α β γ : ℂ) : Prop :=
  α ≠ β ∧ β ≠ γ ∧ γ ≠ α ∧ 0 < p ∧ (p + I) * α - 2 * p * β + (p - I) * γ = 0

/-- p が実数のとき p - i ≠ 0。 -/
theorem sub_I_ne_zero (p : ℝ) : (p : ℂ) - I ≠ 0 := fun e ↦ by simpa using congrArg im e

/-- どんな正の数 p と異なる2点 A(α)，C(γ) に対しても，設定を満たす点 B(β) が存在する
（とくに (2) の |α - γ| = p，(3) の p = |α - γ| = √3 を満たすものもある）。 -/
theorem exists_setting {p : ℝ} (hp : 0 < p) {α γ : ℂ} (h : α ≠ γ) : ∃ β, Setting p α β γ := by
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have h₁ : (p : ℂ) + I ≠ 0 := fun e ↦ by simpa using congrArg im e
  have h₂ : (p : ℂ) - I ≠ 0 := sub_I_ne_zero p
  have eα : ((p + I) * α + (p - I) * γ) / (2 * p) - α = (p - I) * (γ - α) / (2 * p) := by
    field_simp; ring
  have eγ : ((p + I) * α + (p - I) * γ) / (2 * p) - γ = (p + I) * (α - γ) / (2 * p) := by
    field_simp; ring
  refine ⟨((p + I) * α + (p - I) * γ) / (2 * p), fun e ↦ ?_, fun e ↦ ?_, h.symm, hp, ?_⟩
  · rw [← e, sub_self] at eα
    exact div_ne_zero (mul_ne_zero h₂ (sub_ne_zero.2 h.symm)) (by simpa using hp') eα.symm
  · rw [e, sub_self] at eγ
    exact div_ne_zero (mul_ne_zero h₁ (sub_ne_zero.2 h)) (by simpa using hp') eγ.symm
  · field_simp; ring

/-- 複素数 z_n（n = 1, 2, 3, …）の条件：z₁ = β，z₂ = γ，
(p + i)α - 2p z_n + (p - i)z_{n+1} = 0。 -/
def IsSeq (p : ℝ) (α β γ : ℂ) (z : ℕ → ℂ) : Prop :=
  z 1 = β ∧ z 2 = γ ∧ ∀ n ≥ 1, (p + I) * α - 2 * p * z n + (p - I) * z (n + 1) = 0

/-- 条件を満たす z_n が存在する。 -/
theorem exists_isSeq {p : ℝ} {α β γ : ℂ} (h : Setting p α β γ) : ∃ z, IsSeq p α β γ z := by
  obtain ⟨-, -, -, -, h⟩ := h
  have hq := sub_I_ne_zero p
  refine ⟨fun n ↦ α + (2 * p / (p - I)) ^ (n - 1) * (β - α), by simp, ?_, fun n hn ↦ ?_⟩
  · simp only [Nat.add_one_sub_one, pow_one]
    field_simp
    linear_combination -h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

/-- S_n：3点 α，z_n，z_{n+1} を頂点とする三角形の面積。 -/
noncomputable def S (α : ℂ) (z : ℕ → ℂ) (n : ℕ) : ℝ :=
  (volume (convexHull ℝ {α, z n, z (n + 1)})).toReal

/-! ### (1) -/

/-- (1) 線分 AC の中点 M。 -/
noncomputable def M (α γ : ℂ) : ℂ := midpoint ℝ α γ

/-- (1) 線分 AC と直線 BM が垂直に交わる：B ≠ M で（直線 BM が定まる），線分 AC と直線 BM は
共有点をもち，直線 AC と直線 BM の方向は垂直。 -/
def PerpMeet (α β γ : ℂ) : Prop :=
  β ≠ M α γ ∧ (segment ℝ α γ ∩ line[ℝ, β, M α γ]).Nonempty ∧
    line[ℝ, α, γ].direction ⟂ line[ℝ, β, M α γ].direction

/-- (1) 線分 AC の中点 M を表す複素数は (α + γ)/2。 -/
theorem M_eq (α γ : ℂ) : M α γ = (α + γ) / 2 := by
  rw [M, midpoint_eq_smul_add, real_smul, invOf_eq_inv]
  push_cast
  ring

/-- (1) β - M = (i/(2p))(α - γ)：MB→ は CA→ を 90° 回転して 1/(2p) 倍したもの。 -/
theorem sub_M {p : ℝ} {α β γ : ℂ} (h : Setting p α β γ) :
    β - M α γ = I / (2 * p) * (α - γ) := by
  obtain ⟨-, -, -, hp, h⟩ := h
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  rw [M_eq]
  field_simp
  linear_combination -h

/-- (1) M を表す複素数は (α + γ)/2 で，線分 AC と直線 BM は垂直に交わる。 -/
theorem part1 {p : ℝ} {α β γ : ℂ} (h : Setting p α β γ) :
    M α γ = (α + γ) / 2 ∧ PerpMeet α β γ := by
  have hM := M_eq α γ
  have hsub := sub_M h
  obtain ⟨-, -, hγα, hp, -⟩ := h
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  refine ⟨hM, fun e ↦ ?_, ⟨M α γ, midpoint_mem_segment α γ, right_mem_affineSpan_pair ℝ _ _⟩, ?_⟩
  · rw [← e, sub_self] at hsub
    exact mul_ne_zero (div_ne_zero I_ne_zero (by simpa using hp'))
      (sub_ne_zero.2 hγα.symm) hsub.symm
  · rw [NyushiMath.isOrtho_line_line_iff, vsub_eq_sub, vsub_eq_sub]
    -- BM→ は AC→ の i/(2p) 倍で，i/(2p) は純虚数
    have hBM : M α γ - β = ((1 / (2 * p) : ℝ) : ℂ) * I * (γ - α) := by
      push_cast
      linear_combination -hsub
    rw [hBM, Complex.inner]
    simp
    ring

/-! ### (2) -/

/-- 漸化式を α からの差で書くと，z_{n+1} - α = (2p/(p - i))(z_n - α)。 -/
theorem succ_sub {p : ℝ} {α β γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq p α β γ z) {n : ℕ} (hn : 1 ≤ n) :
    z (n + 1) - α = 2 * p / (p - I) * (z n - α) := by
  have h := hz.2.2 n hn
  have hq := sub_I_ne_zero p
  field_simp
  linear_combination h

/-- 長さの倍率の2乗：|2p/(p - i)|² = 4p²/(p² + 1)。 -/
theorem normSq_ratio (p : ℝ) : normSq (2 * p / (p - I)) = 4 * p ^ 2 / (p ^ 2 + 1) := by
  rw [normSq_div, normSq_apply, normSq_apply]
  simp
  ring

/-- S₁ = ½・AC・BM = |α - γ|²/(4p)。 -/
theorem S_one {p : ℝ} {α β γ : ℂ} {z : ℕ → ℂ} (h : Setting p α β γ) (hz : IsSeq p α β γ z) :
    S α z 1 = ‖α - γ‖ ^ 2 / (4 * p) := by
  have hsub := sub_M h
  have hp := h.2.2.2.1
  rw [M_eq] at hsub
  have hβ : β - α = (1 / 2 - ((1 / (2 * p) : ℝ) : ℂ) * I) * (γ - α) := by
    push_cast
    linear_combination hsub
  have him : ((starRingEnd ℂ) (β - α) * (γ - α)).im = ‖α - γ‖ ^ 2 / (2 * p) := by
    rw [hβ, ← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  rw [S, NyushiMath.area_triangle_complex, show (1 + 1 : ℕ) = 2 from rfl, hz.1, hz.2.1, him,
    abs_of_nonneg (by positivity)]
  ring

/-- △αz_{n+1}z_{n+2} は △αz_nz_{n+1} を回転し |2p/(p - i)| 倍に拡大したものなので，
S_{n+1} = 4p²/(p² + 1)・S_n。 -/
theorem S_succ {p : ℝ} {α β γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq p α β γ z) {n : ℕ} (hn : 1 ≤ n) :
    S α z (n + 1) = 4 * p ^ 2 / (p ^ 2 + 1) * S α z n := by
  have h₂ := succ_sub hz (Nat.le_add_right_of_le (k := 1) hn)
  have h₁ := succ_sub hz hn
  rw [S, S, NyushiMath.area_triangle_complex, NyushiMath.area_triangle_complex, h₂]
  nth_rw 1 [h₁]
  rw [← normSq_ratio, map_mul, mul_mul_mul_comm, ← normSq_eq_conj_mul_self, im_ofReal_mul,
    abs_mul, abs_of_nonneg (normSq_nonneg _), mul_div_assoc]

/-- (2) |α - γ| = p のとき，(チ) S₁ = p/4，(ツ) S₂ = p³/(p² + 1)。 -/
theorem part2 {p : ℝ} {α β γ : ℂ} {z : ℕ → ℂ} (h : Setting p α β γ) (hz : IsSeq p α β γ z)
    (hαγ : ‖α - γ‖ = p) :
    S α z 1 = p / 4 ∧ S α z 2 = p ^ 3 / (p ^ 2 + 1) := by
  have h₁ : S α z 1 = p / 4 := by
    have hp := h.2.2.2.1
    rw [S_one h hz, hαγ]
    field_simp
  refine ⟨h₁, ?_⟩
  rw [S_succ hz le_rfl, h₁]
  field_simp

/-! ### (3) -/

/-- S₁ > 0（(3) の S_n/S₁ の分母は 0 でない）。 -/
theorem S_one_pos {p : ℝ} {α β γ : ℂ} {z : ℕ → ℂ} (h : Setting p α β γ)
    (hz : IsSeq p α β γ z) : 0 < S α z 1 := by
  rw [S_one h hz]
  have hp := h.2.2.2.1
  have := norm_pos_iff.2 (sub_ne_zero.2 h.2.2.1.symm)
  positivity

/-- p = √3 のとき S_{n+1} = 3S_n。 -/
theorem S_succ_sqrt_three {α β γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z) {n : ℕ} (hn : 1 ≤ n) :
    S α z (n + 1) = 3 * S α z n := by
  rw [S_succ hz hn, Real.sq_sqrt (by norm_num)]
  norm_num

/-- p = √3 のとき S_n = 3ⁿ⁻¹S₁（公比 3 の等比数列）。 -/
theorem S_eq {α β γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z) (n : ℕ) (hn : 1 ≤ n) :
    S α z n = 3 ^ (n - 1) * S α z 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [S_succ_sqrt_three hz hn, ih]
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- (3) p = √3，|α - γ| = √3 のとき，(テ) S_n/S₁ = 3ⁿ⁻¹。 -/
theorem part3 {α β γ : ℂ} {z : ℕ → ℂ} (h : Setting √3 α β γ) (hz : IsSeq √3 α β γ z)
    (_hαγ : ‖α - γ‖ = √3) :
    ∀ n ≥ 1, S α z n / S α z 1 = 3 ^ (n - 1) := by
  intro n hn
  rw [div_eq_iff (S_one_pos h hz).ne', S_eq hz n hn]

/-! ### (4) -/

/-- (4) の N：z_{N+1} が実数となるような最小の正の整数。 -/
def IsN (z : ℕ → ℂ) (N : ℕ) : Prop := IsLeast {n | 1 ≤ n ∧ ∃ x : ℝ, z (n + 1) = x} N

/-- (4) の多角形の周：z₁，z₂，…，z_N，z_{N+1} をこの順に結び，z_{N+1} と z₁ を結んだ折れ線。 -/
noncomputable def perimeter (z : ℕ → ℂ) (N : ℕ) : Set ℂ :=
  (⋃ k ∈ Set.Icc 1 N, segment ℝ (z k) (z (k + 1))) ∪ segment ℝ (z (N + 1)) (z 1)

/-- (4) の z₁，z₂，…，z_N，z_{N+1} を頂点とする多角形：周で囲まれた図形。周上にない点のうち，
周の補集合で属する連結成分が有界なもの全体の閉包（多角形は周を含む）。 -/
noncomputable def polygon (z : ℕ → ℂ) (N : ℕ) : Set ℂ :=
  closure {w | w ∉ perimeter z N ∧
    Bornology.IsBounded (connectedComponentIn (perimeter z N)ᶜ w)}

/-- (4) の設定を満たす実数 α < β と γ が存在する（p = √3，|α - γ| = √3）。 -/
theorem exists_setting_real :
    ∃ (α β : ℝ) (γ : ℂ), α < β ∧ ‖(α : ℂ) - γ‖ = √3 ∧ Setting √3 α β γ := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast h3
  refine ⟨0, 1, ⟨3 / 2, √3 / 2⟩, one_pos, ?_, by simp, fun e ↦ ?_, fun e ↦ ?_, by positivity, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), h3, ← normSq_eq_norm_sq, normSq_apply]
    simp
    linarith
  · exact (by positivity : (0 : ℝ) < √3 / 2).ne (congrArg im e)
  · exact (by positivity : (0 : ℝ) < √3 / 2).ne' (congrArg im e)
  · apply Complex.ext
    · simp
      linarith
    · simp
      linarith

/-- (4) p = √3 のとき，倍率 2p/(p - i) は √3(cos(π/6) + i sin(π/6))。 -/
theorem ratio_eq : 2 * (√3 : ℝ) / ((√3 : ℝ) - I) =
    (√3 : ℝ) * (Real.cos (Real.pi / 6) + Real.sin (Real.pi / 6) * I) := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hq := sub_I_ne_zero √3
  rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  field_simp
  linear_combination -h3 + I_sq

/-- (4) z_{n+1} - α = (β - α)(√3)ⁿ(cos(nπ/6) + i sin(nπ/6))。 -/
theorem succ_sub_eq_polar {α β γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z) (n : ℕ) :
    z (n + 1) - α = (β - α) * (((√3 ^ n : ℝ) : ℂ) *
      (Real.cos (n * (Real.pi / 6)) + Real.sin (n * (Real.pi / 6)) * I)) := by
  rw [← NyushiMath.polar_pow, ← ratio_eq]
  induction n with
  | zero => simp [hz.1]
  | succ n ih => rw [succ_sub hz (Nat.le_add_left 1 n), ih, pow_succ]; ring

/-- (4) α，β が実数で |α - γ| = √3 のとき，β - α = 1。 -/
theorem beta_eq {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z)
    (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) : β = α + 1 := by
  have h := congrArg norm (succ_sub_eq_polar hz 1)
  rw [show (1 + 1 : ℕ) = 2 from rfl, hz.2.1, norm_sub_rev, hαγ, norm_mul,
    NyushiMath.norm_polar (by positivity), pow_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.2 hαβ)] at h
  have := (mul_eq_right₀ (by positivity : √3 ≠ 0)).1 h.symm
  linarith

/-- (4) z_{n+1} が実数となる最小の正の整数は N = 6（z_{n+1} - α の虚部は
(β - α)(√3)ⁿ sin(nπ/6) で，0 < n < 6 では正，n = 6 では 0）。 -/
theorem isN_six {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z) (hαβ : α < β) :
    IsN z 6 := by
  refine ⟨⟨by norm_num, α - (β - α) * √3 ^ 6, ?_⟩, ?_⟩
  · have h := succ_sub_eq_polar hz 6
    rw [show ((6 : ℕ) : ℝ) * (Real.pi / 6) = Real.pi by push_cast; ring, Real.cos_pi,
      Real.sin_pi] at h
    push_cast at h ⊢
    linear_combination h
  · rintro n ⟨hn, x, hx⟩
    by_contra! hn6
    have h := congrArg im (succ_sub_eq_polar hz n)
    rw [hx, ← ofReal_sub, ← ofReal_sub, im_ofReal_mul, im_ofReal_mul, ofReal_im] at h
    have hsin : 0 < Real.sin (n * (Real.pi / 6)) := by
      have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn6' : (n : ℝ) < 6 := by exact_mod_cast hn6
      have := Real.pi_pos
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    have him : ((Real.cos (n * (Real.pi / 6)) : ℂ) + Real.sin (n * (Real.pi / 6)) * I).im =
        Real.sin (n * (Real.pi / 6)) := by
      rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    rw [him] at h
    have : 0 < (β - α) * (√3 ^ n * Real.sin (n * (Real.pi / 6))) :=
      mul_pos (sub_pos.2 hαβ) (by positivity)
    exact this.ne h

/-- (4) の設定のとき，N が存在する。 -/
theorem exists_isN {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (_h : Setting √3 α β γ)
    (hz : IsSeq √3 α β γ z) (_hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) : ∃ N, IsN z N := by
  exact ⟨6, isN_six hz hαβ⟩

/-- (4) の計算用の座標：α から実軸方向に x，虚軸方向に √3v 進んだ点。z₁，…，z₇ では x，v が
有理数になる。 -/
noncomputable def pt (α x v : ℝ) : ℂ := ⟨α + x, √3 * v⟩

/-- どの点も pt α x v の形に書ける。 -/
theorem exists_pt (α : ℝ) (w : ℂ) : ∃ x v, w = pt α x v :=
  ⟨w.re - α, w.im / √3, Complex.ext (by simp [pt]) (by
    simp only [pt]
    field_simp)⟩

/-- 座標 x，v は点から定まる。 -/
theorem pt_inj {α x v x' v' : ℝ} : pt α x v = pt α x' v' ↔ x = x' ∧ v = v' := by
  simp [pt, Complex.ext_iff]

/-- 重み s，t で α から2点へ向かうベクトルを足した点の座標。 -/
theorem add_smul_pt (α a b c d s t : ℝ) :
    (α : ℂ) + s • (pt α a b - α) + t • (pt α c d - α) =
      pt α (s * a + t * c) (s * b + t * d) := by
  apply Complex.ext
  · simp [pt]
    ring
  · simp [pt]
    ring

/-- 点 (x, v) を2つのベクトル (a, b)，(c, d)（ad - bc ≠ 0）の1次結合で表したときの係数。 -/
theorem eq_coeff {a b c d x v : ℝ} (hD : a * d - b * c ≠ 0) :
    x = (x * d - v * c) / (a * d - b * c) * a + (a * v - b * x) / (a * d - b * c) * c ∧
      v = (x * d - v * c) / (a * d - b * c) * b + (a * v - b * x) / (a * d - b * c) * d := by
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
    ring

/-- 三角形 α，P(a, b)，Q(c, d)（反時計回り）の周と内部を，座標の不等式で表す。 -/
theorem pt_mem_triangle_iff {α a b c d x v : ℝ} (hD : 0 < a * d - b * c) :
    pt α x v ∈ convexHull ℝ {(α : ℂ), pt α a b, pt α c d} ↔
      0 ≤ x * d - v * c ∧ 0 ≤ a * v - b * x ∧
        (x * d - v * c) + (a * v - b * x) ≤ a * d - b * c := by
  rw [NyushiMath.mem_convexHull_triangle_iff]
  simp only [add_smul_pt, pt_inj]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · linarith [mul_nonneg hs hD.le]
    · linarith [mul_nonneg ht hD.le]
    · linarith [mul_nonneg (sub_nonneg.2 hst) hD.le]
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨(x * d - v * c) / (a * d - b * c), (a * v - b * x) / (a * d - b * c),
      div_nonneg h₁ hD.le, div_nonneg h₂ hD.le, ?_, eq_coeff hD.ne'⟩
    rwa [← add_div, div_le_one hD]

/-- 線分 PQ（P(a, b)，Q(c, d)，α は直線 PQ 上にない）を，座標の式で表す。 -/
theorem pt_mem_segment_iff {α a b c d x v : ℝ} (hD : 0 < a * d - b * c) :
    pt α x v ∈ segment ℝ (pt α a b) (pt α c d) ↔
      0 ≤ x * d - v * c ∧ 0 ≤ a * v - b * x ∧
        (x * d - v * c) + (a * v - b * x) = a * d - b * c := by
  have hseg (s t : ℝ) (hst : s + t = 1) : s • pt α a b + t • pt α c d =
      pt α (s * a + t * c) (s * b + t * d) := by
    rw [← add_smul_pt]
    simp only [real_smul]
    linear_combination (α : ℂ) * (by exact_mod_cast hst : (s : ℂ) + t = 1)
  constructor
  · rintro ⟨s, t, hs, ht, hst, h⟩
    rw [hseg s t hst, pt_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · linarith [mul_nonneg hs hD.le]
    · linarith [mul_nonneg ht hD.le]
    · linear_combination (a * d - b * c) * hst
  · rintro ⟨h₁, h₂, h₃⟩
    have hst : (x * d - v * c) / (a * d - b * c) + (a * v - b * x) / (a * d - b * c) = 1 := by
      rw [← add_div, h₃, div_self hD.ne']
    refine ⟨_, _, div_nonneg h₁ hD.le, div_nonneg h₂ hD.le, hst, ?_⟩
    rw [hseg _ _ hst, eq_comm, pt_inj]
    exact eq_coeff hD.ne'

/-- 実軸上の線分（a < b）を，座標の式で表す。 -/
theorem pt_mem_segment_real_iff {α a b x v : ℝ} (hab : a < b) :
    pt α x v ∈ segment ℝ (pt α a 0) (pt α b 0) ↔ a ≤ x ∧ x ≤ b ∧ v = 0 := by
  have e (y : ℝ) : pt α y 0 = ((α + y : ℝ) : ℂ) := Complex.ext rfl (by simp [pt])
  have himg : segment ℝ (pt α a 0) (pt α b 0) = ofReal '' segment ℝ (α + a) (α + b) := by
    rw [e, e]
    exact (image_segment ℝ ofRealLI.toLinearMap.toAffineMap _ _).symm
  rw [himg, segment_eq_Icc (by linarith)]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, h⟩
    rw [show ((y : ℝ) : ℂ) = pt α (y - α) 0 by rw [e]; simp, pt_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by linarith, by linarith, rfl⟩
  · rintro ⟨h₁, h₂, rfl⟩
    exact ⟨α + x, ⟨by linarith, by linarith⟩, (e x).symm⟩

/-- (4) 漸化式を座標で書く：(x, v) の次は (3(x - v)/2, (x + 3v)/2)
（倍率は √3(cos(π/6) + i sin(π/6)) = 3/2 + (√3/2)i）。 -/
theorem succ_eq_pt {α : ℝ} {β γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z) {n : ℕ} (hn : 1 ≤ n)
    {x v : ℝ} (h : z n = pt α x v) :
    z (n + 1) = pt α (3 * (x - v) / 2) ((x + 3 * v) / 2) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs := succ_sub hz hn
  rw [ratio_eq, Real.cos_pi_div_six, Real.sin_pi_div_six, h] at hs
  rw [sub_eq_iff_eq_add.1 hs]
  apply Complex.ext
  · simp [pt]
    linear_combination (x / 2 - v / 2) * h3
  · simp [pt]
    linear_combination (√3 * v / 2) * h3

/-- (4) z₁，…，z₇ の座標。 -/
theorem vertices {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z)
    (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) :
    z 1 = pt α 1 0 ∧ z 2 = pt α (3 / 2) (1 / 2) ∧ z 3 = pt α (3 / 2) (3 / 2) ∧
      z 4 = pt α 0 3 ∧ z 5 = pt α (-9 / 2) (9 / 2) ∧ z 6 = pt α (-27 / 2) (9 / 2) ∧
      z 7 = pt α (-27) 0 := by
  have h₁ : z 1 = pt α 1 0 := by
    rw [hz.1, beta_eq hz hαγ hαβ]
    exact Complex.ext rfl (by simp [pt])
  have h₂ := succ_eq_pt hz (by norm_num) h₁
  have h₃ := succ_eq_pt hz (by norm_num) h₂
  have h₄ := succ_eq_pt hz (by norm_num) h₃
  have h₅ := succ_eq_pt hz (by norm_num) h₄
  have h₆ := succ_eq_pt hz (by norm_num) h₅
  have h₇ := succ_eq_pt hz (by norm_num) h₆
  norm_num at h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨h₁, h₂, h₃, h₄, ?_, ?_, h₇⟩
  · rw [h₅]; norm_num
  · rw [h₆]; norm_num

/-- (4) α を共通の頂点とする6つの三角形 αz_nz_{n+1}（n = 1，…，6）の和集合。 -/
noncomputable def fan (α : ℂ) (z : ℕ → ℂ) : Set ℂ :=
  convexHull ℝ {α, z 1, z 2} ∪ convexHull ℝ {α, z 2, z 3} ∪ convexHull ℝ {α, z 3, z 4} ∪
    convexHull ℝ {α, z 4, z 5} ∪ convexHull ℝ {α, z 5, z 6} ∪ convexHull ℝ {α, z 6, z 7}

/-- 三角形はコンパクト。 -/
theorem isCompact_triangle (A B C : ℂ) : IsCompact (convexHull ℝ {A, B, C}) :=
  (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

/-- 6つの三角形の和集合はコンパクト。 -/
theorem isCompact_fan (α : ℂ) (z : ℕ → ℂ) : IsCompact (fan α z) :=
  ((((((isCompact_triangle _ _ _).union (isCompact_triangle _ _ _)).union
    (isCompact_triangle _ _ _)).union (isCompact_triangle _ _ _)).union
    (isCompact_triangle _ _ _)).union (isCompact_triangle _ _ _))

/-- 6つの三角形の和集合は閉集合。 -/
theorem isClosed_fan (α : ℂ) (z : ℕ → ℂ) : IsClosed (fan α z) := (isCompact_fan α z).isClosed

/-- (4) 6つの三角形の和集合は，7本の辺の直線の片側（半平面）の共通部分。 -/
theorem pt_mem_fan_iff {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z)
    (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) (x v : ℝ) :
    pt α x v ∈ fan α z ↔ 0 ≤ v ∧ 0 ≤ v - x + 1 ∧ 0 ≤ 3 / 2 - x ∧ 0 ≤ 3 - x - v ∧
      0 ≤ 9 - x - 3 * v ∧ 0 ≤ 9 / 2 - v ∧ 0 ≤ x + 27 - 3 * v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := vertices hz hαγ hαβ
  simp only [fan, Set.mem_union, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  rw [pt_mem_triangle_iff (by norm_num), pt_mem_triangle_iff (by norm_num),
    pt_mem_triangle_iff (by norm_num), pt_mem_triangle_iff (by norm_num),
    pt_mem_triangle_iff (by norm_num), pt_mem_triangle_iff (by norm_num)]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h) <;> obtain ⟨a, b, c⟩ := h <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩
    -- α から見た方向で，どの三角形に入るかを分ける
    rcases le_total (3 * v) x with b₂ | b₂
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    rcases le_total v x with b₃ | b₃
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩))))
    rcases le_total 0 x with b₄ | b₄
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
    rcases le_total 0 (x + v) with b₅ | b₅
    · exact Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩))
    rcases le_total 0 (x + 3 * v) with b₆ | b₆
    · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩

/-- 半平面 ax + bv + c ≥ 0（(a, b) ≠ (0, 0)）に含まれる集合の内部の点は，境界の直線上にない。 -/
theorem pos_of_pt_mem_interior {α a b c : ℝ} (hab : 0 < a ^ 2 + b ^ 2) {K : Set ℂ}
    (hK : ∀ x v, pt α x v ∈ K → 0 ≤ a * x + b * v + c) {x v : ℝ}
    (h : pt α x v ∈ interior K) : 0 < a * x + b * v + c := by
  -- 内部の点を，直線に近づく向きに少しずらしても K に入る
  have hcont : Continuous fun ε : ℝ ↦ pt α (x - ε * a) (v - ε * b) := by
    have e : (fun ε : ℝ ↦ pt α (x - ε * a) (v - ε * b)) =
        fun ε : ℝ ↦ ((α + (x - ε * a) : ℝ) : ℂ) + ((√3 * (v - ε * b) : ℝ) : ℂ) * I := by
      funext ε
      exact mk_eq_add_mul_I _ _
    rw [e]
    fun_prop
  have hnhds : ∀ᶠ ε in nhds (0 : ℝ), pt α (x - ε * a) (v - ε * b) ∈ interior K :=
    hcont.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by simpa using h))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
  have hmem := hK _ _ (interior_subset (hball (y := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr)))
  nlinarith [mul_pos (half_pos hr) hab]

/-- (4) 6つの三角形の和集合の内部は，7つの不等式の等号を除いた部分。 -/
theorem pt_mem_interior_fan_iff {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z)
    (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) (x v : ℝ) :
    pt α x v ∈ interior (fan α z) ↔ 0 < v ∧ 0 < v - x + 1 ∧ 0 < 3 / 2 - x ∧ 0 < 3 - x - v ∧
      0 < 9 - x - 3 * v ∧ 0 < 9 / 2 - v ∧ 0 < x + 27 - 3 * v := by
  have hmem := pt_mem_fan_iff hz hαγ hαβ
  constructor
  · intro h
    have key (a b c : ℝ) (hab : 0 < a ^ 2 + b ^ 2)
        (hK : ∀ x v, pt α x v ∈ fan α z → 0 ≤ a * x + b * v + c) := pos_of_pt_mem_interior hab hK h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [key 0 1 0 (by norm_num) fun x v h ↦ by linarith [((hmem x v).1 h).1]]
    · linarith [key (-1) 1 1 (by norm_num) fun x v h ↦ by linarith [((hmem x v).1 h).2.1]]
    · linarith [key (-1) 0 (3 / 2) (by norm_num) fun x v h ↦ by
        linarith [((hmem x v).1 h).2.2.1]]
    · linarith [key (-1) (-1) 3 (by norm_num) fun x v h ↦ by
        linarith [((hmem x v).1 h).2.2.2.1]]
    · linarith [key (-1) (-3) 9 (by norm_num) fun x v h ↦ by
        linarith [((hmem x v).1 h).2.2.2.2.1]]
    · linarith [key 0 (-1) (9 / 2) (by norm_num) fun x v h ↦ by
        linarith [((hmem x v).1 h).2.2.2.2.2.1]]
    · linarith [key 1 (-3) 27 (by norm_num) fun x v h ↦ by
        linarith [((hmem x v).1 h).2.2.2.2.2.2]]
  · intro h
    -- 不等式で定まる開集合が 6つの三角形の和集合に含まれる
    let X : ℂ → ℝ := fun w ↦ w.re - α
    let V : ℂ → ℝ := fun w ↦ w.im / √3
    have hX : Continuous X := by fun_prop
    have hV : Continuous V := by fun_prop
    have hXV (x v : ℝ) : X (pt α x v) = x ∧ V (pt α x v) = v :=
      ⟨by simp [X, pt], by simp only [V, pt]; field_simp⟩
    let U : Set ℂ := {w | 0 < V w ∧ 0 < V w - X w + 1 ∧ 0 < 3 / 2 - X w ∧ 0 < 3 - X w - V w ∧
      0 < 9 - X w - 3 * V w ∧ 0 < 9 / 2 - V w ∧ 0 < X w + 27 - 3 * V w}
    have hlt (f : ℂ → ℝ) (hf : Continuous f) : IsOpen {w | 0 < f w} :=
      isOpen_lt continuous_const hf
    have hU : IsOpen U :=
      (hlt V hV).inter <| (hlt (fun w ↦ V w - X w + 1) (by fun_prop)).inter <|
        (hlt (fun w ↦ 3 / 2 - X w) (by fun_prop)).inter <|
        (hlt (fun w ↦ 3 - X w - V w) (by fun_prop)).inter <|
        (hlt (fun w ↦ 9 - X w - 3 * V w) (by fun_prop)).inter <|
        (hlt (fun w ↦ 9 / 2 - V w) (by fun_prop)).inter <|
        hlt (fun w ↦ X w + 27 - 3 * V w) (by fun_prop)
    have hUK : U ⊆ fan α z := by
      intro w hw
      obtain ⟨x, v, rfl⟩ := exists_pt α w
      simp only [U, Set.mem_ofPred_eq, hXV] at hw
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := hw
      exact (hmem x v).2 ⟨a₁.le, a₂.le, a₃.le, a₄.le, a₅.le, a₆.le, a₇.le⟩
    refine interior_maximal hUK hU ?_
    simpa only [U, Set.mem_ofPred_eq, hXV] using h

/-- (4) 7点は凸多角形の頂点で，周の折れ線は6つの三角形の和集合の境界。 -/
theorem perimeter_eq_frontier {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z)
    (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) : perimeter z 6 = frontier (fan α z) := by
  have hmem := pt_mem_fan_iff hz hαγ hαβ
  have hclosed : IsClosed (fan α z) := isClosed_fan _ _
  have hint := pt_mem_interior_fan_iff hz hαγ hαβ
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := vertices hz hαγ hαβ
  have hIcc : Set.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Set ℕ) := by
    ext k
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  ext w
  obtain ⟨x, v, rfl⟩ := exists_pt α w
  rw [hclosed.frontier_eq, Set.mem_sdiff, hmem, hint, perimeter, hIcc]
  simp only [Set.mem_union, Set.biUnion_insert, Set.biUnion_singleton, Nat.reduceAdd, h₁, h₂, h₃,
    h₄, h₅, h₆, h₇]
  rw [pt_mem_segment_iff (by norm_num), pt_mem_segment_iff (by norm_num),
    pt_mem_segment_iff (by norm_num), pt_mem_segment_iff (by norm_num),
    pt_mem_segment_iff (by norm_num), pt_mem_segment_iff (by norm_num),
    pt_mem_segment_real_iff (by norm_num)]
  constructor
  · rintro ((h | h | h | h | h | h) | h) <;> obtain ⟨a, b, c⟩ := h <;>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ ↦ ?_⟩ <;> linarith
  · rintro ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩, hn⟩
    -- どの不等式で等号が成り立つかで，どの辺上の点かが決まる
    rcases a₁.eq_or_lt with b₁ | b₁
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    rcases a₂.eq_or_lt with b₂ | b₂
    · exact Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    rcases a₃.eq_or_lt with b₃ | b₃
    · exact Or.inl (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    rcases a₄.eq_or_lt with b₄ | b₄
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    rcases a₅.eq_or_lt with b₅ | b₅
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    rcases a₆.eq_or_lt with b₆ | b₆
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
    rcases a₇.eq_or_lt with b₇ | b₇
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨by linarith, by linarith, by linarith⟩)))))
    exact absurd ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ hn

/-- (4) 6つの三角形の和集合は凸（7つの半平面の共通部分だから）。 -/
theorem convex_fan {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z)
    (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) : Convex ℝ (fan α z) := by
  intro p hp q hq s t hs ht hst
  obtain ⟨x, v, rfl⟩ := exists_pt α p
  obtain ⟨x', v', rfl⟩ := exists_pt α q
  have e : s • pt α x v + t • pt α x' v' = pt α (s * x + t * x') (s * v + t * v') := by
    rw [← add_smul_pt]
    simp only [real_smul]
    linear_combination (α : ℂ) * (by exact_mod_cast hst : (s : ℂ) + t = 1)
  rw [pt_mem_fan_iff hz hαγ hαβ] at hp hq
  rw [e, pt_mem_fan_iff hz hαγ hαβ]
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := hp
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hq
  obtain rfl : t = 1 - s := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg hs a₁, mul_nonneg ht b₁]
  · linarith [mul_nonneg hs a₂, mul_nonneg ht b₂]
  · linarith [mul_nonneg hs a₃, mul_nonneg ht b₃]
  · linarith [mul_nonneg hs a₄, mul_nonneg ht b₄]
  · linarith [mul_nonneg hs a₅, mul_nonneg ht b₅]
  · linarith [mul_nonneg hs a₆, mul_nonneg ht b₆]
  · linarith [mul_nonneg hs a₇, mul_nonneg ht b₇]

/-- (4) z₁，…，z₇ を頂点とする多角形は，6つの三角形 αz_nz_{n+1} を合わせたもの。 -/
theorem polygon_eq {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z)
    (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) : polygon z 6 = fan α z := by
  have hc := convex_fan hz hαγ hαβ
  have hne : (interior (fan α z)).Nonempty :=
    ⟨pt α 0 1, (pt_mem_interior_fan_iff hz hαγ hαβ 0 1).2 (by norm_num)⟩
  rw [polygon, perimeter_eq_frontier hz hαγ hαβ,
    NyushiMath.enclosed_frontier_eq_interior hc (isCompact_fan _ _).isBounded
      (hne.mono interior_subset),
    hc.closure_interior_eq_closure_of_nonempty_interior hne, (isClosed_fan _ _).closure_eq]

/-- α を通る直線の両側にある2つの図形を合わせた面積は，面積の和。 -/
theorem volume_union_fan {α a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) {U T : Set ℂ} (hU : IsCompact U)
    (hT : IsCompact T) (hU' : ∀ x v, pt α x v ∈ U → a * v - b * x ≤ 0)
    (hT' : ∀ x v, pt α x v ∈ T → 0 ≤ a * v - b * x) :
    (volume (U ∪ T)).toReal = (volume U).toReal + (volume T).toReal := by
  refine NyushiMath.volume_union_of_inter_subset_affineSpan_pair finrank_real_complex volume hU hT
    (P := α) (Q := pt α a b) fun w hw ↦ ?_
  obtain ⟨x, v, rfl⟩ := exists_pt α w
  have h := le_antisymm (hU' x v hw.1) (hT' x v hw.2)
  have e : pt α x v = AffineMap.lineMap (α : ℂ) (pt α a b) ((a * x + b * v) / (a ^ 2 + b ^ 2)) := by
    have := add_smul_pt α a b 0 0 ((a * x + b * v) / (a ^ 2 + b ^ 2)) 0
    rw [zero_smul, add_zero] at this
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm, this, pt_inj]
    constructor
    · field_simp
      linear_combination (-b) * h
    · field_simp
      linear_combination a * h
  rw [e]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- (4) 6つの三角形は重ならないので，面積は S₁ + S₂ + … + S₆ = (1 + 3 + … + 3⁵)S₁ = 364S₁。 -/
theorem volume_fan {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (hz : IsSeq √3 α β γ z)
    (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) :
    (volume (fan α z)).toReal = 364 * S α z 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := vertices hz hαγ hαβ
  have hc := isCompact_triangle
  have hsum : (volume (fan α z)).toReal =
      S α z 1 + S α z 2 + S α z 3 + S α z 4 + S α z 5 + S α z 6 := by
    simp only [S, fan, Nat.reduceAdd, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
    have c₂ := (hc α (pt α 1 0) (pt α (3 / 2) (1 / 2))).union
      (hc α (pt α (3 / 2) (1 / 2)) (pt α (3 / 2) (3 / 2)))
    have c₃ := c₂.union (hc α (pt α (3 / 2) (3 / 2)) (pt α 0 3))
    have c₄ := c₃.union (hc α (pt α 0 3) (pt α (-9 / 2) (9 / 2)))
    have c₅ := c₄.union (hc α (pt α (-9 / 2) (9 / 2)) (pt α (-27 / 2) (9 / 2)))
    -- 直線 αz₆，αz₅，αz₄，αz₃，αz₂ で順に切り離す
    rw [volume_union_fan (α := α) (a := -3) (b := 1) (by norm_num) c₅ (hc _ _ _) ?_ ?_,
      volume_union_fan (α := α) (a := -1) (b := 1) (by norm_num) c₄ (hc _ _ _) ?_ ?_,
      volume_union_fan (α := α) (a := 0) (b := 1) (by norm_num) c₃ (hc _ _ _) ?_ ?_,
      volume_union_fan (α := α) (a := 1) (b := 1) (by norm_num) c₂ (hc _ _ _) ?_ ?_,
      volume_union_fan (α := α) (a := 3) (b := 1) (by norm_num) (hc _ _ _) (hc _ _ _) ?_ ?_]
    all_goals
      intro x v h
      try simp only [Set.mem_union] at h
      repeat rw [pt_mem_triangle_iff (by norm_num)] at h
      first
        | obtain ⟨a, b, c⟩ := h
          linarith
          done
        | rcases h with (((h | h) | h) | h) | h <;> obtain ⟨a, b, c⟩ := h <;> linarith
        | rcases h with ((h | h) | h) | h <;> obtain ⟨a, b, c⟩ := h <;> linarith
        | rcases h with (h | h) | h <;> obtain ⟨a, b, c⟩ := h <;> linarith
        | rcases h with h | h <;> obtain ⟨a, b, c⟩ := h <;> linarith
  rw [hsum, S_eq hz 2 (by norm_num), S_eq hz 3 (by norm_num), S_eq hz 4 (by norm_num),
    S_eq hz 5 (by norm_num), S_eq hz 6 (by norm_num)]
  norm_num
  ring

/-- (4) p = √3，|α - γ| = √3 で，α，β が α < β を満たす実数のとき，z₁，z₂，…，z_N，z_{N+1} を
頂点とする多角形の面積は (ト) 91√3。 -/
theorem part4 {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} {N : ℕ} (h : Setting √3 α β γ)
    (hz : IsSeq √3 α β γ z) (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) (hN : IsN z N) :
    (volume (polygon z N)).toReal = 91 * √3 := by
  obtain rfl := hN.unique (isN_six hz hαβ)
  rw [polygon_eq hz hαγ hαβ, volume_fan hz hαγ hαβ, S_one h hz, hαγ,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  field_simp
  linarith

/-! ### 別解 -/

namespace Alt.Isosceles

/-- |p + i| = |p - i| なので，BA = BC（三角形 ABC は B を頂点とする二等辺三角形）。 -/
theorem dist_eq {p : ℝ} {α β γ : ℂ} (h : Setting p α β γ) : dist β α = dist β γ := by
  obtain ⟨-, -, -, -, h⟩ := h
  have e : ((p : ℂ) + I) * (β - α) = -((p - I) * (β - γ)) := by linear_combination -h
  have hconj : ‖(p : ℂ) + I‖ = ‖(p : ℂ) - I‖ := by
    rw [← norm_conj ((p : ℂ) - I)]
    simp
  have hn := congrArg norm e
  rw [norm_neg, norm_mul, norm_mul, hconj] at hn
  rw [dist_eq_norm, dist_eq_norm]
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 (sub_I_ne_zero p)) hn

/-- (1) 別解（二等辺三角形）：BA = BC なので，底辺 AC の中点 M と頂点 B を結ぶ直線は AC と
垂直に交わる。 -/
theorem part1 {p : ℝ} {α β γ : ℂ} (h : Setting p α β γ) :
    M α γ = (α + γ) / 2 ∧ PerpMeet α β γ := by
  refine ⟨M_eq α γ, fun e ↦ ?_,
    ⟨M α γ, midpoint_mem_segment α γ, right_mem_affineSpan_pair ℝ _ _⟩, ?_⟩
  · -- β = M とすると，与式は i(α - γ) = 0 となり α ≠ γ に反する
    obtain ⟨-, -, hγα, -, h⟩ := h
    rw [M_eq] at e
    have : I * (α - γ) = 0 := by
      rw [e] at h
      linear_combination h
    exact mul_ne_zero I_ne_zero (sub_ne_zero.2 hγα.symm) this
  · rw [NyushiMath.isOrtho_line_line_iff]
    -- |β - α|² - |β - γ|² = 2 AC→・MB→
    have hd := dist_eq h
    have hB : β ∈ AffineSubspace.perpBisector α γ :=
      AffineSubspace.mem_perpBisector_iff_dist_eq.2 hd
    rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero] at hB
    rw [real_inner_comm, ← neg_vsub_eq_vsub_rev, inner_neg_left, neg_eq_zero]
    exact hB

end Alt.Isosceles

end NyushiMath.Keio.Y2026.SciEng.Problem04
