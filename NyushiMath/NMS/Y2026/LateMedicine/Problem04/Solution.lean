module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.InverseFunction
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 日本医科大学 2026年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/LateMedicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.LateMedicine.Problem04

open MeasureTheory Filter Topology Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 関数 f(x) = √3 x + e^{-x}。 -/
noncomputable def f (x : ℝ) : ℝ := √3 * x + exp (-x)

/-- 曲線 C: y = f(x)（x ≥ 0）。 -/
def C : Set Plane := {p | 0 ≤ p 0 ∧ p 1 = f (p 0)}

/-- 直線 L: y = √3 x。 -/
def L : Set Plane := {p | p 1 = √3 * p 0}

/-- X は点 P から直線 L に下ろした垂線 PX の足：X は L 上にあり，PX ⊥ L
（L 上のどの点 Y についても XP→ · XY→ = 0）。 -/
def IsFoot (P X : Plane) : Prop := X ∈ L ∧ ∀ Y ∈ L, inner ℝ (P - X) (Y - X) = 0

/-- 点 P から直線 L に下ろした垂線の足は，X(t/2, √3 t/2)（t = (P₀ + √3 P₁)/2 は OP→ の L 方向の
単位ベクトル (1/2, √3/2) への正射影）。 -/
theorem isFoot_iff (P X : Plane) :
    IsFoot P X ↔ X = !₂[(P 0 + √3 * P 1) / 4, √3 * (P 0 + √3 * P 1) / 4] := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hX, h⟩
    have hX' : X 1 = √3 * X 0 := hX
    -- L 上の点 X + (1, √3) をとると，(P - X)·(1, √3) = 0
    have hY : X + !₂[1, √3] ∈ L := by
      change (X + !₂[1, √3] : Plane) 1 = √3 * (X + !₂[1, √3] : Plane) 0
      simp [hX']
      ring
    have h₁ := h _ hY
    simp only [NyushiMath.inner_eq_fin_two, add_sub_cancel_left, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₁
    rw [NyushiMath.eq_vec_iff_fin_two]
    have h₀ : X 0 = (P 0 + √3 * P 1) / 4 := by
      rw [hX'] at h₁
      linear_combination (-1 / 4) * h₁ - X 0 / 4 * hs
    exact ⟨h₀, by rw [hX', h₀]; ring⟩
  · rintro rfl
    refine ⟨by change _ = _; simp; ring, fun Y hY ↦ ?_⟩
    have hY' : Y 1 = √3 * Y 0 := hY
    simp only [NyushiMath.inner_eq_fin_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hY']
    linear_combination (-(P 0 + √3 * P 1) / 4 * (Y 0 - (P 0 + √3 * P 1) / 4)) * hs

/-- 点 P から直線 L に下ろした垂線の足 X がただ 1 つ存在する。 -/
theorem existsUnique_isFoot (P : Plane) : ∃! X, IsFoot P X := by
  exact ⟨_, (isFoot_iff P _).2 rfl, fun X hX ↦ (isFoot_iff P X).1 hX⟩

/-- 点 Pₙ(aₙ, n)。 -/
noncomputable def P (a : ℕ → ℝ) (n : ℕ) : Plane := !₂[a n, n]

/-- 数列 aₙ の条件：1 以上の整数 n について，直線 y = n と曲線 C の共有点が Pₙ(aₙ, n)
（ただ 1 つ）である。 -/
def IsSeq (a : ℕ → ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → {p : Plane | p 1 = n} ∩ C = {P a n}

/-- f(x) は x ≥ 0 で狭義単調増加（x > 0 で f'(x) = √3 - e^{-x} > 0）。 -/
theorem strictMonoOn_f : StrictMonoOn f (Set.Ici 0) := by
  have hs : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold f; fun_prop) fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hd : HasDerivAt f (√3 * 1 + exp (-x) * -1) x :=
    ((hasDerivAt_id x).const_mul √3).add (hasDerivAt_neg x).exp
  rw [hd.deriv]
  have : exp (-x) < 1 := exp_lt_one_iff.2 (by linarith)
  linarith

/-- 直線 y = n と曲線 C の共有点は，f(x) = n，x ≥ 0 を満たす x について点 (x, n)。 -/
theorem mem_inter_C_iff {n : ℕ} {p : Plane} :
    p ∈ {p : Plane | p 1 = n} ∩ C ↔ p 1 = n ∧ 0 ≤ p 0 ∧ f (p 0) = n := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, h₃.symm.trans h₁⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, h₁.trans h₃.symm⟩

/-- n ≥ 1 のとき，f(x) = n を満たす x ≥ 0 が存在する（f(0) = 1 ≤ n ≤ √3 n + e^{-n} = f(n) と
中間値の定理）。 -/
theorem exists_f_eq {n : ℕ} (hn : 1 ≤ n) : ∃ x, 0 ≤ x ∧ f x = n := by
  have hs : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := intermediate_value_Icc (a := (0 : ℝ)) (b := n) (by linarith) (f := f)
    (by unfold f; fun_prop)
  obtain ⟨x, hx, hfx⟩ := h (show (n : ℝ) ∈ Set.Icc (f 0) (f n) from
    ⟨by simpa [f] using hn', by unfold f; nlinarith [exp_pos (-(n : ℝ))]⟩)
  exact ⟨x, hx.1, hfx⟩

/-- 直線 y = n と曲線 C の共有点は各 n ≥ 1 でただ 1 つ存在し，数列 aₙ が定まる。 -/
theorem exists_isSeq : ∃ a, IsSeq a := by
  have h (n : ℕ) : ∃ x, 1 ≤ n → 0 ≤ x ∧ f x = n := by
    by_cases hn : 1 ≤ n
    · obtain ⟨x, hx⟩ := exists_f_eq hn
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose a ha using h
  refine ⟨a, fun n hn ↦ ?_⟩
  obtain ⟨h₀, h₁⟩ := ha n hn
  ext p
  rw [mem_inter_C_iff, Set.mem_singleton_iff, P, NyushiMath.eq_vec_iff_fin_two]
  constructor
  · rintro ⟨hp, hp₀, hp₁⟩
    exact ⟨strictMonoOn_f.injOn hp₀ h₀ (hp₁.trans h₁.symm), hp⟩
  · rintro ⟨hp₀, hp⟩
    exact ⟨hp, hp₀ ▸ h₀, hp₀ ▸ h₁⟩

/-- 点 Xₙ の条件：1 以上の整数 n について，Xₙ は点 Pₙ から直線 L に下ろした垂線 PₙXₙ の足。 -/
def IsFeet (a : ℕ → ℝ) (X : ℕ → Plane) : Prop := ∀ n : ℕ, 1 ≤ n → IsFoot (P a n) (X n)

/-- 囲まれた部分の境界になる曲線 C，直線 L，線分 PₙXₙ，線分 Pₙ₊₁Xₙ₊₁ の和集合。 -/
noncomputable def boundary (a : ℕ → ℝ) (X : ℕ → Plane) (n : ℕ) : Set Plane :=
  C ∪ L ∪ segment ℝ (P a n) (X n) ∪ segment ℝ (P a (n + 1)) (X (n + 1))

/-- 曲線 C，直線 L，線分 PₙXₙ，線分 Pₙ₊₁Xₙ₊₁ で囲まれた部分：これらの上にない点のうち，これらを
横切らずに行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region (a : ℕ → ℝ) (X : ℕ → Plane) (n : ℕ) : Set Plane :=
  closure {p | p ∉ boundary a X n ∧
    Bornology.IsBounded (connectedComponentIn (boundary a X n)ᶜ p)}

/-- 座標平面を座標空間の xy 平面とみなす埋め込み (x, y) ↦ (x, y, 0)。 -/
noncomputable def embed (p : Plane) : Space := !₂[p 0, p 1, 0]

/-- 囲まれた部分を直線 L の周りに 1 回転させてできる立体：囲まれた部分の点 p から L に下ろした垂線の
足を H とし，p を L の周りに角 θ だけ回転した点 H + cos θ · Hp→ + sin θ · |Hp| (0, 0, 1)
（(0, 0, 1) は平面に垂直な単位ベクトル）全体。 -/
def solid (a : ℕ → ℝ) (X : ℕ → Plane) (n : ℕ) : Set Space :=
  {q | ∃ p ∈ region a X n, ∃ H, IsFoot p H ∧ ∃ θ : ℝ,
    q = embed H + cos θ • (embed p - embed H) + (sin θ * dist p H) • !₂[0, 0, 1]}

/-- 立体の体積 Vₙ。 -/
noncomputable def V (a : ℕ → ℝ) (X : ℕ → Plane) (n : ℕ) : ℝ := (volume (solid a X n)).toReal

/-- 直線 L: √3 x - y = 0。 -/
theorem L_eq : L = {X : Plane | √3 * X 0 + (-1) * X 1 + 0 = 0} := by
  ext X
  simp only [L, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- 問1 C 上の点 P(x, f(x)) から直線 L に下ろした垂線を PX とすると，線分 PX の長さは
d(x) = e^{-x}/2，線分 OX の長さは s(x) = 2x + (√3/2)e^{-x} である。 -/
theorem part1 {x : ℝ} (hx : 0 ≤ x) {X : Plane} (hX : IsFoot !₂[x, f x] X) :
    dist !₂[x, f x] X = exp (-x) / 2 ∧ dist O X = 2 * x + √3 / 2 * exp (-x) := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 < √3 := by positivity
  have he := exp_pos (-x)
  -- 点と直線の距離の公式：PX = |√3 x - f(x)|/2
  have hd : dist (!₂[x, f x] : Plane) X = exp (-x) / 2 := by
    rw [← NyushiMath.infDist_eq_dist_of_inner_eq_zero hX.1 hX.2, L_eq,
      NyushiMath.infDist_line _ (Or.inl hs₀.ne'),
      show √3 ^ 2 + (-1) ^ 2 = 2 ^ 2 by rw [hs]; norm_num, Real.sqrt_sq zero_le_two,
      show √3 * (!₂[x, f x] : Plane) 0 + -1 * (!₂[x, f x] : Plane) 1 + 0 = -exp (-x) by
        simp [f], abs_neg, abs_of_pos he]
  refine ⟨hd, ?_⟩
  -- 三平方の定理：OX² = OP² - PX²
  have hO : O ∈ L := by simp [O, L]
  have hperp := hX.2 O hO
  have h₁ : dist O X ^ 2 = dist (!₂[x, f x] : Plane) O ^ 2 - dist (!₂[x, f x] : Plane) X ^ 2 := by
    rw [NyushiMath.inner_eq_fin_two] at hperp
    simp only [PiLp.sub_apply] at hperp
    rw [NyushiMath.dist_sq_eq_fin_two, NyushiMath.dist_sq_eq_fin_two,
      NyushiMath.dist_sq_eq_fin_two]
    linear_combination 2 * hperp
  refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [h₁, hd, NyushiMath.dist_sq_eq_fin_two]
  simp only [O, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (x ^ 2 - exp (-x) ^ 2 / 4) * hs

/-- 数列 aₙ は aₙ ≥ 0，√3 aₙ + e^{-aₙ} = n を満たす（n ≥ 1）。 -/
theorem IsSeq.spec {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ a n ∧ f (a n) = n := by
  have h : P a n ∈ {p : Plane | p 1 = n} ∩ C := by
    rw [ha n hn]
    rfl
  exact (mem_inter_C_iff.1 h).2

/-- aₙ - (√3/3)n = -(√3/3)e^{-aₙ}（n = √3 aₙ + e^{-aₙ} より）。 -/
theorem IsSeq.sub_eq {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a n - √3 / 3 * n = -(√3 / 3) * exp (-a n) := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := (ha.spec hn).2
  unfold f at h
  linear_combination √3 / 3 * h - a n / 3 * hs

/-- n → ∞ のとき aₙ → ∞（e^{-aₙ} ≤ 1 より aₙ ≥ (√3/3)(n - 1)）。 -/
theorem IsSeq.tendsto_atTop {a : ℕ → ℝ} (ha : IsSeq a) : Tendsto a atTop atTop := by
  have hs₀ : 0 < √3 / 3 := by positivity
  refine tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ √3 / 3 * ((n : ℝ) + -1)) ?_
    ((tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop).const_mul_atTop hs₀)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ := ha.sub_eq hn
  have h₂ : exp (-a n) ≤ 1 := exp_le_one_iff.2 (by linarith [(ha.spec hn).1])
  nlinarith

/-- n → ∞ のとき e^{-aₙ} → 0。 -/
theorem IsSeq.tendsto_exp_neg {a : ℕ → ℝ} (ha : IsSeq a) :
    Tendsto (fun n ↦ exp (-a n)) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp ha.tendsto_atTop

/-- 問2 aₙ - (√3/3)n の n → ∞ での極限は 0 である。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsSeq a) :
    Tendsto (fun n : ℕ ↦ a n - √3 / 3 * n) atTop (𝓝 0) := by
  have h := ha.tendsto_exp_neg.const_mul (-(√3 / 3))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (ha.sub_eq hn).symm

/-- aₙ < aₙ₊₁（f(aₙ) = n < n + 1 = f(aₙ₊₁) で，f は x ≥ 0 で単調増加）。 -/
theorem IsSeq.lt_succ {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) : a n < a (n + 1) := by
  obtain ⟨h₀, h₁⟩ := ha.spec hn
  obtain ⟨h₂, h₃⟩ := ha.spec (Nat.le_add_right_of_le hn : 1 ≤ n + 1)
  refine (strictMonoOn_f.lt_iff_lt h₀ h₂).1 ?_
  rw [h₁, h₃]
  exact_mod_cast n.lt_succ_self

/-- s'(x) = 2 - (√3/2)e^{-x}。 -/
theorem hasDerivAt_s (x : ℝ) :
    HasDerivAt (fun x ↦ 2 * x + √3 / 2 * exp (-x)) (2 - √3 / 2 * exp (-x)) x := by
  have h := ((hasDerivAt_id x).const_mul 2).add ((hasDerivAt_neg x).exp.const_mul (√3 / 2))
  exact h.congr_deriv (by ring)

/-- s(x) = 2x + (√3/2)e^{-x} は x ≥ 0 で狭義単調増加（s'(x) = 2 - (√3/2)e^{-x} > 0）。 -/
theorem strictMonoOn_s : StrictMonoOn (fun x ↦ 2 * x + √3 / 2 * exp (-x)) (Set.Ici 0) := by
  have hs : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have hs₀ : 0 < √3 := by positivity
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_s x).deriv]
  have : exp (-x) < 1 := exp_lt_one_iff.2 (by linarith)
  nlinarith [exp_pos (-x)]

/-- L 上の座標 t と L からの（符号つきの）距離 w が与えられた平面の点
t(1/2, √3/2) + w(-√3/2, 1/2)。 -/
local notation "ρ[" t ", " w "]" => (!₂[(t - √3 * w) / 2, (√3 * t + w) / 2] : Plane)

/-- 座標軸を回転して L を軸にとる座標 (t, w) と平面の点の対応は，線形同型（同相）。 -/
theorem exists_equiv : ∃ e : (ℝ × ℝ) ≃L[ℝ] Plane, ∀ t w, e (t, w) = ρ[t, w] := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let e : (ℝ × ℝ) ≃ₗ[ℝ] Plane :=
    { toFun := fun q ↦ ρ[q.1, q.2]
      invFun := fun p ↦ ((p 0 + √3 * p 1) / 2, (p 1 - √3 * p 0) / 2)
      map_add' := fun p q ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      left_inv := fun q ↦ by
        ext
        · simp
          linear_combination q.1 / 4 * hs
        · simp
          linear_combination q.2 / 4 * hs
      right_inv := fun p ↦ by
        ext i
        fin_cases i
        · simp
          linear_combination p 0 / 4 * hs
        · simp
          linear_combination p 1 / 4 * hs }
  exact ⟨e.toContinuousLinearEquiv, fun _ _ ↦ rfl⟩

/-- 平面の点 p は，座標 t = (p₀ + √3 p₁)/2，w = (p₁ - √3 p₀)/2 の点。 -/
theorem eq_rot (p : Plane) : p = ρ[(p 0 + √3 * p 1) / 2, (p 1 - √3 * p 0) / 2] := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [NyushiMath.eq_vec_iff_fin_two]
  constructor
  · linear_combination -(p 0 / 4) * hs
  · linear_combination -(p 1 / 4) * hs

/-- 座標 (t, w) の点が L 上にあるのは w = 0 のとき。 -/
theorem rot_mem_L_iff (t w : ℝ) : ρ[t, w] ∈ L ↔ w = 0 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change (√3 * t + w) / 2 = √3 * ((t - √3 * w) / 2) ↔ _
  constructor <;> intro h
  · linear_combination h / 2 - w / 4 * hs
  · linear_combination 2 * h + w / 2 * hs

/-- 座標 (t, w) の点が C 上にあるのは，ある x ≥ 0 について t = s(x) = 2x + (√3/2)e^{-x}，
w = d(x) = e^{-x}/2 となるとき（問1 の OX，PX）。 -/
theorem rot_mem_C_iff (t w : ℝ) :
    ρ[t, w] ∈ C ↔ ∃ x, 0 ≤ x ∧ t = 2 * x + √3 / 2 * exp (-x) ∧ w = exp (-x) / 2 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change 0 ≤ (t - √3 * w) / 2 ∧ (√3 * t + w) / 2 = f ((t - √3 * w) / 2) ↔ _
  unfold f
  constructor
  · rintro ⟨h₀, h₁⟩
    have h₂ : w = exp (-((t - √3 * w) / 2)) / 2 := by
      linear_combination h₁ / 2 - w / 4 * hs
    refine ⟨_, h₀, ?_, h₂⟩
    linear_combination √3 * h₂
  · rintro ⟨x, h₀, h₁, h₂⟩
    have hx : (t - √3 * w) / 2 = x := by
      rw [h₁, h₂]
      ring
    rw [hx]
    refine ⟨h₀, ?_⟩
    rw [h₁, h₂]
    linear_combination exp (-x) / 4 * hs

/-- 座標 (t, w) の点から L に下ろした垂線の足は，座標 (t, 0) の点。 -/
theorem isFoot_rot_iff (t w : ℝ) (X : Plane) : IsFoot (ρ[t, w]) X ↔ X = ρ[t, 0] := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : (!₂[((ρ[t, w]) 0 + √3 * (ρ[t, w]) 1) / 4,
      √3 * ((ρ[t, w]) 0 + √3 * (ρ[t, w]) 1) / 4] : Plane) = ρ[t, 0] := by
    rw [NyushiMath.vec_eq_iff_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · linear_combination t / 8 * hs
    · linear_combination √3 * t / 8 * hs
  rw [isFoot_iff, h]

/-- C 上の点 (x, y) を P とし，P から L に下ろした垂線の足を X とすると，線分 PX は，座標 (t, w) が
t = s(x)，0 ≤ w ≤ d(x) の点全体。 -/
theorem rot_mem_segment_iff {x y : ℝ} (hy : f x = y) {X : Plane} (hX : IsFoot !₂[x, y] X)
    (t w : ℝ) :
    ρ[t, w] ∈ segment ℝ !₂[x, y] X ↔
      t = 2 * x + √3 / 2 * exp (-x) ∧ w ∈ Set.Icc 0 (exp (-x) / 2) := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨e, he⟩ := exists_equiv
  have hP : (!₂[x, y] : Plane) = ρ[2 * x + √3 / 2 * exp (-x), exp (-x) / 2] := by
    rw [NyushiMath.vec_eq_iff_fin_two, ← hy, f]
    constructor
    · ring
    · linear_combination -(exp (-x) / 4) * hs
  rw [hP, isFoot_rot_iff] at hX
  -- 座標 (t, w) の平面では縦の線分
  have hseg := image_segment ℝ (e : ℝ × ℝ →ₗ[ℝ] Plane).toAffineMap
    (2 * x + √3 / 2 * exp (-x), 0) (2 * x + √3 / 2 * exp (-x), exp (-x) / 2)
  rw [hX, hP, ← he, ← he, ← he, segment_symm]
  change e (t, w) ∈ segment ℝ ((e : ℝ × ℝ →ₗ[ℝ] Plane).toAffineMap _)
    ((e : ℝ × ℝ →ₗ[ℝ] Plane).toAffineMap _) ↔ _
  rw [← hseg]
  change e (t, w) ∈ e '' _ ↔ _
  rw [e.injective.mem_set_image, ← Prod.image_mk_segment_right,
    segment_eq_Icc (by positivity)]
  simp [eq_comm, and_comm]

/-- 境界の点の座標 (t, w)：曲線 C は t = s(x)，w = d(x)（x ≥ 0），直線 L は w = 0，
線分 PₙXₙ，Pₙ₊₁Xₙ₊₁ は t = s(aₙ)，0 ≤ w ≤ d(aₙ) と t = s(aₙ₊₁)，0 ≤ w ≤ d(aₙ₊₁)。 -/
theorem rot_mem_boundary_iff {a : ℕ → ℝ} (ha : IsSeq a) {X : ℕ → Plane} (hX : IsFeet a X)
    {n : ℕ} (hn : 1 ≤ n) (t w : ℝ) :
    ρ[t, w] ∈ boundary a X n ↔
      (∃ x, 0 ≤ x ∧ t = 2 * x + √3 / 2 * exp (-x) ∧ w = exp (-x) / 2) ∨ w = 0 ∨
      (t = 2 * a n + √3 / 2 * exp (-a n) ∧ w ∈ Set.Icc 0 (exp (-a n) / 2)) ∨
      (t = 2 * a (n + 1) + √3 / 2 * exp (-a (n + 1)) ∧
        w ∈ Set.Icc 0 (exp (-a (n + 1)) / 2)) := by
  have hn' : 1 ≤ n + 1 := by lia
  rw [boundary, Set.mem_union, Set.mem_union, Set.mem_union, rot_mem_C_iff, rot_mem_L_iff,
    P, P, rot_mem_segment_iff (ha.spec hn).2 (hX n hn),
    rot_mem_segment_iff (ha.spec hn').2 (hX (n + 1) hn'), or_assoc, or_assoc]

/-- 囲まれた部分は，座標 (t, w) で，aₙ ≤ x ≤ aₙ₊₁ のある x について t = s(x)，0 ≤ w ≤ d(x) となる点
（線分 PX 上の点）全体。 -/
theorem rot_mem_region_iff {a : ℕ → ℝ} (ha : IsSeq a) {X : ℕ → Plane} (hX : IsFeet a X)
    {n : ℕ} (hn : 1 ≤ n) (t w : ℝ) :
    ρ[t, w] ∈ region a X n ↔ ∃ x ∈ Set.Icc (a n) (a (n + 1)),
      t = 2 * x + √3 / 2 * exp (-x) ∧ w ∈ Set.Icc 0 (exp (-x) / 2) := by
  set s : ℝ → ℝ := fun x ↦ 2 * x + √3 / 2 * exp (-x) with hsdef
  have hsc : Continuous s := by fun_prop
  have ha₀ := (ha.spec hn).1
  have hab := ha.lt_succ hn
  have hsab : s (a n) < s (a (n + 1)) := strictMonoOn_s ha₀ (ha₀.trans hab.le) hab
  have hIci : Set.Icc (a n) (a (n + 1)) ⊆ Set.Ici 0 := fun x hx ↦ ha₀.trans hx.1
  -- s の逆関数 g をとると，C は w = d(g(t)) のグラフ
  obtain ⟨g, -, hg, -⟩ := NyushiMath.exists_inverse strictMonoOn_s.injOn
  have himg : Set.Icc (s (a n)) (s (a (n + 1))) ⊆ s '' Set.Icc (a n) (a (n + 1)) :=
    intermediate_value_Icc hab.le hsc.continuousOn
  have hgc : ContinuousOn g (Set.Icc (s (a n)) (s (a (n + 1)))) :=
    (NyushiMath.continuousOn_inverse_of_strictMonoOn Set.ordConnected_Ici hsc.continuousOn
      strictMonoOn_s hg).mono (himg.trans (Set.image_mono hIci))
  obtain ⟨e, he⟩ := exists_equiv
  have hB (q : ℝ × ℝ) : q ∈ e ⁻¹' boundary a X n ↔
      (∃ x, 0 ≤ x ∧ q.1 = s x ∧ q.2 = exp (-x) / 2) ∨ q.2 = 0 ∨
      (q.1 = s (a n) ∧ q.2 ∈ Set.Icc 0 (exp (-a n) / 2)) ∨
      (q.1 = s (a (n + 1)) ∧ q.2 ∈ Set.Icc 0 (exp (-a (n + 1)) / 2)) := by
    rw [Set.mem_preimage, he]
    exact rot_mem_boundary_iff ha hX hn q.1 q.2
  have key := NyushiMath.closure_enclosed_eq_between_of_graphs_segments
    (S := e ⁻¹' boundary a X n) (u := fun _ ↦ 0) (v := fun t ↦ exp (-g t) / 2)
    (a := s (a n)) (b := s (a (n + 1))) continuousOn_const (by fun_prop) hsab
    (fun _ _ ↦ by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
  · rw [← he, ← Set.mem_preimage, region, NyushiMath.preimage_closure_enclosed, key]
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨x, hx, hxq⟩ := himg h₁
      refine ⟨x, hx, hxq.symm, ?_⟩
      rwa [← hxq, hg (hIci hx)] at h₂
    · rintro ⟨x, hx, h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · change t ∈ _
        rw [h₁]
        exact ⟨strictMonoOn_s.monotoneOn ha₀ (hIci hx) hx.1,
          strictMonoOn_s.monotoneOn (hIci hx) (ha₀.trans hab.le) hx.2⟩
      · change w ∈ Set.Icc 0 (exp (-g t) / 2)
        rw [h₁]
        rwa [hg (hIci hx)]
  · -- 境界は w = 0，w = d(g(t))，両端の線分の上にある
    intro q hq
    rcases (hB q).1 hq with ⟨x, hx, h₁, h₂⟩ | h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inr (Or.inl (by rw [h₁, h₂]; rw [hg hx]))
    · exact Or.inl h
    · refine Or.inr (Or.inr ⟨Or.inl h₁, ?_⟩)
      rw [h₁]
      rwa [hg ha₀]
    · refine Or.inr (Or.inr ⟨Or.inr h₁, ?_⟩)
      rw [h₁]
      rwa [hg (ha₀.trans hab.le)]
  · exact fun t _ ↦ (hB _).2 (Or.inr (Or.inl rfl))
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := himg ht
    exact (hB _).2 (Or.inl ⟨x, hIci hx, rfl, by rw [hg (hIci hx)]⟩)
  · rintro q (h | h) hq
    · refine (hB q).2 (Or.inr (Or.inr (Or.inl ⟨h, ?_⟩)))
      rw [h] at hq
      rwa [hg ha₀] at hq
    · refine (hB q).2 (Or.inr (Or.inr (Or.inr ⟨h, ?_⟩)))
      rw [h] at hq
      rwa [hg (ha₀.trans hab.le)] at hq
  · -- t が s(aₙ) より小さいか s(aₙ₊₁) より大きい点からは，いくらでも遠くへ行ける
    intro p hp ht
    have hp' := mt (hB p).2 hp
    push Not at hp'
    obtain ⟨hpC, hpL, -, -⟩ := hp'
    have hend : p.1 ≠ s (a n) ∧ p.1 ≠ s (a (n + 1)) :=
      ⟨fun h ↦ ht ⟨h.ge, h.trans_le hsab.le⟩, fun h ↦ ht ⟨hsab.le.trans h.ge, h.le⟩⟩
    rcases hpL.lt_or_gt with hneg | hpos
    · -- L より下の点からは，下へ
      refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq _ ↦ ?_
      rcases (hB q).1 hq with ⟨x, hx, h₁, h₂⟩ | h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₂]
        exact hneg.trans (by positivity)
      · rwa [h]
      · exact hneg.trans_le h₂.1
      · exact hneg.trans_le h₂.1
    by_cases hC : ∃ x, 0 ≤ x ∧ p.1 = s x ∧ p.2 < exp (-x) / 2
    · obtain ⟨x, hx, hpx, hpd⟩ := hC
      rcases lt_or_ge p.1 (s (a n)) with hlt | hge
      · -- s(aₙ) より左で C と L の間の点からは，左へ（C は左へ行くほど L から離れる）
        refine NyushiMath.not_isBounded_connectedComponentIn_of_left fun q hq hqp ↦ ?_
        rcases (hB q).1 hq with ⟨y, hy, h₁, h₂⟩ | h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [h₁, hpx]
          refine strictMonoOn_s hx hy ?_
          have : exp (-y) < exp (-x) := by linarith
          linarith [exp_lt_exp.1 this]
        · exact absurd (hqp.symm.trans h) hpL
        · rw [h₁]
          exact hlt
        · rw [h₁]
          exact hlt.trans hsab
      · -- s(aₙ₊₁) より右で C と L の間の点からは，C と L の間を通って右へ
        have hgt : s (a (n + 1)) < p.1 := by
          by_contra h
          exact ht ⟨hge, not_lt.1 h⟩
        have hbx : a (n + 1) < x :=
          (strictMonoOn_s.lt_iff_lt (ha₀.trans hab.le) hx).1 (hgt.trans_eq hpx)
        set c := p.2 / (exp (-x) / 2) with hc
        have hc₀ : 0 < c := by positivity
        have hc₁ : c < 1 := (div_lt_one (by positivity)).2 hpd
        refine NyushiMath.not_isBounded_connectedComponentIn_of_path
          (fun r ↦ (s (x + r), c * (exp (-(x + r)) / 2))) (by fun_prop) ?_ ?_ ?_
        · ext
          · simp only [add_zero, hpx]
          · simp only [add_zero, hc]
            exact div_mul_cancel₀ _ (by positivity)
        · intro r hr hmem
          have hr' : 0 < c * (exp (-(x + r)) / 2) := by positivity
          have hsr : s (a (n + 1)) < s (x + r) :=
            strictMonoOn_s (ha₀.trans hab.le) (show 0 ≤ x + r by linarith) (by linarith)
          rcases (hB _).1 hmem with ⟨y, hy, h₁, h₂⟩ | h | ⟨h₁, -⟩ | ⟨h₁, -⟩
          · have hxy : x + r = y := strictMonoOn_s.injOn (show 0 ≤ x + r by linarith) hy h₁
            rw [← hxy] at h₂
            have : 0 < exp (-(x + r)) / 2 := by positivity
            nlinarith
          · exact hr'.ne' h
          · exact (hsab.trans hsr).ne' h₁
          · exact hsr.ne' h₁
        · intro K
          refine ⟨|K|, abs_nonneg K, Or.inl ?_⟩
          have h₁ : |K| < s (x + |K|) := by
            have : 0 < √3 / 2 * exp (-(x + |K|)) := by positivity
            have := abs_nonneg K
            simp only [hsdef]
            linarith
          exact (le_abs_self K).trans_lt (h₁.trans_le (le_abs_self _))
    · -- それ以外の点からは，上へ
      push Not at hC
      refine NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq hqp ↦ ?_
      rcases (hB q).1 hq with ⟨x, hx, h₁, h₂⟩ | h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₂]
        exact lt_of_le_of_ne (hC x hx (hqp ▸ h₁)) fun h ↦ hpC x hx (hqp ▸ h₁) h.symm
      · rwa [h]
      · exact absurd (hqp.symm.trans h₁) hend.1
      · exact absurd (hqp.symm.trans h₁) hend.2

/-- 直線 L の向きの単位ベクトル (1/2, √3/2, 0)。 -/
local notation "𝐮" => (!₂[1 / 2, √3 / 2, 0] : Space)

/-- 直線 L の向きの単位ベクトル (1/2, √3/2, 0) の大きさは 1。 -/
theorem norm_dir : ‖𝐮‖ = 1 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [NyushiMath.norm_eq_fin_three, Real.sqrt_eq_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination hs / 4

/-- 座標空間の点 q から L へ下ろした垂線の足の，O を原点とする L 上の座標は (q₀ + √3 q₁)/2。 -/
theorem inner_dir (q : Space) : inner ℝ 𝐮 (q - 0) = (q 0 + √3 * q 1) / 2 := by
  simp [NyushiMath.inner_eq_fin_three]
  ring

/-- 座標空間の点 q と直線 L の距離の2乗は ((q₁ - √3 q₀)/2)² + q₂²。 -/
theorem dist_axis_sq (q : Space) :
    dist q (0 + inner ℝ 𝐮 (q - 0) • 𝐮) ^ 2 = ((q 1 - √3 * q 0) / 2) ^ 2 + q 2 ^ 2 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [inner_dir, NyushiMath.dist_sq_eq_fin_three]
  simp only [zero_add, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, sub_zero]
  linear_combination
    ((-3 * q 0 ^ 2 + 2 * √3 * q 0 * q 1 + (√3 ^ 2 - 4) * q 1 ^ 2) / 16) * hs

/-- 座標 (t, w)（w ≥ 0）の点を L の周りに角 θ だけ回転した点の座標は，
t(1/2, √3/2, 0) + w cos θ(-√3/2, 1/2, 0) + w sin θ(0, 0, 1)。 -/
theorem rotate_eq (t θ : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    embed (ρ[t, 0]) + cos θ • (embed (ρ[t, w]) - embed (ρ[t, 0])) +
        (sin θ * dist (ρ[t, w]) (ρ[t, 0])) • !₂[0, 0, 1] =
      !₂[(t - √3 * (w * cos θ)) / 2, (√3 * t + w * cos θ) / 2, w * sin θ] := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : dist (ρ[t, w]) (ρ[t, 0]) = w := by
    refine (pow_left_inj₀ dist_nonneg hw two_ne_zero).1 ?_
    rw [NyushiMath.dist_sq_eq_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination w ^ 2 / 4 * hs
  rw [hd, NyushiMath.eq_vec_iff_fin_three]
  refine ⟨?_, ?_, ?_⟩
  · simp [embed]
    ring
  · simp [embed]
    ring
  · simp [embed]
    ring

/-- 立体は，aₙ ≤ x ≤ aₙ₊₁ のある x について，L 上の座標が s(x)，L からの距離が d(x) 以下である点
全体。 -/
theorem solid_eq {a : ℕ → ℝ} (ha : IsSeq a) {X : ℕ → Plane} (hX : IsFeet a X)
    {n : ℕ} (hn : 1 ≤ n) :
    solid a X n = {q : Space | ∃ x ∈ Set.Icc (a n) (a (n + 1)),
      inner ℝ 𝐮 (q - 0) = 2 * x + √3 / 2 * exp (-x) ∧
        dist q (0 + inner ℝ 𝐮 (q - 0) • 𝐮) ≤ exp (-x) / 2} := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext q
  constructor
  · rintro ⟨p, hp, H, hH, θ, hq⟩
    -- p の座標を (t, w) とすると，p を回転した点 q の L 上の座標は t，L からの距離は w
    rw [eq_rot p] at hp hH hq
    set t := (p 0 + √3 * p 1) / 2
    set w := (p 1 - √3 * p 0) / 2
    obtain ⟨x, hx, ht, hw₀, hw₁⟩ := (rot_mem_region_iff ha hX hn t w).1 hp
    rw [isFoot_rot_iff] at hH
    rw [hH, rotate_eq t θ hw₀, NyushiMath.eq_vec_iff_fin_three] at hq
    obtain ⟨h₀, h₁, h₂⟩ := hq
    refine ⟨x, hx, ?_, le_trans (le_of_eq ?_) hw₁⟩
    · rw [inner_dir, h₀, h₁]
      linear_combination ht + t / 4 * hs
    · refine (pow_left_inj₀ dist_nonneg hw₀ two_ne_zero).1 ?_
      rw [dist_axis_sq, h₀, h₁, h₂]
      have hc : ((√3 * t + w * cos θ) / 2 - √3 * ((t - √3 * (w * cos θ)) / 2)) / 2 =
          w * cos θ := by
        linear_combination w * cos θ / 4 * hs
      rw [hc]
      linear_combination w ^ 2 * sin_sq_add_cos_sq θ
  · rintro ⟨x, hx, ht, hd⟩
    -- q の L 上の座標を t，L からの距離を w とすると，q は座標 (t, w) の点を回転した点
    set w := dist q (0 + inner ℝ 𝐮 (q - 0) • 𝐮) with hw
    have hw₀ : 0 ≤ w := dist_nonneg
    obtain ⟨θ, hθ₁, hθ₂⟩ := NyushiMath.exists_polar (dist_axis_sq q).symm
    rw [← hw] at hθ₁ hθ₂
    rw [inner_dir] at ht
    set t := (q 0 + √3 * q 1) / 2 with htdef
    refine ⟨ρ[t, w], (rot_mem_region_iff ha hX hn t w).2 ⟨x, hx, ht, hw₀, hd⟩,
      ρ[t, 0], (isFoot_rot_iff _ _ _).2 rfl, θ, ?_⟩
    rw [rotate_eq t θ hw₀, ← hθ₁, ← hθ₂, NyushiMath.eq_vec_iff_fin_three, htdef]
    refine ⟨?_, ?_, rfl⟩
    · linear_combination -(q 0 / 4) * hs
    · linear_combination -(q 1 / 4) * hs

/-- π∫ PX² dOX の計算：∫ (e^{-x}/2)²(2 - (√3/2)e^{-x}) dx = [(√3/24)e^{-3x} - (1/4)e^{-2x}]。 -/
theorem integral_eq (α β : ℝ) :
    ∫ x in α..β, (exp (-x) / 2) ^ 2 * (2 - √3 / 2 * exp (-x)) =
      (√3 / 24 * exp (-3 * β) - 1 / 4 * exp (-2 * β)) -
        (√3 / 24 * exp (-3 * α) - 1 / 4 * exp (-2 * α)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ √3 / 24 * exp (-3 * x) - 1 / 4 * exp (-2 * x)) (fun x _ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h₃ : HasDerivAt (fun x : ℝ ↦ exp (-3 * x)) (exp (-3 * x) * (-3 * 1)) x :=
    ((hasDerivAt_id x).const_mul (-3)).exp
  have h₂ : HasDerivAt (fun x : ℝ ↦ exp (-2 * x)) (exp (-2 * x) * (-2 * 1)) x :=
    ((hasDerivAt_id x).const_mul (-2)).exp
  convert (h₃.const_mul (√3 / 24)).sub (h₂.const_mul (1 / 4)) using 1
  rw [show -3 * x = -x + -x + -x by ring, show -2 * x = -x + -x by ring, exp_add, exp_add]
  ring

/-- 問3 F(x) = π((√3/24)e^{-3x} - (1/4)e^{-2x}) とすると，1 以上のすべての整数 n について
Vₙ = F(aₙ₊₁) - F(aₙ) が成り立つ。 -/
theorem part3 {a : ℕ → ℝ} (ha : IsSeq a) {X : ℕ → Plane} (hX : IsFeet a X) :
    let F : ℝ → ℝ := fun x ↦ π * (√3 / 24 * exp (-3 * x) - 1 / 4 * exp (-2 * x))
    ∀ n : ℕ, 1 ≤ n → V a X n = F (a (n + 1)) - F (a n) := by
  intro F n hn
  have ha₀ := (ha.spec hn).1
  have hab := ha.lt_succ hn
  -- 斜回転体の公式：Vₙ = π∫ PX² dOX = π∫ d(x)² s'(x) dx
  have h := NyushiMath.volume_solid_of_revolution_axis_param (O := (0 : Space)) norm_dir
    (φ := fun x ↦ 2 * x + √3 / 2 * exp (-x)) (φ' := fun x ↦ 2 - √3 / 2 * exp (-x))
    (r := fun x ↦ exp (-x) / 2) hab.le (by fun_prop) (fun x _ ↦ hasDerivAt_s x) (by fun_prop)
    (strictMonoOn_s.mono fun x hx ↦ ha₀.trans hx.1) (by fun_prop) (fun x _ ↦ by positivity)
  beta_reduce at h
  rw [V, solid_eq ha hX hn, h, integral_eq]
  simp only [F]
  ring

/-- 問4 の対象：極限 lim e^{kn}Vₙ（n → ∞）が存在し，かつその極限値が正となる正の定数 k の全体。 -/
def goodK (a : ℕ → ℝ) (X : ℕ → Plane) : Set ℝ :=
  {k | 0 < k ∧ ∃ l, 0 < l ∧ Tendsto (fun n : ℕ ↦ exp (k * n) * V a X n) atTop (𝓝 l)}

/-- lim (aₙ₊₁ - aₙ) = √3/3（aₙ₊₁ - aₙ = (√3/3){1 - (e^{-aₙ₊₁} - e^{-aₙ})}）。 -/
theorem IsSeq.tendsto_succ_sub {a : ℕ → ℝ} (ha : IsSeq a) :
    Tendsto (fun n ↦ a (n + 1) - a n) atTop (𝓝 (√3 / 3)) := by
  have h := ((ha.tendsto_exp_neg.comp (tendsto_add_atTop_nat 1)).sub
    ha.tendsto_exp_neg).const_sub 1 |>.const_mul (√3 / 3)
  rw [sub_zero, sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ := ha.sub_eq hn
  have h₂ := ha.sub_eq (Nat.le_add_right_of_le hn : 1 ≤ n + 1)
  push_cast at h₂
  simp only [Function.comp_apply]
  linear_combination h₁ - h₂

/-- Vₙ = (π/8)e^{-2aₙ}{2(1 - e^{-2(aₙ₊₁ - aₙ)}) + (√3/3)e^{-aₙ}(e^{-3(aₙ₊₁ - aₙ)} - 1)}
（問3 の結果を e^{-2aₙ} でくくる）で，e^{(2√3/3)n}e^{-2aₙ} = e^{(2√3/3)e^{-aₙ}}
（(2√3/3)n - 2aₙ = (2√3/3)e^{-aₙ}）。 -/
theorem exp_mul_V_eq {a : ℕ → ℝ} (ha : IsSeq a) {X : ℕ → Plane} (hX : IsFeet a X)
    {n : ℕ} (hn : 1 ≤ n) :
    exp (2 * √3 / 3 * n) * V a X n = π / 8 * exp (2 * √3 / 3 * exp (-a n)) *
      (2 * (1 - exp (-2 * (a (n + 1) - a n))) +
        √3 / 3 * exp (-a n) * (exp (-3 * (a (n + 1) - a n)) - 1)) := by
  have h := ha.sub_eq hn
  have h₁ : exp (2 * √3 / 3 * n) = exp (2 * √3 / 3 * exp (-a n)) * exp (2 * a n) := by
    rw [← exp_add]
    congr 1
    linear_combination (-2) * h
  have h₂ : exp (-2 * a (n + 1)) = exp (-2 * a n) * exp (-2 * (a (n + 1) - a n)) := by
    rw [← exp_add]
    congr 1
    ring
  have h₃ : exp (-3 * a (n + 1)) =
      exp (-2 * a n) * exp (-a n) * exp (-3 * (a (n + 1) - a n)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have h₄ : exp (-3 * a n) = exp (-2 * a n) * exp (-a n) := by
    rw [← exp_add]
    congr 1
    ring
  have h₅ : exp (2 * a n) * exp (-2 * a n) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    ring
  have hV : V a X n = _ := part3 ha hX n hn
  beta_reduce at hV
  rw [hV, h₁, h₂, h₃, h₄]
  linear_combination (π / 8 * exp (2 * √3 / 3 * exp (-a n)) *
      (2 * (1 - exp (-2 * (a (n + 1) - a n))) +
        √3 / 3 * exp (-a n) * (exp (-3 * (a (n + 1) - a n)) - 1))) * h₅

/-- k = 2√3/3 のとき，lim e^{kn}Vₙ = (π/4)(1 - e^{-2√3/3})。 -/
theorem tendsto_exp_mul_V {a : ℕ → ℝ} (ha : IsSeq a) {X : ℕ → Plane} (hX : IsFeet a X) :
    Tendsto (fun n : ℕ ↦ exp (2 * √3 / 3 * n) * V a X n) atTop
      (𝓝 (π / 4 * (1 - exp (-(2 * √3 / 3))))) := by
  have hd := ha.tendsto_succ_sub
  have he := ha.tendsto_exp_neg
  have h₁ := (he.const_mul (2 * √3 / 3)).rexp.const_mul (π / 8)
  have h₂ := ((hd.const_mul (-2)).rexp.const_sub 1).const_mul 2
  have h₃ := (he.const_mul (√3 / 3)).mul ((hd.const_mul (-3)).rexp.sub_const 1)
  have h := h₁.mul (h₂.add h₃)
  have hl : π / 8 * exp (2 * √3 / 3 * 0) * (2 * (1 - exp (-2 * (√3 / 3))) +
      √3 / 3 * 0 * (exp (-3 * (√3 / 3)) - 1)) = π / 4 * (1 - exp (-(2 * √3 / 3))) := by
    rw [mul_zero, exp_zero, show -2 * (√3 / 3) = -(2 * √3 / 3) by ring]
    ring
  rw [hl] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (exp_mul_V_eq ha hX hn).symm

/-- 問4 極限 lim e^{kn}Vₙ が存在し，かつその極限値が正となる正の定数 k は 2√3/3 だけで，そのときの
極限値は (π/4)(1 - e^{-2√3/3}) である。 -/
theorem part4 {a : ℕ → ℝ} (ha : IsSeq a) {X : ℕ → Plane} (hX : IsFeet a X) :
    goodK a X = {2 * √3 / 3} ∧
      Tendsto (fun n : ℕ ↦ exp (2 * √3 / 3 * n) * V a X n) atTop
        (𝓝 (π / 4 * (1 - exp (-(2 * √3 / 3))))) := by
  have hlim := tendsto_exp_mul_V ha hX
  have hl₀ : 0 < π / 4 * (1 - exp (-(2 * √3 / 3))) := by
    have : exp (-(2 * √3 / 3)) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
    exact mul_pos (by positivity) (by linarith)
  refine ⟨?_, hlim⟩
  ext k
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, l, hl, h⟩
    -- e^{kn}Vₙ = e^{(k - 2√3/3)n} · e^{(2√3/3)n}Vₙ
    have hk (n : ℕ) : exp (k * n) * V a X n =
        exp ((k - 2 * √3 / 3) * n) * (exp (2 * √3 / 3 * n) * V a X n) := by
      rw [← mul_assoc, ← exp_add]
      congr 2
      ring
    simp only [hk] at h
    rcases lt_trichotomy k (2 * √3 / 3) with hlt | heq | hgt
    · -- k < 2√3/3 なら e^{(k - 2√3/3)n} → 0 なので極限は 0
      have h₁ : Tendsto (fun n : ℕ ↦ exp ((k - 2 * √3 / 3) * n)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
      have h₂ := h₁.mul hlim
      rw [zero_mul] at h₂
      exact absurd (tendsto_nhds_unique h h₂) hl.ne'
    · exact heq
    · -- k > 2√3/3 なら e^{(k - 2√3/3)n} → ∞ なので発散する
      have h₁ : Tendsto (fun n : ℕ ↦ exp ((k - 2 * √3 / 3) * n)) atTop atTop :=
        tendsto_exp_atTop.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))
      exact absurd h (not_tendsto_nhds_of_tendsto_atTop (h₁.atTop_mul_pos hl₀ hlim) l)
  · rintro rfl
    exact ⟨by positivity, _, hl₀, hlim⟩

namespace Alt.FootCoordinates

/-- 問1 別解（垂線の足の座標）：C 上の点 P(x, f(x)) から直線 L に下ろした垂線を PX とすると，線分 PX の
長さは d(x) = e^{-x}/2，線分 OX の長さは s(x) = 2x + (√3/2)e^{-x} である。 -/
theorem part1 {x : ℝ} (hx : 0 ≤ x) {X : Plane} (hX : IsFoot !₂[x, f x] X) :
    dist !₂[x, f x] X = exp (-x) / 2 ∧ dist O X = 2 * x + √3 / 2 * exp (-x) := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- X(x + (√3/4)e^{-x}, √3 x + (3/4)e^{-x})
  have hX' : X = !₂[x + √3 / 4 * exp (-x), √3 * x + 3 / 4 * exp (-x)] := by
    rw [(isFoot_iff _ X).1 hX, NyushiMath.vec_eq_iff_fin_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · linear_combination x / 4 * hs
    · linear_combination (√3 * x / 4 + exp (-x) / 4) * hs
  rw [hX']
  constructor
  · -- PX→ = (e^{-x}/2)(√3/2, -1/2)
    refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [NyushiMath.dist_sq_eq_fin_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination exp (-x) ^ 2 / 16 * hs
  · -- OX→ = (2x + (√3/2)e^{-x})(1/2, √3/2)
    refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [NyushiMath.dist_sq_eq_fin_two]
    simp only [O, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (x ^ 2 - 3 / 16 * exp (-x) ^ 2) * hs

end Alt.FootCoordinates

end NyushiMath.NMS.Y2026.LateMedicine.Problem04
