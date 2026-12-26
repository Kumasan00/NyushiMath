module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Volume

/-!
# 大阪医科薬科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.Medicine.Problem03

open MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Plane := !₂[0, 0]

/-- 曲線 C: y = x² - x + 2。 -/
def C : Set Plane := {p | p 1 = p 0 ^ 2 - p 0 + 2}

/-- 直線 L: y = 2x。 -/
def L : Set Plane := {p | p 1 = 2 * p 0}

/-- 曲線 C と直線 L で囲まれた図形 S：C 上にも L 上にもない点のうち，C と L を横切らずに行ける範囲
（C と L の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた図形は境界を含む）。 -/
def S : Set Plane :=
  closure {p | p ∉ C ∪ L ∧ Bornology.IsBounded (connectedComponentIn (C ∪ L)ᶜ p)}

/-- 点 P の条件：P は図形 S の境界に含まれる C 上の点である。 -/
def IsP (P : Plane) : Prop := P ∈ frontier S ∧ P ∈ C

/-- H は点 P から L におろした垂線と L の交点（P が L 上にあるときは P 自身）：H は L 上にあり，
PH ⊥ L（L 上のどの点 Y についても HP→ · HY→ = 0）。 -/
def IsFoot (P H : Plane) : Prop := H ∈ L ∧ ∀ Y ∈ L, inner ℝ (P - H) (Y - H) = 0

/-- C と L の交点の x 座標は 1，2（2x - (x² - x + 2) = (x - 1)(2 - x)）で，図形 S（平面の点 (x, y) を
`ℝ × ℝ` の元 (x, y) とみなす）は，1 ≦ x ≦ 2，x² - x + 2 ≦ y ≦ 2x の表す図形。 -/
theorem preimage_S :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' S =
      {p | p.1 ∈ Set.Icc 1 2 ∧ p.2 ∈ Set.Icc (p.1 ^ 2 - p.1 + 2) (2 * p.1)} := by
  rw [S, NyushiMath.preimage_toLp_fin_two_closure_enclosed]
  exact NyushiMath.closure_enclosed_graph_union_graph_of_quadratic
    (u := fun x ↦ x ^ 2 - x + 2) (v := fun x ↦ 2 * x) (by fun_prop) (by fun_prop)
    (fun _ ↦ Iff.rfl) one_pos one_lt_two fun x ↦ by ring

/-- 図形 S は 1 ≦ x ≦ 2，x² - x + 2 ≦ y ≦ 2x の表す図形。 -/
theorem mem_S_iff {p : Plane} :
    p ∈ S ↔ p 0 ∈ Set.Icc 1 2 ∧ p 1 ∈ Set.Icc (p 0 ^ 2 - p 0 + 2) (2 * p 0) := by
  have h := Set.ext_iff.1 preimage_S (p 0, p 1)
  have hp : (!₂[p 0, p 1] : Plane) = p := (NyushiMath.eq_vec_iff_fin_two.2 ⟨rfl, rfl⟩).symm
  rwa [Set.mem_preimage, hp] at h

/-- 図形 S の境界は，C と L の 1 ≦ x ≦ 2 の部分。 -/
theorem mem_frontier_S_iff {p : Plane} :
    p ∈ frontier S ↔ p 0 ∈ Set.Icc 1 2 ∧ (p 1 = p 0 ^ 2 - p 0 + 2 ∨ p 1 = 2 * p 0) := by
  -- 平面の点 (x, y) を `ℝ × ℝ` の元とみなす同相写像
  let e : ℝ × ℝ ≃ₜ Plane := ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm).toHomeomorph
  have he : e ⁻¹' frontier S =
      {p | p.1 ∈ Set.Icc 1 2 ∧ (p.2 = p.1 ^ 2 - p.1 + 2 ∨ p.2 = 2 * p.1)} := by
    rw [e.preimage_frontier, show e ⁻¹' S = _ from preimage_S]
    exact NyushiMath.frontier_between_of_eq (u := fun x ↦ x ^ 2 - x + 2) (v := fun x ↦ 2 * x)
      (by fun_prop) (by fun_prop) (fun x hx ↦ by nlinarith [hx.1, hx.2]) (by norm_num) (by norm_num)
  have h := Set.ext_iff.1 he (p 0, p 1)
  have hp : e (p 0, p 1) = p := (NyushiMath.eq_vec_iff_fin_two.2 ⟨rfl, rfl⟩).symm
  rwa [Set.mem_preimage, hp] at h

/-- 図形 S の境界に含まれる C 上の点は，C 上の 1 ≦ x ≦ 2 の部分の点である（とくに，存在する）。 -/
theorem isP_iff {P : Plane} : IsP P ↔ P ∈ C ∧ P 0 ∈ Set.Icc 1 2 := by
  rw [IsP, mem_frontier_S_iff]
  exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, Or.inl h.1⟩, h.1⟩⟩

/-- 点 P から L におろした垂線の足は H((x + 2y)/5, 2(x + 2y)/5)（P(x, y) とする）。 -/
theorem isFoot_iff (P H : Plane) :
    IsFoot P H ↔ H = !₂[(P 0 + 2 * P 1) / 5, 2 * (P 0 + 2 * P 1) / 5] := by
  constructor
  · rintro ⟨hH, h⟩
    have hH' : H 1 = 2 * H 0 := hH
    -- L 上の点 H + (1, 2) をとると，(P - H)·(1, 2) = 0
    have hY : H + !₂[1, 2] ∈ L := by
      change (H + !₂[1, 2] : Plane) 1 = 2 * (H + !₂[1, 2] : Plane) 0
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hH']
      ring
    have h₁ := h _ hY
    simp only [NyushiMath.inner_eq_fin_two, add_sub_cancel_left, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₁
    exact NyushiMath.eq_vec_iff_fin_two.2 ⟨by linarith, by linarith⟩
  · rintro rfl
    refine ⟨?_, fun Y hY ↦ ?_⟩
    · simp only [L, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    · have hY' : Y 1 = 2 * Y 0 := hY
      simp only [NyushiMath.inner_eq_fin_two, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hY']
      ring

/-- 点 P から L におろした垂線と L の交点 H がただ1つ存在する。 -/
theorem existsUnique_isFoot (P : Plane) : ∃! H, IsFoot P H :=
  ⟨_, (isFoot_iff P _).2 rfl, fun H hH ↦ (isFoot_iff P H).1 hH⟩

/-- 座標平面の点 (x, y) を座標空間の点 (x, y, 0) とみなす。 -/
noncomputable def embed (p : Plane) : Space := !₂[p 0, p 1, 0]

/-- 図形 S を直線 L の周りに1回転させてできる立体：S の各点 X を，X から L におろした垂線と L の
交点 H を中心として，L に垂直な平面上で角 θ だけ回転した点 H + cos θ · HX→ + sin θ · |HX| (0, 0, 1)
（(0, 0, 1) は座標平面に垂直な単位ベクトル）の全体。 -/
def solid : Set Space :=
  {q | ∃ X ∈ S, ∃ H, IsFoot X H ∧ ∃ θ : ℝ,
    q = embed H + cos θ • (embed X - embed H) + (sin θ * dist X H) • !₂[0, 0, 1]}

/-- 立体の体積 V。 -/
noncomputable def V : ℝ := (volume solid).toReal

/-- 点と直線の距離の公式：C 上の 1 ≦ t ≦ 2 の点 P(t, t² - t + 2) と直線 L: 2x - y = 0 の距離は
PH = |2t - (t² - t + 2)|/√5 = (-t² + 3t - 2)/√5。 -/
theorem dist_foot {P H : Plane} (hP : IsP P) (hH : IsFoot P H) :
    dist P H = (-P 0 ^ 2 + 3 * P 0 - 2) / √5 := by
  obtain ⟨hC, h₁, h₂⟩ := isP_iff.1 hP
  have hL : L = {p : Plane | 2 * p 0 + -1 * p 1 + 0 = 0} := by
    ext p
    simp only [L, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [← NyushiMath.infDist_eq_dist_of_inner_eq_zero hH.1 hH.2, hL,
    NyushiMath.infDist_line _ (Or.inl two_ne_zero), show P 1 = P 0 ^ 2 - P 0 + 2 from hC,
    abs_of_nonneg (by nlinarith)]
  norm_num
  ring

/-- 点と直線の距離の公式：C 上の点 P(t, t² - t + 2) を通り L に垂直な直線は x + 2y - (2t² - t + 4) = 0 で，
原点 O とこの直線の距離は OH = |2t² - t + 4|/√5 = (2t² - t + 4)/√5。 -/
theorem dist_O_foot {P H : Plane} (hP : IsP P) (hH : IsFoot P H) :
    dist O H = (2 * P 0 ^ 2 - P 0 + 4) / √5 := by
  have hC : P 1 = P 0 ^ 2 - P 0 + 2 := hP.2
  rw [isFoot_iff] at hH
  -- 垂線 PH 上の点 Y について OH ⊥ HY
  have hO : ∀ Y ∈ {p : Plane | 1 * p 0 + 2 * p 1 + -(2 * P 0 ^ 2 - P 0 + 4) = 0},
      inner ℝ (O - H) (Y - H) = 0 := by
    intro Y hY
    simp only [Set.mem_ofPred_eq] at hY
    simp only [hH, O, NyushiMath.inner_eq_fin_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hC]
    linear_combination (-(2 * P 0 ^ 2 - P 0 + 4) / 5) * hY
  have hHM : H ∈ {p : Plane | 1 * p 0 + 2 * p 1 + -(2 * P 0 ^ 2 - P 0 + 4) = 0} := by
    simp only [Set.mem_ofPred_eq, hH, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hC]
    ring
  have hpos : 0 ≤ 2 * P 0 ^ 2 - P 0 + 4 := by nlinarith [sq_nonneg (P 0 - 1 / 4)]
  rw [← NyushiMath.infDist_eq_dist_of_inner_eq_zero hHM hO,
    NyushiMath.infDist_line _ (Or.inl one_ne_zero)]
  simp only [O, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    add_zero, zero_add, abs_neg, abs_of_nonneg hpos]
  norm_num

/-- (1) 点 P の x 座標を t とするとき，r = PH = (-t² + 3t - 2)/√5，h = OH = (2t² - t + 4)/√5。 -/
theorem part1 {P H : Plane} (hP : IsP P) (hH : IsFoot P H) {t : ℝ} (ht : P 0 = t) :
    dist P H = (-t ^ 2 + 3 * t - 2) / √5 ∧ dist O H = (2 * t ^ 2 - t + 4) / √5 := by
  subst ht
  exact ⟨dist_foot hP hH, dist_O_foot hP hH⟩

/-- 図形 S は，C 上の点 P(t, t² - t + 2)（1 ≦ t ≦ 2）から L におろした垂線の線分 PH 全体：S の点 (x, y) は，
ある t について x + 2y = 2t² - t + 4（垂線 PH 上），0 ≦ 2x - y ≦ -t² + 3t - 2（L との距離が PH 以下）を
満たす点。 -/
theorem mem_S_iff_exists {p : Plane} :
    p ∈ S ↔ ∃ t ∈ Set.Icc (1 : ℝ) 2, p 0 + 2 * p 1 = 2 * t ^ 2 - t + 4 ∧
      0 ≤ 2 * p 0 - p 1 ∧ 2 * p 0 - p 1 ≤ -t ^ 2 + 3 * t - 2 := by
  rw [mem_S_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    -- 5 ≦ x + 2y ≦ 10 だから，中間値の定理より t がとれる
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc one_le_two
      (f := fun t : ℝ ↦ 2 * t ^ 2 - t + 4) (by fun_prop)
      (show p 0 + 2 * p 1 ∈ _ from ⟨by nlinarith, by linarith⟩)
    beta_reduce at h
    refine ⟨t, ht, h.symm, by linarith, ?_⟩
    -- (t - x)(t + x - 1/2) ≧ 0 より x ≦ t
    have hxt : p 0 ≤ t := by
      by_contra! hlt
      nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < t + p 0 - 1 / 2 by linarith [ht.1])]
    linarith
  · rintro ⟨t, ⟨h₁, h₂⟩, h₃, h₄, h₅⟩
    -- x = t - (2/5){(-t² + 3t - 2) - (2x - y)} だから，1 ≦ x ≦ t
    have hx₁ : p 0 ≤ t := by linarith
    have hx₂ : 1 ≤ p 0 := by nlinarith
    refine ⟨⟨hx₂, hx₁.trans h₂⟩, ?_, by linarith⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hx₁) (show 0 ≤ t + p 0 - 1 / 2 by linarith)]

/-- 直線 L の向きの単位ベクトル (1/√5, 2/√5, 0)。 -/
local notation "𝐮" => (!₂[1 / √5, 2 / √5, 0] : Space)

/-- 直線 L の向きの単位ベクトル (1/√5, 2/√5, 0) の大きさは 1。 -/
theorem norm_dir : ‖𝐮‖ = 1 := by
  rw [NyushiMath.norm_eq_fin_three, Real.sqrt_eq_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  norm_num

/-- 回転体の点を L 上の座標と L からの距離で表す：O を原点とする L 上の座標が t で L からの符号つきの距離が w の
平面の点 (t/√5 - 2w/√5, 2t/√5 + w/√5) が図形 S に入り，L からの距離が |w| である点の全体。 -/
theorem mem_solid_iff (q : Space) :
    q ∈ solid ↔ ∃ w : ℝ,
      (!₂[inner ℝ 𝐮 (q - embed O) / √5 - 2 * w / √5,
        2 * inner ℝ 𝐮 (q - embed O) / √5 + w / √5] : Plane) ∈ S ∧
      dist q (embed O + inner ℝ 𝐮 (q - embed O) • 𝐮) = |w| := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs₀ : √5 ≠ 0 := by positivity
  have h := NyushiMath.rotate_plane_eq (O := O) (a := 1 / √5) (b := 2 / √5) (L := L)
    (by rw [div_pow, div_pow, hs]; norm_num) (fun Y ↦ by
      simp only [L, O, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_zero, div_mul_eq_mul_div, div_left_inj₀ hs₀, one_mul]
      exact eq_comm) S
  refine (Set.ext_iff.1 h q).trans (exists_congr fun w ↦ and_congr_left fun _ ↦ ?_)
  refine iff_of_eq (congrArg (· ∈ S) (NyushiMath.vec_eq_iff_fin_two.2 ⟨?_, ?_⟩))
  · simp only [O, embed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · simp only [O, embed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- 立体は，1 ≦ t ≦ 2 のある t について，O を原点とする L 上の座標が h = (2t² - t + 4)/√5，L からの距離が
r = (-t² + 3t - 2)/√5 以下である点の全体（線分 PH を L の周りに回転した円板の全体）。 -/
theorem solid_eq :
    solid = {q | ∃ t ∈ Set.Icc (1 : ℝ) 2,
      inner ℝ 𝐮 (q - embed O) = (2 * t ^ 2 - t + 4) / √5 ∧
      dist q (embed O + inner ℝ 𝐮 (q - embed O) • 𝐮) ≤ (-t ^ 2 + 3 * t - 2) / √5} := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 < √5 := by positivity
  ext q
  rw [mem_solid_iff, Set.mem_ofPred_eq]
  set k := inner ℝ 𝐮 (q - embed O)
  -- L 上の座標が k，L からの符号つきの距離が w の点 (x, y) では x + 2y = √5 k，2x - y = -√5 w
  have e₁ (w : ℝ) : k / √5 - 2 * w / √5 + 2 * (2 * k / √5 + w / √5) = k * √5 := by
    field_simp
    linear_combination -k * hs
  have e₂ (w : ℝ) : 2 * (k / √5 - 2 * w / √5) - (2 * k / √5 + w / √5) = -w * √5 := by
    field_simp
    linear_combination w * hs
  simp only [mem_S_iff_exists, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    e₁, e₂, eq_div_iff hs₀.ne', le_div_iff₀ hs₀]
  constructor
  · rintro ⟨w, ⟨t, ht, h₁, h₂, h₃⟩, hd⟩
    have hw : w ≤ 0 := by
      have := nonneg_of_mul_nonneg_left h₂ hs₀
      linarith
    exact ⟨t, ht, h₁, by rwa [hd, abs_of_nonpos hw]⟩
  · rintro ⟨t, ht, h₁, h₂⟩
    refine ⟨-dist q (embed O + k • 𝐮), ⟨t, ht, h₁, ?_, ?_⟩, ?_⟩
    · rw [neg_neg]
      positivity
    · rwa [neg_neg]
    · rw [abs_neg, abs_of_nonneg dist_nonneg]

/-- dh/dt = (4t - 1)/√5。 -/
theorem hasDerivAt_h (t : ℝ) :
    HasDerivAt (fun t ↦ (2 * t ^ 2 - t + 4) / √5) ((4 * t - 1) / √5) t := by
  convert ((((hasDerivAt_pow 2 t).const_mul 2).sub (hasDerivAt_id t)).add_const 4).div_const √5
    using 1
  · norm_num
  · ring

/-- h = (2t² - t + 4)/√5 は 1 ≦ t ≦ 2 で単調に増加する。 -/
theorem strictMonoOn_h :
    StrictMonoOn (fun t ↦ (2 * t ^ 2 - t + 4) / √5) (Set.Icc 1 2) := by
  intro a ha b hb hab
  refine div_lt_div_of_pos_right ?_ (by positivity)
  nlinarith [ha.1, hb.1]

/-- ∫ r² (dh/dt) dt の計算：(t - 1)²(t - 2)²(4t - 1) = 4(t - 1)³(2 - t)² + 3(t - 1)²(2 - t)² と
ベータ積分の公式から，∫_1^2 r² (dh/dt) dt = (4·3!2!/6! + 3·2!2!/5!)/(5√5) = 1/(30√5)。 -/
theorem integral_eq :
    ∫ t in (1 : ℝ)..2, ((-t ^ 2 + 3 * t - 2) / √5) ^ 2 * ((4 * t - 1) / √5) = 1 / (30 * √5) := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h (t : ℝ) : ((-t ^ 2 + 3 * t - 2) / √5) ^ 2 * ((4 * t - 1) / √5) =
      1 / (5 * √5) * (4 * ((t - 1) ^ 3 * (2 - t) ^ 2) + 3 * ((t - 1) ^ 2 * (2 - t) ^ 2)) := by
    rw [div_pow, hs]
    ring
  simp only [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, NyushiMath.integral_sub_pow_mul_sub_pow,
    NyushiMath.integral_sub_pow_mul_sub_pow]
  norm_num [Nat.factorial]
  ring

/-- (2) 図形 S を直線 L の周りに1回転させてできる立体の体積は V = √5π/150。 -/
theorem part2 : V = √5 * π / 150 := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs₀ : √5 ≠ 0 := by positivity
  -- V = π∫ r² dh = π∫_1^2 r² (dh/dt) dt
  have h := NyushiMath.volume_solid_of_revolution_axis_param (O := embed O) norm_dir
    (φ := fun t ↦ (2 * t ^ 2 - t + 4) / √5) (φ' := fun t ↦ (4 * t - 1) / √5)
    (r := fun t ↦ (-t ^ 2 + 3 * t - 2) / √5) one_le_two (by fun_prop)
    (fun t _ ↦ hasDerivAt_h t) (by fun_prop) strictMonoOn_h (by fun_prop)
    (fun t ht ↦ div_nonneg (by nlinarith [ht.1, ht.2]) (by positivity))
  beta_reduce at h
  rw [V, solid_eq, h, integral_eq]
  field_simp
  linear_combination -30 * hs

namespace Alt.Foot

/-- (1) 別解（垂線の足の座標）：H の座標 ((t + 2(t² - t + 2))/5, 2(t + 2(t² - t + 2))/5) を求めて
2点間の距離を計算すると，r = PH = (-t² + 3t - 2)/√5，h = OH = (2t² - t + 4)/√5。 -/
theorem part1 {P H : Plane} (hP : IsP P) (hH : IsFoot P H) {t : ℝ} (ht : P 0 = t) :
    dist P H = (-t ^ 2 + 3 * t - 2) / √5 ∧ dist O H = (2 * t ^ 2 - t + 4) / √5 := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨hC, h₁, h₂⟩ := isP_iff.1 hP
  have hC' : P 1 = P 0 ^ 2 - P 0 + 2 := hC
  rw [isFoot_iff] at hH
  subst ht
  constructor
  · rw [← sq_eq_sq₀ dist_nonneg (div_nonneg (by nlinarith) (by positivity)), div_pow, hs,
      NyushiMath.dist_sq_eq_fin_two, hH]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hC']
    ring
  · rw [← sq_eq_sq₀ dist_nonneg (div_nonneg (by nlinarith) (by positivity)), div_pow, hs,
      NyushiMath.dist_sq_eq_fin_two, hH]
    simp only [O, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hC']
    ring

end Alt.Foot

namespace Alt.Umbrella

/-- (2) 別解（傘型分割）：S を y 軸に平行な線分 PQ（P は C 上，Q は L 上の点で，x 座標が x）に分けると，PQ を
L の周りに回転してできる傘（円錐の側面）の面積は π PQ² cos θ（θ は L と x 軸のなす角で，
cos θ = 1/√5）だから，V = ∫_1^2 π{2x - (x² - x + 2)}² cos θ dx = √5π/150。 -/
theorem part2 : V = √5 * π / 150 := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h := NyushiMath.volume_umbrella (f := fun x ↦ x ^ 2 - x + 2) (m := 2) (k := 0) (L := L)
    one_le_two (by fun_prop) (Or.inr fun x hx ↦ by nlinarith [hx.1, hx.2])
    (by simp only [L, add_zero])
  have hS : S = {p : Plane | p 0 ∈ Set.Icc 1 2 ∧
      p 1 ∈ Set.uIcc (2 * p 0 + 0) (p 0 ^ 2 - p 0 + 2)} := by
    ext p
    rw [mem_S_iff]
    refine and_congr_right fun hp ↦ ?_
    rw [Set.uIcc_of_ge (by nlinarith [hp.1, hp.2]), add_zero]
  rw [← hS, show (1 : ℝ) + 2 ^ 2 = 5 by norm_num] at h
  refine Eq.trans h ?_
  -- ∫_1^2 {2x - (x² - x + 2)}² dx = ∫_1^2 (x - 1)²(2 - x)² dx = 1/30（ベータ積分の公式）
  have he (x : ℝ) : (x ^ 2 - x + 2 - (2 * x + 0)) ^ 2 = (x - 1) ^ 2 * (2 - x) ^ 2 := by ring
  simp only [he]
  rw [NyushiMath.integral_sub_pow_mul_sub_pow]
  norm_num [Nat.factorial]
  field_simp
  linear_combination -30 * hs

end Alt.Umbrella

end NyushiMath.OMPU.Y2025.Medicine.Problem03
