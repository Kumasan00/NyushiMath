module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 和歌山県立医科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2026/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2026.Medicine.Problem01

open EuclideanGeometry MeasureTheory

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- △ABC：3点 A，B，C は一直線上になく，BC = a，CA = b，AB = c。 -/
def IsTriangle (a b c : ℝ) (A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist B C = a ∧ dist C A = b ∧ dist A B = c

/-- 円 ω は △ABC の内接円で，辺 BC，辺 CA，辺 AB との接点がそれぞれ P，Q，R：3辺のそれぞれに，
その辺上の点で接する（辺を含む直線との共有点がただ1つで，それが辺上にある）。 -/
def IsIncircle (A B C : Plane) (ω : Sphere Plane) (P Q R : Plane) : Prop :=
  (P ∈ segment ℝ B C ∧ (line[ℝ, B, C] : Set Plane) ∩ ω = {P}) ∧
    (Q ∈ segment ℝ C A ∧ (line[ℝ, C, A] : Set Plane) ∩ ω = {Q}) ∧
    (R ∈ segment ℝ A B ∧ (line[ℝ, A, B] : Set Plane) ∩ ω = {R})

/-- 三角形 XYZ の面積（△ABC の面積 S，△PQR の面積 T に使う）。 -/
noncomputable def area (X Y Z : Plane) : ℝ := (volume (convexHull ℝ {X, Y, Z})).toReal

/-- 三角形の成立条件を満たす a，b，c に対して，BC = a，CA = b，AB = c である △ABC が存在する。 -/
theorem exists_isTriangle {a b c : ℝ} (ha : a < b + c) (hb : b < c + a) (hc : c < a + b) :
    ∃ A B C : Plane, IsTriangle a b c A B C :=
  NyushiMath.exists_triangle_iff_fin_two.2 ⟨ha, hb, hc⟩

open RealInnerProductSpace

/-- 三角形の成立条件：a < b + c，b < c + a，c < a + b。 -/
theorem lt_add_of_isTriangle {a b c : ℝ} {A B C : Plane} (h : IsTriangle a b c A B C) :
    a < b + c ∧ b < c + a ∧ c < a + b :=
  NyushiMath.exists_triangle_iff_fin_two.1 ⟨A, B, C, h⟩

/-- △ABC の頂点を順に送った △BCA。 -/
theorem isTriangle_rotate {a b c : ℝ} {A B C : Plane} (h : IsTriangle a b c A B C) :
    IsTriangle b c a B C A := by
  refine ⟨?_, h.2.2.1, h.2.2.2, h.2.1⟩
  rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_two]
  have := NyushiMath.cross_ne_zero_of_affineIndependent h.1
  contrapose this
  linear_combination this

/-- 内心 I = (aA + bB + cC)/(a + b + c) を中心とし，半径が
√((b + c - a)(c + a - b)(a + b - c)/(4(a + b + c))) の円は，辺 AB 上の AR = (b + c - a)/2 である点 R で
直線 AB と接する。 -/
theorem inter_eq_singleton_of_center {a b c : ℝ} {A B C : Plane} (h : IsTriangle a b c A B C)
    {ω : Sphere Plane} (hI : ω.center = (a + b + c)⁻¹ • (a • A + b • B + c • C))
    (hr : ω.radius = √((b + c - a) * (c + a - b) * (a + b - c) / (4 * (a + b + c)))) :
    AffineMap.lineMap A B ((b + c - a) / (2 * c)) ∈ segment ℝ A B ∧
      (line[ℝ, A, B] : Set Plane) ∩ ω = {AffineMap.lineMap A B ((b + c - a) / (2 * c))} := by
  obtain ⟨h₁, h₂, h₃⟩ := lt_add_of_isTriangle h
  obtain ⟨-, hBC, hCA, hAB⟩ := h
  have hc : 0 < c := by linarith
  have hs : 0 < a + b + c := by linarith
  -- u = AB→，v = AC→ とおくと |u| = c，|v| = b，2u・v = b² + c² - a²
  have hu : ‖B - A‖ = c := by rw [← dist_eq_norm, dist_comm, hAB]
  have hv : ‖C - A‖ = b := by rw [← dist_eq_norm, hCA]
  have huv : ⟪B - A, C - A⟫ = (b ^ 2 + c ^ 2 - a ^ 2) / 2 := by
    have := norm_sub_sq_real (B - A) (C - A)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hBC, hu, hv] at this
    linarith
  -- IR→ = ((b + c - a)/(2c) - b/(a + b + c))u - c/(a + b + c) v
  have hIR : AffineMap.lineMap A B ((b + c - a) / (2 * c)) - ω.center =
      ((b + c - a) / (2 * c) - b / (a + b + c)) • (B - A) + (-(c / (a + b + c))) • (C - A) := by
    have h1 : A = (a + b + c)⁻¹ • ((a + b + c) • A) := (inv_smul_smul₀ hs.ne' A).symm
    rw [hI, AffineMap.lineMap_apply_module']
    nth_rw 2 [h1]
    module
  refine ⟨?_, (NyushiMath.inter_affineSpan_pair_eq_singleton_iff ω).2
    ⟨?_, AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, rfl⟩
  · rw [mem_sphere, dist_eq_norm, hr, eq_comm, Real.sqrt_eq_iff_eq_sq
      (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        (by linarith)) (norm_nonneg _), hIR, NyushiMath.norm_smul_add_smul_sq, hu, hv, huv]
    field_simp
    ring
  · rw [hIR, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, huv]
    field_simp
    ring

/-- △ABC の内接円と，3辺との接点 P，Q，R が存在する。 -/
theorem exists_isIncircle {a b c : ℝ} {A B C : Plane} (h : IsTriangle a b c A B C) :
    ∃ ω P Q R, IsIncircle A B C ω P Q R := by
  -- 頂点を順に送って，3辺のそれぞれに `inter_eq_singleton_of_center` を使う
  have h' := isTriangle_rotate h
  refine ⟨⟨(a + b + c)⁻¹ • (a • A + b • B + c • C),
    √((b + c - a) * (c + a - b) * (a + b - c) / (4 * (a + b + c)))⟩, _, _, _,
    inter_eq_singleton_of_center h' ?_ ?_,
    inter_eq_singleton_of_center (isTriangle_rotate h') ?_ ?_,
    inter_eq_singleton_of_center h rfl rfl⟩
  · rw [show b + c + a = a + b + c by ring]
    module
  · change √_ = √_
    congr 1
    ring
  · rw [show c + a + b = a + b + c by ring]
    module
  · change √_ = √_
    congr 1
    ring

/-- △BPI ≡ △BRI などより，頂点から2つの接点までの距離は等しい：AR = AQ，BP = BR，CQ = CP。 -/
theorem dist_tangent_eq {A B C P Q R : Plane} {ω : Sphere Plane}
    (hω : IsIncircle A B C ω P Q R) :
    dist A R = dist A Q ∧ dist B P = dist B R ∧ dist C Q = dist C P := by
  obtain ⟨⟨-, hP⟩, ⟨-, hQ⟩, ⟨-, hR⟩⟩ := hω
  rw [NyushiMath.inter_sphere_eq_singleton_iff] at hP hQ hR
  exact ⟨hR.dist_eq_of_mem_of_mem hQ (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..),
    hP.dist_eq_of_mem_of_mem hR (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..),
    hQ.dist_eq_of_mem_of_mem hP (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..)⟩

/-- AR = AQ = x，BP = BR = y，CQ = CP = z とおくと y + z = a，z + x = b，x + y = c だから，
x = (b + c - a)/2，y = (c + a - b)/2，z = (a + b - c)/2。 -/
theorem dist_tangent {a b c : ℝ} {A B C P Q R : Plane} {ω : Sphere Plane}
    (h : IsTriangle a b c A B C) (hω : IsIncircle A B C ω P Q R) :
    dist A R = (b + c - a) / 2 ∧ dist B P = (c + a - b) / 2 ∧ dist C Q = (a + b - c) / 2 := by
  obtain ⟨hA, hB, hC⟩ := dist_tangent_eq hω
  have h₁ := dist_add_dist_of_mem_segment hω.1.1
  have h₂ := dist_add_dist_of_mem_segment hω.2.1.1
  have h₃ := dist_add_dist_of_mem_segment hω.2.2.1
  rw [h.2.1, dist_comm P C] at h₁
  rw [h.2.2.1, dist_comm Q A] at h₂
  rw [h.2.2.2, dist_comm R B] at h₃
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- 三角形の面積は頂点を順に送っても同じ。 -/
theorem area_rotate (X Y Z : Plane) : area Y Z X = area X Y Z := by
  rw [area, area, Set.pair_comm Z X, Set.insert_comm Y X]

/-- 一直線上にない3点を頂点とする三角形の面積は正。 -/
theorem area_pos {a b c : ℝ} {A B C : Plane} (h : IsTriangle a b c A B C) : 0 < area A B C := by
  rw [area, NyushiMath.area_triangle_fin_two]
  have := NyushiMath.cross_ne_zero_of_affineIndependent h.1
  rw [mul_comm (B 1 - A 1)] at this
  positivity

/-- 角 X を共有する三角形の面積比：辺 XY 上の点 M と辺 XZ 上の点 N について
△XMN = △XYZ・(XM/XY)・(XN/XZ)。 -/
theorem area_corner {X Y Z M N : Plane} (hY : 0 < dist X Y) (hZ : 0 < dist X Z)
    (hM : M ∈ segment ℝ X Y) (hN : N ∈ segment ℝ X Z) :
    area X M N = area X Y Z * (dist X M / dist X Y) * (dist X N / dist X Z) := by
  rw [segment_eq_image_lineMap] at hM hN
  obtain ⟨s, hs, rfl⟩ := hM
  obtain ⟨t, ht, rfl⟩ := hN
  rw [dist_left_lineMap, dist_left_lineMap, mul_div_cancel_right₀ _ hY.ne',
    mul_div_cancel_right₀ _ hZ.ne', Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1, area,
    area, NyushiMath.area_triangle_fin_two, NyushiMath.area_triangle_fin_two]
  simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, add_sub_cancel_right]
  rw [show s * (Y 0 - X 0) * (t * (Z 1 - X 1)) - t * (Z 0 - X 0) * (s * (Y 1 - X 1)) =
    s * t * ((Y 0 - X 0) * (Z 1 - X 1) - (Z 0 - X 0) * (Y 1 - X 1)) by ring, abs_mul,
    abs_of_nonneg (mul_nonneg hs.1 ht.1)]
  ring

/-- △PQR = △ABC - (△ARQ + △BPR + △CQP)（P，Q，R は辺 BC，CA，AB 上の点）。 -/
theorem area_eq_sub {A B C P Q R : Plane} (hP : P ∈ segment ℝ B C) (hQ : Q ∈ segment ℝ C A)
    (hR : R ∈ segment ℝ A B) :
    area P Q R = area A B C - (area A R Q + area B P R + area C Q P) := by
  rw [segment_eq_image_lineMap] at hP hQ hR
  obtain ⟨p, ⟨hp, hp'⟩, rfl⟩ := hP
  obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := hQ
  obtain ⟨r, ⟨hr, hr'⟩, rfl⟩ := hR
  simp only [area, NyushiMath.area_triangle_fin_two, AffineMap.lineMap_apply_module',
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  -- 5つの三角形の（符号つき）面積は，すべて △ABC の 0 以上の実数倍
  set Δ := (B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1) with hΔ
  obtain ⟨S, hS⟩ : ∃ S, S = |Δ| := ⟨_, rfl⟩
  have key {k x : ℝ} (hk : 0 ≤ k) (hx : x = k * Δ) : |x| = k * S := by
    rw [hx, abs_mul, abs_of_nonneg hk, hS]
  have hp1 := sub_nonneg.2 hp'
  have hq1 := sub_nonneg.2 hq'
  have hr1 := sub_nonneg.2 hr'
  rw [← hS, key (k := p * q * r + (1 - p) * (1 - q) * (1 - r)) (by positivity) (by rw [hΔ]; ring),
    key (k := r * (1 - q)) (by positivity) (by rw [hΔ]; ring),
    key (k := p * (1 - r)) (by positivity) (by rw [hΔ]; ring),
    key (k := q * (1 - p)) (by positivity) (by rw [hΔ]; ring)]
  ring

/-- (1) T/S = (b + c - a)(c + a - b)(a + b - c)/(4abc) である。 -/
theorem part1 {a b c : ℝ} {A B C P Q R : Plane} {ω : Sphere Plane}
    (h : IsTriangle a b c A B C) (hω : IsIncircle A B C ω P Q R) :
    area P Q R / area A B C = (b + c - a) * (c + a - b) * (a + b - c) / (4 * a * b * c) := by
  obtain ⟨h₁, h₂, h₃⟩ := lt_add_of_isTriangle h
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have hS := area_pos h
  obtain ⟨hA, hB, hC⟩ := dist_tangent_eq hω
  obtain ⟨hx, hy, hz⟩ := dist_tangent h hω
  obtain ⟨⟨hP, -⟩, ⟨hQ, -⟩, ⟨hR, -⟩⟩ := hω
  obtain ⟨-, hBC, hCA, hAB⟩ := h
  have hAC : dist A C = b := by rw [dist_comm, hCA]
  have hBA : dist B A = c := by rw [dist_comm, hAB]
  have hCB : dist C B = a := by rw [dist_comm, hBC]
  -- △ARQ = S・x²/(bc)，△BPR = S・y²/(ca)，△CQP = S・z²/(ab)
  rw [area_eq_sub hP hQ hR,
    area_corner (hAB ▸ hc) (hAC ▸ hb) hR (segment_symm ℝ C A ▸ hQ),
    area_corner (hBC ▸ ha) (hBA ▸ hc) hP (segment_symm ℝ A B ▸ hR),
    area_corner (hCA ▸ hb) (hCB ▸ ha) hQ (segment_symm ℝ B C ▸ hP),
    area_rotate A B C, ← area_rotate C A B, ← hA, ← hB, ← hC, hx, hy, hz, hAB, hAC, hBC, hBA,
    hCA, hCB]
  field_simp
  ring

/-- (2) の対象：a = t，b = c = 1 である △ABC の全体で t を動かしたときの T/S の値全体。 -/
def ratios : Set ℝ :=
  {x | ∃ t A B C ω P Q R,
    IsTriangle t 1 1 A B C ∧ IsIncircle A B C ω P Q R ∧ x = area P Q R / area A B C}

/-- (2) の対象：T/S が最大となる t 全体（a = t，b = c = 1 である △ABC での T/S の値が，(2) の値全体の
最大値になる t）。 -/
def maximizers : Set ℝ :=
  {t | ∃ A B C ω P Q R, IsTriangle t 1 1 A B C ∧ IsIncircle A B C ω P Q R ∧
    IsGreatest ratios (area P Q R / area A B C)}

/-- a = t，b = c = 1 のとき，(1) より T/S = t²(2 - t)/(4t) = -(t - 1)²/4 + 1/4。 -/
theorem ratio_eq {t : ℝ} {A B C P Q R : Plane} {ω : Sphere Plane}
    (h : IsTriangle t 1 1 A B C) (hω : IsIncircle A B C ω P Q R) :
    area P Q R / area A B C = -(t - 1) ^ 2 / 4 + 1 / 4 := by
  obtain ⟨-, ht, -⟩ := lt_add_of_isTriangle h
  have ht : 0 < t := by linarith
  rw [part1 h hω]
  field_simp
  ring

/-- (2) a = t，b = c = 1 のとき，T/S の最大値は 1/4 で，それをとる t の値は t = 1 である。 -/
theorem part2 : IsGreatest ratios (1 / 4) ∧ maximizers = {1} := by
  -- t = 1（正三角形）のときの三角形と内接円
  obtain ⟨A, B, C, h⟩ := exists_isTriangle (a := 1) (b := 1) (c := 1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ω, P, Q, R, hω⟩ := exists_isIncircle h
  have h1 : area P Q R / area A B C = 1 / 4 := by rw [ratio_eq h hω]; norm_num
  have hmax : IsGreatest ratios (1 / 4) := by
    refine ⟨⟨1, A, B, C, ω, P, Q, R, h, hω, h1.symm⟩, ?_⟩
    rintro _ ⟨t, A, B, C, ω, P, Q, R, h, hω, rfl⟩
    rw [ratio_eq h hω]
    linarith [sq_nonneg (t - 1)]
  refine ⟨hmax, Set.eq_singleton_iff_unique_mem.2 ⟨⟨A, B, C, ω, P, Q, R, h, hω, h1 ▸ hmax⟩, ?_⟩⟩
  rintro t ⟨A, B, C, ω, P, Q, R, h, hω, hg⟩
  -- 最大値 1/4 をとるのは (t - 1)² = 0 のとき
  have := hg.unique hmax
  rw [ratio_eq h hω] at this
  have h0 : (t - 1) ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

namespace Alt.Inradius

/-- 円 ω が △ABC の内接円なら，頂点を順に送った △BCA の内接円でもある。 -/
theorem isIncircle_rotate {A B C P Q R : Plane} {ω : Sphere Plane}
    (hω : IsIncircle A B C ω P Q R) : IsIncircle B C A ω Q R P :=
  ⟨hω.2.1, hω.2.2, hω.1⟩

/-- IR→ は AB→ に垂直で，内心 I は辺 AB から見て △ABC の側にある：AB→ = (u₁, u₂) とすると，
△ABC の符号つき面積の2倍 Δ と同符号の実数 γ を用いて IR→ = γ(u₂, -u₁)，|γ| AB = r と表せる。 -/
theorem exists_normal {a b c : ℝ} {A B C P Q R : Plane} {ω : Sphere Plane}
    (h : IsTriangle a b c A B C) (hω : IsIncircle A B C ω P Q R) :
    ∃ γ : ℝ, 0 < γ * ((B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)) ∧
      R 0 - ω.center 0 = γ * (B 1 - A 1) ∧ R 1 - ω.center 1 = -γ * (B 0 - A 0) ∧
      |γ| * c = ω.radius := by
  obtain ⟨h₁, h₂, h₃⟩ := lt_add_of_isTriangle h
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have hx := (dist_tangent h hω).1
  have hx' := (dist_tangent_eq hω).1.symm.trans hx
  obtain ⟨-, ⟨hQ, hQω⟩, ⟨hR, hRω⟩⟩ := hω
  obtain ⟨-, hBC, hCA, hAB⟩ := h
  obtain ⟨-, -, hQ0⟩ := (NyushiMath.inter_affineSpan_pair_eq_singleton_iff ω).1 hQω
  obtain ⟨hRr, -, hR0⟩ := (NyushiMath.inter_affineSpan_pair_eq_singleton_iff ω).1 hRω
  -- R = A + s AB→，Q = A + t AC→，sc = tb = (b + c - a)/2
  rw [segment_eq_image_lineMap] at hR
  rw [segment_symm, segment_eq_image_lineMap] at hQ
  obtain ⟨s, hs, rfl⟩ := hR
  obtain ⟨t, ht, rfl⟩ := hQ
  rw [dist_left_lineMap, Real.norm_of_nonneg hs.1, hAB] at hx
  rw [dist_left_lineMap, Real.norm_of_nonneg ht.1, dist_comm, hCA] at hx'
  have hr : 0 ≤ ω.radius := ω.radius_nonneg_of_mem hRr
  have hRr' := (NyushiMath.dist_sq_eq_fin_two _ _).symm.trans (congrArg (· ^ 2) (mem_sphere.1 hRr))
  have hBC2 := (NyushiMath.dist_sq_eq_fin_two _ _).symm.trans (congrArg (· ^ 2) hBC)
  have hCA2 := (NyushiMath.dist_sq_eq_fin_two _ _).symm.trans (congrArg (· ^ 2) hCA)
  have hAB2 := (NyushiMath.dist_sq_eq_fin_two _ _).symm.trans (congrArg (· ^ 2) hAB)
  simp only [NyushiMath.inner_eq_fin_two, AffineMap.lineMap_apply_module', PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hQ0 hR0 hRr' hBC2 hCA2 hAB2 ⊢
  set w₀ := s * (B 0 - A 0) + A 0 - ω.center 0 with hw₀
  set w₁ := s * (B 1 - A 1) + A 1 - ω.center 1 with hw₁
  have hγ₀ : w₀ = (w₀ * (B 1 - A 1) - w₁ * (B 0 - A 0)) / c ^ 2 * (B 1 - A 1) := by
    field_simp
    linear_combination (-w₀) * hAB2 + (B 0 - A 0) * hR0
  have hγ₁ : w₁ = -((w₀ * (B 1 - A 1) - w₁ * (B 0 - A 0)) / c ^ 2) * (B 0 - A 0) := by
    field_simp
    linear_combination (-w₁) * hAB2 + (B 1 - A 1) * hR0
  set γ := (w₀ * (B 1 - A 1) - w₁ * (B 0 - A 0)) / c ^ 2
  refine ⟨γ, ?_, hγ₀, hγ₁, ?_⟩
  · -- γΔ = s(bc - AB→・AC→) = s(a² - (b - c)²)/2 > 0
    have hs0 : 0 < s := pos_of_mul_pos_left (hx ▸ by linarith : 0 < s * c) hc.le
    have : γ * ((B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)) =
        s * ((a - b + c) * (a + b - c) / 2) := by
      linear_combination (C 0 - A 0) * hγ₀ + (C 1 - A 1) * hγ₁ + hQ0 - (C 0 - A 0) * hw₀ -
        (C 1 - A 1) * hw₁ + t * hCA2 + b * (hx' - hx) - s / 2 * (hAB2 + hCA2 - hBC2)
    rw [this]
    exact mul_pos hs0 (div_pos (mul_pos (by linarith) (by linarith)) two_pos)
  · refine (pow_left_inj₀ (by positivity) hr two_ne_zero).1 ?_
    rw [mul_pow, sq_abs, ← hRr', hγ₀, hγ₁, ← hAB2]
    ring

/-- △PQR = △IQR + △IRP + △IPQ（I は内心）で，∠QIR = π - ∠A などより，
△IQR = (r²/2) sin A = (r²/(bc))S，△IRP = (r²/(ca))S，△IPQ = (r²/(ab))S。 -/
theorem area_eq_add {a b c : ℝ} {A B C P Q R : Plane} {ω : Sphere Plane}
    (h : IsTriangle a b c A B C) (hω : IsIncircle A B C ω P Q R) :
    area P Q R = area ω.center Q R + area ω.center R P + area ω.center P Q ∧
      area ω.center Q R = ω.radius ^ 2 / (b * c) * area A B C ∧
      area ω.center R P = ω.radius ^ 2 / (c * a) * area A B C ∧
      area ω.center P Q = ω.radius ^ 2 / (a * b) * area A B C := by
  obtain ⟨h₁, h₂, h₃⟩ := lt_add_of_isTriangle h
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have h' := isTriangle_rotate h
  have hω' := isIncircle_rotate hω
  obtain ⟨γ, hγ, hR₀, hR₁, hγr⟩ := exists_normal h hω
  obtain ⟨α, hα, hP₀, hP₁, hαr⟩ := exists_normal h' hω'
  obtain ⟨β, hβ, hQ₀, hQ₁, hβr⟩ := exists_normal (isTriangle_rotate h') (isIncircle_rotate hω')
  simp only [area, NyushiMath.area_triangle_fin_two]
  rw [show (C 0 - B 0) * (A 1 - B 1) - (A 0 - B 0) * (C 1 - B 1) =
    (B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1) by ring] at hα
  rw [show (A 0 - C 0) * (B 1 - C 1) - (B 0 - C 0) * (A 1 - C 1) =
    (B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1) by ring] at hβ
  set Δ := (B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1) with hΔ
  -- α，β，γ は Δ と同符号
  have hpos {x y : ℝ} (hx : 0 < x * Δ) (hy : 0 < y * Δ) : 0 < x * y :=
    pos_of_mul_pos_left (by linarith [mul_pos hx hy] : 0 < x * y * Δ ^ 2) (sq_nonneg Δ)
  have hαβ := hpos hα hβ
  have hβγ := hpos hβ hγ
  have hγα := hpos hγ hα
  -- △IQR = βγ|Δ|/2，△IRP = γα|Δ|/2，△IPQ = αβ|Δ|/2
  have hQR : (Q 0 - ω.center 0) * (R 1 - ω.center 1) - (R 0 - ω.center 0) * (Q 1 - ω.center 1) =
      β * γ * Δ := by rw [hQ₀, hQ₁, hR₀, hR₁, hΔ]; ring
  have hRP : (R 0 - ω.center 0) * (P 1 - ω.center 1) - (P 0 - ω.center 0) * (R 1 - ω.center 1) =
      γ * α * Δ := by rw [hR₀, hR₁, hP₀, hP₁, hΔ]; ring
  have hPQ : (P 0 - ω.center 0) * (Q 1 - ω.center 1) - (Q 0 - ω.center 0) * (P 1 - ω.center 1) =
      α * β * Δ := by rw [hP₀, hP₁, hQ₀, hQ₁, hΔ]; ring
  have hPQR : (Q 0 - P 0) * (R 1 - P 1) - (R 0 - P 0) * (Q 1 - P 1) =
      (β * γ + γ * α + α * β) * Δ := by linear_combination hQR + hRP + hPQ
  rw [hQR, hRP, hPQ, hPQR, abs_mul, abs_mul (β * γ), abs_mul (γ * α), abs_mul (α * β),
    abs_of_pos (by positivity : 0 < β * γ + γ * α + α * β)]
  -- |α| = r/a，|β| = r/b，|γ| = r/c
  refine ⟨by rw [abs_of_pos hαβ, abs_of_pos hβγ, abs_of_pos hγα]; ring, ?_, ?_, ?_⟩
  · rw [abs_mul, eq_div_of_mul_eq hb.ne' hβr, eq_div_of_mul_eq hc.ne' hγr]
    ring
  · rw [abs_mul, eq_div_of_mul_eq hc.ne' hγr, eq_div_of_mul_eq ha.ne' hαr]
    ring
  · rw [abs_mul, eq_div_of_mul_eq ha.ne' hαr, eq_div_of_mul_eq hb.ne' hβr]
    ring

/-- S = r(a + b + c)/2 より，内接円の半径は r = 2S/(a + b + c)。 -/
theorem radius_eq {a b c : ℝ} {A B C P Q R : Plane} {ω : Sphere Plane}
    (h : IsTriangle a b c A B C) (hω : IsIncircle A B C ω P Q R) :
    ω.radius = 2 * area A B C / (a + b + c) := by
  rw [NyushiMath.inradius_eq_area h.1 ω ⟨R, hω.2.2⟩ ⟨P, hω.1⟩ ⟨Q, hω.2.1⟩, area, h.2.1,
    h.2.2.1, h.2.2.2, show c + a + b = a + b + c by ring]

/-- ヘロンの公式：16S² = (a + b + c)(b + c - a)(c + a - b)(a + b - c)。 -/
theorem area_sq {a b c : ℝ} {A B C : Plane} (h : IsTriangle a b c A B C) :
    16 * area A B C ^ 2 = (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) := by
  obtain ⟨h₁, h₂, h₃⟩ := lt_add_of_isTriangle h
  rw [area, NyushiMath.area_triangle_heron A B C h.2.1 h.2.2.1 h.2.2.2, Real.sq_sqrt
    (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (by linarith))]
  ring

/-- (1) 別解（内接円の半径）：T/S = (b + c - a)(c + a - b)(a + b - c)/(4abc) である。 -/
theorem part1 {a b c : ℝ} {A B C P Q R : Plane} {ω : Sphere Plane}
    (h : IsTriangle a b c A B C) (hω : IsIncircle A B C ω P Q R) :
    area P Q R / area A B C = (b + c - a) * (c + a - b) * (a + b - c) / (4 * a * b * c) := by
  obtain ⟨h₁, h₂, h₃⟩ := lt_add_of_isTriangle h
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have hS := area_pos h
  have hS2 := area_sq h
  obtain ⟨hT, hQR, hRP, hPQ⟩ := area_eq_add h hω
  -- T = r²S(1/(bc) + 1/(ca) + 1/(ab)) = 4S³/((a + b + c)abc)
  have hT' : area P Q R / area A B C = 4 * area A B C ^ 2 / ((a + b + c) * (a * b * c)) := by
    rw [hT, hQR, hRP, hPQ, radius_eq h hω]
    field_simp
    ring
  rw [hT', div_eq_div_iff (by positivity) (by positivity)]
  linear_combination a * b * c * hS2

end Alt.Inradius

end NyushiMath.WakayamaMed.Y2026.Medicine.Problem01
