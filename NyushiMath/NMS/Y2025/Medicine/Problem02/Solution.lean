module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 日本医科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/Medicine/Problem02/README.md)

原点 O は `0` で，a→ = OA→，b→ = OB→，c→ = OC→，OH→，OI→ はそれぞれ `A`，`B`，`C`，`H`，`I` で表す。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.Medicine.Problem02

open MeasureTheory EuclideanGeometry RealInnerProductSpace

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 四面体 OABC（O は原点。4点は同一平面上にない）で，OA = OB = AB = 1，AC = 2，
OC = BC = √3。 -/
def IsTetrahedron (A B C : Space) : Prop :=
  AffineIndependent ℝ ![0, A, B, C] ∧
    dist 0 A = 1 ∧ dist 0 B = 1 ∧ dist A B = 1 ∧ dist A C = 2 ∧ dist 0 C = √3 ∧ dist B C = √3

/-- D は線分 OA を x : (1 - x) に内分する点。 -/
noncomputable def D (A : Space) (x : ℝ) : Space := AffineMap.lineMap 0 A x

/-- H は点 O から平面 ABC に下ろした垂線 OH の足：H は平面 ABC 上にあり，直線 OH は平面 ABC に
垂直である。 -/
def IsH (A B C H : Space) : Prop :=
  H ∈ affineSpan ℝ {A, B, C} ∧ line[ℝ, 0, H].direction ⟂ (affineSpan ℝ {A, B, C}).direction

/-- 平面 ABC 上の円（平面 ABC 上の点を中心とする球面 ω の，平面 ABC による切り口）は三角形 ABC の
内接円：3辺 AB，BC，CA のそれぞれに，その辺上の点で接する（辺を含む直線との共有点がただ1つで，
それが辺上にある。直線は平面 ABC に含まれるので，円との共有点は ω との共有点と同じ）。 -/
def IsIncircle (A B C : Space) (ω : Sphere Space) : Prop :=
  ω.center ∈ affineSpan ℝ {A, B, C} ∧
    (∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set Space) ∩ ω = {Q}) ∧
    (∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set Space) ∩ ω = {Q}) ∧
    (∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set Space) ∩ ω = {Q})

/-- I は三角形 ABC の内心（内接円の中心）。 -/
def IsI (A B C I : Space) : Prop := ∃ ω, IsIncircle A B C ω ∧ ω.center = I

/-- 三角形 DHI（3頂点の凸包）の面積 S（2次元のユークリッド Hausdorff 測度 `μHE[2]`）。 -/
noncomputable def S (A H I : Space) (x : ℝ) : ℝ := (μHE[2] (convexHull ℝ {D A x, H, I})).toReal

/-- 条件を満たす四面体 OABC が存在する。 -/
theorem exists_isTetrahedron : ∃ A B C, IsTetrahedron A B C := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  -- A(1, 0, 0)，B(1/2, √3/2, 0)，C(0, √3/3, 2√6/3)
  refine ⟨!₂[1, 0, 0], !₂[1 / 2, √3 / 2, 0], !₂[0, √3 / 3, 2 * √6 / 3], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- pa→ + qb→ + rc→ = 0→ ならば，z 成分，y 成分，x 成分の順に r = 0，q = 0，p = 0
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4),
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4)), Fintype.linearIndependent_iff]
    intro g hg
    have e₀ : g 0 + g 1 * 2⁻¹ = 0 := by
      simpa [Fin.sum_univ_three, finSuccAboveEquiv] using congrArg (fun v : Space ↦ v.ofLp 0) hg
    have e₁ : g 1 * (√3 / 2) + g 2 * (√3 / 3) = 0 := by
      simpa [Fin.sum_univ_three, finSuccAboveEquiv] using congrArg (fun v : Space ↦ v.ofLp 1) hg
    have e₂ : g 2 = 0 := by
      simpa [Fin.sum_univ_three, finSuccAboveEquiv] using congrArg (fun v : Space ↦ v.ofLp 2) hg
    have g₁ : g 1 = 0 := by simpa [e₂] using e₁
    have g₀ : g 0 = 0 := by simpa [g₁] using e₀
    intro i
    fin_cases i <;> assumption
  · simp [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  all_goals
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), NyushiMath.dist_sq_eq_fin_three]
    simp
    linarith

/-- |a→| = 1，|b→| = 1，|c→| = √3 と a→・b→ = 1/2，b→・c→ = 1/2，c→・a→ = 0。
内積は |AB→|² = |a→|² - 2a→・b→ + |b→|² などから。 -/
theorem norm_inner {A B C : Space} (h : IsTetrahedron A B C) :
    ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖C‖ = √3 ∧ ⟪A, B⟫ = 1 / 2 ∧ ⟪B, C⟫ = 1 / 2 ∧ ⟪C, A⟫ = 0 := by
  obtain ⟨-, hA, hB, hAB, hAC, hC, hBC⟩ := h
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_zero_left] at hA hB hC
  rw [dist_eq_norm] at hAB hAC hBC
  have e₁ := norm_sub_sq_real A B
  have e₂ := norm_sub_sq_real A C
  have e₃ := norm_sub_sq_real B C
  rw [hA, hB, hAB] at e₁
  rw [hA, hC, hAC, h3, real_inner_comm] at e₂
  rw [hB, hC, hBC, h3] at e₃
  exact ⟨hA, hB, hC, by linarith, by linarith, by linarith⟩

/-- 1次結合どうしの内積：(xa→ + yb→ + zc→)・(x'a→ + y'b→ + z'c→) を，|a→| = |b→| = 1，|c→| = √3，
a→・b→ = b→・c→ = 1/2，c→・a→ = 0 を使って展開したもの。 -/
theorem inner_comb {A B C : Space} (h : IsTetrahedron A B C) (x y z x' y' z' : ℝ) :
    ⟪x • A + y • B + z • C, x' • A + y' • B + z' • C⟫ =
      x * x' + y * y' + 3 * (z * z') + (x * y' + y * x') / 2 + (y * z' + z * y') / 2 := by
  obtain ⟨hA, hB, hC, hab, hbc, hca⟩ := norm_inner h
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm A B, real_inner_comm B C, real_inner_comm C A,
    hA, hB, hC, hab, hbc, hca, h3]
  ring

/-- 点 sa→ + tb→ + uc→ が垂線 OH の足である条件：s + t + u = 1 で，OH→・AB→ = 0，OH→・AC→ = 0 から
-s + t + u = 0，-s + 3u = 0。 -/
theorem isOrtho_iff {A B C : Space} (h : IsTetrahedron A B C) (s t u : ℝ) :
    line[ℝ, 0, s • A + t • B + u • C].direction ⟂ (affineSpan ℝ {A, B, C}).direction ↔
      -s + t + u = 0 ∧ -s + 3 * u = 0 := by
  rw [NyushiMath.isOrtho_line_affineSpan_iff, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, sub_zero,
    show B - A = (-1 : ℝ) • A + (1 : ℝ) • B + (0 : ℝ) • C by module,
    show C - A = (-1 : ℝ) • A + (0 : ℝ) • B + (1 : ℝ) • C by module,
    inner_comb h, inner_comb h]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- 点 O から平面 ABC に垂線 OH を下ろせる。 -/
theorem exists_isH {A B C : Space} (h : IsTetrahedron A B C) : ∃ H, IsH A B C H := by
  refine ⟨(1 / 2 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 6 : ℝ) • C, ?_, ?_⟩
  · exact NyushiMath.mem_affineSpan_of_vsub_eq (O := (0 : Space)) (a := 1 / 2) (b := 1 / 3)
      (c := 1 / 6) (by norm_num) (by simp)
  · exact (isOrtho_iff h _ _ _).2 (by norm_num)

/-- AB² + BC² = CA² より ∠ABC = 90° なので，BA→・BC→ = 0 で，
(xBA→ + yBC→)・(x'BA→ + y'BC→) = xx' + 3yy'。 -/
theorem inner_BA_BC {A B C : Space} (h : IsTetrahedron A B C) (x y x' y' : ℝ) :
    ⟪x • (A - B) + y • (C - B), x' • (A - B) + y' • (C - B)⟫ = x * x' + 3 * (y * y') := by
  rw [show x • (A - B) + y • (C - B) = x • A + (-x - y) • B + y • C by module,
    show x' • (A - B) + y' • (C - B) = x' • A + (-x' - y') • B + y' • C by module, inner_comb h]
  ring

/-- |xBA→ + yBC→|² = x² + 3y²。 -/
theorem norm_sq_BA_BC {A B C : Space} (h : IsTetrahedron A B C) (x y : ℝ) :
    ‖x • (A - B) + y • (C - B)‖ ^ 2 = x ^ 2 + 3 * y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_BA_BC h]
  ring

/-- 三角形 ABC の内心 I が存在する。 -/
theorem exists_isI {A B C : Space} (h : IsTetrahedron A B C) : ∃ I, IsI A B C I := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have h2 : √3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  -- 中心 I，BI→ = pBA→ + qBC→（p = (√3 - 1)/2，q = (3 - √3)/6），半径 p の円
  set I : Space := B + (((√3 - 1) / 2) • (A - B) + ((3 - √3) / 6) • (C - B)) with hI
  refine ⟨I, ⟨I, (√3 - 1) / 2⟩, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · exact NyushiMath.mem_affineSpan_of_vsub_eq (O := (0 : Space)) (a := (√3 - 1) / 2)
      (b := (3 - √3) / 3) (c := (3 - √3) / 6) (by ring) (by simp only [vsub_eq_sub, hI]; module)
  -- 接点は，AB，BC，CA をそれぞれ t : (1 - t) に内分する点（t = (3 - √3)/2，(3 - √3)/6，(1 + √3)/4）
  · rw [NyushiMath.exists_mem_segment_inter_eq_singleton_iff]
    refine ⟨(3 - √3) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by dsimp only; linarith),
        show AffineMap.lineMap A B ((3 - √3) / 2) - I =
          (0 : ℝ) • (A - B) + (-((3 - √3) / 6)) • (C - B) by
            rw [AffineMap.lineMap_apply_module, hI]; module, norm_sq_BA_BC h]
      linear_combination (-1 / 6 : ℝ) * h3
    · rw [show AffineMap.lineMap A B ((3 - √3) / 2) - I =
          (0 : ℝ) • (A - B) + (-((3 - √3) / 6)) • (C - B) by
            rw [AffineMap.lineMap_apply_module, hI]; module,
        show B - A = (-1 : ℝ) • (A - B) + (0 : ℝ) • (C - B) by module, inner_BA_BC h]
      ring
  · rw [NyushiMath.exists_mem_segment_inter_eq_singleton_iff]
    refine ⟨(3 - √3) / 6, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by dsimp only; linarith),
        show AffineMap.lineMap B C ((3 - √3) / 6) - I =
          (-((√3 - 1) / 2)) • (A - B) + (0 : ℝ) • (C - B) by
            rw [AffineMap.lineMap_apply_module, hI]; module, norm_sq_BA_BC h]
      ring
    · rw [show AffineMap.lineMap B C ((3 - √3) / 6) - I =
          (-((√3 - 1) / 2)) • (A - B) + (0 : ℝ) • (C - B) by
            rw [AffineMap.lineMap_apply_module, hI]; module,
        show ∀ v : Space, ⟪C - B, v⟫ = ⟪(0 : ℝ) • (A - B) + (1 : ℝ) • (C - B), v⟫ from
          fun v ↦ by rw [zero_smul, zero_add, one_smul], inner_BA_BC h]
      ring
  · have hF : AffineMap.lineMap C A ((1 + √3) / 4) - I =
        ((3 - √3) / 4) • (A - B) + ((3 - √3) / 12) • (C - B) := by
      rw [AffineMap.lineMap_apply_module, hI]; module
    rw [NyushiMath.exists_mem_segment_inter_eq_singleton_iff]
    refine ⟨(1 + √3) / 4, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by dsimp only; linarith), hF,
        norm_sq_BA_BC h]
      linear_combination (-1 / 6 : ℝ) * h3
    · rw [hF, show A - C = (1 : ℝ) • (A - B) + (-1 : ℝ) • (C - B) by module, inner_BA_BC h]
      ring

/-- 問1 (ア) a→・b→ = 1/2，(イ) b→・c→ = 1/2，(ウ) c→・a→ = 0。 -/
theorem part1 {A B C : Space} (h : IsTetrahedron A B C) :
    ⟪A, B⟫ = 1 / 2 ∧ ⟪B, C⟫ = 1 / 2 ∧ ⟪C, A⟫ = 0 := by
  exact (norm_inner h).2.2.2

/-- 問2 (エ)(オ)(カ) OH→ = (1/2)a→ + (1/3)b→ + (1/6)c→。 -/
theorem part2 {A B C H : Space} (h : IsTetrahedron A B C) (hH : IsH A B C H) :
    H = (1 / 2 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 6 : ℝ) • C := by
  -- H は平面 ABC 上にあるので OH→ = sa→ + tb→ + uc→，s + t + u = 1
  obtain ⟨s, t, u, hs, hH'⟩ :=
    (NyushiMath.mem_affineSpan_iff_exists_add_eq_one (O := (0 : Space))).1 hH.1
  simp only [vsub_eq_sub, sub_zero] at hH'
  have ho := hH.2
  rw [hH'] at ho ⊢
  obtain ⟨h₁, h₂⟩ := (isOrtho_iff h s t u).1 ho
  rw [show s = 1 / 2 by linarith, show t = 1 / 3 by linarith, show u = 1 / 6 by linarith]

/-- 中心 I，半径 r の円が線分 XY に接するとき，接点を X + tXY→（0 ≤ t ≤ 1）とすると，
XY→・XI→ = t|XY→|² で，三平方の定理から XI² = (t|XY→|)² + r²。 -/
theorem tangent_length {X Y : Space} {ω : Sphere Space}
    (h : ∃ Q ∈ segment ℝ X Y, (line[ℝ, X, Y] : Set Space) ∩ ω = {Q}) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ⟪Y - X, ω.center - X⟫ = t * ‖Y - X‖ ^ 2 ∧
      ‖ω.center - X‖ ^ 2 = t ^ 2 * ‖Y - X‖ ^ 2 + ω.radius ^ 2 := by
  obtain ⟨t, ht, hd, hp⟩ := (NyushiMath.exists_mem_segment_inter_eq_singleton_iff ω).1 h
  set F := AffineMap.lineMap X Y t with hF
  -- XI→ = tXY→ - IF→
  have hI : ω.center - X = t • (Y - X) - (F - ω.center) := by
    rw [hF, AffineMap.lineMap_apply_module]; module
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hI, inner_sub_right, hp, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_zero]
  · rw [hI, norm_sub_sq_real, real_inner_smul_left, hp, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ← dist_eq_norm F, hd]
    ring

/-- I は平面 ABC 上にあるので，BI→ = pBA→ + qBC→ と表せる。 -/
theorem exists_center_eq {A B C : Space} {ω : Sphere Space} (hω : IsIncircle A B C ω) :
    ∃ p q : ℝ, ω.center = B + (p • (A - B) + q • (C - B)) := by
  have h := hω.1
  rw [Set.insert_comm] at h
  obtain ⟨p, q, hpq⟩ := NyushiMath.mem_affineSpan_iff_exists_vsub_eq.1 h
  simp only [vsub_eq_sub] at hpq
  exact ⟨p, q, by rw [← hpq]; abel⟩

/-- BI→ = pBA→ + qBC→ のとき，∠B = 90° で内接円の半径は p = √3q に等しく，A，C から引いた接線の長さは
1 - p，√3(1 - q)。その和が AC = 2 なので p = (√3 - 1)/2，q = (3 - √3)/6。 -/
theorem center_coeff {A B C : Space} (h : IsTetrahedron A B C) {ω : Sphere Space}
    (hω : IsIncircle A B C ω) {p q : ℝ} (hI : ω.center = B + (p • (A - B) + q • (C - B))) :
    p = (√3 - 1) / 2 ∧ q = (3 - √3) / 6 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  obtain ⟨-, hAB, hBC, hCA⟩ := hω
  obtain ⟨t₁, ⟨ht₁, ht₁'⟩, a₁, a₂⟩ := tangent_length hAB
  obtain ⟨t₂, ⟨ht₂, ht₂'⟩, b₁, b₂⟩ := tangent_length hBC
  obtain ⟨t₃, ⟨ht₃, ht₃'⟩, c₁, c₂⟩ := tangent_length hCA
  -- AI→，BI→，CI→ と AB→，BC→，CA→ を BA→，BC→ で表す
  have eA : ω.center - A = (p - 1) • (A - B) + q • (C - B) := by rw [hI]; module
  have eB : ω.center - B = p • (A - B) + q • (C - B) := by rw [hI]; module
  have eC : ω.center - C = p • (A - B) + (q - 1) • (C - B) := by rw [hI]; module
  have eAB : B - A = (-1 : ℝ) • (A - B) + (0 : ℝ) • (C - B) := by module
  have eBC : C - B = (0 : ℝ) • (A - B) + (1 : ℝ) • (C - B) := by module
  have eCA : A - C = (1 : ℝ) • (A - B) + (-1 : ℝ) • (C - B) := by module
  have nAB : ‖B - A‖ ^ 2 = 1 := by rw [eAB, norm_sq_BA_BC h]; norm_num
  have nBC : ‖C - B‖ ^ 2 = 3 := by rw [eBC, norm_sq_BA_BC h]; norm_num
  have nCA : ‖A - C‖ ^ 2 = 4 := by rw [eCA, norm_sq_BA_BC h]; norm_num
  rw [nAB, eA, eAB, inner_BA_BC h] at a₁
  rw [nAB, eA, norm_sq_BA_BC h] at a₂
  rw [nBC, eB, show ∀ v : Space, ⟪C - B, v⟫ = ⟪(0 : ℝ) • (A - B) + (1 : ℝ) • (C - B), v⟫ from
    fun v ↦ by rw [← eBC], inner_BA_BC h] at b₁
  rw [nBC, eB, norm_sq_BA_BC h] at b₂
  rw [nCA, eC, eCA, inner_BA_BC h] at c₁
  rw [nCA, eC, norm_sq_BA_BC h] at c₂
  have hp₁ : t₁ = 1 - p := by linarith
  have hq₁ : t₂ = q := by linarith
  subst hp₁ hq₁
  -- 半径について r² = p² = 3q² で，p = √3q
  have hpq : p = √3 * t₂ := by
    rw [← sq_eq_sq₀ (by linarith) (by positivity)]
    linear_combination b₂ - a₂ - t₂ ^ 2 * h3
  -- C からの接線の長さは √3(1 - q) = 2t₃，A からの接線の長さは 1 - p = 2(1 - t₃)
  have hC : √3 * (1 - t₂) = 2 * t₃ := by
    rw [← sq_eq_sq₀ (mul_nonneg hs.le (by linarith)) (by positivity)]
    linear_combination c₂ - b₂ + (1 - t₂) ^ 2 * h3
  have hA : 1 - p = 2 * (1 - t₃) := by
    rw [← sq_eq_sq₀ ht₁ (by linarith)]
    linear_combination c₂ - a₂ - 2 * c₁
  have hp : p = (√3 - 1) / 2 := by linarith
  refine ⟨hp, mul_left_cancel₀ hs.ne' ?_⟩
  linear_combination hp - hpq + (1 / 6 : ℝ) * h3

/-- 問3 (キ)(ク)(ケ) OI→ = ((√3 - 1)/2)a→ + ((3 - √3)/3)b→ + ((3 - √3)/6)c→。 -/
theorem part3 {A B C I : Space} (h : IsTetrahedron A B C) (hI : IsI A B C I) :
    I = ((√3 - 1) / 2) • A + ((3 - √3) / 3) • B + ((3 - √3) / 6) • C := by
  obtain ⟨ω, hω, rfl⟩ := hI
  obtain ⟨p, q, hpq⟩ := exists_center_eq hω
  obtain ⟨hp, hq⟩ := center_coeff h hω hpq
  rw [hpq, hp, hq]
  module

/-- |xa→ + yb→ + zc→|² = x² + y² + 3z² + xy + yz。 -/
theorem norm_sq_comb {A B C : Space} (h : IsTetrahedron A B C) (x y z : ℝ) :
    ‖x • A + y • B + z • C‖ ^ 2 = x ^ 2 + y ^ 2 + 3 * z ^ 2 + x * y + y * z := by
  rw [← real_inner_self_eq_norm_sq, inner_comb h]
  ring

/-- |OH→| = (1/6)|3a→ + 2b→ + c→| = √6/3。 -/
theorem norm_H {A B C H : Space} (h : IsTetrahedron A B C) (hH : IsH A B C H) :
    ‖H‖ = √6 / 3 := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), part2 h hH, norm_sq_comb h]
  linear_combination (-1 / 9 : ℝ) * h6

/-- AI→ = (3 - √3)AH→ なので，3点 A，H，I は一直線上にあり，HI→ = (2 - √3)AH→。 -/
theorem HI_eq {A B C H I : Space} (h : IsTetrahedron A B C) (hH : IsH A B C H)
    (hI : IsI A B C I) : I - H = (2 - √3) • (H - A) := by
  rw [part2 h hH, part3 h hI]
  module

/-- |HI→| = ((2 - √3)/6)|-3a→ + 2b→ + c→| = (2 - √3)/√3。 -/
theorem dist_HI {A B C H I : Space} (h : IsTetrahedron A B C) (hH : IsH A B C H)
    (hI : IsI A B C I) : dist H I = (2 - √3) / √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : 0 < 2 - √3 := by nlinarith [Real.sqrt_nonneg 3]
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_comm, dist_eq_norm, HI_eq h hH hI, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, part2 h hH,
    show (1 / 2 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 6 : ℝ) • C - A =
      (-1 / 2 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 6 : ℝ) • C by module, norm_sq_comb h,
    div_pow (2 - √3), h3]
  ring

/-- 点 D から直線 HI（直線 AH）に下ろした垂線の足を J とすると，DJ : OH = AD : AO = (1 - x) : 1
なので，D と直線 HI の距離は (1 - x)OH。 -/
theorem infDist_D {A B C H I : Space} (h : IsTetrahedron A B C) (hH : IsH A B C H)
    (hI : IsI A B C I) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Metric.infDist (D A x) (line[ℝ, H, I] : Set Space) = (1 - x) * ‖H‖ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hHI := HI_eq h hH hI
  -- J は AH を (1 - x) : x に内分する点
  set J : Space := x • A + (1 - x) • H with hJ
  have hJm : J ∈ line[ℝ, H, I] := by
    have : J = AffineMap.lineMap H I (-x * (2 + √3)) := by
      rw [AffineMap.lineMap_apply_module', hHI, smul_smul,
        show -x * (2 + √3) * (2 - √3) = -x by linear_combination x * h3, hJ]
      module
    rw [this]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  -- DJ→ = (1 - x)OH→
  have hDJ : D A x - J = -((1 - x) • H) := by
    rw [D, AffineMap.lineMap_apply_module, hJ]; module
  -- OH ⊥ AH なので DJ ⊥ HI
  have ho : ⟪D A x - J, I - H⟫ = 0 := by
    rw [real_inner_comm, hDJ, hHI, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      part2 h hH, show (1 / 2 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 6 : ℝ) • C - A =
        (-1 / 2 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 6 : ℝ) • C by module, inner_comb h]
    ring
  rw [NyushiMath.infDist_line_eq_dist hJm ho, dist_eq_norm, hDJ, norm_neg, norm_smul,
    Real.norm_of_nonneg (by linarith [hx.2])]

/-- S = (1/2)HI・DJ = (1 - x)(2√2 - √6)/6。 -/
theorem S_eq {A B C H I : Space} (h : IsTetrahedron A B C) (hH : IsH A B C H)
    (hI : IsI A B C I) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    S A H I x = (1 - x) * ((2 * √2 - √6) / 6) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [S, NyushiMath.area_triangle_infDist_hausdorff, infDist_D h hH hI hx, norm_H h hH,
    dist_HI h hH hI, h6]
  field_simp
  ring

/-- S = (1 - x)(2√2 - √6)/6 = √2/24 ⟺ 1 - x = 1/(4(2 - √3)) = (2 + √3)/4 ⟺ x = (2 - √3)/4。 -/
theorem solve_x {x : ℝ} : (1 - x) * ((2 * √2 - √6) / 6) = √2 / 24 ↔ x = (2 - √3) / 4 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : 0 < √2 := by positivity
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h6]
  constructor
  · intro h
    have h' : (1 - x) * (2 - √3) = 1 / 4 :=
      mul_left_cancel₀ h2.ne' (by linear_combination 6 * h)
    linear_combination -(2 + √3) * h' - (1 - x) * h3
  · rintro rfl
    linear_combination (-√2 / 24) * h3

/-- 問4 0 < x < 1 のとき，S = √2/24 となる x の値は (2 - √3)/4 である。 -/
theorem part4 {A B C H I : Space} (h : IsTetrahedron A B C) (hH : IsH A B C H)
    (hI : IsI A B C I) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    S A H I x = √2 / 24 ↔ x = (2 - √3) / 4 := by
  rw [S_eq h hH hI hx, solve_x]

namespace Alt.AngleBisector

/-- 角の二等分線のベクトル表示：円が2辺 XY，XZ に接するとき，X からの接線の長さが等しいので，中心 I は
∠YXZ の二等分線上にある。よって XY→，XZ→ と同じ向きの単位ベクトルを e→，f→（e→ ≠ f→）とし，
XI→ = αe→ + βf→ と表すと，α = β。 -/
theorem coeff_eq {X Y Z : Space} {ω : Sphere Space}
    (hY : ∃ Q ∈ segment ℝ X Y, (line[ℝ, X, Y] : Set Space) ∩ ω = {Q})
    (hZ : ∃ Q ∈ segment ℝ X Z, (line[ℝ, X, Z] : Set Space) ∩ ω = {Q})
    {e f : Space} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ ≠ 1)
    {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hYe : Y - X = m • e) (hZf : Z - X = n • f)
    {α β : ℝ} (hI : ω.center - X = α • e + β • f) : α = β := by
  obtain ⟨t, ⟨ht, -⟩, h₁, h₂⟩ := tangent_length hY
  obtain ⟨s, ⟨hs, -⟩, h₃, h₄⟩ := tangent_length hZ
  rw [hYe, norm_smul, he, Real.norm_of_nonneg hm.le, mul_one] at h₁ h₂
  rw [hZf, norm_smul, hf, Real.norm_of_nonneg hn.le, mul_one] at h₃ h₄
  rw [real_inner_smul_left] at h₁ h₃
  -- 接線の長さ tm，sn は等しい
  have hts : t * m = s * n := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity)]
    linear_combination h₄ - h₂
  have h₁' : ⟪e, ω.center - X⟫ = t * m := mul_left_cancel₀ hm.ne' (by linear_combination h₁)
  have h₃' : ⟪f, ω.center - X⟫ = s * n := mul_left_cancel₀ hn.ne' (by linear_combination h₃)
  rw [hI, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he] at h₁'
  rw [hI, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hf, real_inner_comm] at h₃'
  have : (α - β) * (1 - ⟪e, f⟫) = 0 := by linear_combination h₁' - h₃' + hts
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hef.symm))

/-- 問3 (キ)(ク)(ケ) 別解（角の二等分線のベクトル表示）：
OI→ = ((√3 - 1)/2)a→ + ((3 - √3)/3)b→ + ((3 - √3)/6)c→。 -/
theorem part3 {A B C I : Space} (h : IsTetrahedron A B C) (hI : IsI A B C I) :
    I = ((√3 - 1) / 2) • A + ((3 - √3) / 3) • B + ((3 - √3) / 6) • C := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  obtain ⟨ω, hω, rfl⟩ := hI
  obtain ⟨p, q, hpq⟩ := exists_center_eq hω
  obtain ⟨-, hAB, hBC, hCA⟩ := hω
  have hn (x y : ℝ) (hxy : x ^ 2 + 3 * y ^ 2 = 1) : ‖x • (A - B) + y • (C - B)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_BA_BC h, hxy, one_pow]
  -- ∠B の二等分線：BI→ は BA→/1 + BC→/√3 に平行で，p = √3q
  have hB : p = √3 * q := by
    refine coeff_eq (X := B) (Y := A) (Z := C) (ω := ω)
      (e := (1 : ℝ) • (A - B) + (0 : ℝ) • (C - B))
      (f := (0 : ℝ) • (A - B) + (√3 / 3) • (C - B)) (by rwa [segment_symm, Set.pair_comm]) hBC
      (hn _ _ (by norm_num)) (hn _ _ (by linear_combination h3 / 3))
      (by rw [inner_BA_BC h]; norm_num) one_pos hs (by module) ?_ ?_
    · linear_combination (norm := module) (-h3 / 3) • (C - B)
    · rw [hpq]
      linear_combination (norm := module) (-(q / 3) * h3) • (C - B)
  -- ∠A の二等分線：AI→ は AB→/1 + AC→/2 に平行で，1 - p - q = 2q
  have hA : 1 - p - q = 2 * q := by
    refine coeff_eq (X := A) (Y := B) (Z := C) (ω := ω)
      (e := (-1 : ℝ) • (A - B) + (0 : ℝ) • (C - B))
      (f := (-1 / 2 : ℝ) • (A - B) + (1 / 2 : ℝ) • (C - B)) hAB
      (by rwa [segment_symm, Set.pair_comm]) (hn _ _ (by norm_num)) (hn _ _ (by norm_num))
      (by rw [inner_BA_BC h]; norm_num) one_pos two_pos (by module) (by module) ?_
    rw [hpq]
    module
  -- (3 + √3)q = 1
  have hq : q = (3 - √3) / 6 := by
    rw [hB] at hA
    linear_combination (-(3 - √3) / 6) * hA + (q / 6) * h3
  have hp : p = (√3 - 1) / 2 := by rw [hB, hq]; linear_combination (-1 / 6 : ℝ) * h3
  rw [hpq, hp, hq]
  module

end Alt.AngleBisector

namespace Alt.InnerProduct

/-- 問4 別解（面積公式 S = (1/2)√(|DH→|²|DI→|² - (DH→・DI→)²)）：0 < x < 1 のとき，S = √2/24 となる x の
値は (2 - √3)/4 である。 -/
theorem part4 {A B C H I : Space} (h : IsTetrahedron A B C) (hH : IsH A B C H)
    (hI : IsI A B C I) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    S A H I x = √2 / 24 ↔ x = (2 - √3) / 4 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : 0 < 2 - √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hDH : H - D A x = (1 / 2 - x) • A + (1 / 3 : ℝ) • B + (1 / 6 : ℝ) • C := by
    rw [D, AffineMap.lineMap_apply_module, part2 h hH]; module
  have hDI : I - D A x =
      ((√3 - 1) / 2 - x) • A + ((3 - √3) / 3) • B + ((3 - √3) / 6) • C := by
    rw [D, AffineMap.lineMap_apply_module, part3 h hI]; module
  -- |DH→|²|DI→|² - (DH→・DI→)² = 2(1 - x)²(2 - √3)²/9
  have hS : S A H I x = (1 - x) * (√2 * (2 - √3) / 3) / 2 := by
    rw [S, NyushiMath.area_triangle_inner_hausdorff, hDH, hDI, norm_sq_comb h, norm_sq_comb h,
      inner_comb h, ← Real.sqrt_sq (show 0 ≤ (1 - x) * (√2 * (2 - √3) / 3) from
        mul_nonneg (by linarith [hx.2]) (by positivity))]
    congr 2
    linear_combination (-((1 - x) ^ 2 * (2 - √3) ^ 2 / 9)) * h2
  rw [hS]
  constructor
  · intro he
    have h' : (1 - x) * (2 - √3) = 1 / 4 :=
      mul_left_cancel₀ (show √2 ≠ 0 by positivity) (by linear_combination 6 * he)
    linear_combination -(2 + √3) * h' - (1 - x) * h3
  · rintro rfl
    linear_combination (-√2 / 24) * h3

end Alt.InnerProduct

end NyushiMath.NMS.Y2025.Medicine.Problem02
