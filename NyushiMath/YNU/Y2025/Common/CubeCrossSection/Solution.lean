module

public import Mathlib
import NyushiMath.Lib.Vector

/-!
# 立方体と平面上の点（横浜国立大学 2025年度入試 理系 第3問・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Common/CubeCrossSection/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Common.CubeCrossSection

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 立方体 ABCD-EFGH：辺 AB，AD，AE は長さが等しく（長さは 0 でない）互いに垂直で，ほかの頂点は
AC→ = AB→ + AD→，AF→ = AB→ + AE→，AG→ = AB→ + AD→ + AE→，AH→ = AD→ + AE→ で定まる。 -/
def IsCube (A B C D E F G H : Space) : Prop :=
  A ≠ B ∧ dist A D = dist A B ∧ dist A E = dist A B ∧
    inner ℝ (B - A) (D - A) = 0 ∧ inner ℝ (B - A) (E - A) = 0 ∧ inner ℝ (D - A) (E - A) = 0 ∧
    C - A = (B - A) + (D - A) ∧ F - A = (B - A) + (E - A) ∧
    G - A = (B - A) + (D - A) + (E - A) ∧ H - A = (D - A) + (E - A)

/-- P，Q はそれぞれ辺 AD，GH の中点，R は辺 AB を t : (1 - t) に内分する点（0 < t < 1）。 -/
def IsPQR (t : ℝ) (A B D G H P Q R : Space) : Prop :=
  P = midpoint ℝ A D ∧ Q = midpoint ℝ G H ∧ t ∈ Set.Ioo 0 1 ∧ R = AffineMap.lineMap A B t

/-- S は 4 点 B，C，G，F を通る平面上の点で，AS→ = α AB→ + β AD→ + γ AE→。 -/
def IsS (α β γ : ℝ) (A B C D E F G S : Space) : Prop :=
  S ∈ affineSpan ℝ {B, C, G, F} ∧ S - A = α • (B - A) + β • (D - A) + γ • (E - A)

/-- 問題の設定：立方体 ABCD-EFGH と点 P，Q，R，S。 -/
def Setting (t α β γ : ℝ) (A B C D E F G H P Q R S : Space) : Prop :=
  IsCube A B C D E F G H ∧ IsPQR t A B D G H P Q R ∧ IsS α β γ A B C D E F G S

/-- 直線 PS と直線 QR が垂直に交わる：2 直線が共有点をもち，方向が垂直。 -/
def PerpMeet (P Q R S : Space) : Prop :=
  ((line[ℝ, P, S] : Set Space) ∩ line[ℝ, Q, R]).Nonempty ∧
    line[ℝ, P, S].direction ⟂ line[ℝ, Q, R].direction

/-- 立方体 ABCD-EFGH が存在する：A(0, 0, 0)，B(1, 0, 0)，C(1, 1, 0)，D(0, 1, 0)，E(0, 0, 1)，
F(1, 0, 1)，G(1, 1, 1)，H(0, 1, 1)。 -/
theorem exists_isCube : ∃ A B C D E F G H : Space, IsCube A B C D E F G H := by
  refine ⟨0, !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 0, 1], !₂[1, 1, 1],
    !₂[0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun p : Space ↦ p.ofLp 0) h
    simp at this
  · simp [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  · simp [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  all_goals ext i; fin_cases i <;> simp

/-- 立方体の辺 AB，AD，AE は長さが等しく互いに垂直：|b→|² = |c→|² = |a→|² ≠ 0，
a→ · b→ = b→ · c→ = c→ · a→ = 0（a→ = AB→，b→ = AD→，c→ = AE→）。 -/
theorem inner_of_cube {A B C D E F G H : Space} (h : IsCube A B C D E F G H) :
    inner ℝ (B - A) (B - A) ≠ 0 ∧ inner ℝ (D - A) (D - A) = inner ℝ (B - A) (B - A) ∧
      inner ℝ (E - A) (E - A) = inner ℝ (B - A) (B - A) ∧
      inner ℝ (B - A) (D - A) = 0 ∧ inner ℝ (B - A) (E - A) = 0 ∧ inner ℝ (D - A) (E - A) = 0 ∧
      inner ℝ (D - A) (B - A) = 0 ∧ inner ℝ (E - A) (B - A) = 0 ∧
      inner ℝ (E - A) (D - A) = 0 := by
  obtain ⟨hAB, hD, hE, hab, hac, hbc, -⟩ := h
  rw [dist_comm A D, dist_comm A B, dist_eq_norm, dist_eq_norm] at hD
  rw [dist_comm A E, dist_comm A B, dist_eq_norm, dist_eq_norm] at hE
  refine ⟨?_, ?_, ?_, hab, hac, hbc, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hAB.symm))
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hD]
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hE]
  · rw [real_inner_comm]; exact hab
  · rw [real_inner_comm]; exact hac
  · rw [real_inner_comm]; exact hbc

/-- a→，b→，c→ は1次独立なので，x a→ + y b→ + z c→ = x' a→ + y' b→ + z' c→ ならば
x = x'，y = y'，z = z'（係数比較）。 -/
theorem coeff_unique {A B C D E F G H : Space} (h : IsCube A B C D E F G H) {x y z x' y' z' : ℝ}
    (he : x • (B - A) + y • (D - A) + z • (E - A) = x' • (B - A) + y' • (D - A) + z' • (E - A)) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h0, hbb, hcc, hab, hac, hbc, hba, hca, hcb⟩ := inner_of_cube h
  have h1 := congrArg (inner ℝ (B - A)) he
  have h2 := congrArg (inner ℝ (D - A)) he
  have h3 := congrArg (inner ℝ (E - A)) he
  simp only [inner_add_right, real_inner_smul_right, hab, hac, hba, hbc, hca, hcb, hbb, hcc,
    mul_zero, add_zero, zero_add] at h1 h2 h3
  exact ⟨mul_right_cancel₀ h0 h1, mul_right_cancel₀ h0 h2, mul_right_cancel₀ h0 h3⟩

/-- 平面 BCGF 上の点 S は，BS→ = u BC→ + v BF→ = u b→ + v c→ と表せるので，
AS→ = a→ + u b→ + v c→。 -/
theorem exists_of_mem_plane {A B C D E F G H S : Space} (h : IsCube A B C D E F G H)
    (hS : S ∈ affineSpan ℝ {B, C, G, F}) :
    ∃ u v : ℝ, S - A = (B - A) + u • (D - A) + v • (E - A) := by
  obtain ⟨-, -, -, -, -, -, hC, hF, hG, -⟩ := h
  have hdir : S -ᵥ B ∈ (affineSpan ℝ ({B, C, G, F} : Set Space)).direction :=
    AffineSubspace.vsub_mem_direction hS (mem_affineSpan ℝ (by simp))
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (by simp : B ∈ _)] at hdir
  have hle : Submodule.span ℝ ((· -ᵥ B) '' ({B, C, G, F} : Set Space)) ≤
      Submodule.span ℝ {D - A, E - A} := by
    rw [Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · simp
    · change X - B ∈ _
      rw [show X - B = D - A by linear_combination (norm := module) hC]
      exact Submodule.subset_span (by simp)
    · change X - B ∈ _
      rw [show X - B = (D - A) + (E - A) by linear_combination (norm := module) hG]
      exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · change X - B ∈ _
      rw [show X - B = E - A by linear_combination (norm := module) hF]
      exact Submodule.subset_span (by simp)
  obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.1 (hle hdir)
  refine ⟨u, v, ?_⟩
  rw [vsub_eq_sub] at huv
  linear_combination (norm := module) -huv

/-- P，Q，R の位置ベクトル：AP→ = (1/2) b→，AQ→ = (1/2)(AG→ + AH→) = (1/2) a→ + b→ + c→，
AR→ = t a→。 -/
theorem vec_of_isPQR {t : ℝ} {A B C D E F G H P Q R : Space} (h : IsCube A B C D E F G H)
    (hPQR : IsPQR t A B D G H P Q R) :
    P - A = (1 / 2 : ℝ) • (D - A) ∧ Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A) ∧
      R - A = t • (B - A) := by
  obtain ⟨-, -, -, -, -, -, -, -, hG, hH⟩ := h
  obtain ⟨rfl, rfl, -, rfl⟩ := hPQR
  refine ⟨?_, ?_, ?_⟩
  · rw [← vsub_eq_sub, midpoint_vsub_left, invOf_eq_inv, vsub_eq_sub]
    norm_num
  · rw [midpoint_eq_smul_add, invOf_eq_inv]
    linear_combination (norm := module) (2⁻¹ : ℝ) • hG + (2⁻¹ : ℝ) • hH
  · rw [← vsub_eq_sub, AffineMap.lineMap_vsub_left, vsub_eq_sub]

/-- PQ→ = (1/2) a→ + (1/2) b→ + c→ と PR→ = t a→ - (1/2) b→ は1次独立。 -/
theorem linearIndependent_PQ_PR {t : ℝ} {A B C D E F G H P Q R : Space}
    (h : IsCube A B C D E F G H) (hP : P - A = (1 / 2 : ℝ) • (D - A))
    (hQ : Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A)) (hR : R - A = t • (B - A)) :
    LinearIndependent ℝ ![Q -ᵥ P, R -ᵥ P] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have he : (x / 2 + t * y) • (B - A) + (x / 2 - y / 2) • (D - A) + x • (E - A) =
      (0 : ℝ) • (B - A) + (0 : ℝ) • (D - A) + (0 : ℝ) • (E - A) := by
    simp only [vsub_eq_sub] at hxy
    linear_combination (norm := module) hxy + (x + y) • hP - x • hQ - y • hR
  obtain ⟨-, h2, h3⟩ := coeff_unique h he
  constructor <;> linarith

/-- PS→ = x PQ→ + y PR→ と表し，a→，b→，c→ の係数を比べると
x + 2ty = 2，x - y = 2β - 1，2x = 2γ。 -/
theorem coeff_of_coplanar {t β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : IsCube A B C D E F G H) (hP : P - A = (1 / 2 : ℝ) • (D - A))
    (hQ : Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A)) (hR : R - A = t • (B - A))
    (hS : S - A = (B - A) + β • (D - A) + γ • (E - A))
    (hc : Coplanar ℝ ({P, Q, R, S} : Set Space)) :
    ∃ x y : ℝ, x + 2 * t * y = 2 ∧ x - y = 2 * β - 1 ∧ 2 * x = 2 * γ := by
  obtain ⟨x, y, hxy⟩ := NyushiMath.exists_eq_add_of_coplanar hc (linearIndependent_PQ_PR h hP hQ hR)
  simp only [vsub_eq_sub] at hxy
  have he : (1 : ℝ) • (B - A) + (β - 1 / 2) • (D - A) + γ • (E - A) =
      (x / 2 + t * y) • (B - A) + (x / 2 - y / 2) • (D - A) + x • (E - A) := by
    linear_combination (norm := module) hxy - hS + (1 - x - y) • hP + x • hQ + y • hR
  obtain ⟨h1, h2, h3⟩ := coeff_unique h he
  exact ⟨x, y, by linarith, by linarith, by linarith⟩

/-- x + 2ty = 2，x - y = 2β - 1，2x = 2γ，t > 0 ならば β = ((1 + 2t)γ + 2t - 2)/(4t)。 -/
theorem beta_eq_of_coeff {t β γ x y : ℝ} (ht : 0 < t) (h1 : x + 2 * t * y = 2)
    (h2 : x - y = 2 * β - 1) (h3 : 2 * x = 2 * γ) :
    β = ((1 + 2 * t) * γ + 2 * t - 2) / (4 * t) := by
  rw [eq_div_iff (by positivity)]
  have hx : x = γ := by linarith
  subst hx
  linear_combination (-2 * t) * h2 - h1

/-- β = ((1 + 2t)γ + 2t - 2)/(4t)，t > 0 ならば，PS→ = γ PQ→ + ((2 - γ)/(2t)) PR→ となり，
P，Q，R，S は同一平面上にある。 -/
theorem coplanar_of_beta_eq {t β γ : ℝ} {A B D E P Q R S : Space} (ht : 0 < t)
    (hP : P - A = (1 / 2 : ℝ) • (D - A))
    (hQ : Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A)) (hR : R - A = t • (B - A))
    (hS : S - A = (B - A) + β • (D - A) + γ • (E - A))
    (hβ : β = ((1 + 2 * t) * γ + 2 * t - 2) / (4 * t)) :
    Coplanar ℝ ({P, Q, R, S} : Set Space) := by
  have e1 : γ / 2 + t * ((2 - γ) / (2 * t)) - 1 = 0 := by field_simp; ring
  have e2 : γ / 2 - (2 - γ) / (2 * t) / 2 - (β - 1 / 2) = 0 := by
    rw [hβ]; field_simp; ring
  have hmem : S ∈ affineSpan ℝ ({P, Q, R} : Set Space) := by
    refine NyushiMath.mem_affineSpan_of_vsub_eq (O := P)
      (a := 1 - γ - (2 - γ) / (2 * t)) (b := γ) (c := (2 - γ) / (2 * t)) (by ring) ?_
    simp only [vsub_eq_sub]
    linear_combination (norm := module) hS - hP - γ • (hQ - hP) - ((2 - γ) / (2 * t)) • (hR - hP)
      - e1 • (B - A) - e2 • (D - A)
  rw [show ({P, Q, R, S} : Set Space) = insert S {P, Q, R} by ext; simp; tauto,
    coplanar_insert_iff_of_mem_affineSpan hmem]
  exact coplanar_triple ℝ P Q R

/-- PS→ · QR→ = {(t - 1/2) - (β - 1/2) - γ}|a→|²。 -/
theorem inner_PS_QR {t β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : IsCube A B C D E F G H) (hP : P - A = (1 / 2 : ℝ) • (D - A))
    (hQ : Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A)) (hR : R - A = t • (B - A))
    (hS : S - A = (B - A) + β • (D - A) + γ • (E - A)) :
    inner ℝ (S - P) (R - Q) = ((t - 1 / 2) - (β - 1 / 2) - γ) * inner ℝ (B - A) (B - A) := by
  obtain ⟨-, hbb, hcc, hab, hac, hbc, hba, hca, hcb⟩ := inner_of_cube h
  rw [show S - P = (S - A) - (P - A) by abel, show R - Q = (R - A) - (Q - A) by abel, hP, hQ, hR,
    hS]
  generalize B - A = a at *
  generalize D - A = b at *
  generalize E - A = c at *
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hbb, hcc, hab, hac, hbc, hba, hca, hcb]
  ring

/-- 直線 PS と直線 QR の方向が垂直ならば PS→ · QR→ = 0。 -/
theorem inner_eq_zero_of_perpMeet {P Q R S : Space} (hp : PerpMeet P Q R S) :
    inner ℝ (S - P) (R - Q) = 0 := by
  have h := hp.2
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_rev, vectorSpan_pair_rev,
    Submodule.isOrtho_span] at h
  exact h rfl rfl

/-- PS→ · QR→ = 0 ならば，|a→| ≠ 0 より β + γ = t。 -/
theorem add_eq_of_inner {t β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : IsCube A B C D E F G H) (hP : P - A = (1 / 2 : ℝ) • (D - A))
    (hQ : Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A)) (hR : R - A = t • (B - A))
    (hS : S - A = (B - A) + β • (D - A) + γ • (E - A)) (hi : inner ℝ (S - P) (R - Q) = 0) :
    β + γ = t := by
  rw [inner_PS_QR h hP hQ hR hS] at hi
  have := (mul_eq_zero.1 hi).resolve_right (inner_of_cube h).1
  linarith

/-- β + γ = t，β = ((1 + 2t)γ + 2t - 2)/(4t)，t > 0 ならば
γ = (4t² - 2t + 2)/(6t + 1)，β = t - γ = (2t² + 3t - 2)/(6t + 1)。 -/
theorem beta_gamma_eq {t β γ : ℝ} (ht : 0 < t) (hs : β + γ = t)
    (hβ : β = ((1 + 2 * t) * γ + 2 * t - 2) / (4 * t)) :
    β = (2 * t ^ 2 + 3 * t - 2) / (6 * t + 1) ∧ γ = (4 * t ^ 2 - 2 * t + 2) / (6 * t + 1) := by
  have h4 : 4 * t ≠ 0 := by positivity
  have h6 : 6 * t + 1 ≠ 0 := by positivity
  rw [eq_div_iff h4] at hβ
  have hγ : γ = (4 * t ^ 2 - 2 * t + 2) / (6 * t + 1) := by
    rw [eq_div_iff h6]
    have hb : β = t - γ := by linarith
    subst hb
    linear_combination -hβ
  refine ⟨?_, hγ⟩
  rw [show β = t - γ by linarith, hγ]
  field_simp
  ring

/-- β = (2t² + 3t - 2)/(6t + 1)，γ = (4t² - 2t + 2)/(6t + 1)，t > 0 のとき，直線 PS と直線 QR は
垂直に交わる（交点は PS→ を (6t + 1)/(4t² - 4t + 9) 倍，QR→ を (7 - 2t)/(4t² - 4t + 9) 倍した点）。 -/
theorem perpMeet_of_eq {t β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : IsCube A B C D E F G H) (ht : 0 < t) (hP : P - A = (1 / 2 : ℝ) • (D - A))
    (hQ : Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A)) (hR : R - A = t • (B - A))
    (hS : S - A = (B - A) + β • (D - A) + γ • (E - A))
    (hβ : β = (2 * t ^ 2 + 3 * t - 2) / (6 * t + 1))
    (hγ : γ = (4 * t ^ 2 - 2 * t + 2) / (6 * t + 1)) :
    PerpMeet P Q R S := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 4 * t ^ 2 - 4 * t + 9 := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; nlinarith [sq_nonneg (2 * t - 1)]
  have h6 : 6 * t + 1 ≠ 0 := by positivity
  set s := (6 * t + 1) / d
  set u := (7 - 2 * t) / d
  have e1 : s - u * t - (1 - u) / 2 = 0 := by
    simp only [s, u]; field_simp; rw [hd]; ring
  have e2 : s * β + (1 - s) / 2 - (1 - u) = 0 := by
    simp only [s, u, hβ]; field_simp; rw [hd]; ring
  have e3 : s * γ - (1 - u) = 0 := by simp only [s, u, hγ]; field_simp; rw [hd]; ring
  constructor
  · have hX : AffineMap.lineMap P S s = AffineMap.lineMap Q R u := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      linear_combination (norm := module) s • hS + (1 - s) • hP - u • hR - (1 - u) • hQ
        + e1 • (B - A) + e2 • (D - A) + e3 • (E - A)
    exact ⟨_, AffineMap.lineMap_mem_affineSpan_pair _ _ _,
      by rw [hX]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _⟩
  · rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_rev, vectorSpan_pair_rev,
      Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    rw [vsub_eq_sub, vsub_eq_sub, inner_PS_QR h hP hQ hR hS,
      show (t - 1 / 2) - (β - 1 / 2) - γ = 0 by rw [hβ, hγ]; field_simp; ring, zero_mul]

/-- AS→ = a→ + β b→ + γ c→ のとき，S が面 BCGF（正方形 BCGF の周と内部）上にあるための条件は
0 ≤ β ≤ 1 かつ 0 ≤ γ ≤ 1。 -/
theorem mem_face_iff {β γ : ℝ} {A B C D E F G H S : Space} (h : IsCube A B C D E F G H)
    (hS : S - A = (B - A) + β • (D - A) + γ • (E - A)) :
    S ∈ convexHull ℝ {B, C, G, F} ↔ β ∈ Set.Icc 0 1 ∧ γ ∈ Set.Icc 0 1 := by
  obtain ⟨-, -, -, -, -, -, hC, hF, hG, -⟩ := id h
  constructor
  · intro hmem
    let K : Set Space :=
      {X | ∃ y ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ Set.Icc (0 : ℝ) 1,
        X - A = (B - A) + y • (D - A) + z • (E - A)}
    have hK : Convex ℝ K := by
      rintro X ⟨y₁, hy₁, z₁, hz₁, hX⟩ Y ⟨y₂, hy₂, z₂, hz₂, hY⟩ p q hp hq hpq
      refine ⟨p * y₁ + q * y₂, ⟨by nlinarith [hy₁.1, hy₂.1], by nlinarith [hy₁.2, hy₂.2]⟩,
        p * z₁ + q * z₂, ⟨by nlinarith [hz₁.1, hz₂.1], by nlinarith [hz₁.2, hz₂.2]⟩, ?_⟩
      linear_combination (norm := module) p • hX + q • hY + hpq • B
    have hsub : ({B, C, G, F} : Set Space) ⊆ K := by
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp, 0, by simp, by module⟩
      · exact ⟨1, by simp, 0, by simp, by linear_combination (norm := module) hC⟩
      · exact ⟨1, by simp, 1, by simp, by linear_combination (norm := module) hG⟩
      · exact ⟨0, by simp, 1, by simp, by linear_combination (norm := module) hF⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := convexHull_min hsub hK hmem
    have he : (1 : ℝ) • (B - A) + β • (D - A) + γ • (E - A) =
        (1 : ℝ) • (B - A) + y • (D - A) + z • (E - A) := by
      linear_combination (norm := module) hyz - hS
    obtain ⟨-, rfl, rfl⟩ := coeff_unique h he
    exact ⟨hy, hz⟩
  · rintro ⟨hβ, hγ⟩
    have h1 : AffineMap.lineMap B F γ ∈ convexHull ℝ {B, C, G, F} :=
      segment_subset_convexHull (x := B) (y := F) (by simp) (by simp)
        (by rw [segment_eq_image_lineMap]; exact ⟨γ, hγ, rfl⟩)
    have h2 : AffineMap.lineMap C G γ ∈ convexHull ℝ {B, C, G, F} :=
      segment_subset_convexHull (x := C) (y := G) (by simp) (by simp)
        (by rw [segment_eq_image_lineMap]; exact ⟨γ, hγ, rfl⟩)
    have hS' : S = AffineMap.lineMap (AffineMap.lineMap B F γ) (AffineMap.lineMap C G γ) β := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      linear_combination (norm := module) hS - (β * γ) • hG - (β * (1 - γ)) • hC
        - (γ * (1 - β)) • hF
    rw [hS']
    exact (convex_convexHull ℝ _).segment_subset h1 h2
      (by rw [segment_eq_image_lineMap]; exact ⟨β, hβ, rfl⟩)

/-- AS→ = a→ + β b→ + γ c→ ならば，S は平面 BCGF 上にある
（AS→ = (1 - β - γ) AB→ + β AC→ + γ AF→ で，係数の和は 1）。 -/
theorem mem_plane_of_eq {β γ : ℝ} {A B C D E F G H S : Space} (h : IsCube A B C D E F G H)
    (hS : S - A = (B - A) + β • (D - A) + γ • (E - A)) :
    S ∈ affineSpan ℝ {B, C, G, F} := by
  obtain ⟨-, -, -, -, -, -, hC, hF, -, -⟩ := h
  have hmem : S ∈ affineSpan ℝ ({B, C, F} : Set Space) := by
    refine NyushiMath.mem_affineSpan_of_vsub_eq (O := A) (a := 1 - β - γ) (b := β) (c := γ)
      (by ring) ?_
    simp only [vsub_eq_sub]
    linear_combination (norm := module) hS - β • hC - γ • hF
  exact affineSpan_mono ℝ (by intro X; simp; tauto) hmem

/-- 0 < t < 1 のとき，0 ≤ (2t² + 3t - 2)/(6t + 1) ≤ 1 かつ 0 ≤ (4t² - 2t + 2)/(6t + 1) ≤ 1
となる条件は 1/2 ≤ t。 -/
theorem range_iff {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ((2 * t ^ 2 + 3 * t - 2) / (6 * t + 1) ∈ Set.Icc 0 1 ∧
        (4 * t ^ 2 - 2 * t + 2) / (6 * t + 1) ∈ Set.Icc 0 1) ↔ 1 / 2 ≤ t := by
  obtain ⟨t0, t1⟩ := ht
  have h6 : 0 < 6 * t + 1 := by positivity
  simp only [Set.mem_Icc, le_div_iff₀ h6, div_le_one h6, zero_mul]
  constructor
  · rintro ⟨⟨h1, -⟩, -⟩
    -- 2t² + 3t - 2 = (2t - 1)(t + 2) ≥ 0
    nlinarith
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- 立方体 ABCD-EFGH と 0 < t < 1 のそれぞれに対して，P，Q，R，S が同一平面上にあり，直線 PS と
直線 QR が垂直に交わるような点 S がある（AS→ = AB→ + β AD→ + γ AE→，
β = (2t² + 3t - 2)/(6t + 1)，γ = (4t² - 2t + 2)/(6t + 1)）。 -/
theorem exists_setting {t : ℝ} {A B C D E F G H : Space} (hcube : IsCube A B C D E F G H)
    (ht : t ∈ Set.Ioo 0 1) :
    ∃ (α β γ : ℝ) (P Q R S : Space), Setting t α β γ A B C D E F G H P Q R S ∧
      Coplanar ℝ ({P, Q, R, S} : Set Space) ∧ PerpMeet P Q R S := by
  have t0 : 0 < t := ht.1
  set β := (2 * t ^ 2 + 3 * t - 2) / (6 * t + 1) with hβ
  set γ := (4 * t ^ 2 - 2 * t + 2) / (6 * t + 1) with hγ
  have hPQR : IsPQR t A B D G H (midpoint ℝ A D) (midpoint ℝ G H) (AffineMap.lineMap A B t) :=
    ⟨rfl, rfl, ht, rfl⟩
  obtain ⟨hP, hQ, hR⟩ := vec_of_isPQR hcube hPQR
  set S := A + ((B - A) + β • (D - A) + γ • (E - A))
  have hS : S - A = (B - A) + β • (D - A) + γ • (E - A) := add_sub_cancel_left _ _
  have hrel : β = ((1 + 2 * t) * γ + 2 * t - 2) / (4 * t) := by
    have h6 : 6 * t + 1 ≠ 0 := by positivity
    rw [hβ, hγ]
    field_simp
    ring
  refine ⟨1, β, γ, _, _, _, S, ⟨hcube, hPQR, mem_plane_of_eq hcube hS, by rw [hS, one_smul]⟩,
    coplanar_of_beta_eq t0 hP hQ hR hS hrel, perpMeet_of_eq hcube t0 hP hQ hR hS rfl rfl⟩

/-- (1) α = 1 で，AP→ = (1/2) b→，AQ→ = (1/2) a→ + b→ + c→，AR→ = t a→
（a→ = AB→，b→ = AD→，c→ = AE→）。 -/
theorem part1 {t α β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : Setting t α β γ A B C D E F G H P Q R S) :
    α = 1 ∧ P - A = (1 / 2 : ℝ) • (D - A) ∧
      Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A) ∧ R - A = t • (B - A) := by
  obtain ⟨hcube, hPQR, hSpan, hS⟩ := h
  obtain ⟨u, v, huv⟩ := exists_of_mem_plane hcube hSpan
  have he : α • (B - A) + β • (D - A) + γ • (E - A) =
      (1 : ℝ) • (B - A) + u • (D - A) + v • (E - A) := by
    linear_combination (norm := module) huv - hS
  exact ⟨(coeff_unique hcube he).1, vec_of_isPQR hcube hPQR⟩

/-- (2) P，Q，R，S が同一平面上にあるとき，β = ((1 + 2t)γ + 2t - 2)/(4t)。 -/
theorem part2 {t α β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : Setting t α β γ A B C D E F G H P Q R S) (hc : Coplanar ℝ ({P, Q, R, S} : Set Space)) :
    β = ((1 + 2 * t) * γ + 2 * t - 2) / (4 * t) := by
  obtain ⟨hα, hP, hQ, hR⟩ := part1 h
  have hS := h.2.2.2
  rw [hα, one_smul] at hS
  obtain ⟨x, y, h1, h2, h3⟩ := coeff_of_coplanar h.1 hP hQ hR hS hc
  exact beta_eq_of_coeff h.2.1.2.2.1.1 h1 h2 h3

/-- (3) さらに直線 PS と直線 QR が垂直に交わるとき，β = (2t² + 3t - 2)/(6t + 1)，
γ = (4t² - 2t + 2)/(6t + 1)。 -/
theorem part3 {t α β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : Setting t α β γ A B C D E F G H P Q R S) (hc : Coplanar ℝ ({P, Q, R, S} : Set Space))
    (hp : PerpMeet P Q R S) :
    β = (2 * t ^ 2 + 3 * t - 2) / (6 * t + 1) ∧ γ = (4 * t ^ 2 - 2 * t + 2) / (6 * t + 1) := by
  obtain ⟨hα, hP, hQ, hR⟩ := part1 h
  have hS := h.2.2.2
  rw [hα, one_smul] at hS
  exact beta_gamma_eq h.2.1.2.2.1.1
    (add_eq_of_inner h.1 hP hQ hR hS (inner_eq_zero_of_perpMeet hp)) (part2 h hc)

/-- (4) P，Q，R，S が同一平面上にあり，直線 PS と直線 QR が垂直に交わり，かつ点 S が立方体の
面 BCGF 上にあるような t の範囲は 1/2 ≤ t < 1。 -/
theorem part4 {t : ℝ} {A B C D E F G H : Space} (hcube : IsCube A B C D E F G H) :
    (∃ (α β γ : ℝ) (P Q R S : Space), Setting t α β γ A B C D E F G H P Q R S ∧
        Coplanar ℝ ({P, Q, R, S} : Set Space) ∧ PerpMeet P Q R S ∧
        S ∈ convexHull ℝ {B, C, G, F}) ↔
      t ∈ Set.Ico (1 / 2) 1 := by
  constructor
  · rintro ⟨α, β, γ, P, Q, R, S, hs, hc, hp, hface⟩
    obtain ⟨hα, -⟩ := part1 hs
    have hS := hs.2.2.2
    rw [hα, one_smul] at hS
    have ht := hs.2.1.2.2.1
    obtain ⟨hβ, hγ⟩ := part3 hs hc hp
    have h := (mem_face_iff hcube hS).1 hface
    rw [hβ, hγ] at h
    exact ⟨(range_iff ht).1 h, ht.2⟩
  · rintro ⟨h1, h2⟩
    have ht : t ∈ Set.Ioo 0 1 := ⟨by linarith, h2⟩
    obtain ⟨α, β, γ, P, Q, R, S, hs, hc, hp⟩ := exists_setting hcube ht
    refine ⟨α, β, γ, P, Q, R, S, hs, hc, hp, ?_⟩
    obtain ⟨hα, -⟩ := part1 hs
    have hS := hs.2.2.2
    rw [hα, one_smul] at hS
    obtain ⟨hβ, hγ⟩ := part3 hs hc hp
    rw [mem_face_iff hcube hS, hβ, hγ]
    exact (range_iff ht).2 h1

namespace Alt.Normal

/-- 平面 PQR の法線ベクトル n→ = 2a→ + 4t b→ - (1 + 2t) c→ は PQ→ と垂直。 -/
theorem inner_normal_PQ {t : ℝ} {A B C D E F G H P Q : Space} (h : IsCube A B C D E F G H)
    (hP : P - A = (1 / 2 : ℝ) • (D - A))
    (hQ : Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A)) :
    inner ℝ ((2 : ℝ) • (B - A) + (4 * t) • (D - A) - (1 + 2 * t) • (E - A)) (Q - P) = 0 := by
  obtain ⟨-, hbb, hcc, hab, hac, hbc, hba, hca, hcb⟩ := inner_of_cube h
  rw [show Q - P = (Q - A) - (P - A) by abel, hP, hQ]
  generalize B - A = a at *
  generalize D - A = b at *
  generalize E - A = c at *
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hbb, hcc, hab, hac, hbc, hba, hca, hcb]
  ring

/-- n→ = 2a→ + 4t b→ - (1 + 2t) c→ は PR→ と垂直。 -/
theorem inner_normal_PR {t : ℝ} {A B C D E F G H P R : Space} (h : IsCube A B C D E F G H)
    (hP : P - A = (1 / 2 : ℝ) • (D - A)) (hR : R - A = t • (B - A)) :
    inner ℝ ((2 : ℝ) • (B - A) + (4 * t) • (D - A) - (1 + 2 * t) • (E - A)) (R - P) = 0 := by
  obtain ⟨-, hbb, -, hab, -, -, hba, hca, hcb⟩ := inner_of_cube h
  rw [show R - P = (R - A) - (P - A) by abel, hP, hR]
  generalize B - A = a at *
  generalize D - A = b at *
  generalize E - A = c at *
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hbb, hab, hba, hca, hcb]
  ring

/-- P，Q，R，S が同一平面上にあれば，PS→ = x PQ→ + y PR→ と表せるので n→ · PS→ = 0。 -/
theorem inner_normal_PS_eq_zero {t : ℝ} {A B C D E F G H P Q R S : Space}
    (h : IsCube A B C D E F G H) (hP : P - A = (1 / 2 : ℝ) • (D - A))
    (hQ : Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A)) (hR : R - A = t • (B - A))
    (hc : Coplanar ℝ ({P, Q, R, S} : Set Space)) :
    inner ℝ ((2 : ℝ) • (B - A) + (4 * t) • (D - A) - (1 + 2 * t) • (E - A)) (S - P) = 0 := by
  obtain ⟨x, y, hxy⟩ := NyushiMath.exists_eq_add_of_coplanar hc (linearIndependent_PQ_PR h hP hQ hR)
  simp only [vsub_eq_sub] at hxy
  rw [hxy, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_normal_PQ h hP hQ, inner_normal_PR h hP hR, mul_zero, mul_zero, add_zero]

/-- n→ · PS→ = {2 + 4t(β - 1/2) - (1 + 2t)γ}|a→|²。 -/
theorem inner_normal_PS {t β γ : ℝ} {A B C D E F G H P S : Space}
    (h : IsCube A B C D E F G H) (hP : P - A = (1 / 2 : ℝ) • (D - A))
    (hS : S - A = (B - A) + β • (D - A) + γ • (E - A)) :
    inner ℝ ((2 : ℝ) • (B - A) + (4 * t) • (D - A) - (1 + 2 * t) • (E - A)) (S - P) =
      (2 + 4 * t * (β - 1 / 2) - (1 + 2 * t) * γ) * inner ℝ (B - A) (B - A) := by
  obtain ⟨-, hbb, hcc, hab, hac, hbc, hba, hca, hcb⟩ := inner_of_cube h
  rw [show S - P = (S - A) - (P - A) by abel, hP, hS]
  generalize B - A = a at *
  generalize D - A = b at *
  generalize E - A = c at *
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hbb, hcc, hab, hac, hbc, hba, hca, hcb]
  ring

/-- (2) 別解（法線ベクトル）：P，Q，R，S が同一平面上にあるとき，
β = ((1 + 2t)γ + 2t - 2)/(4t)。 -/
theorem part2 {t α β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : Setting t α β γ A B C D E F G H P Q R S) (hc : Coplanar ℝ ({P, Q, R, S} : Set Space)) :
    β = ((1 + 2 * t) * γ + 2 * t - 2) / (4 * t) := by
  obtain ⟨hα, hP, hQ, hR⟩ := part1 h
  have hS := h.2.2.2
  rw [hα, one_smul] at hS
  have ht : 0 < t := h.2.1.2.2.1.1
  have h0 := inner_normal_PS_eq_zero h.1 hP hQ hR hc
  rw [inner_normal_PS h.1 hP hS] at h0
  have he := (mul_eq_zero.1 h0).resolve_right (inner_of_cube h.1).1
  rw [eq_div_iff (by positivity)]
  linarith

end Alt.Normal

end NyushiMath.YNU.Y2025.Common.CubeCrossSection
