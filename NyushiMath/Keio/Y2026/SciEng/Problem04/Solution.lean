module

public import Mathlib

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

/-- どんな正の数 p と異なる2点 A(α)，C(γ) に対しても，設定を満たす点 B(β) が存在する
（とくに (2) の |α - γ| = p，(3) の p = |α - γ| = √3 を満たすものもある）。 -/
theorem exists_setting {p : ℝ} (hp : 0 < p) {α γ : ℂ} (h : α ≠ γ) : ∃ β, Setting p α β γ := by
  sorry

/-- 複素数 z_n（n = 1, 2, 3, …）の条件：z₁ = β，z₂ = γ，
(p + i)α - 2p z_n + (p - i)z_{n+1} = 0。 -/
def IsSeq (p : ℝ) (α β γ : ℂ) (z : ℕ → ℂ) : Prop :=
  z 1 = β ∧ z 2 = γ ∧ ∀ n ≥ 1, (p + I) * α - 2 * p * z n + (p - I) * z (n + 1) = 0

/-- 条件を満たす z_n が存在する。 -/
theorem exists_isSeq {p : ℝ} {α β γ : ℂ} (h : Setting p α β γ) : ∃ z, IsSeq p α β γ z := by
  sorry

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

/-- (1) M を表す複素数は (α + γ)/2 で，線分 AC と直線 BM は垂直に交わる。 -/
theorem part1 {p : ℝ} {α β γ : ℂ} (h : Setting p α β γ) :
    M α γ = (α + γ) / 2 ∧ PerpMeet α β γ := by
  sorry

/-! ### (2) -/

/-- (2) |α - γ| = p のとき，(チ) S₁ = p/4，(ツ) S₂ = p³/(p² + 1)。 -/
theorem part2 {p : ℝ} {α β γ : ℂ} {z : ℕ → ℂ} (h : Setting p α β γ) (hz : IsSeq p α β γ z)
    (hαγ : ‖α - γ‖ = p) :
    S α z 1 = p / 4 ∧ S α z 2 = p ^ 3 / (p ^ 2 + 1) := by
  sorry

/-! ### (3) -/

/-- S₁ > 0（(3) の S_n/S₁ の分母は 0 でない）。 -/
theorem S_one_pos {p : ℝ} {α β γ : ℂ} {z : ℕ → ℂ} (h : Setting p α β γ)
    (hz : IsSeq p α β γ z) : 0 < S α z 1 := by
  sorry

/-- (3) p = √3，|α - γ| = √3 のとき，(テ) S_n/S₁ = 3ⁿ⁻¹。 -/
theorem part3 {α β γ : ℂ} {z : ℕ → ℂ} (h : Setting √3 α β γ) (hz : IsSeq √3 α β γ z)
    (hαγ : ‖α - γ‖ = √3) :
    ∀ n ≥ 1, S α z n / S α z 1 = 3 ^ (n - 1) := by
  sorry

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
  sorry

/-- (4) の設定のとき，N が存在する。 -/
theorem exists_isN {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} (h : Setting √3 α β γ)
    (hz : IsSeq √3 α β γ z) (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) : ∃ N, IsN z N := by
  sorry

/-- (4) p = √3，|α - γ| = √3 で，α，β が α < β を満たす実数のとき，z₁，z₂，…，z_N，z_{N+1} を
頂点とする多角形の面積は (ト) 91√3。 -/
theorem part4 {α β : ℝ} {γ : ℂ} {z : ℕ → ℂ} {N : ℕ} (h : Setting √3 α β γ)
    (hz : IsSeq √3 α β γ z) (hαγ : ‖(α : ℂ) - γ‖ = √3) (hαβ : α < β) (hN : IsN z N) :
    (volume (polygon z N)).toReal = 91 * √3 := by
  sorry

end NyushiMath.Keio.Y2026.SciEng.Problem04
