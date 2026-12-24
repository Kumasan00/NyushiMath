module

public import Mathlib

/-!
# 日本医科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/Medicine/Problem01/README.md)

さいころを n 回投げた結果を目の列 `ω : Fin n → Fin 6` で表す（`ω i` は i + 1 回目の結果で，
出た目は `ω i + 1`）。6ⁿ 通りの列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.Medicine.Problem01

open Finset

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 規則：4 以下の目が出たら現在の点に対応する複素数 w に √2 i を掛け，5 または 6 の目が出たら
1 + i で割る。 -/
noncomputable def move (d : Fin 6) (w : ℂ) : ℂ :=
  if face d ≤ 4 then w * (√2 * Complex.I) else w / (1 + Complex.I)

/-- さいころを n 回投げた目の列が ω のときの点 z：z_0 = 1 から出発し，n - 1 回目までの目
（`Fin.init ω`）で決まる点を，n 回目の目（`ω (Fin.last _)`）に応じて規則に従って動かす。 -/
noncomputable def z : {n : ℕ} → (Fin n → Fin 6) → ℂ
  | 0, _ => 1
  | n + 1, ω => move (ω (Fin.last n)) (z (Fin.init ω))

/-- 目の列 ω で，4 以下の目が出た回数。 -/
def count {n : ℕ} (ω : Fin n → Fin 6) : ℕ := #{i | face (ω i) ≤ 4}

/-- 確率 P_{n,k}：さいころを n 回投げた 6ⁿ 通りの目の列（どれも同様に確からしい）のうち，4 以下の
目が k 回出るものの割合。 -/
def P (n k : ℕ) : ℚ := #{ω : Fin n → Fin 6 | count ω = k} / 6 ^ n

/-- z_{n,k} = w：さいころを n 回投げて 4 以下の目が k 回出る場合の点 z に対応する複素数が（目の出る
順によらず）w である。そのような目の列 ω 全体での z の値の集合が {w} であることで表す。 -/
def IsZ (n k : ℕ) (w : ℂ) : Prop := z '' {ω : Fin n → Fin 6 | count ω = k} = {w}

/-- 問2 の対象：確率 P_{n,k}（k = 0，1，…，n）が最大値をとる k 全体。 -/
def maxPoints (n : ℕ) : Set ℕ := {k ∈ Set.Iic n | IsMaxOn (P n) (Set.Iic n) k}

/-- 問3 の対象：複素数 z_{n,k} が純虚数（実部が 0 で虚部が 0 でない）となる k（k = 0，1，…，n）
全体。 -/
def imaginaryPoints (n : ℕ) : Set ℕ := {k ∈ Set.Iic n | ∃ w, IsZ n k w ∧ w.re = 0 ∧ w.im ≠ 0}

/-- 問1 (ア) 2，(イ) 3：P_{n,k} = ₙCₖ 2ᵏ/3ⁿ，(ウ) 2，(エ) 2，(オ) 2，(カ) 3，(キ) 4：
z_{n,k} = 2^((2k - n)/2) {cos((3k - n)π/4) + i sin((3k - n)π/4)}。 -/
theorem part1 {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    P n k = n.choose k * (2 ^ k / 3 ^ n) ∧
      IsZ n k (((2 : ℝ) ^ ((2 * k - n) / 2 : ℝ) : ℝ) *
        (Real.cos ((3 * k - n) / 4 * Real.pi) +
          Complex.I * Real.sin ((3 * k - n) / 4 * Real.pi))) := by
  sorry

/-- 問2 (ク) 確率 P_{2025,k} が最大値をとるのは k = 1350 のとき（だけ）。 -/
theorem part2 : maxPoints 2025 = {1350} := by
  sorry

/-- 問3 (ケ) 複素数 z_{2025,k} が純虚数となる k は 507 個ある。 -/
theorem part3 : (imaginaryPoints 2025).ncard = 507 := by
  sorry

end NyushiMath.NMS.Y2025.Medicine.Problem01
