module

public import Mathlib

/-!
# 千葉大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem05/README.md)

さいころを n 回投げた結果を目の列 `s : Fin n → Fin 6` で表す（`s i` は i + 1 回目の試行 S で
出た目）。6ⁿ 通りの目の列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem05

open Complex Finset

/-- ω = (-1 + √3 i)/2。 -/
noncomputable def ω : ℂ := (-1 + Real.sqrt 3 * I) / 2

/-- f(w)：点 0 を中心として，w を 2π/3 だけ回転した点。 -/
noncomputable def f (w : ℂ) : ℂ := 0 + exp (↑(2 * Real.pi / 3) * I) * (w - 0)

/-- g(w)：点 1 を中心として，w を 2π/3 だけ回転した点。 -/
noncomputable def g (w : ℂ) : ℂ := 1 + exp (↑(2 * Real.pi / 3) * I) * (w - 1)

/-- h(w)：点 ω + 1 を中心として，w を 2π/3 だけ回転した点。 -/
noncomputable def h (w : ℂ) : ℂ := (ω + 1) + exp (↑(2 * Real.pi / 3) * I) * (w - (ω + 1))

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 試行 S：出た目 d が 1 か 2 なら w を f(w) に，3 か 4 なら g(w) に，5 か 6 なら h(w) に動かす。 -/
noncomputable def S (d : Fin 6) (w : ℂ) : ℂ :=
  if face d = 1 ∨ face d = 2 then f w
  else if face d = 3 ∨ face d = 4 then g w
  else h w

/-- 最初の n 回の試行 S の目の列が s のときの点 z_n：z_0 = 0 とし，z_{n-1}（最初の n - 1 回の
目 `Fin.init s` で決まる）を n 回目の目 `s (Fin.last _)` の試行 S で動かした先の点を z_n とする。 -/
noncomputable def z : {n : ℕ} → (Fin n → Fin 6) → ℂ
  | 0, _ => 0
  | n + 1, s => S (s (Fin.last n)) (z (Fin.init s))

/-- 事象 E の確率：試行 S を n 回行った結果の 6ⁿ 通りの目の列 s（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{s | E s} / 6 ^ n

/-- (1) f(w) = ωw，g(w) = ωw - ω + 1，h(w) = ωw + ω + 2（a, b はそれぞれ 0, 0；-1, 1；1, 2）。 -/
theorem part1 :
    (∀ w, f w = ω * w) ∧ (∀ w, g w = ω * w - ω + 1) ∧ (∀ w, h w = ω * w + ω + 2) := by
  sorry

/-- (2) z_2 としてとり得る点の個数は 6。 -/
theorem part2 : {p | ∃ s : Fin 2 → Fin 6, z s = p}.encard = 6 := by
  sorry

/-- (3) z_3 = 0 となる確率は 2/9。 -/
theorem part3 : prob 3 (fun s ↦ z s = 0) = 2 / 9 := by
  sorry

/-- (4) m を正の整数とするとき，|z_{3m}| = 3m となる確率は 0 でない。 -/
theorem part4 (m : ℕ) (hm : 0 < m) : prob (3 * m) (fun s ↦ ‖z s‖ = 3 * m) ≠ 0 := by
  sorry

end NyushiMath.Chiba.Y2026.LateScience.Problem05
