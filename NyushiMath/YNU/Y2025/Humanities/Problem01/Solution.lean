module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Humanities/Problem01/README.md)

7 枚のカードを区別して `Fin 7` で表し，カード 0, 1, 2, 3 を白，カード 4, 5, 6 を黒とする。
操作 I, II, III, IV で取り出したカードを順に c₁, c₂, c₃, c₄ とし，取り出し方を組
(c₁, c₂, c₃, c₄) で表す。取り出し方 (c₁, c₂, c₃, c₄) の確率は，各操作でそのときの箱の中から
そのカードを取り出す確率を掛け合わせたもの。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Humanities.Problem01

/-- 白いカード 4 枚：カード 0, 1, 2, 3。 -/
def white : Finset (Fin 7) := {0, 1, 2, 3}

/-- 黒いカード 3 枚：カード 4, 5, 6。 -/
def black : Finset (Fin 7) := {4, 5, 6}

/-- 操作 I の前の箱の中：7 枚のカードすべて。 -/
def box₀ : Finset (Fin 7) := Finset.univ

/-- 操作 I の後の箱の中：箱から c₁ を取り出す。 -/
def box₁ (c₁ : Fin 7) : Finset (Fin 7) := box₀.erase c₁

/-- 操作 II の後の箱の中：箱から c₂ を取り出す。 -/
def box₂ (c₁ c₂ : Fin 7) : Finset (Fin 7) := (box₁ c₁).erase c₂

/-- 操作 III の後の箱の中：箱から c₃ を取り出し，操作 I で取り出した c₁ を箱に戻す。 -/
def box₃ (c₁ c₂ c₃ : Fin 7) : Finset (Fin 7) := insert c₁ ((box₂ c₁ c₂).erase c₃)

/-- 操作 IV の後の箱の中：箱から c₄ を取り出し，操作 II で取り出した c₂ を箱に戻す。 -/
def box₄ (c₁ c₂ c₃ c₄ : Fin 7) : Finset (Fin 7) := insert c₂ ((box₃ c₁ c₂ c₃).erase c₄)

/-- 箱の中が X のときに，箱からカード c を取り出す確率：X の中から無作為に 1 枚取り出したものが
c である確率（c が X の中になければ 0）。 -/
def draw (X : Finset (Fin 7)) (c : Fin 7) : ℚ :=
  if c ∈ X then 1 / X.card else 0

/-- 操作 I, II, III, IV で c₁, c₂, c₃, c₄ を順に取り出す確率：各操作でそのときの箱の中から
そのカードを取り出す確率の積。 -/
def weight : Fin 7 × Fin 7 × Fin 7 × Fin 7 → ℚ
  | (c₁, c₂, c₃, c₄) =>
    draw box₀ c₁ * draw (box₁ c₁) c₂ * draw (box₂ c₁ c₂) c₃ * draw (box₃ c₁ c₂ c₃) c₄

/-- 事象 E の確率：E を満たす取り出し方 (c₁, c₂, c₃, c₄) の確率の和。 -/
def prob (E : Fin 7 × Fin 7 × Fin 7 × Fin 7 → Prop) [DecidablePred E] : ℚ :=
  ∑ ω with E ω, weight ω

/-- 操作 III を終えたときに箱の中に入っている白いカードの枚数が 3。 -/
def White3After3 : Fin 7 × Fin 7 × Fin 7 × Fin 7 → Prop
  | (c₁, c₂, c₃, _) => (box₃ c₁ c₂ c₃ ∩ white).card = 3

/-- 「操作 III を終えたときに白が 3 枚」は判定できる。 -/
instance : DecidablePred White3After3 := fun (c₁, c₂, c₃, _) ↦
  inferInstanceAs (Decidable ((box₃ c₁ c₂ c₃ ∩ white).card = 3))

/-- 操作 IV を終えたときに箱の中に入っている白いカードの枚数が 4。 -/
def White4After4 : Fin 7 × Fin 7 × Fin 7 × Fin 7 → Prop
  | (c₁, c₂, c₃, c₄) => (box₄ c₁ c₂ c₃ c₄ ∩ white).card = 4

/-- 「操作 IV を終えたときに白が 4 枚」は判定できる。 -/
instance : DecidablePred White4After4 := fun (c₁, c₂, c₃, c₄) ↦
  inferInstanceAs (Decidable ((box₄ c₁ c₂ c₃ c₄ ∩ white).card = 4))

/-- (3) の対象：操作 IV を終えたときに箱の中の白いカードの枚数が 4 であったという条件のもとで，
操作 III を終えたときに箱の中の白いカードの枚数が 3 である条件付き確率。 -/
def condProb : ℚ :=
  prob (fun ω ↦ White4After4 ω ∧ White3After3 ω) / prob White4After4

open Finset

/-! ### 取り出したカードの色の並び -/

/-- 操作 I, II, III, IV で取り出したカードの色の並び (C₁, C₂, C₃, C₄)：白なら `true`，
黒なら `false`。 -/
def colors : Fin 7 × Fin 7 × Fin 7 × Fin 7 → Bool × Bool × Bool × Bool
  | (c₁, c₂, c₃, c₄) =>
    (decide (c₁ ∈ white), decide (c₂ ∈ white), decide (c₃ ∈ white), decide (c₄ ∈ white))

/-- 色が b のカード全体（b = `true` なら白いカード，`false` なら黒いカード）。 -/
def cls (b : Bool) : Finset (Fin 7) := {c | decide (c ∈ white) = b}

/-- 白いカードは 4 枚。 -/
theorem card_white : #white = 4 := rfl

/-- 色が b のカードは，白なら 4 枚，黒なら 3 枚。 -/
theorem card_cls (b : Bool) : (#(cls b) : ℚ) = if b then 4 else 3 := by
  cases b <;> rfl

/-- 黒いカードは白いカードでないカード。 -/
theorem mem_black {c : Fin 7} : c ∈ black ↔ c ∉ white := by
  revert c
  decide

/-- 色が a のカード c が色 b のカードであるのは，a = b のとき。 -/
theorem mem_cls_iff {c : Fin 7} {a : Bool} (h : c ∈ cls a) (b : Bool) : c ∈ cls b ↔ a = b := by
  simp only [cls, mem_filter, mem_univ, true_and] at h ⊢
  rw [h]

/-! ### 箱の中のカード -/

/-- 箱の中のカードの確率は，取り出したカードが箱の中にあるときだけ 0 でない。 -/
theorem mem_of_draw_ne_zero {X : Finset (Fin 7)} {c : Fin 7} (h : draw X c ≠ 0) : c ∈ X := by
  unfold draw at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

/-- 取り出したカードが箱の中にないとき，その取り出し方を含む積は 0 なので，箱の中にあるときだけ
考えればよい。 -/
theorem draw_mul_congr {X : Finset (Fin 7)} {c : Fin 7} {f g : ℚ} (h : c ∈ X → f = g) :
    draw X c * f = draw X c * g := by
  unfold draw
  split_ifs with hc
  · rw [h hc]
  · simp

/-- 箱の中が X のとき，取り出したカードが S に入る確率は #(X ∩ S)/#X。 -/
theorem sum_draw (X S : Finset (Fin 7)) : ∑ c ∈ S, draw X c = #(X ∩ S) / #X := by
  simp only [draw]
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, inter_comm, mul_one_div]

/-- 確率が 0 でない取り出し方では，c₂ は c₁ と，c₃ は c₁, c₂ と，c₄ は c₂, c₃ と異なる。 -/
theorem ne_of_weight_ne_zero {c₁ c₂ c₃ c₄ : Fin 7} (h : weight (c₁, c₂, c₃, c₄) ≠ 0) :
    c₂ ≠ c₁ ∧ c₃ ≠ c₁ ∧ c₃ ≠ c₂ ∧ c₄ ≠ c₂ ∧ c₄ ≠ c₃ := by
  simp only [weight, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨⟨⟨-, h₂⟩, h₃⟩, h₄⟩ := h
  have h₂ := mem_of_draw_ne_zero h₂
  have h₃ := mem_of_draw_ne_zero h₃
  have h₄ := mem_of_draw_ne_zero h₄
  simp only [box₃, box₂, box₁, box₀, mem_insert, mem_erase, mem_univ, and_true] at h₂ h₃ h₄
  refine ⟨h₂, h₃.2, h₃.1, ?_, ?_⟩
  · rintro rfl
    rcases h₄ with h₄ | h₄
    · exact h₂ h₄
    · exact h₄.2.1 rfl
  · rintro rfl
    rcases h₄ with h₄ | h₄
    · exact h₃.2 h₄
    · exact h₄.1 rfl

/-- 操作 III を終えたときの箱の中は，c₂, c₃ 以外の 5 枚（操作 I で取り出した c₁ は戻っている）。 -/
theorem box₃_eq {c₁ c₂ c₃ : Fin 7} (h₂ : c₂ ≠ c₁) (h₃ : c₃ ≠ c₁) :
    box₃ c₁ c₂ c₃ = (univ.erase c₂).erase c₃ := by
  ext c
  simp only [box₃, box₂, box₁, box₀, mem_insert, mem_erase, mem_univ, and_true]
  by_cases hc : c = c₁
  · subst hc
    simp [h₂.symm, h₃.symm]
  · simp [hc]

/-- 操作 IV を終えたときの箱の中は，c₃, c₄ 以外の 5 枚（操作 II で取り出した c₂ は戻っている）。 -/
theorem box₄_eq {c₁ c₂ c₃ c₄ : Fin 7} (h₂ : c₂ ≠ c₁) (h₃ : c₃ ≠ c₁) (h₃₂ : c₃ ≠ c₂)
    (h₄₂ : c₄ ≠ c₂) : box₄ c₁ c₂ c₃ c₄ = (univ.erase c₃).erase c₄ := by
  rw [box₄, box₃_eq h₂ h₃]
  ext c
  simp only [mem_insert, mem_erase, mem_univ, and_true]
  by_cases hc : c = c₂
  · subst hc
    simp [h₃₂.symm, h₄₂.symm]
  · simp [hc]

/-- 7 枚から x を除いたとき，S に入るカードの枚数は，x が S に入っていれば 1 枚減る。 -/
theorem card_erase_inter (S : Finset (Fin 7)) (x : Fin 7) :
    #(univ.erase x ∩ S) + (if x ∈ S then 1 else 0) = #S := by
  rw [erase_inter, univ_inter]
  split_ifs with hx
  · exact card_erase_add_one hx
  · rw [erase_eq_of_notMem hx, add_zero]

/-- 7 枚から異なる x, y を除いたとき，S に入るカードの枚数は，x, y のうち S に入っているものの
枚数だけ減る。 -/
theorem card_erase_erase_inter (S : Finset (Fin 7)) {x y : Fin 7} (hxy : y ≠ x) :
    #((univ.erase x).erase y ∩ S) + (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) =
      #S := by
  rw [erase_inter, ← card_erase_inter S x, add_right_comm]
  congr 1
  by_cases hy : y ∈ S
  · simp only [hy, ↓reduceIte]
    exact card_erase_add_one (by simp [hxy, hy])
  · simp only [hy, ↓reduceIte, add_zero]
    rw [erase_eq_of_notMem (by simp [hy])]

/-- 色の並びが (a₁, a₂, a₃, a₄) となる確率：各操作でその色のカードを取り出す確率の積。
操作 I の前の箱は白 4 枚・黒 3 枚の 7 枚，操作 II の前は c₁ を除く 6 枚，操作 III の前は
c₁, c₂ を除く 5 枚，操作 IV の前は c₂, c₃ を除く 5 枚。 -/
theorem prob_colors (a₁ a₂ a₃ a₄ : Bool) :
    prob (fun ω ↦ colors ω = (a₁, a₂, a₃, a₄)) =
      (if a₁ then 4 else 3) / 7 *
        (((if a₂ then 4 else 3) - (if a₁ = a₂ then 1 else 0)) / 6 *
          (((if a₃ then 4 else 3) - (if a₁ = a₃ then 1 else 0) - (if a₂ = a₃ then 1 else 0)) / 5 *
            (((if a₄ then 4 else 3) - (if a₂ = a₄ then 1 else 0) -
              (if a₃ = a₄ then 1 else 0)) / 5))) := by
  have hfib : ({ω | colors ω = (a₁, a₂, a₃, a₄)} : Finset _) =
      cls a₁ ×ˢ cls a₂ ×ˢ cls a₃ ×ˢ cls a₄ := by
    ext ⟨c₁, c₂, c₃, c₄⟩
    simp [colors, cls]
  -- 色が b, b' のカード x, y を除いた箱の中の，色が S のカードの枚数
  have hcast₁ (S : Bool) {x : Fin 7} {b : Bool} (hx : x ∈ cls b) :
      (#(univ.erase x ∩ cls S) : ℚ) = (if S then 4 else 3) - (if b = S then 1 else 0) := by
    have h := card_erase_inter (cls S) x
    simp only [mem_cls_iff hx] at h
    rw [← card_cls S, ← h]
    push_cast
    ring
  have hcast₂ (S : Bool) {x y : Fin 7} {b b' : Bool} (hx : x ∈ cls b) (hy : y ∈ cls b')
      (hxy : y ≠ x) :
      (#((univ.erase x).erase y ∩ cls S) : ℚ) =
        (if S then 4 else 3) - (if b = S then 1 else 0) - (if b' = S then 1 else 0) := by
    have h := card_erase_erase_inter (cls S) hxy
    simp only [mem_cls_iff hx, mem_cls_iff hy] at h
    rw [← card_cls S, ← h]
    push_cast
    ring
  have hcard₁ (x : Fin 7) : (#(univ.erase x) : ℚ) = 6 := by
    rw [card_erase_of_mem (mem_univ x)]
    rfl
  have hcard₂ {x y : Fin 7} (hxy : y ≠ x) : (#((univ.erase x).erase y) : ℚ) = 5 := by
    rw [card_erase_of_mem (by simp [hxy]), card_erase_of_mem (mem_univ x)]
    rfl
  rw [prob, hfib]
  simp only [sum_product, weight]
  calc ∑ c₁ ∈ cls a₁, ∑ c₂ ∈ cls a₂, ∑ c₃ ∈ cls a₃, ∑ c₄ ∈ cls a₄,
        draw box₀ c₁ * draw (box₁ c₁) c₂ * draw (box₂ c₁ c₂) c₃ * draw (box₃ c₁ c₂ c₃) c₄
      = ∑ c₁ ∈ cls a₁, draw box₀ c₁ * ∑ c₂ ∈ cls a₂, draw (box₁ c₁) c₂ *
          ∑ c₃ ∈ cls a₃, draw (box₂ c₁ c₂) c₃ * ∑ c₄ ∈ cls a₄, draw (box₃ c₁ c₂ c₃) c₄ := by
        simp only [mul_sum, mul_assoc]
    -- 操作 IV：箱の中は c₂, c₃ を除く 5 枚
    _ = ∑ c₁ ∈ cls a₁, draw box₀ c₁ * ∑ c₂ ∈ cls a₂, draw (box₁ c₁) c₂ *
          ∑ c₃ ∈ cls a₃, draw (box₂ c₁ c₂) c₃ * (((if a₄ then 4 else 3) -
            (if a₂ = a₄ then 1 else 0) - (if a₃ = a₄ then 1 else 0)) / 5) := by
        refine sum_congr rfl fun c₁ _ ↦ ?_
        congr 1
        refine sum_congr rfl fun c₂ h₂ ↦ draw_mul_congr fun m₂ ↦ ?_
        refine sum_congr rfl fun c₃ h₃ ↦ draw_mul_congr fun m₃ ↦ ?_
        simp only [box₁, box₂, box₀, mem_erase, mem_univ, and_true] at m₂ m₃
        rw [sum_draw, box₃_eq m₂ m₃.2, hcast₂ a₄ h₂ h₃ m₃.1, hcard₂ m₃.1]
    -- 操作 III：箱の中は c₁, c₂ を除く 5 枚
    _ = ∑ c₁ ∈ cls a₁, draw box₀ c₁ * ∑ c₂ ∈ cls a₂, draw (box₁ c₁) c₂ *
          ((((if a₃ then 4 else 3) - (if a₁ = a₃ then 1 else 0) - (if a₂ = a₃ then 1 else 0)) /
            5) * (((if a₄ then 4 else 3) - (if a₂ = a₄ then 1 else 0) -
              (if a₃ = a₄ then 1 else 0)) / 5)) := by
        refine sum_congr rfl fun c₁ h₁ ↦ ?_
        congr 1
        refine sum_congr rfl fun c₂ h₂ ↦ draw_mul_congr fun m₂ ↦ ?_
        simp only [box₁, box₀, mem_erase, mem_univ, and_true] at m₂
        rw [← sum_mul, sum_draw, box₂, box₁, box₀, hcast₂ a₃ h₁ h₂ m₂, hcard₂ m₂]
    -- 操作 II：箱の中は c₁ を除く 6 枚
    _ = ∑ c₁ ∈ cls a₁, draw box₀ c₁ * (((if a₂ then 4 else 3) - (if a₁ = a₂ then 1 else 0)) / 6 *
          ((((if a₃ then 4 else 3) - (if a₁ = a₃ then 1 else 0) - (if a₂ = a₃ then 1 else 0)) /
            5) * (((if a₄ then 4 else 3) - (if a₂ = a₄ then 1 else 0) -
              (if a₃ = a₄ then 1 else 0)) / 5))) := by
        refine sum_congr rfl fun c₁ h₁ ↦ ?_
        rw [← sum_mul, sum_draw, box₁, box₀, hcast₁ a₂ h₁, hcard₁]
    -- 操作 I：箱の中は 7 枚
    _ = _ := by
        rw [← sum_mul, sum_draw, box₀, univ_inter, card_cls, card_univ, Fintype.card_fin]
        push_cast
        rfl

/-- 事象 E が，確率が 0 でない取り出し方では色の並びの条件 F で決まるとき，E の確率は F を満たす
色の並びそれぞれの確率の和。 -/
theorem prob_eq_sum_colors (E : Fin 7 × Fin 7 × Fin 7 × Fin 7 → Prop) [DecidablePred E]
    (F : Bool × Bool × Bool × Bool → Prop) [DecidablePred F]
    (h : ∀ ω, weight ω ≠ 0 → (E ω ↔ F (colors ω))) :
    prob E = ∑ a with F a, prob (fun ω ↦ colors ω = a) := by
  simp only [prob]
  rw [← sum_fiberwise _ colors, sum_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [filter_filter, sum_filter, sum_filter]
  split_ifs with hF
  · refine sum_congr rfl fun ω _ ↦ ?_
    by_cases hw : weight ω = 0
    · simp [hw]
    · have := h ω hw
      by_cases hc : colors ω = a
      · subst hc
        simp [this.2 hF]
      · simp [hc]
  · refine sum_eq_zero fun ω _ ↦ ?_
    by_cases hw : weight ω = 0
    · simp [hw]
    · refine ite_eq_right_iff.2 fun ⟨hE, hc⟩ ↦ absurd ((h ω hw).1 hE) ?_
      rwa [hc]

/-- 確率が 0 でない取り出し方では，操作 III を終えたときの箱の中の白いカードの枚数は，
c₂, c₃ のうち白いものの枚数だけ 4 から減る。 -/
theorem card_box₃_white {c₁ c₂ c₃ c₄ : Fin 7} (h : weight (c₁, c₂, c₃, c₄) ≠ 0) :
    #(box₃ c₁ c₂ c₃ ∩ white) + (if c₂ ∈ white then 1 else 0) +
      (if c₃ ∈ white then 1 else 0) = 4 := by
  obtain ⟨h₂, h₃, h₃₂, -, -⟩ := ne_of_weight_ne_zero h
  rw [box₃_eq h₂ h₃, card_erase_erase_inter _ h₃₂, card_white]

/-- 確率が 0 でない取り出し方では，操作 IV を終えたときの箱の中の S のカードの枚数は，
c₃, c₄ のうち S に入るものの枚数だけ #S から減る。 -/
theorem card_box₄_inter (S : Finset (Fin 7)) {c₁ c₂ c₃ c₄ : Fin 7}
    (h : weight (c₁, c₂, c₃, c₄) ≠ 0) :
    #(box₄ c₁ c₂ c₃ c₄ ∩ S) + (if c₃ ∈ S then 1 else 0) + (if c₄ ∈ S then 1 else 0) = #S := by
  obtain ⟨h₂, h₃, h₃₂, h₄₂, h₄₃⟩ := ne_of_weight_ne_zero h
  rw [box₄_eq h₂ h₃ h₃₂ h₄₂, card_erase_erase_inter _ h₄₃]

/-- 操作 III を終えたときに白が 3 枚であるのは，C₂, C₃ の一方が白で他方が黒のとき。 -/
theorem white3After3_iff (ω : Fin 7 × Fin 7 × Fin 7 × Fin 7) (h : weight ω ≠ 0) :
    White3After3 ω ↔ (colors ω).2.1 ≠ (colors ω).2.2.1 := by
  obtain ⟨c₁, c₂, c₃, c₄⟩ := ω
  have := card_box₃_white h
  simp only [White3After3, colors]
  by_cases h₂ : c₂ ∈ white <;> by_cases h₃ : c₃ ∈ white <;> simp [h₂, h₃] at this ⊢ <;> omega

/-- 操作 IV を終えたときに白が 4 枚であるのは，C₃, C₄ がともに黒のとき。 -/
theorem white4After4_iff (ω : Fin 7 × Fin 7 × Fin 7 × Fin 7) (h : weight ω ≠ 0) :
    White4After4 ω ↔ (colors ω).2.2.1 = false ∧ (colors ω).2.2.2 = false := by
  obtain ⟨c₁, c₂, c₃, c₄⟩ := ω
  have := card_box₄_inter white h
  rw [card_white] at this
  simp only [White4After4, colors]
  by_cases h₃ : c₃ ∈ white <;> by_cases h₄ : c₄ ∈ white <;> simp [h₃, h₄] at this ⊢ <;> omega

/-- 操作 IV を終えたときに白が 4 枚である確率：(C₁, C₂, C₃, C₄) が (W, W, B, B)，(W, B, B, B)，
(B, W, B, B)，(B, B, B, B) の場合で，12/175 + 4/175 + 8/175 + 1/175 = 1/7。 -/
theorem prob_white4After4 : prob White4After4 = 1 / 7 := by
  rw [prob_eq_sum_colors _ (fun a ↦ a.2.2.1 = false ∧ a.2.2.2 = false) white4After4_iff]
  simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, prob_colors]
  norm_num

/-- 操作 IV を終えたときに白が 4 枚で，操作 III を終えたときに白が 3 枚である確率：
(C₁, C₂, C₃, C₄) が (W, W, B, B)，(B, W, B, B) の場合で，12/175 + 8/175 = 4/35。 -/
theorem prob_white4After4_and_white3After3 :
    prob (fun ω ↦ White4After4 ω ∧ White3After3 ω) = 4 / 35 := by
  rw [prob_eq_sum_colors _ (fun a ↦ (a.2.2.1 = false ∧ a.2.2.2 = false) ∧ a.2.1 ≠ a.2.2.1)
    fun ω h ↦ and_congr (white4After4_iff ω h) (white3After3_iff ω h)]
  simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, prob_colors]
  norm_num

/-- (1) 操作 III を終えたときに箱の中に入っている白いカードの枚数が 3 である確率は 4/7。 -/
theorem part1 : prob White3After3 = 4 / 7 := by
  -- (C₂, C₃) が (W, B) か (B, W) の場合
  rw [prob_eq_sum_colors _ (fun a ↦ a.2.1 ≠ a.2.2.1) white3After3_iff]
  simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, prob_colors]
  norm_num

/-- (2) 操作 III を終えたときに箱の中に入っている白いカードの枚数と，操作 IV を終えたときに
箱の中に入っている黒いカードの枚数が同じである確率は 12/35。 -/
theorem part2 :
    prob (fun (c₁, c₂, c₃, c₄) ↦
      (box₃ c₁ c₂ c₃ ∩ white).card = (box₄ c₁ c₂ c₃ c₄ ∩ black).card) = 12 / 35 := by
  -- 操作 III 後の白は 4 - (C₂, C₃ の白の数)，操作 IV 後の黒は 3 - (C₃, C₄ の黒の数) なので，
  -- 等しいのは C₃ が白で，C₂, C₄ の一方が白で他方が黒のとき
  rw [prob_eq_sum_colors _ (fun a ↦ a.2.2.1 = true ∧ a.2.1 ≠ a.2.2.2) fun ⟨c₁, c₂, c₃, c₄⟩ h ↦ by
    have hw := card_box₃_white h
    have hb := card_box₄_inter black h
    rw [show #black = 3 from rfl] at hb
    simp only [colors, mem_black] at hb ⊢
    by_cases h₂ : c₂ ∈ white <;> by_cases h₃ : c₃ ∈ white <;> by_cases h₄ : c₄ ∈ white <;>
      simp [h₂, h₃, h₄] at hw hb ⊢ <;> omega]
  simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, prob_colors]
  norm_num

/-- (3) 操作 IV を終えたときに箱の中に入っている白いカードの枚数が 4 であったという条件のもとで，
操作 III を終えたときに箱の中に入っている白いカードの枚数が 3 である条件付き確率は 4/5。 -/
theorem part3 : condProb = 4 / 5 := by
  rw [condProb, prob_white4After4_and_white3After3, prob_white4After4]
  norm_num

end NyushiMath.YNU.Y2025.Humanities.Problem01
