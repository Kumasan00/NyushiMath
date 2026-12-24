module

public import Mathlib
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.IntermediateValue
import NyushiMath.Lib.InverseFunction
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Volume

/-!
# 早稲田大学 2026年度入試 基幹・創造・先進理工学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SciEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SciEng.Problem05

open Filter MeasureTheory Real Set Topology

/-- 関数 f(x) = x log x（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := x * log x

/-- 関数 g(x) = ax - 1。 -/
def g (a x : ℝ) : ℝ := a * x - 1

/-- 曲線 y = f(x)（x > 0）。 -/
def C : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = f p.1}

/-- 直線 y = g(x)。 -/
def ℓ (a : ℝ) : Set (ℝ × ℝ) := {p | p.2 = g a p.1}

/-- 直線 x = 1/e。 -/
def m : Set (ℝ × ℝ) := {p | p.1 = 1 / exp 1}

/-- (3) の境界：曲線 y = f(x)，直線 y = g(x)，直線 x = 1/e の和集合。 -/
def boundary (a : ℝ) : Set (ℝ × ℝ) := C ∪ ℓ a ∪ m

/-- 曲線 y = f(x)，直線 y = g(x)，直線 x = 1/e で囲まれた部分：曲線上にも2直線上にもない点のうち，
曲線と2直線を横切らずに行ける範囲（3つの和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region (a : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary a ∧ Bornology.IsBounded (connectedComponentIn (boundary a)ᶜ p)}

/-- 囲まれた部分を y 軸の周りに1回転させてできる立体：座標平面を座標空間の平面 z = 0 とみなし，
囲まれた部分の点 (x, y) を y 軸の周りに角 θ だけ回転した点 (x cos θ, y, x sin θ) 全体。 -/
def solid (a : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ region a, ∃ θ : ℝ, q = (p.1 * cos θ, p.2, p.1 * sin θ)}

/-! ### (1) 増減と極値 -/

/-- 1/e は正で 1 より小さい。 -/
theorem inv_e_mem : 1 / exp 1 ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (exp_pos 1)]
  linarith [exp_one_gt_two]

/-- log(1/e) = -1。 -/
theorem log_inv_e : log (1 / exp 1) = -1 := by
  rw [one_div, log_inv, log_exp]

/-- f'(x) = log x + 1（x > 0）。 -/
theorem hasDerivAt_f {x : ℝ} (hx : 0 < x) : HasDerivAt f (log x + 1) x :=
  hasDerivAt_mul_log hx.ne'

/-- 0 < x < 1/e で f'(x) < 0。 -/
theorem log_add_one_neg {x : ℝ} (hx : 0 < x) (hxe : x < 1 / exp 1) : log x + 1 < 0 := by
  have := log_lt_log hx hxe
  rw [log_inv_e] at this
  linarith

/-- x > 1/e で f'(x) > 0。 -/
theorem log_add_one_pos {x : ℝ} (hxe : 1 / exp 1 < x) : 0 < log x + 1 := by
  have := log_lt_log inv_e_mem.1 hxe
  rw [log_inv_e] at this
  linarith

/-- f は x > 0 で連続。 -/
theorem continuousOn_f : ContinuousOn f (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_f hx).continuousAt.continuousWithinAt

/-- f は 0 < x ≤ 1/e で減少する。 -/
theorem strictAntiOn_f : StrictAntiOn f (Ioc 0 (1 / exp 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (continuousOn_f.mono fun x hx ↦ hx.1) ?_
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_f hx.1).deriv]
  exact log_add_one_neg hx.1 hx.2

/-- f は x ≥ 1/e で増加する。 -/
theorem strictMonoOn_f : StrictMonoOn f (Ici (1 / exp 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuousOn_f.mono fun x hx ↦ inv_e_mem.1.trans_le hx) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_f (inv_e_mem.1.trans hx)).deriv]
  exact log_add_one_pos hx

/-- f(1/e) = -1/e。 -/
theorem f_inv_e : f (1 / exp 1) = -(1 / exp 1) := by
  rw [f, log_inv_e]
  ring

/-- f(1) = 0。 -/
theorem f_one : f 1 = 0 := by rw [f, log_one, mul_zero]

/-- 増減表から，x > 0 で極小となるのは x = 1/e だけ。 -/
theorem isLocalMin_f_iff : {x ∈ Ioi 0 | IsLocalMin f x} = {1 / exp 1} := by
  have he := inv_e_mem.1
  ext x
  constructor
  · rintro ⟨hx, hmin⟩
    have hx₀ : 0 < x := hx
    rcases lt_trichotomy x (1 / exp 1) with h | h | h
    · exact absurd hmin (NyushiMath.not_isLocalMin_of_strictAntiOn (a := x) ⟨le_rfl, h⟩
        (strictAntiOn_f.mono fun y hy ↦ ⟨hx₀.trans_le hy.1, hy.2⟩))
    · exact h
    · exact absurd hmin (NyushiMath.not_isLocalMin_of_strictMonoOn (b := x) ⟨h, le_rfl⟩
        (strictMonoOn_f.mono fun y hy ↦ hy.1))
  · rintro rfl
    refine ⟨he, ?_⟩
    filter_upwards [Ioi_mem_nhds he] with y hy
    rcases le_total y (1 / exp 1) with h | h
    · exact strictAntiOn_f.antitoneOn ⟨hy, h⟩ ⟨he, le_rfl⟩ h
    · exact strictMonoOn_f.monotoneOn (mem_Ici.2 le_rfl) h h

/-- 増減表から，x > 0 で極大となる x はない。 -/
theorem isLocalMax_f_eq_empty : {x ∈ Ioi 0 | IsLocalMax f x} = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨hx, hmax⟩ ↦ ?_
  have hx₀ : 0 < x := hx
  rcases le_or_gt x (1 / exp 1) with h | h
  · exact NyushiMath.not_isLocalMax_of_strictAntiOn (a := x / 2) (b := x)
      ⟨by linarith, le_rfl⟩
      (strictAntiOn_f.mono fun y hy ↦ ⟨by linarith [hy.1], hy.2.trans h⟩) hmax
  · exact NyushiMath.not_isLocalMax_of_strictMonoOn (a := x) (b := x + 1)
      ⟨le_rfl, by linarith⟩ (strictMonoOn_f.mono fun y hy ↦ h.le.trans hy.1) hmax

/-- x → +0 で f(x) → 0。 -/
theorem tendsto_f_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  refine h.congr fun x ↦ ?_
  rw [rpow_one, f, mul_comm]

/-- x → ∞ で f(x) → ∞。 -/
theorem tendsto_f_atTop : Tendsto f atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop

/-- (1) x > 0 において，f は 0 < x ≤ 1/e で減少，x ≥ 1/e で増加する。極小となるのは x = 1/e だけで
極小値は -1/e，極大値はない。グラフは下に凸で，x → +0 で f(x) → 0（原点に近づく），点 (1, 0) を
通り，x → ∞ で f(x) → ∞ となる。 -/
theorem part1 :
    StrictAntiOn f (Ioc 0 (1 / exp 1)) ∧ StrictMonoOn f (Ici (1 / exp 1)) ∧
      {x ∈ Ioi 0 | IsLocalMin f x} = {1 / exp 1} ∧ f (1 / exp 1) = -(1 / exp 1) ∧
      {x ∈ Ioi 0 | IsLocalMax f x} = ∅ ∧
      StrictConvexOn ℝ (Ioi 0) f ∧
      Tendsto f (𝓝[>] 0) (𝓝 0) ∧ (1, 0) ∈ C ∧ Tendsto f atTop atTop := by
  exact ⟨strictAntiOn_f, strictMonoOn_f, isLocalMin_f_iff, f_inv_e, isLocalMax_f_eq_empty,
    strictConvexOn_mul_log.subset Ioi_subset_Ici_self (convex_Ioi 0), tendsto_f_zero,
    ⟨one_pos, f_one.symm⟩, tendsto_f_atTop⟩

/-! ### (2) 共有点の個数 -/

/-- h(x) = f(x) - g(x) = x log x - ax + 1 について h'(x) = log x + 1 - a（x > 0）。 -/
theorem hasDerivAt_f_sub_g (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ f x - g a x) (log x + 1 - a) x := by
  have hg : HasDerivAt (g a) a x := by
    have h := ((hasDerivAt_id' x).const_mul a).sub_const 1
    rwa [mul_one] at h
  exact (hasDerivAt_f hx).sub hg

/-- h(x) = f(x) - g(x) は x > 0 で連続。 -/
theorem continuousOn_f_sub_g (a : ℝ) : ContinuousOn (fun x ↦ f x - g a x) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_f_sub_g a hx).continuousAt.continuousWithinAt

/-- h(x) = f(x) - g(x) は 0 < x ≤ e^(a-1) で減少する。 -/
theorem strictAntiOn_f_sub_g (a : ℝ) :
    StrictAntiOn (fun x ↦ f x - g a x) (Ioi 0 ∩ Iic (exp (a - 1))) := by
  rw [Ioi_inter_Iic]
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    ((continuousOn_f_sub_g a).mono fun x hx ↦ hx.1) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_f_sub_g a hx.1).deriv]
  linarith [(log_lt_iff_lt_exp hx.1).2 hx.2]

/-- h(x) = f(x) - g(x) は x ≥ e^(a-1) で増加する。 -/
theorem strictMonoOn_f_sub_g (a : ℝ) :
    StrictMonoOn (fun x ↦ f x - g a x) (Ioi 0 ∩ Ici (exp (a - 1))) := by
  rw [inter_eq_right.2 fun x hx ↦ (exp_pos (a - 1)).trans_le hx]
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_f_sub_g a).mono fun x hx ↦ (exp_pos (a - 1)).trans_le hx) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx₀ : 0 < x := (exp_pos _).trans hx
  rw [(hasDerivAt_f_sub_g a hx₀).deriv]
  linarith [(lt_log_iff_exp_lt hx₀).2 hx]

/-- h(x) = f(x) - g(x) の最小値は h(e^(a-1)) = 1 - e^(a-1)。 -/
theorem f_sub_g_exp (a : ℝ) : f (exp (a - 1)) - g a (exp (a - 1)) = 1 - exp (a - 1) := by
  rw [f, g, log_exp]
  ring

/-- x > 0，x ≠ e^(a-1) では h(x) = f(x) - g(x) は最小値 1 - e^(a-1) より大きい。 -/
theorem lt_f_sub_g (a : ℝ) {x : ℝ} (hx : 0 < x) (hne : x ≠ exp (a - 1)) :
    1 - exp (a - 1) < f x - g a x := by
  rw [← f_sub_g_exp]
  exact NyushiMath.lt_of_strictAntiOn_of_strictMonoOn (strictAntiOn_f_sub_g a)
    (strictMonoOn_f_sub_g a) (exp_pos _) hx hne

/-- x → +0 で h(x) = f(x) - g(x) → 1。 -/
theorem tendsto_f_sub_g_zero (a : ℝ) : Tendsto (fun x ↦ f x - g a x) (𝓝[>] 0) (𝓝 1) := by
  have hg : Tendsto (g a) (𝓝[>] 0) (𝓝 (g a 0)) :=
    ((by unfold g; fun_prop : Continuous (g a)).tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [g] using tendsto_f_zero.sub hg

/-- x → ∞ で h(x) = x(log x - a) + 1 → ∞。 -/
theorem tendsto_f_sub_g_atTop (a : ℝ) : Tendsto (fun x ↦ f x - g a x) atTop atTop := by
  have h := tendsto_atTop_add_const_right _ 1
    (tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-a) tendsto_log_atTop))
  refine h.congr fun x ↦ ?_
  simp only [f, g, id]
  ring

/-- 共有点の個数は，方程式 f(x) - g(x) = 0 の x > 0 での解の個数に等しい。 -/
theorem encard_inter (a : ℝ) :
    (C ∩ ℓ a).encard = {x ∈ Ioi 0 | f x - g a x = 0}.encard := by
  have hinj : Function.Injective fun x ↦ (x, g a x) := fun x y h ↦ congrArg Prod.fst h
  rw [← hinj.encard_image]
  congr 1
  ext ⟨x, y⟩
  simp only [C, ℓ, mem_inter_iff, mem_ofPred_eq, mem_image, mem_Ioi, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hf⟩, hg⟩
    exact ⟨x, ⟨hx, by rw [← hf, ← hg, sub_self]⟩, rfl, hg.symm⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl, rfl⟩
    exact ⟨⟨hx, (sub_eq_zero.1 h).symm⟩, rfl⟩

/-- (2) 曲線 y = f(x) と直線 y = g(x) の共有点の個数は，a < 1 のとき 0 個，a = 1 のとき 1 個，
a > 1 のとき 2 個。 -/
theorem part2 (a : ℝ) :
    (a < 1 → (C ∩ ℓ a).encard = 0) ∧ (a = 1 → (C ∩ ℓ a).encard = 1) ∧
      (1 < a → (C ∩ ℓ a).encard = 2) := by
  rw [encard_inter]
  refine ⟨fun ha ↦ ?_, ?_, fun ha ↦ ?_⟩
  · -- 最小値 1 - e^(a-1) が正
    have hm : exp (a - 1) < 1 := exp_lt_one_iff.2 (by linarith)
    rw [encard_eq_zero]
    refine eq_empty_of_forall_notMem fun x ⟨hx, h⟩ ↦ ?_
    rcases eq_or_ne x (exp (a - 1)) with rfl | hne
    · linarith [f_sub_g_exp a]
    · linarith [lt_f_sub_g a hx hne]
  · -- 最小値が 0 で，最小となるのは x = 1 だけ
    rintro rfl
    have h := NyushiMath.sep_eq_singleton_of_strictAntiOn_of_strictMonoOn
      (strictAntiOn_f_sub_g 1) (strictMonoOn_f_sub_g 1) (exp_pos _)
    rw [f_sub_g_exp, sub_self, exp_zero, sub_self] at h
    rw [h, encard_singleton]
  · -- 最小値が負で，x → +0，x → ∞ での極限は正
    have hm : 1 < exp (a - 1) := one_lt_exp_iff.2 (by linarith)
    obtain ⟨u, hfu, hu⟩ := (((tendsto_f_sub_g_zero a).eventually_const_lt one_pos).and
      (Ioo_mem_nhdsGT (exp_pos (a - 1)))).exists
    obtain ⟨v, hfv, hv⟩ := (((tendsto_f_sub_g_atTop a).eventually_gt_atTop 0).and
      (eventually_gt_atTop (exp (a - 1)))).exists
    obtain ⟨x₁, x₂, h₁, h₂, h⟩ := NyushiMath.eq_pair_of_strictAntiOn_of_strictMonoOn
      ordConnected_Ioi (strictAntiOn_f_sub_g a) (strictMonoOn_f_sub_g a)
      (continuousOn_f_sub_g a) (exp_pos _) (by linarith [f_sub_g_exp a]) hu.1 hu.2 hfu
      ((exp_pos _).trans hv) hv hfv
    rw [h, encard_pair (h₁.trans h₂).ne]

/-! ### (3) 囲まれた部分と回転体 -/

/-- 共有点の個数が 1 個なのは a = 1 のとき。 -/
theorem eq_one_of_encard {a : ℝ} (h : (C ∩ ℓ a).encard = 1) : a = 1 := by
  obtain ⟨h₀, -, h₂⟩ := part2 a
  rcases lt_trichotomy a 1 with ha | ha | ha
  · rw [h₀ ha] at h
    exact absurd h (by norm_num)
  · exact ha
  · rw [h₂ ha] at h
    exact absurd h (by norm_num)

/-- x > 0，x ≠ 1 で，曲線 y = f(x) は直線 y = x - 1 より上にある。 -/
theorem g_lt_f {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : g 1 x < f x := by
  have h := lt_f_sub_g 1 hx (by simpa using hne)
  rw [sub_self, exp_zero, sub_self] at h
  linarith

/-- x > 0 で g(x) ≤ f(x)（等号は接点 x = 1）。 -/
theorem g_le_f {x : ℝ} (hx : 0 < x) : g 1 x ≤ f x := by
  rcases eq_or_ne x 1 with rfl | hne
  · rw [f_one, g]
    norm_num
  · exact (g_lt_f hx hne).le

/-- x > 0 の曲線 y = f(x) を，x ≤ 0 では y = 0 として延ばした関数。 -/
noncomputable def extend (x : ℝ) : ℝ := if 0 < x then f x else 0

/-- x > 0 では，延ばした関数は f(x)。 -/
theorem extend_of_pos {x : ℝ} (hx : 0 < x) : extend x = f x := ite_eq_left hx

/-- x ≤ 0 では，延ばした関数は 0。 -/
theorem extend_of_nonpos {x : ℝ} (hx : x ≤ 0) : extend x = 0 := ite_eq_right hx.not_gt

/-- x → +0 で f(x) → 0 なので，延ばした関数は連続。 -/
theorem continuous_extend : Continuous extend := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact continuousAt_const.congr
      (eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ (extend_of_nonpos (le_of_lt hy)).symm)
  · have hl : Tendsto extend (𝓝[≤] 0) (𝓝 0) := tendsto_const_nhds.congr'
      (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (extend_of_nonpos hy).symm)
    have hr : Tendsto extend (𝓝[>] 0) (𝓝 0) := tendsto_f_zero.congr'
      (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (extend_of_pos hy).symm)
    have h : Tendsto extend (𝓝 0) (𝓝 0) := nhdsLE_sup_nhdsGT (0 : ℝ) ▸ hl.sup hr
    rwa [ContinuousAt, extend_of_nonpos le_rfl]
  · exact (hasDerivAt_f hx).continuousAt.congr
      (eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ (extend_of_pos hy).symm)

/-- 延ばした関数も x ≠ 1 で直線 y = x - 1 より上にある。 -/
theorem g_lt_extend {x : ℝ} (hne : x ≠ 1) : g 1 x < extend x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [extend_of_nonpos hx, g]
    linarith
  · rw [extend_of_pos hx]
    exact g_lt_f hx hne

/-- 境界上にない点 (x, y) から左（d = -1）または右（d = 1）へ，直線 x = 1/e，x = 1 をまたがずに
進めるなら，曲線と直線 y = x - 1 との上下関係を保ったまま境界を横切らずに遠くへ行けるので，
その点を含む補集合の連結成分は有界でない。 -/
theorem not_isBounded_of_dir {x y d : ℝ} (hp : (x, y) ∉ boundary 1) (hd : |d| = 1)
    (hdir : ∀ t, 0 ≤ t → x + t * d ≠ 1 / exp 1 ∧ x + t * d ≠ 1 ∧ (0 < x + t * d → 0 < x)) :
    ¬ Bornology.IsBounded (connectedComponentIn (boundary 1)ᶜ (x, y)) := by
  have hw {t : ℝ} (ht : 0 ≤ t) := g_lt_extend (hdir t ht).2.1
  have hw₀ : 0 < extend x - g 1 x := by
    have := hw le_rfl
    rw [zero_mul, add_zero] at this
    linarith
  -- 2曲線の間を s : (1 - s) に分ける高さを保って進む
  set s := (y - g 1 x) / (extend x - g 1 x) with hs
  have hsw : s * (extend x - g 1 x) = y - g 1 x := div_mul_cancel₀ _ hw₀.ne'
  have hg : Continuous (g 1) := by unfold g; fun_prop
  have hv := continuous_extend
  refine NyushiMath.not_isBounded_connectedComponentIn_of_path
    (fun t ↦ (x + t * d, g 1 (x + t * d) + s * (extend (x + t * d) - g 1 (x + t * d))))
    ?_ ?_ (fun t ht hq ↦ ?_) (fun B ↦ ?_)
  · have hl : Continuous fun t : ℝ ↦ x + t * d := by fun_prop
    exact hl.prodMk ((hg.comp hl).add (continuous_const.mul ((hv.comp hl).sub (hg.comp hl))))
  · simp only [zero_mul, add_zero, hsw, add_sub_cancel]
  · have hwt := hw ht
    rcases hq with (⟨hpos, h⟩ | h) | h
    · -- 曲線上なら s = 1 となり，はじめの点も曲線上
      dsimp only at hpos h
      have hx := (hdir t ht).2.2 hpos
      rw [extend_of_pos hpos] at h hwt
      have hs₁ : s = 1 := by
        have : (s - 1) * (f (x + t * d) - g 1 (x + t * d)) = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_right (by linarith)
        linarith
      rw [hs₁, extend_of_pos hx] at hsw
      exact hp (Or.inl (Or.inl ⟨hx, by dsimp only; linarith⟩))
    · -- 直線 y = x - 1 上なら s = 0 となり，はじめの点もその直線上
      have h : s * (extend (x + t * d) - g 1 (x + t * d)) = 0 := by
        simp only [ℓ, mem_ofPred_eq] at h
        linarith
      have hs₀ := (mul_eq_zero.1 h).resolve_right (by linarith)
      rw [hs₀] at hsw
      exact hp (Or.inl (Or.inr (by simp only [ℓ, mem_ofPred_eq]; linarith)))
    · exact (hdir t ht).1 h
  · refine ⟨|B| + |x| + 1, by positivity, Or.inl ?_⟩
    have h₁ : |(|B| + |x| + 1) * d| = |B| + |x| + 1 := by
      rw [abs_mul, hd, mul_one, abs_of_pos (by positivity)]
    have h₂ := abs_sub (x + (|B| + |x| + 1) * d) x
    rw [add_sub_cancel_left, h₁] at h₂
    dsimp only
    linarith [le_abs_self B]

/-- 囲まれた部分は 1/e ≤ x ≤ 1 で直線 y = x - 1 の上，曲線 y = f(x) の下の部分。 -/
theorem region_eq :
    region 1 = {p | p.1 ∈ Icc (1 / exp 1) 1 ∧ p.2 ∈ Icc (g 1 p.1) (f p.1)} := by
  obtain ⟨he₀, he₁⟩ := inv_e_mem
  have hg : Continuous (g 1) := by unfold g; fun_prop
  refine NyushiMath.closure_enclosed_eq_between hg.continuousOn
    (continuousOn_f.mono fun x hx ↦ he₀.trans_le hx.1) he₁
    (fun x hx ↦ g_lt_f (he₀.trans hx.1) hx.2.ne) ?_ ?_ ?_
  · -- 1/e < x < 1，g(x) < y < f(x) の部分は境界と交わらない
    rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩ ((⟨-, h⟩ | h) | h)
    · exact h₂.ne h
    · exact h₁.ne' h
    · exact hx.1.ne' h
  · -- 1/e ≤ x ≤ 1，g(x) ≤ y ≤ f(x) で境界上にない点は，等号が成り立たない
    rintro ⟨x, y⟩ hx hy hq
    dsimp only at hx hy
    have hx₀ : 0 < x := he₀.trans_le hx.1
    have h₁ : g 1 x < y := lt_of_le_of_ne hy.1 fun h ↦ hq (Or.inl (Or.inr h.symm))
    have h₂ : y < f x := lt_of_le_of_ne hy.2 fun h ↦ hq (Or.inl (Or.inl ⟨hx₀, h⟩))
    refine ⟨⟨lt_of_le_of_ne hx.1 fun h ↦ hq (Or.inr h.symm), lt_of_le_of_ne hx.2 ?_⟩, h₁, h₂⟩
    rintro rfl
    rw [f_one] at h₂
    rw [g] at h₁
    linarith
  · -- その外の点を含む連結成分は有界でない
    rintro ⟨x, y⟩ hq hnR
    have hxe : x ≠ 1 / exp 1 := fun h ↦ hq (Or.inr h)
    rcases lt_or_gt_of_ne hxe with hx | hx
    · -- x < 1/e なら左へ
      exact not_isBounded_of_dir hq (d := -1) (by simp) fun t ht ↦
        ⟨by linarith, by linarith, fun h ↦ by linarith⟩
    rcases lt_or_ge 1 x with hx₁ | hx₁
    · -- x > 1 なら右へ
      exact not_isBounded_of_dir hq (d := 1) (by simp) fun t ht ↦
        ⟨by linarith, by linarith, fun _ ↦ by linarith⟩
    -- 1/e < x ≤ 1 なら，曲線より上の点は上へ，直線 y = x - 1 より下の点は下へ
    have hx₀ : 0 < x := he₀.trans hx
    have hle := g_le_f hx₀
    rcases lt_or_ge (f x) y with hy | hy
    · refine NyushiMath.not_isBounded_connectedComponentIn_of_above ?_
      rintro ⟨x', y'⟩ ((⟨-, h⟩ | h) | h) rfl
      · exact h.trans_lt hy
      · exact (h.trans_le hle).trans_lt hy
      · exact absurd h hxe
    rcases lt_or_ge y (g 1 x) with hy' | hy'
    · refine NyushiMath.not_isBounded_connectedComponentIn_of_below ?_
      rintro ⟨x', y'⟩ ((⟨-, h⟩ | h) | h) rfl
      · exact (hy'.trans_le hle).trans_eq h.symm
      · exact hy'.trans_eq h.symm
      · exact absurd h hxe
    have h₁ : g 1 x < y := lt_of_le_of_ne hy' fun h ↦ hq (Or.inl (Or.inr h.symm))
    have h₂ : y < f x := lt_of_le_of_ne hy fun h ↦ hq (Or.inl (Or.inl ⟨hx₀, h⟩))
    refine absurd ⟨⟨hx, lt_of_le_of_ne hx₁ ?_⟩, h₁, h₂⟩ hnR
    rintro rfl
    rw [f_one] at h₂
    rw [g] at h₁
    linarith

/-- 立体は，y 軸からの距離 r = √(x² + z²) が 1/e ≤ r ≤ 1 で g(r) ≤ y ≤ f(r) である点 (x, y, z)
全体。 -/
theorem solid_eq : solid 1 = {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc (1 / exp 1) 1 ∧
    q.2.1 ∈ Icc (g 1 √(q.1 ^ 2 + q.2.2 ^ 2)) (f √(q.1 ^ 2 + q.2.2 ^ 2))} := by
  ext q
  rw [solid, NyushiMath.mem_solid_of_revolution_y_iff, region_eq]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨t, h, hr⟩
    rw [hr, sqrt_sq (inv_e_mem.1.le.trans h.1.1)]
    exact h
  · intro h
    exact ⟨_, h, (sq_sqrt (by positivity)).symm⟩

/-- 曲線 y = f(x) の 1/e ≤ x ≤ 1 の部分（-1/e ≤ y ≤ 0）を x について解いた x = F(y)：
F は f の逆関数で，連続。 -/
theorem exists_inverse_f : ∃ F : ℝ → ℝ, ContinuousOn F (Icc (-(1 / exp 1)) 0) ∧
    (∀ y ∈ Icc (-(1 / exp 1)) 0, F y ∈ Icc (1 / exp 1) 1 ∧ f (F y) = y) ∧
    ∀ x ∈ Icc (1 / exp 1) 1, F (f x) = x := by
  have hmono : StrictMonoOn f (Icc (1 / exp 1) 1) := strictMonoOn_f.mono fun x hx ↦ hx.1
  have hf : ContinuousOn f (Icc (1 / exp 1) 1) :=
    continuousOn_f.mono fun x hx ↦ inv_e_mem.1.trans_le hx.1
  obtain ⟨F, hF, hleft, hright⟩ := NyushiMath.exists_inverse hmono.injOn
  have himage : f '' Icc (1 / exp 1) 1 = Icc (-(1 / exp 1)) 0 := by
    rw [hf.image_Icc_of_monotoneOn inv_e_mem.2.le hmono.monotoneOn, f_inv_e, f_one]
  have hcont := NyushiMath.continuousOn_inverse ordConnected_Icc hf (.inl hmono) hleft
  rw [himage] at hF hright hcont
  exact ⟨F, hcont, fun y hy ↦ ⟨hF hy, hright hy⟩, hleft⟩

/-- 立体の高さ y での断面は円環：1/e - 1 ≤ y ≤ 0 で，外半径は y + 1（直線 y = x - 1），内半径は
y ≤ -1/e なら 1/e（直線 x = 1/e），y ≥ -1/e なら F(y)（曲線 y = f(x)）。
2つの場合の内半径をまとめて F(max(y, -1/e)) と書く。 -/
theorem mem_iff_washer {F : ℝ → ℝ}
    (hF : ∀ y ∈ Icc (-(1 / exp 1)) 0, F y ∈ Icc (1 / exp 1) 1 ∧ f (F y) = y)
    {r y : ℝ} (hr : 0 ≤ r) :
    (r ∈ Icc (1 / exp 1) 1 ∧ y ∈ Icc (g 1 r) (f r)) ↔
      (y ∈ Icc (1 / exp 1 - 1) 0 ∧ F (max y (-(1 / exp 1))) ^ 2 ≤ r ^ 2 ∧
        r ^ 2 ≤ (y + 1) ^ 2) := by
  obtain ⟨he₀, he₁⟩ := inv_e_mem
  have hmem (hy : y ≤ 0) : max y (-(1 / exp 1)) ∈ Icc (-(1 / exp 1)) 0 :=
    ⟨le_max_right _ _, max_le hy (by linarith)⟩
  constructor
  · rintro ⟨hr', hy₁, hy₂⟩
    rw [g] at hy₁
    have hfr₁ : f r ≤ 0 := f_one ▸ strictMonoOn_f.monotoneOn hr'.1 he₁.le hr'.2
    have hfr₀ : -(1 / exp 1) ≤ f r :=
      f_inv_e ▸ strictMonoOn_f.monotoneOn (mem_Ici.2 le_rfl) hr'.1 hr'.1
    have hy : y ≤ 0 := hy₂.trans hfr₁
    obtain ⟨hG, hfG⟩ := hF _ (hmem hy)
    refine ⟨⟨by linarith [hr'.1], hy⟩, ?_, by gcongr; linarith⟩
    have : F (max y (-(1 / exp 1))) ≤ r := by
      rw [← strictMonoOn_f.le_iff_le hG.1 hr'.1, hfG]
      exact max_le hy₂ hfr₀
    have := he₀.le.trans hG.1
    gcongr
  · rintro ⟨⟨hy₁, hy₀⟩, h₁, h₂⟩
    obtain ⟨hG, hfG⟩ := hF _ (hmem hy₀)
    have h₁ := le_of_sq_le_sq h₁ hr
    have h₂ := le_of_sq_le_sq h₂ (by linarith)
    have hr' : 1 / exp 1 ≤ r := hG.1.trans h₁
    refine ⟨⟨hr', by linarith⟩, by rw [g]; linarith, ?_⟩
    calc y ≤ max y (-(1 / exp 1)) := le_max_left _ _
      _ = f (F (max y (-(1 / exp 1)))) := hfG.symm
      _ ≤ f r := strictMonoOn_f.monotoneOn hG.1 hr' h₁

/-- 断面積を積分して V = V₁ - V₂ - V₃。V₁ = π∫_{1/e-1}^0 (y + 1)² dy は直線 y = x - 1 と
x 軸，y 軸，直線 y = 1/e - 1 で囲まれた部分，V₂ = π∫_{1/e-1}^{-1/e} (1/e)² dy は長方形，
V₃ = π∫_{-1/e}^0 F(y)² dy は曲線 y = f(x)（1/e ≤ x ≤ 1）と直線 y = -1/e，x 軸，y 軸で囲まれた部分を
それぞれ y 軸の周りに1回転した立体の体積。 -/
theorem volume_solid_eq {F : ℝ → ℝ} (hFc : ContinuousOn F (Icc (-(1 / exp 1)) 0))
    (hF : ∀ y ∈ Icc (-(1 / exp 1)) 0, F y ∈ Icc (1 / exp 1) 1 ∧ f (F y) = y) :
    (volume (solid 1)).toReal =
      π * (∫ y in (1 / exp 1 - 1)..0, (y + 1) ^ 2) -
        π * (∫ _ in (1 / exp 1 - 1)..(-(1 / exp 1)), (1 / exp 1) ^ 2) -
        π * ∫ y in (-(1 / exp 1))..0, F y ^ 2 := by
  obtain ⟨he₀, he₁⟩ := inv_e_mem
  -- e > 2 より 1/e - 1 < -1/e
  have he₂ : 1 / exp 1 - 1 ≤ -(1 / exp 1) := by
    have : 1 / exp 1 ≤ 1 / 2 := by
      gcongr
      exact exp_one_gt_two.le
    linarith
  have hwasher : solid 1 = {q | q.2.1 ∈ Icc (1 / exp 1 - 1) 0 ∧
      F (max q.2.1 (-(1 / exp 1))) ^ 2 ≤ q.1 ^ 2 + q.2.2 ^ 2 ∧
        q.1 ^ 2 + q.2.2 ^ 2 ≤ (q.2.1 + 1) ^ 2} := by
    rw [solid_eq]
    ext ⟨X, Y, Z⟩
    have h := mem_iff_washer hF (y := Y) (sqrt_nonneg (X ^ 2 + Z ^ 2))
    rwa [sq_sqrt (by positivity)] at h
  have hmem {y : ℝ} (hy : y ≤ 0) : max y (-(1 / exp 1)) ∈ Icc (-(1 / exp 1)) 0 :=
    ⟨le_max_right _ _, max_le hy (by linarith)⟩
  have hGc : ContinuousOn (fun y ↦ F (max y (-(1 / exp 1)))) (Icc (1 / exp 1 - 1) 0) :=
    hFc.comp (by fun_prop) fun y hy ↦ hmem hy.2
  have hle (y : ℝ) (hy : y ∈ Icc (1 / exp 1 - 1) 0) : F (max y (-(1 / exp 1))) ≤ y + 1 := by
    rcases le_total y (-(1 / exp 1)) with h | h
    · have hFe := (hF _ (hmem hy.2)).2
      have hG := (hF _ (hmem hy.2)).1.1
      rw [max_eq_right h] at hFe hG ⊢
      have : F (-(1 / exp 1)) = 1 / exp 1 :=
        strictMonoOn_f.injOn hG (mem_Ici.2 le_rfl) (hFe.trans f_inv_e.symm)
      linarith [hy.1]
    · rw [max_eq_left h]
      obtain ⟨hG, hfG⟩ := hF y ⟨h, hy.2⟩
      have := g_le_f (he₀.trans_le hG.1)
      rw [hfG, g] at this
      linarith
  have hGi : ContinuousOn (fun y ↦ F (max y (-(1 / exp 1))) ^ 2) (Icc (1 / exp 1 - 1) 0) :=
    hGc.pow 2
  have hi₁ : IntervalIntegrable (fun y ↦ F (max y (-(1 / exp 1))) ^ 2) volume
      (1 / exp 1 - 1) (-(1 / exp 1)) :=
    (hGi.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc he₂
  have hi₂ : IntervalIntegrable (fun y ↦ F (max y (-(1 / exp 1))) ^ 2) volume
      (-(1 / exp 1)) 0 :=
    (hGi.mono (Icc_subset_Icc_left he₂)).intervalIntegrable_of_Icc (by linarith)
  have hv₂ : ∫ y in (1 / exp 1 - 1)..(-(1 / exp 1)), F (max y (-(1 / exp 1))) ^ 2 =
      ∫ _ in (1 / exp 1 - 1)..(-(1 / exp 1)), (1 / exp 1) ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le he₂] at hy
    obtain ⟨hG, hfG⟩ := hF _ (hmem (by linarith [hy.2] : y ≤ 0))
    rw [max_eq_right hy.2] at hG hfG ⊢
    rw [strictMonoOn_f.injOn hG.1 (mem_Ici.2 le_rfl) (hfG.trans f_inv_e.symm)]
  have hv₃ : ∫ y in (-(1 / exp 1))..0, F (max y (-(1 / exp 1))) ^ 2 =
      ∫ y in (-(1 / exp 1))..0, F y ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith)] at hy
    rw [max_eq_left hy.1]
  rw [hwasher, NyushiMath.volume_solid_of_revolution_y (f := fun y ↦ y + 1) (by fun_prop) hGc
      (by linarith) (fun y hy ↦ he₀.le.trans (hF _ (hmem hy.2)).1.1) hle,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y : ℝ ↦ (y + 1) ^ 2).intervalIntegrable _ _)
      (hi₁.trans hi₂), ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hv₂, hv₃]
  ring

/-- V₁ の計算：∫_{1/e-1}^0 (y + 1)² dy = (1 - 1/e³)/3。 -/
theorem integral_line :
    ∫ y in (1 / exp 1 - 1)..0, (y + 1) ^ 2 = (1 - (1 / exp 1) ^ 3) / 3 := by
  rw [intervalIntegral.integral_comp_add_right (fun y ↦ y ^ 2) 1, integral_pow]
  norm_num

/-- x² log x は 1/e ≤ x ≤ 1 で積分可能（連続）。 -/
theorem intervalIntegrable_sq_mul_log :
    IntervalIntegrable (fun x ↦ x ^ 2 * log x) volume (1 / exp 1) 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc inv_e_mem.2.le fun x hx ↦ ?_
  have hx₀ : x ≠ 0 := (inv_e_mem.1.trans_le hx.1).ne'
  exact ((continuousAt_id.pow 2).mul (continuousAt_log hx₀)).continuousWithinAt

/-- 部分積分：∫_{1/e}^1 x² log x dx = [x³ log x/3]_{1/e}^1 - ∫_{1/e}^1 x²/3 dx = 4/(9e³) - 1/9。 -/
theorem integral_sq_mul_log :
    ∫ x in (1 / exp 1)..1, x ^ 2 * log x = 4 / 9 * (1 / exp 1) ^ 3 - 1 / 9 := by
  have hpos {x : ℝ} (hx : x ∈ uIcc (1 / exp 1) 1) : 0 < x := by
    rw [uIcc_of_le inv_e_mem.2.le] at hx
    exact inv_e_mem.1.trans_le hx.1
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1 / exp 1) (b := 1)
    (u := log) (u' := fun x ↦ x⁻¹) (v := fun x ↦ x ^ 3 / 3) (v' := fun x ↦ x ^ 2)
    (fun x hx ↦ hasDerivAt_log (hpos hx).ne')
    (fun x _ ↦ by simpa using (hasDerivAt_pow 3 x).div_const 3)
    (ContinuousOn.intervalIntegrable fun x hx ↦
      (continuousAt_inv₀ (hpos hx).ne').continuousWithinAt)
    ((continuous_pow 2).intervalIntegrable _ _)
  have h' : ∫ x in (1 / exp 1)..1, x⁻¹ * (x ^ 3 / 3) = ∫ x in (1 / exp 1)..1, x ^ 2 / 3 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have := (hpos hx).ne'
    field_simp
  simp_rw [mul_comm _ (log _)]
  rw [h, h', intervalIntegral.integral_div, integral_pow, log_one, log_inv_e]
  ring

/-- V₃ の計算：y = f(x)（dy = (log x + 1) dx）と置換して
∫_{-1/e}^0 F(y)² dy = ∫_{1/e}^1 x²(log x + 1) dx = 2/9 + 1/(9e³)。 -/
theorem integral_curve {F : ℝ → ℝ} (hFc : ContinuousOn F (Icc (-(1 / exp 1)) 0))
    (hFf : ∀ x ∈ Icc (1 / exp 1) 1, F (f x) = x) :
    ∫ y in (-(1 / exp 1))..0, F y ^ 2 = 2 / 9 + 1 / 9 * (1 / exp 1) ^ 3 := by
  obtain ⟨he₀, he₁⟩ := inv_e_mem
  have hf : ContinuousOn f (Icc (1 / exp 1) 1) :=
    continuousOn_f.mono fun x hx ↦ he₀.trans_le hx.1
  have hlog : ContinuousOn log (Icc (1 / exp 1) 1) := fun x hx ↦
    (continuousAt_log (he₀.trans_le hx.1).ne').continuousWithinAt
  have himage : f '' Icc (1 / exp 1) 1 = Icc (-(1 / exp 1)) 0 := by
    rw [hf.image_Icc_of_monotoneOn he₁.le (strictMonoOn_f.monotoneOn.mono fun x hx ↦ hx.1),
      f_inv_e, f_one]
  have h := intervalIntegral.integral_comp_mul_deriv' (a := 1 / exp 1) (b := 1) (f := f)
    (f' := fun x ↦ log x + 1) (g := fun y ↦ F y ^ 2)
    (fun x hx ↦ hasDerivAt_f (by rw [uIcc_of_le he₁.le] at hx; exact he₀.trans_le hx.1))
    (by rw [uIcc_of_le he₁.le]; exact hlog.add continuousOn_const)
    (by rw [uIcc_of_le he₁.le, himage]; exact hFc.pow 2)
  rw [f_inv_e, f_one] at h
  rw [← h]
  have h' : ∫ x in (1 / exp 1)..1, ((fun y ↦ F y ^ 2) ∘ f) x * (log x + 1) =
      ∫ x in (1 / exp 1)..1, (x ^ 2 * log x + x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le he₁.le] at hx
    simp only [Function.comp_apply, hFf x hx]
    ring
  rw [h', intervalIntegral.integral_add
    intervalIntegrable_sq_mul_log
    ((continuous_pow 2).intervalIntegrable _ _), integral_sq_mul_log, integral_pow]
  ring

/-- (3) 曲線 y = f(x) と直線 y = g(x) の共有点の個数が 1 個のとき，曲線 y = f(x)，直線 y = g(x)，
直線 x = 1/e で囲まれた部分を y 軸の周りに1回転させてできる立体の体積は
π(1/9 - 1/e² + 14/(9e³))。 -/
theorem part3 (a : ℝ) (h : (C ∩ ℓ a).encard = 1) :
    (volume (solid a)).toReal = π * (1 / 9 - 1 / exp 1 ^ 2 + 14 / (9 * exp 1 ^ 3)) := by
  obtain rfl := eq_one_of_encard h
  obtain ⟨F, hFc, hF, hFf⟩ := exists_inverse_f
  rw [volume_solid_eq hFc hF, integral_line, intervalIntegral.integral_const,
    integral_curve hFc hFf, smul_eq_mul]
  field_simp
  ring

namespace Alt.Separation

/-- 定数 a を分離する：x > 0 で f(x) = g(x) は log x + 1/x = a と同値。 -/
theorem f_sub_g_eq_zero_iff (a : ℝ) {x : ℝ} (hx : 0 < x) :
    f x - g a x = 0 ↔ log x + 1 / x = a := by
  have h : f x - g a x = x * (log x + 1 / x - a) := by
    rw [f, g]
    field_simp
    ring
  rw [h, mul_eq_zero, or_iff_right hx.ne', sub_eq_zero]

/-- k(x) = log x + 1/x について k'(x) = 1/x - 1/x² = (x - 1)/x²（x > 0）。 -/
theorem hasDerivAt_k {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ log x + 1 / x) ((x - 1) / x ^ 2) x := by
  have h := (hasDerivAt_log hx.ne').add (hasDerivAt_inv hx.ne')
  simp only [one_div]
  convert h using 1
  field_simp
  ring

/-- k(x) = log x + 1/x は x > 0 で連続。 -/
theorem continuousOn_k : ContinuousOn (fun x ↦ log x + 1 / x) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_k hx).continuousAt.continuousWithinAt

/-- k(x) = log x + 1/x は 0 < x ≤ 1 で減少する。 -/
theorem strictAntiOn_k : StrictAntiOn (fun x ↦ log x + 1 / x) (Ioi 0 ∩ Iic 1) := by
  rw [Ioi_inter_Iic]
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (continuousOn_k.mono fun x hx ↦ hx.1)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_k hx.1).deriv]
  exact div_neg_of_neg_of_pos (by linarith [hx.2]) (pow_pos hx.1 2)

/-- k(x) = log x + 1/x は x ≥ 1 で増加する。 -/
theorem strictMonoOn_k : StrictMonoOn (fun x ↦ log x + 1 / x) (Ioi 0 ∩ Ici 1) := by
  rw [inter_eq_right.2 fun x hx ↦ one_pos.trans_le hx]
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuousOn_k.mono fun x hx ↦ one_pos.trans_le hx) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx₀ : 0 < x := one_pos.trans hx
  rw [(hasDerivAt_k hx₀).deriv]
  exact div_pos (sub_pos.2 hx) (pow_pos hx₀ 2)

/-- x → +0 で k(x) = (x log x + 1)/x → ∞。 -/
theorem tendsto_k_zero : Tendsto (fun x ↦ log x + 1 / x) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun x ↦ (f x + 1) * x⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_f_zero.add_const 1).pos_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx₀ : x ≠ 0 := ne_of_gt hx
  rw [f]
  field_simp

/-- x → ∞ で k(x) = log x + 1/x → ∞。 -/
theorem tendsto_k_atTop : Tendsto (fun x ↦ log x + 1 / x) atTop atTop := by
  simp only [one_div]
  exact tendsto_log_atTop.atTop_add tendsto_inv_atTop_zero

/-- (2) 別解（定数分離）：曲線 y = f(x) と直線 y = g(x) の共有点の個数は，a < 1 のとき 0 個，
a = 1 のとき 1 個，a > 1 のとき 2 個。 -/
theorem part2 (a : ℝ) :
    (a < 1 → (C ∩ ℓ a).encard = 0) ∧ (a = 1 → (C ∩ ℓ a).encard = 1) ∧
      (1 < a → (C ∩ ℓ a).encard = 2) := by
  -- 共有点の個数は，曲線 y = log x + 1/x と直線 y = a の共有点の個数に等しい
  have hset : {x ∈ Ioi 0 | f x - g a x = 0} = {x ∈ Ioi 0 | log x + 1 / x = a} := by
    ext x
    exact and_congr_right fun hx ↦ f_sub_g_eq_zero_iff a hx
  have h₁ : log 1 + 1 / 1 = (1 : ℝ) := by rw [log_one]; norm_num
  rw [encard_inter, hset]
  refine ⟨fun ha ↦ ?_, ?_, fun ha ↦ ?_⟩
  · rw [encard_eq_zero]
    refine eq_empty_of_forall_notMem fun x ⟨hx, h⟩ ↦ ?_
    rcases eq_or_ne x 1 with rfl | hne
    · linarith
    · have := NyushiMath.lt_of_strictAntiOn_of_strictMonoOn strictAntiOn_k strictMonoOn_k
        one_pos hx hne
      linarith
  · rintro rfl
    have h := NyushiMath.sep_eq_singleton_of_strictAntiOn_of_strictMonoOn strictAntiOn_k
      strictMonoOn_k one_pos
    rw [h₁] at h
    rw [h, encard_singleton]
  · obtain ⟨u, hku, hu⟩ := ((tendsto_k_zero.eventually_gt_atTop a).and
      (Ioo_mem_nhdsGT one_pos)).exists
    obtain ⟨v, hkv, hv⟩ := ((tendsto_k_atTop.eventually_gt_atTop a).and
      (eventually_gt_atTop 1)).exists
    obtain ⟨x₁, x₂, hx₁, hx₂, h⟩ := NyushiMath.eq_pair_of_strictAntiOn_of_strictMonoOn
      ordConnected_Ioi strictAntiOn_k strictMonoOn_k continuousOn_k one_pos
      (by linarith) hu.1 hu.2 hku (one_pos.trans hv) hv hkv
    rw [h, encard_pair (hx₁.trans hx₂).ne]

end Alt.Separation

namespace Alt.Shell

/-- バウムクーヘン積分の計算：∫_{1/e}^1 x(f(x) - g(x)) dx = ∫_{1/e}^1 (x² log x - x² + x) dx
= 1/18 - 1/(2e²) + 7/(9e³)。 -/
theorem integral_shell : ∫ x in (1 / exp 1)..1, x * (f x - g 1 x) =
    1 / 18 - 1 / 2 * (1 / exp 1) ^ 2 + 7 / 9 * (1 / exp 1) ^ 3 := by
  have h : (fun x ↦ x * (f x - g 1 x)) = fun x ↦ x ^ 2 * log x - (x ^ 2 - x) := by
    funext x
    rw [f, g]
    ring
  rw [h, intervalIntegral.integral_sub
      intervalIntegrable_sq_mul_log
      ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 - x).intervalIntegrable _ _),
    intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _), integral_sq_mul_log, integral_pow, integral_id]
  ring

/-- (3) 別解（バウムクーヘン積分）：曲線 y = f(x) と直線 y = g(x) の共有点の個数が 1 個のとき，
曲線 y = f(x)，直線 y = g(x)，直線 x = 1/e で囲まれた部分を y 軸の周りに1回転させてできる立体の
体積は π(1/9 - 1/e² + 14/(9e³))。 -/
theorem part3 (a : ℝ) (h : (C ∩ ℓ a).encard = 1) :
    (volume (solid a)).toReal = π * (1 / 9 - 1 / exp 1 ^ 2 + 14 / (9 * exp 1 ^ 3)) := by
  obtain rfl := eq_one_of_encard h
  obtain ⟨he₀, he₁⟩ := inv_e_mem
  rw [solid_eq, NyushiMath.volume_shell (continuousOn_f.mono fun x hx ↦ he₀.trans_le hx.1)
    (by unfold g; fun_prop) he₀.le he₁.le fun x hx ↦ g_le_f (he₀.trans_le hx.1), integral_shell]
  field_simp
  ring

end Alt.Shell

end NyushiMath.Waseda.Y2026.SciEng.Problem05
