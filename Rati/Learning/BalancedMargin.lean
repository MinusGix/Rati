/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryRule

/-!
# Equal and opposite payoff gaps in a finite panel

Take a pair with equal stakes on opposite sides of indifference.
The largest such stake under a discrimination budget of two gives
a universal comparison for binary regret. The statistic is zero
when no pair with positive stake exists.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
    [TopologicalSpace W] {M : Mixtures W} {a : ℝ}

def margins (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (g : W → ℝ) :=
  insert 0 ((fun z : W × W => g z.1) ''
    {z | separation N p z.1 z.2 ≤ 2 ∧ g z.1 = -g z.2})

/-- The largest equal and opposite payoff gaps at discrimination
at most two. Zero also covers a menu with a single dominant action. -/
def balancedMargin (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (g : W → ℝ) :=
  sSup (margins N p g)

omit [Fintype I] in
theorem AffineLaws.counts_mix (ha : AffineLaws M p) (N : I → ℕ) (x y : W)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    counts N p (M.mix x y t) = (1-t) • counts N p x + t • counts N p y := by
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, counts, ha j.1 j.2 x y t ht]
  ring

theorem AffineLaws.symmetric_mix (ha : AffineLaws M p) (N : I → ℕ) (x y : W)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    separation N p (M.mix x y t) (M.mix y x t) = (1 - 2*t)^2 * separation N p x y := by
  rw [separation, ha.counts_mix _ _ _ ht, ha.counts_mix _ _ _ ht, distance_mix]
  rfl

variable [CompactSpace W]

theorem balanced_greatest (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    IsGreatest (margins N p g) (balancedMargin N p g) := by
  have hd : IsClosed {z : W × W | separation N p z.1 z.2 ≤ 2} :=
    distance_closed ((hp.counts_continuous N).comp continuous_fst)
      ((hp.counts_continuous N).comp continuous_snd)
      (fun _ => counts_nonneg _ _ _) (fun _ => counts_nonneg _ _ _) _
  have ht := isClosed_eq (hg.comp (continuous_fst (Y := W))) (hg.comp continuous_snd).neg
  have hk : IsCompact (margins N p g) :=
    ((hd.inter ht).isCompact.image (hg.comp continuous_fst)).insert 0
  obtain ⟨v, hv⟩ := hk.exists_isGreatest (show (margins N p g).Nonempty from ⟨0, Or.inl rfl⟩)
  rwa [balancedMargin, hv.csSup_eq]

theorem balanced_nonneg (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    0 ≤ balancedMargin N p g :=
  (balanced_greatest N hp hg).2 (Or.inl rfl)

theorem balanced_attained (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    balancedMargin N p g = 0 ∨ ∃ x y, separation N p x y ≤ 2 ∧
      g x = balancedMargin N p g ∧ g y = -balancedMargin N p g := by
  rcases (balanced_greatest N hp hg).1 with h | ⟨⟨x,y⟩, ⟨hd, he⟩, hh⟩
  · exact Or.inl h
  have hu : -g y = balancedMargin N p g := he.symm.trans hh
  exact Or.inr ⟨x, y, hd, hh, by rw [← hu, neg_neg]⟩

theorem balanced_le_iff (hp : ContinuousLaws p) (hg : Continuous g) :
    balancedMargin N p g ≤ a ↔ 0 ≤ a ∧
      ∀ x y, separation N p x y ≤ 2 → g x = -g y → g x ≤ a := by
  have h := balanced_greatest N hp hg
  refine ⟨fun he => ⟨(balanced_nonneg _ hp hg).trans he,
    fun x y hd hu => (h.2 (Or.inr ⟨(x,y), ⟨hd, hu⟩, rfl⟩)).trans he⟩, fun he => ?_⟩
  rcases h.1 with eq | ⟨⟨x,y⟩, ⟨hd, hu⟩, eq⟩
  · exact eq.trans_le he.1
  exact eq.symm.trans_le (he.2 x y hd hu)

theorem separated_slices (hp : ContinuousLaws p) (hg : Continuous g)
    (h : balancedMargin N p g < a) (hx : g x = a) (hy : g y = -a) : 2 ≤ separation N p x y := by
  by_contra! he
  exact h.not_ge ((balanced_greatest N hp hg).2 <| Or.inr
    ⟨(x,y), ⟨he.le, show g x = -g y by rw [hx, hy, neg_neg]⟩, hx⟩)

omit [CompactSpace W] [Fintype I] in
theorem gap_between (M : Mixtures W) (hg : Continuous g) (hx : g x ≤ a) (hy : a ≤ g y) :
    ∃ t ∈ Icc (0 : ℝ) 1, g (M.mix x y t) = a :=
  intermediate_value_Icc zero_le_one (hg.comp (M.line x y)).continuousOn
    (by simpa only [mem_Icc, Function.comp_apply, M.left, M.right] using And.intro hx hy)

theorem opposition_le_balanced [Nonempty W] (N : I → ℕ) (hp : ContinuousLaws p)
    (ha : AffineLaws M p) (hg : Continuous g) (hm : M.Affine g) :
    opposition N p g ≤ balancedMargin N p g := by
  obtain ⟨u, v, h, he⟩ := opposition_attained N hp hg
  rw [he, stake]
  refine max_le (balanced_nonneg _ hp hg) ?_
  let r := min (g u) (-g v)
  by_cases hr : 0 < r
  · have h₁ : r ≤ g u := min_le_left _ _
    have h₂ : r ≤ -g v := min_le_right _ _
    obtain ⟨x, y, hx, hy, hd⟩ := opposed_levels N ha hg hm hr h₁ (le_neg.mpr h₂)
    have hx' : 0 < g u - g v := by linarith only [hr, h₁, h₂]
    have hl : separation N p x y ≤ 2 := by
      refine le_of_mul_le_mul_right (hd.trans ?_) hx'
      linarith only [mul_le_mul_of_nonneg_left h hr.le, h₁, h₂, hr]
    exact (balanced_greatest N hp hg).2 <| Or.inr
      ⟨(x, y), ⟨hl, by rw [hx, hy, neg_neg]⟩, hx⟩
  exact (not_lt.mp hr).trans (balanced_nonneg _ hp hg)

theorem balanced_le_opposition [Nonempty W] (N : I → ℕ) (hp : ContinuousLaws p)
    (ha : AffineLaws M p) (hg : Continuous g) (hm : M.Affine g) :
    balancedMargin N p g ≤ √2 * opposition N p g := by
  have ho := opposition_nonneg N hp hg
  refine (balanced_le_iff hp hg).mpr ⟨by positivity, fun x y hd he => ?_⟩
  let t := (2 - √2) / 4
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    unfold t
    constructor <;> nlinarith [Real.sqrt_nonneg 2]
  have hl : separation N p (M.mix x y t) (M.mix y x t) ≤ 1 := by
    rw [ha.symmetric_mix _ _ _ ht, show (1 - 2*t)^2 = 1 / 2 by unfold t; linarith only [hr]]
    linarith only [hd]
  have h := stake_le_opposition hp hg hl
  rw [stake, hm _ _ _ ht, hm _ _ _ ht, he] at h
  have hu : √2 / 2 * (-g y) ≤ opposition N p g := by
    refine (le_min ?_ ?_).trans ((le_max_right _ _).trans h)
    all_goals unfold t; exact le_of_eq (by ring)
  rw [he]
  exact le_trans (le_of_eq (show -g y = √2 * (√2 / 2 * (-g y)) by
    linarith only [congrArg (fun v => v * g y) hr]))
    (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))

/-- The observation law and the payoff difference must be affine.
A common additive term in the two payoffs can be arbitrary. -/
theorem balanced_rule [DecidableEq I] [Nonempty W] {u : W → Bool → ℝ}
    (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    ∃ d : Data N Y → Bool, IsThreshold N d ∧
      ∀ x, (joint N p x).expect (fun w => actionRegret u x (d w)) ≤
        balancedMargin N p (payoffGap u true false) := by
  refine finite_loss_limit (P := IsThreshold N)
    (L := fun d x => (joint N p x).expect (fun w => actionRegret u x (d w))) fun t ht => ?_
  have ht' := (balanced_nonneg N hp hg).trans_lt ht
  refine binary_rule_of_bound N hp ha hg hm ht' le_rfl fun x y hx hy => ?_
  obtain ⟨v, w, hv, hw, hd⟩ := opposed_levels N ha hg hm ht' hx hy
  have hb := separated_slices hp hg ht hv hw
  have hn : 0 ≤ payoffGap u true false x - payoffGap u true false y := by
    linarith only [ht', hx, hy]
  linarith only [hd, mul_le_mul_of_nonneg_right hb hn]

end Rati.Learning.Experiments.Panels
