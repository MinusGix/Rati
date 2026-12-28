/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SummableTolerance

/-!
# Recovering a short list deterministically

The list may keep changing. The requirement is to include the true
answer. The threshold for this task agrees with the threshold obtained
by guessing uniformly from the list.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A} {m N : ℕ}
  {g r : ℕ → ℝ}

/-- A deterministic report on every finite prefix, including the empty one. -/
abbrev Reports (E A : Type*) := ∀ n : ℕ, (Fin n → E) → A

theorem Exhaustible.lists (h : Exhaustible K f m) (hr : Tendsto r atTop (𝓝 0)) :
    ∃ S : ℕ → ProbDist E ℝ → Finset A, (∀ n q, (S n q).card ≤ m) ∧
      ∀ θ, ∀ᶠ n in atTop, ∀ q : ProbDist E ℝ,
        dist q.prob (K θ).prob < r n → f θ ∈ S n q := by
  let X := {S : ProbDist E ℝ → Finset A // ∀ q, (S q).card ≤ m}
  let P (n : ℕ) (S : X) θ := ∀ q : ProbDist E ℝ,
    dist q.prob (K θ).prob < r n → f θ ∈ S.val q
  have hu (s : Set Θ) (hf : FiniteOverlap (submodel K s) (f ∘ Subtype.val) m) :
      ∀ᶠ n in atTop, ∃ S : X, ∀ θ ∈ s, P n S θ := by
    obtain ⟨d,hd,S,hc,hs⟩ := hf.neighborhood
    filter_upwards [hr.eventually_le_const hd.1] with n hn
    exact ⟨⟨S,hc⟩,fun θ hθ q hq => hs q ⟨θ,hθ⟩ (hq.trans_le hn)⟩
  obtain ⟨S,hS⟩ := h.diagonal (X := fun _ => X) (fun _ => ⟨fun _ => ∅,by simp⟩) P hu
  exact ⟨fun n => (S n).val,fun n => (S n).property,hS⟩

/-- A single deterministic list procedure for the chosen exponent.
It reads only empirical frequencies at positive sample sizes. -/
theorem Beats.weighted_lists (h : Beats K f m) (hinf : Tendsto g atTop atTop)
    (hsub : Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ L : Reports E (Finset A), (∀ n w, (L n w).card ≤ m) ∧
      ∀ θ, WeightedErrors g fun n => ((K θ).iid n).chance (fun w => f θ ∉ L n w) := by
  obtain ⟨u,hu,hs,hw⟩ := summable_exponent E hinf hsub
  obtain ⟨r,hr,hg⟩ := choose_tolerance hu hs E
  obtain ⟨S,hc,hS⟩ := h.closedLists.exhaustible.lists hr
  let L : Reports E (Finset A) := fun n w =>
    if hn : n = 0 then ∅ else
      let : NeZero n := ⟨hn⟩
      S n (ProbDist.empirical w)
  refine ⟨L,?_,fun θ => WeightedErrors.mono (ε := rate E u) hw
    (fun n => ProbDist.chance_nonneg _ _) ?_⟩
  · intro n w
    unfold L
    split
    · simp
    exact hc n _
  filter_upwards [eventually_gt_atTop 0,hg,hS θ] with n hn hgr ht
  let : NeZero n := ⟨hn.ne'⟩
  rw [← hgr.2]
  apply le_trans _ ((K θ).empirical_tail n hgr.1)
  apply ProbDist.chance_mono
  intro w hw'
  exact le_of_not_gt fun hl => hw' (by simpa only [L,dite_eq_right hn.ne'] using ht _ hl)

/-- The reciprocal loss from guessing on a list. -/
theorem Rule.guess_bound (L : (Fin N → E) → Finset A)
    (h : ∀ w, (L w).card ≤ m) (p : ProbDist E ℝ) (a : A) :
    (p.iid N).chance (fun w => a ∈ L w) ≤ m * (Rule.guess L).response p.prob a := by
  classical
  rw [Rule.response_eq,← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro w
  by_cases ha : a ∈ L w
  · simp only [Rule.guess,ite_eq_left ha,← div_eq_mul_inv]
    exact (one_le_div (Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨_,ha⟩))).mpr (Nat.cast_le.mpr (h w))
  simp [Rule.guess,ha]

end Rati.Learning.Classification
