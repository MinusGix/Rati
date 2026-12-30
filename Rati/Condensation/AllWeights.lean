/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.RegretGap
import Rati.Condensation.RegretStars
import Rati.Condensation.RegretArchive

/-!
# When one statistical archive works for all weights

At any fixed tolerance, simultaneous attainability of the
coordinate floors for each source is equivalent to a single
table with logarithmic overhead. If this fails there is a
fixed source with linear regret even for randomized encoders.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Filter Topology

variable {E X D : Type} [Fintype E] [Fintype D]
    {x : Bool → E → X} {K : Channel E D ℝ} {t v : ℝ}

open Classical in
/-- The table and decoder precede the choice of source and weighting.
There is no restriction on the number of hidden refinements. -/
def AllWeights (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (n : ℕ) [NeZero n] (v : ℝ) :=
  ∃ (f : Sample E n → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
    (∀ u, f (f u) = f u ∧ counts n (f u) = counts n u) ∧
    ((Channel.ofDet f).comp (experiment E n)).BlackwellDominates (experiment E n) ∧
    ∀ {F : Type} [Fintype F] (ν : Law F) (p : F → E) {P : ProbDist E ℝ}, ν.mass p = P.prob →
      let y := words n (fun j => x j ∘ p)
      let z := f ∘ word n p
      Decodes y (raw y z) ∧
      (∀ e, tvDist (K (p e)) (R.comp ((ν.iid n).push_id.withIndex z) e) ≤ t) ∧
      Protects ((ν.iid n).push_id.withIndex z) (onStates K p) t ∧
      ∀ w : ProbDist (Option Bool) ℝ,
        let cost := n * weightedRate x K t w P
        w.expect (account (excesses (ν.iid n) y (raw y z))) ∈ Icc cost (cost + v)

variable [Nonempty D] {n : ℕ} [NeZero n]

omit [Nonempty D] in
theorem AllWeights.bound (b : AllWeights x K t n v) (P : ProbDist E ℝ) :
    floorPrice x K t P + (fun _ => v / n) ∈ profiles x K t P := by
  obtain ⟨A,_,τ,p,e⟩ := realize P
  obtain ⟨f,R,_,_,h⟩ := b
  obtain ⟨_,u,_,l⟩ := h τ p e
  let y := words n (fun j => x j ∘ p)
  let z := f ∘ word n p
  let r := account (excesses (τ.iid n) y (raw y z))
  have g : (fun i => r i / n) ∈ profiles x K t P := by
    rw [profiles_mass x K t τ p e]
    unfold r
    rw [raw_excesses]
    exact budgets_iff.mpr ⟨_,inferInstance,_,word_allocation (fun j => x j ∘ p)
      (τ.iid n).push_id z,R,u⟩
  have m : totalRegret x K t P n r ≤ n * (v / n) := by
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)),totalRegret_le]
    intro i
    have k := (l (dirac i)).2
    rw [expect_dirac] at k
    exact k
  intro G _ ρ z' k
  exact regret_profile_bound g m ρ z' k

theorem all_weights [Nonempty E] (a : 0 ≤ t)
    (l : ∀ P, floorPrice x K t P ∈ profiles x K t P) (n : ℕ) [NeZero n] :
    AllWeights x K t n (designFee (Fintype.card E) (Fintype.card D) n) := by
  obtain ⟨f,R,h⟩ := profile_table x K _ l n
  refine ⟨f,R,fun z => ⟨h.fixed z,h.counts_eq z⟩,h.reuse,?_⟩
  intro F _ ν p P e y z
  refine ⟨raw_decodes _ _,h.read ν p,h.protects a ν p,fun w => ?_⟩
  have m (Q) : w.expect (floorPrice x K t Q) = weightedRate x K t w Q := by
    obtain ⟨r,u,v⟩ := (least_rate x K a w Q).1
    exact ((w.expect_mono (floor_le_budget a u)).trans_eq v).antisymm
      ((least_rate x K a w Q).2 ⟨_,l Q,rfl⟩)
  rw [weighted_mass x K t w ν p e]
  refine ⟨weighted_lower h a w ν p,?_⟩
  rw [raw_excesses]
  exact h.weighted a m ν p

theorem all_weights_limit
    (b : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (_ : NeZero m) (u : ℝ),
      AllWeights x K t m u ∧ u ≤ m * ε) (P : ProbDist E ℝ) :
    floorPrice x K t P ∈ profiles x K t P := by
  apply profiles_of_approx
  intro ε l
  obtain ⟨m,_,u,c,d⟩ := b ε l
  refine profiles_relax (t := t) ?_ (le_add_of_nonneg_right l.le)
  exact profiles_mono (c.bound P) (add_le_add le_rfl fun _ =>
    (div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos m))).mpr d)

theorem all_weights_iff [Nonempty E] (a : 0 ≤ t) :
    (∀ (m : ℕ) [NeZero m],
      AllWeights x K t m (designFee (Fintype.card E) (Fintype.card D) m)) ↔
    ∀ P, floorPrice x K t P ∈ profiles x K t P := by
  refine ⟨fun h => all_weights_limit ?_,all_weights a⟩
  intro ε l
  obtain ⟨m,b,r⟩ := ((designOverhead_small (Fintype.card E) (Fintype.card D) l).and
    (eventually_gt_atTop 0)).exists
  have : NeZero m := ⟨r.ne'⟩
  have g : 0 ≤ fitting (Fintype.card E) m :=
    add_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos))
  exact ⟨m,inferInstance,_,h m,(le_add_of_nonneg_left g).trans b.le⟩

theorem all_weights_exact_iff [Nonempty E] :
    (∀ (m : ℕ) [NeZero m],
      AllWeights x K 0 m (designFee (Fintype.card E) (Fintype.card D) m)) ↔
    OutputStars x K := by
  rw [all_weights_iff le_rfl,outputStars_iff]
  refine forall_congr' fun P => ?_
  have b := regret_cap x K P 0
  simp only [show (fun _ : Option Bool => (0:ℝ)) = 0 from rfl,add_zero] at b
  exact b.trans ⟨fun l => l.antisymm (rate_bounds _ _).1,fun e => e.le⟩

end Rati.Condensation.TwoReader.Histogram
