/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityIntersection
import Rati.Condensation.ParityEighth

/-!
# Independent masks strictly improve the old value above the intersection

Two binary masks suffice. More generally, for each noise level any two
finite laws with sufficiently small atoms work. This includes identical
uniform laws of every sufficiently large size.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set TwoReader

variable {U V : Type} [Fintype U] [Fintype V]

def Wins (n : Noise) (μ : Law U) (ν : Law V) (u : U → Bool) (v : V → Bool) : Prop :=
  Decodes obs (raw obs (priority u v)) ∧
    worst (law n μ ν) obs (raw obs (priority u v)) < n.target

theorem wins_iff (n : Noise) (μ : Law U) (ν : Law V) (u : U → Bool) (v : V → Bool) :
    Wins n μ ν u v ↔ cost n.p (μ.mass u true) (ν.mass v true) < n.target := by
  rw [Wins, worst_eq, and_iff_right (raw_decodes _ _)]

theorem tied :
    ∃ (n : Noise) (μ ν : Law Bool), n.p = star.p ∧
      Decodes obs (raw obs (priority (id : Bool → Bool) (id : Bool → Bool))) ∧
      worst (law n μ ν) obs (raw obs (priority id id)) = n.target := by
  let n : Noise := ⟨star.p, by linarith [star.hp.1], by linarith [star.hp.2]⟩
  let μ := coin star.q (by linarith [star.hq.1]) (by linarith [star.hq.2])
  let ν := coin star.r (by linarith [star.hr.1]) (by linarith [star.hr.2])
  refine ⟨n, μ, ν, rfl, raw_decodes _ _, ?_⟩
  rw [worst_eq, μ.push_id, ν.push_id, target_eq n star.hp.2]
  change cost star.p star.q star.r = binEntropy star.p / 2
  rw [cost, star.costs.1, star.costs.2.1, star.costs.2.2, max_self, max_self]

variable (n : Noise)

/-- The two biases can differ. For the one-sided rule the right event is empty. -/
theorem binary (above : star.p < n.p) :
    ∃ (μ ν : Law Bool) (v : Bool → Bool), Wins n μ ν id v := by
  rcases le_total n.p 0.17 with hi | lo
  · let μ := coin star.q (by linarith [star.hq.1]) (by linarith [star.hq.2])
    let ν := coin star.r (by linarith [star.hr.1]) (by linarith [star.hr.2])
    refine ⟨μ,ν,id,(wins_iff _ _ _ _ _).mpr ?_⟩
    rw [μ.push_id, ν.push_id, target_eq n hi]
    exact star.improves above hi
  obtain ⟨m,h⟩ := exists_binary n lo
  refine ⟨m,m,fun _ => false,(wins_iff _ _ _ _ _).mpr ?_⟩
  have pos : 0 ≤ side n.p (m.mass id true) := by
    rw [← flag_right n m m id]
    exact sub_nonneg.mpr ((law n m m).H_mono fun _ _ e => congrArg Prod.snd e)
  rw [show m.mass (fun _ => false) true = 0 by simp [Law.mass]]
  simpa only [cost, joint, left, entropy, second, mul_zero, zero_div, binEntropy_zero,
    add_zero, negMulLog_zero, sub_zero, ← binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    max_eq_right pos, Masks.cost] using (improves_iff n m m id).mp h

private theorem approximate (μ : Law U) {ε t : ℝ} (pos : 0 < ε) (small : ∀ i, μ.p i < ε)
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ u : U → Bool, |μ.mass u true - t| < ε := by
  classical
  have pick (s : Finset U) (enough : t ≤ ∑ i ∈ s, μ.p i) :
      ∃ a : Finset U, |(∑ i ∈ a, μ.p i) - t| < ε := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty] at enough
      exact ⟨∅, by simpa [le_antisymm enough ht.1] using pos⟩
    | @insert i s hi ih =>
      by_cases le : t ≤ ∑ j ∈ s, μ.p j
      · exact ih le
      refine ⟨insert i s, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr enough), Finset.sum_insert hi]
      linarith [small i]
  obtain ⟨a,ha⟩ := pick Finset.univ (by rw [μ.p.sum_eq_one]; exact ht.2)
  refine ⟨fun i => decide (i ∈ a), ?_⟩
  simpa [Law.mass, ← Finset.sum_filter] using ha

theorem unit_mass (μ : Law U) (u : U → Bool) : μ.mass u true ∈ Icc (0 : ℝ) 1 := by
  refine ⟨μ.mass_nonneg _ _, ?_⟩
  rw [← μ.p.sum_eq_one]
  exact Finset.sum_le_sum fun i _ => by split <;> simp [μ.p.nonneg]

/-- Strict improvement is stable under approximating the two marked probabilities.
The bound on the atoms is uniform over the two mask alphabets. -/
theorem small_atoms (above : star.p < n.p) :
    ∃ ε > (0 : ℝ), ∀ {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (ν : Law B),
      (∀ i, μ.p i < ε) → (∀ j, ν.p j < ε) → ∃ u v, Wins n μ ν u v := by
  obtain ⟨l,r,w,h⟩ := binary n above
  let F (x : ℝ × ℝ) := cost n.p x.1 x.2
  have c : Continuous F := by
    unfold F cost joint left side entropy second
    fun_prop
  have op := isOpen_lt c (continuous_const (y := n.target))
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp op (l.mass id true, r.mass w true)
    ((wins_iff n l r id w).mp h)
  refine ⟨ε,pos,?_⟩
  intro A B _ _ μ ν a b
  obtain ⟨u,hu⟩ := approximate μ pos a (unit_mass l id)
  obtain ⟨v,hv⟩ := approximate ν pos b (unit_mass r w)
  refine ⟨u,v,(wins_iff _ _ _ _ _).mpr (ball (a := (μ.mass u true,ν.mass v true)) ?_)⟩
  simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hu hv

/-- Both masks may be uniform on the very same alphabet. -/
theorem uniform_large (above : star.p < n.p) :
    ∃ N : ℕ, ∀ {A : Type} [Fintype A] [Nonempty A], N ≤ Fintype.card A →
      ∃ u v, Wins n (uniform A) (uniform A) u v := by
  obtain ⟨ε,pos,works⟩ := small_atoms n above
  obtain ⟨N,hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, ?_⟩
  intro A _ _ h
  have small (i : A) : (uniform A).p i < ε := by
    have lt : ε⁻¹ < (Fintype.card A : ℝ) := hN.trans_le (by exact_mod_cast h)
    simpa [uniform, one_div] using (inv_lt_comm₀ pos ((inv_pos.mpr pos).trans lt)).mp lt
  exact works (uniform A) (uniform A) small small

end Rati.Condensation.NoisyParity.Masks.Priority
