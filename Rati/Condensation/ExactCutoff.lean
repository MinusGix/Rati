/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteBits
import Rati.Condensation.SupplyOrder

/-!
# Exact cutoffs for channels and binary tags

At a positive order it is enough to check success on some word
and failure of the next test on every nonempty word.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter Marginal Marginal.Arithmetic
variable {E X D : Type} [Fintype E] [Fintype D] {μ σ : Law E} {r n : ℕ}
    {x : Bool → E → X} {K : Channel E D ℝ} {q : ℝ}

def ExactCutoff (codes : ℕ → ℕ → ℝ → Prop) (k : ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, codes n j 0 ↔ j ≤ k

theorem exact_cutoff_iff (l : 1 ≤ r) :
    ExactCutoff (ExactCode μ x K) r ↔
      (∃ n, 0 < n ∧ ExactCode μ x K n r 0) ∧
      ¬ ∃ n, 0 < n ∧ ExactCode μ x K n (r+1) 0 := by
  constructor
  · intro a
    refine ⟨(free_order_eventually_iff l).mp (a.mono fun n h => (h r).mpr le_rfl),fun w => ?_⟩
    obtain ⟨n,b,c⟩ := (a.and ((free_order_eventually_iff (Nat.succ_pos r)).mpr w)).exists
    exact Nat.not_succ_le_self r ((b _).mp c)
  rintro ⟨w,v⟩
  refine ((eventually_gt_atTop 0).and ((free_order_eventually_iff l).mpr w)).mono ?_
  rintro n ⟨p,a⟩ j
  exact ⟨fun b => le_of_not_gt fun h => v ⟨n,p,b.mono le_rfl h⟩,
    fun h => a.mono le_rfl h⟩

theorem ExactCutoff.no_longer (a : ExactCutoff (ExactCode μ x K) r) (l : 1 ≤ r)
    (p : 0 < n) {j : ℕ} (v : r < j) : ¬ ExactCode μ x K n j 0 :=
  fun h => ((exact_cutoff_iff l).mp a).2 ⟨n,p,h.mono le_rfl v⟩

theorem finiteBits_tag_iff (p : q ∈ Ioo (0 : ℝ) 1) :
    q ∈ finiteBits σ r ↔
      ∃ n, 0 < n ∧ ExactCode σ (fun _ => id) (withTag σ id (toss q p)) n (r+1) 0 := by
  simp only [tag_iff,supply_order_iff,finiteBits,Set.mem_ofPred_eq,p,true_and,event_toss p]

/-- The biases with exactly k free inspections on all long words. -/
def cutoffBits (σ : Law E) (k : ℕ) :=
  {q | ∃ p : q ∈ Ioo (0 : ℝ) 1,
    ExactCutoff (ExactCode σ (fun _ => id) (withTag σ id (toss q p))) k}

theorem cutoffBits_iff :
    q ∈ cutoffBits σ (r+1) ↔ q ∈ finiteBits σ r ∧ q ∉ finiteBits σ (r+1) := by
  constructor
  · rintro ⟨p,v⟩
    rw [exact_cutoff_iff (Nat.succ_pos _),← finiteBits_tag_iff,← finiteBits_tag_iff] at v
    exact v
  rintro ⟨u,v⟩
  refine ⟨u.1,(exact_cutoff_iff (Nat.succ_pos _)).mpr ?_⟩
  exact ⟨(finiteBits_tag_iff u.1).mp u,mt (finiteBits_tag_iff u.1).mpr v⟩

theorem cutoffBits_signed_iff (m : Mixed σ)
    (l : 1 ≤ r ∨ IsAlgebraic ℚ q) :
    q ∈ cutoffBits σ (r+1) ↔ q ∈ eligible σ ∧ Signed σ r q ∧ ¬ Signed σ (r+1) q := by
  rw [cutoffBits_iff]
  constructor
  · rintro ⟨u,v⟩
    have b := finiteBits_signed u
    have a := eligible_of_event u (l.elim b.algebraic id)
    exact ⟨a,b,fun t => v (finiteBits_of_signed m a t)⟩
  rintro ⟨a,b,h⟩
  exact ⟨finiteBits_of_signed m a b,fun v => h (finiteBits_signed v)⟩

end Rati.Condensation.TwoReader.Experiment
