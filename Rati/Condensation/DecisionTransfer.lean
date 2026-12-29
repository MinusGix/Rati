/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DecisionSaddle
import Rati.Condensation.QuantitativeRegion

/-!
# Do we have to know the task before choosing the code?

The designer can match each bounded task separately if and only
if a single experiment works on every task, even with different
priors. The same tolerance suffices. In finite blocks the extra
cost is logarithmic in length.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Rati.Learning Law

open Channel
variable {E X D A : Type} [Fintype E] [Fintype D] [Fintype A]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ} {v t : ℝ}

/-- The action set and prior are chosen after the archive. -/
def Protects (L : Channel E A ℝ) (K : Channel E D ℝ) (t : ℝ) : Prop :=
  ∀ {B : Type} [Fintype B] [Nonempty B] (π : ProbDist E ℝ) (u : E → B → ℝ), UnitPayoff u →
    K.bayesValue π u - L.bayesValue π u ≤ t

theorem protects_of_simulates {L : Channel E A ℝ} (p : 0 ≤ t) (s : L.Simulates K t) :
    Protects L K t := by
  intro B _ _ π u h
  exact sub_le_iff_le_add'.mpr (s.bayes p π h)

variable [Nonempty D]

/-- The tests may use different observation alphabets and designs. -/
def Separately (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (v t : ℝ) : Prop :=
  ∀ (π : ProbDist E ℝ) (u : E → D → ℝ), UnitPayoff u →
    ∃ (A : Type) (_ : Fintype A) (L : Channel E A ℝ), Dominated μ x L v ∧
      K.bayesValue π u - L.bayesValue π u ≤ t

theorem separately_iff : Separately μ x K v t ↔ Region μ x K v t := by
  classical
  have : Nonempty E := μ.nonempty
  constructor
  · intro a
    obtain ⟨_,_,_,l,_⟩ := a ProbDist.uniform (fun _ _ => 0) (by simp [UnitPayoff])
    have b := floor_le (region_zero.mpr l)
    obtain ⟨π,u,h⟩ := hardest K b
    obtain ⟨_,_,M,d,e⟩ := a π u h.1
    exact Region.mono (least_error K b).1 le_rfl ((h.2 M d).trans e)
  intro a π u h
  obtain ⟨L,l,s,_⟩ := a.via
  exact ⟨D,_,L,l,protects_of_simulates a.nonneg.2 s π u h⟩

/-- One fixed output alphabet suffices, with two-way protection. -/
theorem together_iff :
    Separately μ x K v t ↔ ∃ L : Channel E D ℝ, ExactAt μ x L v ∧
      Protects L K t ∧ Protects K L t := by
  constructor
  · intro h
    have r := separately_iff.mp h
    obtain ⟨L,l,s,g⟩ := r.via
    exact ⟨L,l.exactAt,protects_of_simulates r.nonneg.2 s,protects_of_simulates r.nonneg.2 g⟩
  rintro ⟨L,l,a,_⟩ π u h
  exact ⟨D,_,L,exact_iff_dominated.mp l,a π u h⟩

variable {n : ℕ} [NeZero n] {S : Type} [Fintype S] {M : Channel E (S × Fin n) ℝ}

theorem Published.dominated (m : Published μ x n v M) : Dominated μ x M v := by
  obtain ⟨F,i,ν,z,s,h,c,rfl⟩ := m
  exact region_zero.mp (of_message h s c (simulates_zero.mpr (BlackwellDominates.refl _)))

theorem Obstruction.block {π : ProbDist E ℝ} {u : E → D → ℝ}
    (h : Obstruction μ x K v t π u) (m : Published μ x n v M) :
    t ≤ K.bayesValue π u - M.bayesValue π u := h.2 M m.dominated

/-- A single real code at every positive length, with no slack in
the loss. This implication only needs the forward comparison. -/
theorem Separately.publish (h : Separately μ x K v t) (n : ℕ) [NeZero n] :
    ∃ (S : Type) (_ : Fintype S) (M : Channel E (S × Fin n) ℝ),
      Published μ x n (v + penalty (Fintype.card E) (Fintype.card D) n / n) M ∧
      Protects M K t := by
  have r := separately_iff.mp h
  obtain ⟨L,l,s,_⟩ := r.via
  obtain ⟨B,i,N,p,f,_⟩ := l.published n
  exact ⟨B,i,N,p,protects_of_simulates r.nonneg.2 (by
    simpa using (simulates_zero.mpr f).trans s)⟩

/-- Even if each competitor chooses its own block length and is
allowed vanishing slack in both quantities, the same test suffices. -/
theorem separate_blocks_iff :
    Separately μ x K v t ↔ ∀ ε : ℝ, 0 < ε →
      ∀ (π : ProbDist E ℝ) (u : E → D → ℝ), UnitPayoff u →
        ∃ (k : ℕ) (_ : NeZero k) (B : Type) (_ : Fintype B) (L : Channel E (B × Fin k) ℝ),
          Published μ x k (v+ε) L ∧ K.bayesValue π u - L.bayesValue π u ≤ t+ε := by
  constructor
  · intro h ε e π u b
    obtain ⟨k,pos,s⟩ := ((Filter.eventually_gt_atTop 0).and
      (penalty_small _ (Fintype.card D) (Fintype.card_pos_iff.mpr μ.nonempty) e)).exists
    have : NeZero k := ⟨pos.ne'⟩
    obtain ⟨B,i,L,p,c⟩ := h.publish k
    refine ⟨k,_,B,i,L,Published.mono k p (add_le_add le_rfl ?_),
      (c π u b).trans (le_add_of_nonneg_right e.le)⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr pos),mul_comm ε]
    exact s.le
  intro h
  apply separately_iff.mpr
  refine of_approx fun ε e => separately_iff.mp ?_
  intro π u b
  obtain ⟨k,j,B,i,L,p,c⟩ := h ε e π u b
  exact ⟨_,_,L,p.dominated,c⟩

end Rati.Condensation.TwoReader.Experiment
