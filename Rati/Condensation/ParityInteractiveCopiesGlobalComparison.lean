/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalConversations

/-!
# Comparing optimal conversations under a family of priors
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

/-- Decision gains over an optimal transcript when both the speaker
order and the marked bit may be chosen after seeing the task. -/
def competing {S : Type} [Fintype S] (n : Noise) (μ : Law Bool)
    (W : Uncertain.Priors) (s : World Bool Bool → S) : Set ℝ :=
  {x | ∃ (T : Type) (_ : Fintype T) (t : World Bool Bool → T) (d : ℕ),
    Transcript d t ∧ maxExcess (raw n μ t) = value n ∧
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A), ∃ w ∈ W, ∃ u : Quad → A → ℝ,
      Channel.UnitPayoff u ∧ x = (Dialogue.signal μ μ t).bayesValue w u -
        (Dialogue.signal μ μ s).bayesValue w u}

variable {n : Noise} {μ : Law Bool} {S : Type} [Fintype S] {s : World Bool Bool → S}
  {W : Uncertain.Priors} {x : ℝ}

theorem competing_all : competing n μ univ s = gains n μ s := by
  ext x
  simp [competing,gains]

theorem competing_iff : x ∈ competing n μ W s ↔
    ∃ (T : Type) (_ : Fintype T) (t : World Bool Bool → T), Form n μ t ∧
      x ∈ (Dialogue.signal μ μ s).gainsOn (Dialogue.signal μ μ t)
        ((fun w : ProbDist Quad ℝ => w.prob) '' W) := by
  constructor
  · rintro ⟨T,i,t,d,h,v,A,j,k,w,a,u,y,rfl⟩
    exact ⟨T,i,t,(optimal_iff h).mp v,mem_iUnion₂.mpr ⟨w.prob,⟨w,a,rfl⟩,
      (Channel.gains_iff _ _ w).mpr ⟨A,j,k,u,y,rfl⟩⟩⟩
  rintro ⟨T,i,t,g,b⟩
  obtain ⟨_,⟨w,a,rfl⟩,k⟩ := mem_iUnion₂.mp b
  obtain ⟨A,f,j,u,h,v⟩ := (Channel.gains_iff _ _ w).mp k
  exact ⟨T,i,t,2,g.two,g.price,A,f,j,w,a,u,h,v⟩

/-- One upper bound for each plan and one matching decision
suffice, including for arbitrary numbers of turns and labels. -/
theorem certificate {r : Bool} (e : μ.p r = rate n) (z : switchNoise.p < n.p) {a : Plan}
    (l : (Dialogue.signal μ μ s).BlackwellDominates (view μ r a))
    (y : (view μ r a).BlackwellDominates (Dialogue.signal μ μ s))
    (u : ∀ d : Plan, Repeats n d.2.2 → ∀ (A : Type) [Fintype A] [Nonempty A]
      (p : Quad → A → ℝ), p ∈ Channel.tests ((fun w : ProbDist Quad ℝ => w.prob) '' W) →
        (view μ r d).optimum p ≤ (view μ r a).optimum p + x)
    {b : Plan} (f : Form n μ (Plan.say r b))
    {P : Reward} (g : P ∈ Channel.tests ((fun w : ProbDist Quad ℝ => w.prob) '' W))
    (m : x ≤ (view μ r b).optimum P - (view μ r a).optimum P) :
    IsGreatest (competing n μ W s) x := by
  have upper : ∀ v ∈ competing n μ W s, v ≤ x := by
    intro v p
    obtain ⟨T,i,t,h,k⟩ := competing_iff.mp p
    obtain ⟨d,w,_,j⟩ := represented e z h.two h.price
    obtain ⟨w',a',A,_,_,q,c,rfl⟩ := mem_iUnion₂.mp k
    exact sub_le_iff_le_add'.mpr ((j.optimum_le q).trans
      ((u d w A q ⟨w',a',c⟩).trans (add_le_add_left (l.optimum_le q) _)))
  have k : (view μ r b).optimum P - (Dialogue.signal μ μ s).optimum P ∈ competing n μ W s := by
    obtain ⟨w,h,t⟩ := g
    exact competing_iff.mpr ⟨_,inferInstance,_,f,mem_iUnion₂.mpr
      ⟨w,h,Channel.mem_gains _ _ t⟩⟩
  exact ⟨(le_antisymm (upper _ k) (m.trans (sub_le_sub_left (y.optimum_le P) _))) ▸ k,upper⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
