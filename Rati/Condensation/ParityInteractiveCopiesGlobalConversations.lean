/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalRival
import Rati.Condensation.ParityInteractiveCopiesCount

/-!
# Worst decision loss over all optimal conversations after the price crossing
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

/-- Advantage of selecting any price-optimal transcript after the
decision problem is known. Alphabet, number of turns, prior on the
hidden bits and bounded finite decision problem may all vary. -/
def gains {S : Type} [Fintype S] (n : Noise) (μ : Law Bool)
    (s : World Bool Bool → S) : Set ℝ :=
  {x | ∃ (T : Type) (_ : Fintype T) (t : World Bool Bool → T) (d : ℕ),
    Transcript d t ∧ maxExcess (raw n μ t) = value n ∧
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (w : ProbDist Quad ℝ) (u : Quad → A → ℝ),
      Channel.UnitPayoff u ∧ x = (Dialogue.signal μ μ t).bayesValue w u -
        (Dialogue.signal μ μ s).bayesValue w u}

variable {n : Noise} {μ : Law Bool} {r : Bool} (e : μ.p r = rate n)
  (z : switchNoise.p < n.p) {S : Type} [Fintype S] {s : World Bool Bool → S} {d : ℕ}

include e z

/-- Strictly past the price crossing, every optimal conversation
is a repeat-on-miss plan up to the names of the transcript labels. -/
theorem represented (h : Transcript d s) (v : maxExcess (raw n μ s) = value n) :
    ∃ a : Plan, Repeats n a.2.2 ∧
    (Dialogue.signal μ μ s).BlackwellDominates (view μ r a) ∧
    (view μ r a).BlackwellDominates (Dialogue.signal μ μ s) := by
  obtain ⟨a,k,w⟩ := (catalogue e).mp ((optimal_iff h).mp v)
  have g := (Plan.mem.mp k).2
  refine ⟨a,⟨fun p => ?_,g⟩,signal_refine μ μ (fun i j => (w i j).mp),
    signal_refine μ μ (fun i j => (w i j).mpr)⟩
  rw [p] at g
  exact z.not_ge (allowed_iff.mp g)

theorem rival_form (a : Plan) : Form n μ (Plan.say r (rival n a)) := by
  refine (catalogue e).mpr ⟨rival n a,Plan.mem.mpr ⟨?_,(legal z.le).2⟩,fun _ _ => Iff.rfl⟩
  exact .inl (challenge_flags n).2

/-- All deterministic optima have the same worst loss against the
full menu. A two-message competitor attains it even if the source
conversation is allowed arbitrarily many turns. -/
theorem conversations (h : Transcript d s) (v : maxExcess (raw n μ s) = value n) :
    IsGreatest (gains n μ s) (radius n) := by
  obtain ⟨a,c,l,y⟩ := represented e z h v
  constructor
  · have f := rival_form e z a
    have q := (Channel.deficiency_congr l y
      (Channel.BlackwellDominates.refl (view μ r (rival n a)))
      (Channel.BlackwellDominates.refl (view μ r (rival n a)))).trans (beats z.le e a c)
    obtain ⟨w,u,x,p⟩ := (Channel.worst_problem (Dialogue.signal μ μ s)
      (view μ r (rival n a))).1
    exact ⟨_,inferInstance,_,2,f.two,f.price,_,inferInstance,inferInstance,w,u,x,q.symm.trans p⟩
  rintro t ⟨T,j,t,d,g,m,A,i,k,w,u,x,rfl⟩
  let : Nonempty T := ⟨t ((false,r),(false,r))⟩
  obtain ⟨b,p,_,f⟩ := represented e z g m
  have r := (Channel.deficiency_mono l f).trans (upper z.le e a b c p)
  exact sub_le_iff_le_add'.mpr ((Channel.simulates_iff_deficiency.mpr r).bayes
    (Channel.deficiency_nonneg.trans r) w x)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
