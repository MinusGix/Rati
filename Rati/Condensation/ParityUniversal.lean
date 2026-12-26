/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDecisionRegion
import Rati.Condensation.DecisionStability

/-!
# One message for every finite additive decision problem
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise) {A : Type} (l : Bool × Bool → A → ℝ)

/-- Expected loss when the action is read from the symmetric triple's
bit. This decoder may be chosen after the shared message is fixed. -/
def bitLoss (d : Bool → A) :=
  (triple n).p.expect (fun w => l (source w) (d (label w)))

/-- All decision rules can be tested on one code. The finite-length
loss identity is exact. Optimality of its risk is asymptotic. -/
theorem universal (k : ℕ) :
    ∃ s : (Fin k → Triple) → Fin k → Bool,
      let μ := (triple n).iid k
      let z := Law.word k source
      objective μ (fun i => words k read i ∘ z) s ≤
        k * binaryRate n.p + Law.overhead 8 2 k ∧
      ∀ {D : Type} (f : Bool × Bool → D → ℝ) (d : Bool → D),
        testLoss read μ z s (fun w => d ∘ w) f = k * bitLoss n f d := by
  obtain ⟨s,_,h,m⟩ := cover_losses (triple n) (fun i => read i ∘ source) label k
  rw [raw_worst,triple_cost,show Fintype.card Triple = 8 from by decide,Fintype.card_bool] at h
  exact ⟨s,h,fun f d => m (fun w b => f w (d b))⟩

/-- An action minimizing posterior loss at each value of the fair bit. -/
def Bayes (d : Bool → A) : Prop :=
  ∀ b a, (raised n b).p.expect (fun z => l z (d b)) ≤ (raised n b).p.expect (fun z => l z a)

theorem bayes_exists [Nonempty A] [Finite A] : ∃ d, Bayes n l d := by
  classical
  let := Fintype.ofFinite A
  have pick (b : Bool) := Finset.exists_min_image Finset.univ
    (fun a => (raised n b).p.expect (fun z => l z a)) Finset.univ_nonempty
  choose d h using pick
  exact ⟨d,fun b a => (h b).2 a (Finset.mem_univ _)⟩

variable {l n} {d : Bool → A}

/-- Additional randomization of the bit cannot improve the loss. -/
theorem Bayes.bound (ok : Bayes n l d) {t : Unit → ℝ}
    (h : Feasible (square n) read (fun _ : Unit => l) (binaryRate n.p) t) :
    bitLoss n l d ≤ t () := by
  obtain ⟨K,_,w,b,a,p,c⟩ := (feasible_via_bit n _ _).mp h
  rw [bitLoss,triple,Law.compound_expect,← c]
  refine Eq.trans_le ?_ (w.p.expect_mono fun k => ok (b k) (a k))
  exact (p.expect (fun u => (raised n u).p.expect (fun z => l z (d u)))).symm

/-- The Bayes value for the one bit is exactly the lowest asymptotic
loss on whole words at the optimal compression budget. -/
theorem Bayes.minimum [Finite A] (ok : Bayes n l d) :
    IsLeast {t | Playable (square n) read (fun _ : Unit => l) (binaryRate n.p) (fun _ => t)}
      (bitLoss n l d) := by
  constructor
  · exact playable_iff.mpr ⟨_,_,triple n,source,Bool,label,d,triple_push n,
      (triple_cost n).le,fun _ => rfl⟩
  intro y h
  exact ok.bound (playable_iff.mp h)

/-- Any decoder using the whole common message has nearly this loss
or worse if the actual code comes sufficiently close to the limit.
The same cost tolerance works for every length and private refinement. -/
theorem Bayes.stable [Finite A] (ok : Bayes n l d) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : ℕ}, 0 < k →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin k → Bool × Bool},
      ν.Push ((square n).iid k) z →
      ∀ {y : Bool → F → Y}, (∀ i, Function.FactorsThrough (words k read i ∘ z) (y i)) →
      info ν y ≤ info ((square n).iid k) (words k read) →
      ∀ {C : Finset Bool → Type} {s : (I : Finset Bool) → F → C I}, Decodes y s →
      worst ν y s ≤ k * (binaryRate n.p+δ) → ∀ g : C Finset.univ → Fin k → A,
      bitLoss n l d - ε < testLoss read ν z (s Finset.univ) g l / k :=
  stable_tests (loss := fun _ : Unit => l)
    (U := {t | bitLoss n l d - ε < t ()}) (isOpen_lt continuous_const (continuous_apply _))
    (fun _ f => (sub_lt_self _ he).trans_le (ok.bound f))

end Rati.Condensation.NoisyParity.Words
