/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ObservationProjection

/-!
# An information bound for the entire shared message
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open TwoReader

variable {F Z B X : Type} [Fintype F] [Fintype B] (ν : Law F) (z : F → Z) (q : F → B)
  (k : ℕ) [NeZero k]

/-- Law of a word with a uniformly sampled position. -/
def indexed := (ν.iid k).prod (position k)

def pick {k : ℕ} (w : (Fin k → F) × Fin k) := w.1 w.2

def packet {k : ℕ} (s : (Fin k → F) → Fin k → B) (w : (Fin k → F) × Fin k) := (s w.1,w.2)

/-- A cover retaining the joint law at the selected coordinate. -/
structure LetterCover (s : (Fin k → F) → Fin k → B) : Prop where
  entropy : (ν.iid k).H s ≤ k * (ν.H z - ν.given z q) +
    overhead (Fintype.card F) (Fintype.card B) k
  joint : (ν.indexed k).SameLaw (fun w => (z (pick w), pick (packet s w))) ν
    (fun a => (z a, q a))
  private_le : ∀ {A : Type} (x : F → A), Function.FactorsThrough x z →
    (ν.iid k).given (word k x) s ≤ k * ν.given x q

theorem letter_cover : ∃ s, ν.LetterCover z q k s := by
  obtain ⟨s,a,g,b⟩ := ν.word_cover_losses k z q
  refine ⟨s,a,SameLaw.of_expect fun u => ?_,b⟩
  apply mul_left_cancel₀ (show (k:ℝ) ≠ 0 by exact_mod_cast NeZero.ne k)
  exact (sampled_expect (ν.iid k) (fun w i => u (z (w i),s w i))).trans
    (g (fun x y => u (x,y)))

namespace LetterCover

variable {ν z q k} {s : (Fin k → F) → Fin k → B} (c : ν.LetterCover z q k s)

include c in
/-- Everything in the whole message beyond its indicated letter
carries at most the overhead per position about the hidden state. -/
theorem extra :
    k * (ν.given z q - (ν.indexed k).given (z ∘ pick) (packet s)) ≤
      overhead (Fintype.card F) (Fintype.card B) k := by
  have p : (ν.iid k).given (word k z) s ≤
      k * (ν.indexed k).given (z ∘ pick) (packet s) := by
    unfold indexed packet word
    rw [sampled_given,← (ν.iid k).given_chain (fun i w => z (w i)) s]
    exact Finset.sum_le_sum fun i _ => (ν.iid k).given_le _ fun _ _ e => congrArg Prod.fst e
  have l := (ν.iid k).H_mono (f := word k z)
    (g := fun w => (word k z w,s w)) (fun _ _ e => congrArg Prod.fst e)
  rw [iid_H] at l
  rw [given] at p
  linarith only [l,p,c.entropy]

include c

theorem extra_map (x : Z → X) :
    k * (ν.given (x ∘ z) q - (ν.indexed k).given ((x ∘ z) ∘ pick) (packet s)) ≤
      overhead (Fintype.card F) (Fintype.card B) k := by
  have g : (ν.indexed k).SameLaw
      (fun w => ((x ∘ z) (pick w), pick (packet s w))) ν
      (fun a => ((x ∘ z) a, q a)) := c.joint.map (fun a => (x a.1,a.2))
  have w := (ν.indexed k).given_gap (x := (x ∘ z) ∘ pick) (z := z ∘ pick)
    (s := packet s) (r := pick ∘ packet s)
    (fun _ _ h => congrArg x h) (fun _ _ h => congrArg pick h)
  have h := c.extra
  rw [← g.given]
  rw [← c.joint.given] at h
  exact (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg k)).trans h

variable [Fintype X] {μ : Law X} {u : Z → X}

/-- Read the selected letter of the cover and recover the
one-position experiment exactly. -/
theorem recover (h : ν.Push μ (u ∘ z)) :
    ((h.iid k).withIndex s).BlackwellDominates (h.observe q) := by
  have a : (ν.indexed k).SameLaw
      (fun w => ((u ∘ z) (pick w), pick (packet s w))) ν
      (fun b => ((u ∘ z) b, q b)) := c.joint.map (fun b => (u b.1,b.2))
  exact ⟨_,(((h.iid k).atPosition.observe_map (packet s) pick).trans
    (a.observe (s := pick ∘ packet s) (h.iid k).atPosition h))⟩

/-- A finite, explicit sufficient condition on the overhead for
the reverse simulation. -/
theorem simulate (h : ν.Push μ (u ∘ z)) {ε : ℝ} (e : 0 ≤ ε)
    (b : ∀ i, overhead (Fintype.card F) (Fintype.card B) k ≤ k * (2 * μ.p i * ε ^ 2)) :
    (h.observe q).Simulates ((h.iid k).withIndex s) ε := by
  have a : (ν.indexed k).SameLaw
      (fun w => ((u ∘ z) (pick w), pick (packet s w))) ν
      (fun l => ((u ∘ z) l, q l)) := c.joint.map (fun l => (u l.1,l.2))
  rw [← a.observe (s := pick ∘ packet s) (h.iid k).atPosition h]
  apply (h.iid k).atPosition.simulates_of_given (packet s) pick e
  intro i
  have g := c.extra_map u
  rw [← a.given] at g
  exact le_of_mul_le_mul_left (g.trans (b i)) (Nat.cast_pos.mpr (NeZero.pos k))

omit c [Fintype X] in
/-- The same cover meets all three compression constraints when
the hidden state is the pair of reports. -/
theorem price {y : Bool → F → X} (c : ν.LetterCover (reports y) q k s) :
    objective (ν.iid k) (words k y) s ≤ k * tension ν y q +
      overhead (Fintype.card F) (Fintype.card B) k := by
  have h (i) : (ν.iid k).given (words k y i) s ≤ k * ν.given (y i) q := by
    apply c.private_le
    cases i
    · exact fun _ _ e => congrArg Prod.fst e
    exact fun _ _ e => congrArg Prod.snd e
  refine (objective_le_of_rates _ _ _ (h false) (h true) c.entropy).trans ?_
  rw [reports_words,max_le_iff,max_le_iff]
  simp only [words,iid_H]
  obtain ⟨l,r,t⟩ := (tension_le_iff ν y q).mp le_rfl
  unfold commonRate at l r t
  have nn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  exact ⟨⟨by linarith only [mul_le_mul_of_nonneg_left l nn],
    by linarith only [mul_le_mul_of_nonneg_left r nn]⟩,
    by linarith only [mul_le_mul_of_nonneg_left t nn]⟩

end LetterCover

end Rati.Condensation.Law
