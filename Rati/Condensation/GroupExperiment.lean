/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GroupSample

/-!
# When a code for grouped letters reveals only the intended experiment
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {Z F B E R D : Type} [Fintype F] [Fintype B] [Fintype R]
  {ν : Law F} {ρ : Law R} {k l : ℕ} [NeZero k] [NeZero l]
  {z : F → Z} {q : F → B} {s : (Fin k → F) → Fin k → B}
  {x : Z → Fin l → E} {p : R → E} {t : R → D} {d : Fin l → B → D}

/-- Every position has the desired joint law with its local signal.
Given that signal, the rest of the group's signals add no information
about the state there. -/
structure Projects (ν : Law F) (y : F → Fin l → E) (q : F → B) (d : Fin l → B → D)
    (ρ : Law R) (p : R → E) (t : R → D) : Prop where
  joint : ∀ j, ν.SameLaw (fun a => (y a j, d j (q a))) ρ (fun a => (p a, t a))
  full : ∀ j, ν.given (fun a => y a j) q = ρ.given p t

namespace LetterCover

variable (c : ν.LetterCover z q k s) (a : ν.Projects (x ∘ z) q d ρ p t)
include c a

theorem grouped_joint :
    ((ν.iid k).prod (position (k * l))).SameLaw
      (fun w => (grouped (x ∘ z) k w.1 w.2, decodeGroup d (s w.1,w.2))) ρ
      (fun i => (p i, t i)) := by
  apply grouped_same
  intro j u
  exact (c.joint.map (fun v => (x v.1 j,d j v.2)) u).trans (a.joint j u)

theorem grouped_extra :
    k * (ρ.given p t - ((ν.iid k).prod (position (k * l))).given
        (fun w => grouped (x ∘ z) k w.1 w.2) (fun w => (s w.1,w.2))) ≤
      overhead (Fintype.card F) (Fintype.card B) k := by
  have b (j) := c.extra_map (fun v => x v j)
  have g (j : Fin l) :
      k * (ρ.given p t - (ν.indexed k).given (fun w => (x ∘ z) (pick w) j) (packet s)) ≤
        overhead (Fintype.card F) (Fintype.card B) k := by
    rw [← a.full j]
    exact b j
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos l) : (0 : ℝ) < l)
  rw [mul_left_comm,mul_sub,grouped_given]
  have r := Finset.sum_le_sum (s := Finset.univ) fun j _ => g j
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  exact r

variable [Fintype E] [Fintype D] {μ : Law E}

theorem grouped_comparison (h : ρ.Push μ p)
    (w : (ν.iid k).Push (μ.iid (k * l)) (grouped (x ∘ z) k)) {ε : ℝ} (e : 0 ≤ ε)
    (b : ∀ i, overhead (Fintype.card F) (Fintype.card B) k ≤ k * (2 * μ.p i * ε ^ 2)) :
    (w.withIndex s).BlackwellDominates (h.observe t) ∧
    (h.observe t).Simulates (w.withIndex s) ε := by
  let f := fun w : (Fin k → F) × Fin (k * l) => (s w.1,w.2)
  have j := c.grouped_joint a
  rw [← j.observe (s := decodeGroup d ∘ f) w.atPosition h]
  refine ⟨⟨_,w.atPosition.observe_map f (decodeGroup d)⟩,
    w.atPosition.simulates_of_given f (decodeGroup d) e fun i => ?_⟩
  have r := c.grouped_extra a
  rw [← j.given] at r
  exact le_of_mul_le_mul_left (r.trans (b i)) (Nat.cast_pos.mpr (NeZero.pos k))

end LetterCover

end Rati.Condensation.Law
