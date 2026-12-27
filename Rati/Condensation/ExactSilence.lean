/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactEntropy

/-!
# Exact silence on all small subwords

Equivalently, the public message has the same law for every value
of every selected tuple. There is no decoder to choose.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Marginal Function

variable {E F S D : Type} [Fintype E] [Fintype F] [Fintype S] [Fintype D]
    {μ : Law E} {ν : Law F} {k n r : ℕ} {z : F → Fin n → E}
    {s : F → S} {y : F → Fin n → D} {K : Channel E D ℝ}
    {j : Fin k → Fin n} {h : ν.Push (μ.iid n) z}

def blank (E : Type) : Channel E Unit ℝ := Channel.ofDet fun _ => ()

omit [Fintype E] in
theorem unit_channel {T : Type} [Fintype T] [Unique T] (K L : Channel E T ℝ) : K = L := by
  ext x t
  have k := (K x).sum_eq_one
  have l := (L x).sum_eq_one
  rw [Fintype.sum_unique] at k l
  rw [Subsingleton.elim t default,k,l]

omit [Fintype E] in
theorem dominates_blank (K : Channel E D ℝ) : K.BlackwellDominates (blank E) :=
  ⟨blank D,unit_channel _ _⟩

namespace Push

def Silent (h : ν.Push (μ.iid n) z) (s : F → S) (r : ℕ) :=
  ∀ ⦃k : ℕ⦄ ⦃j : Fin k → Fin n⦄ (p : Injective j), k ≤ r →
    ∀ x x', (h.select p).observe s x = (h.select p).observe s x'

theorem silent_iff :
    h.Silent s r ↔ h.ExactViews s (fun _ _ => ()) (blank E) r := by
  constructor
  · intro a
    refine ⟨fun _ _ _ => rfl,fun _ _ _ _ => unit_channel _ _,?_⟩
    intro k j p b
    obtain ⟨e⟩ := μ.nonempty
    let G : Channel (Fin k → Unit) S ℝ := ⟨fun _ => (h.select p).observe s (fun _ => e)⟩
    refine ⟨G,?_⟩
    ext x v
    rw [Channel.comp_apply]
    simp only [G,← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]
    rw [a p b (fun _ => e) x]
  intro a k j p b x x'
  obtain ⟨G,e⟩ := a.recover p b
  have t : (blank E).power k x = (blank E).power k x' := by
    ext y
    simp [blank,Channel.ofDet_apply]
  rw [← e]
  ext v
  rw [Channel.comp_apply,Channel.comp_apply,t]

theorem silent_exact :
    h.Silent s r ↔ ∃ d : F → Fin n → Unit, h.ExactViews s d (blank E) r := by
  rw [silent_iff]
  exact ⟨fun a => ⟨_,a⟩,fun ⟨d,a⟩ => (Subsingleton.elim d (fun _ _ => ())) ▸ a⟩

end Push

end Rati.Condensation.Law
