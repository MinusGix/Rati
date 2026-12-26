/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityReadout
import Rati.Condensation.BinaryPrediction

/-!
# Predicting either parity from the optimal shared record

Measure the error using only the message. The gate makes a mistake
on one disagreement cell. Every prediction from a pinned message
does at least as badly as copying the opposite bit.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Weak Rati.Learning
variable {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
    {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V} {s : E → S}

private def bit (i : Bool) (w : Bool × Bool) := if i then w.2 else w.1

private theorem gate_square (n : Noise) (i b : Bool) (d : Bool → Bool) :
    (square n).error (bit i) (gate b) d =
      (if d true = b then 0 else (1 - n.p) / 2) +
      (if d false = b then (1 - n.p) / 2 else 0) + n.p / 2 := by
  classical
  cases i <;> cases b <;> cases e : d false <;> cases f : d true <;>
    norm_num [Law.error,ProbDist.expect,Fintype.sum_prod_type,Fintype.sum_bool,
      square,cell,gate,bit,e,f] <;> ring

variable (push : ρ.Push (law n μ ν) proj)
include push

/-- Both parities admit the same optimal decoder from an agreement gate. -/
theorem GateShared.predict (g : GateShared proj s) :
    ρ.Predicts (fun i => parity i ∘ proj) s (fun _ => n.p / 2) := by
  obtain ⟨b,h⟩ := g
  have u : ρ.Push (square n) (bits ∘ proj) := fun w => bits_mass push w.1 w.2
  have a : (square n).Predicts bit (gate b) (fun _ => n.p / 2) := by
    refine ⟨fun t => if t then b else !b,fun i => ⟨?_,fun f => ?_⟩⟩
    · rw [gate_square]
      cases b <;> simp
    rw [gate_square]
    split_ifs <;> linarith [n.small]
  have c : (fun i => bit i ∘ (bits ∘ proj)) = (fun i => parity i ∘ proj) := rfl
  have k := a.pull u
  rw [c] at k
  exact k.same (fun w z => (h w z).symm)

theorem Weak.PinnedShared.predict (hi : star.p ≤ n.p) (g : PinnedShared n μ ν proj s)
    (i : Bool) (d : S → Bool) : n.p ≤ ρ.error (parity i ∘ proj) s d :=
  ρ.binary_error_floor _ _ n.small.le (by
    rw [g.readout push hi i]
    exact le_add_of_nonneg_right (maskInfo_nonneg i)) d

/-- Every minimizer exhibits the switch. The quantifiers include
all choices of finite mask laws, hidden extensions and record types. -/
theorem optimal_parity_error {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (dec : Decodes (fun i => obs i ∘ proj) a)
    (opt : worst ρ (fun i => obs i ∘ proj) a = optimum n) :
    (n.p ≤ star.p ∧ ∃ d, ∀ i, ρ.error (parity i ∘ proj) (a Finset.univ) d = n.p / 2 ∧
      ∀ f, n.p / 2 ≤ ρ.error (parity i ∘ proj) (a Finset.univ) f) ∨
    (star.p ≤ n.p ∧ ∀ i d, n.p ≤ ρ.error (parity i ∘ proj) (a Finset.univ) d) := by
  rcases (((fullSolution n).2 push dec).mp opt).1 with ⟨lo,g⟩|⟨hi,f⟩
  · exact Or.inl ⟨lo,g.predict push⟩
  exact Or.inr ⟨hi,f.predict push hi⟩

end Rati.Condensation.NoisyParity.Masks
