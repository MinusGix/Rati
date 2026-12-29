/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityArchiveTests
import Rati.Condensation.TwoReaderExtra
import Rati.Condensation.ShuffleTests
import Rati.Condensation.BlockUpper

/-!
# The exact entropy needed to make an existing record sufficient

Append the disagreement count. This is the least informative
refinement that can simulate the experiment, so its entropy
increment is optimal. The two-reader objective need only pay
at most this increment.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen.Block
open Rati.Learning CountSimulation TwoReader Real

variable {U V Y Z : Type} [Fintype U] [Fintype V] [Fintype Y] [Fintype Z]
  (μ : Law U) (ν : Law V) {n : ℕ}

def save (s : Sample U V n → Y) (w : Sample U V n) := (total w,s w)

theorem save_exact (s : Sample U V n → Y) :
    Same (archive μ ν (save s)) (reports μ ν n) :=
  (full_iff μ ν _).mpr (fun _ _ e => (Prod.mk.inj e).1)

omit [Fintype Y] in
theorem least {s : Sample U V n → Y} {t : Sample U V n → Z}
    (ht : Function.FactorsThrough s t)
    (he : (archive μ ν t).BlackwellDominates (disagreements.iid n)) :
    Function.FactorsThrough (save s) t :=
  fun _ _ e => Prod.ext ((restore_iff μ ν _).mp he e) (ht e)

omit [Fintype Y] in
theorem least_entropy {s : Sample U V n → Y} {t : Sample U V n → Z}
    (ht : Function.FactorsThrough s t)
    (he : (archive μ ν t).BlackwellDominates (disagreements.iid n)) (x : Noise) :
    let ρ := (law x μ ν).iid n
    ρ.given total s ≤ ρ.H t - ρ.H s :=
  sub_le_sub (((law x μ ν).iid n).H_mono (least μ ν ht he)) le_rfl

omit [Fintype Y] in
theorem premium (s : Sample U V n → Y) (x : Noise) :
    let ρ := (law x μ ν).iid n
    let v := words n (obs (U:=U) (V:=V))
    worst ρ v (raw v (save s)) ≤ objective ρ v s + ρ.given total s ∧
      ρ.given total s ≤ log (n+1 : ℝ) := by
  let ρ := (law x μ ν).iid n
  let v := words n (obs (U:=U) (V:=V))
  dsimp only
  rw [raw_worst]
  refine ⟨refinement_cost ρ v (t:=save s) (s:=s) (fun _ _ e => (Prod.mk.inj e).2),?_⟩
  exact (ρ.given_le_H total s).trans ((ρ.H_card total).trans_eq (by simp))

theorem upgrade (s : Sample U V n → Y) :
    Same (archive μ ν (save s)) (reports μ ν n) ∧
      Decodes (words n obs) (raw (words n obs) (save s)) ∧
      ∀ x : Noise, let ρ := (law x μ ν).iid n
        let v := words n (obs (U:=U) (V:=V))
        worst ρ v (raw v (save s)) ≤ objective ρ v s + log (n+1 : ℝ) :=
  ⟨save_exact μ ν s,raw_decodes _ _,fun x =>
    (premium μ ν s x).1.trans (add_le_add le_rfl (premium μ ν s x).2)⟩

end Rati.Condensation.NoisyParity.Masks.Frozen.Block
