/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRiseTable
import Rati.Condensation.ParityRiseMove

/-!
# The agreement bound survives hidden randomness

Keep one reader's charges unchanged by disclosing the seed only to the
other reader, who can still decode the original report.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Rise
open Real Set Rati.Learning TwoReader

variable {E F U V S : Type} [Fintype E] [Fintype F] [Fintype U] [Fintype V]
  {n : Noise} {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V} {s : E → S}

theorem pull {α : Law F} {e : F → E} {X Y : Type} {x : E → X} {y : F → Y}
    (push : α.Push ρ e) (eq : ∀ i j, y i = y j ↔ x (e i) = x (e j)) (s : E → S) (w : F) :
    α.charge (s ∘ e) y w = ρ.charge s x (e w) := by
  rw [Law.charge,Law.charge,← push.mass x,← push.mass (fun i => (s i,x i))]
  simp only [Law.mass,Function.comp_apply]
  congr 2 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    split_ifs <;> grind

/-- Reveal the seed to the first reader only. This can decrease
the objective and preserves the second reader's charge on every
agreement, including the exact probability weight of that cell. -/
theorem second [Finite S] (h : Window n) (push : ρ.Push (law n μ ν) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ n.target) (heavy : Heavy n ρ s) :
    0.08 < onAgreements ρ proj (ρ.charge s (obs true ∘ proj)) := by
  obtain ⟨⟨z,rare⟩,_⟩ := h.concentration push cheap heavy
  obtain ⟨I,inst,x,e,lift,_,left,right,k⟩ := Axis.reveal_bits push s
  let y := Axis.ofMask ν
  let a : (Bool × V) × I → E := e ∘ Prod.swap
  have back : (Axis.table n y x).Push ρ a := (Axis.swap n y x).comp lift
  have c : Axis.cost n y x (s ∘ a) ≤ 0.22 := by
    refine (Axis.cost_swap n y x (s ∘ e)).trans_le (k.trans (cheap.trans ?_))
    rw [h.budget]
    linarith only [h.entropy.2]
  have mass : 1 - (Axis.table n y x).mass (s ∘ a) z ≤ 0.31 := by rwa [back.mass]
  have eq (i j : (Bool × V) × I) :
      i.1 = j.1 ↔ (obs true ∘ proj) (a i) = (obs true ∘ proj) (a j) := by
    simp [obs,a,right]
  apply (table h mass c).trans_eq
  unfold onAgreements
  apply Eq.trans _ (back.expect (fun w => same (proj w) * ρ.charge s (obs true ∘ proj) w))
  apply Finset.sum_congr rfl
  intro w _
  dsimp only
  rw [pull back eq s]
  simp only [same,a,Function.comp_apply,left,right,Prod.snd_swap,Prod.fst_swap]
  simp [y,Axis.ofMask,eq_comm]

end Rati.Condensation.NoisyParity.Masks.Rise
