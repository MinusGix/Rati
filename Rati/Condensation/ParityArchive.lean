/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenConditional
import Rati.Condensation.WordEntropy
import Rati.Learning.CountArchive
import Rati.Learning.ChannelPower

/-!
# A joint record of noisy pairs sufficient for every new noise

The sequence of disagreements is sufficient for the full masked
experiment. Two fixed noise settings force any exact simulator
of the disagreement sequence to preserve its actual count.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen.Block
open Rati.Learning CountSimulation TwoReader Real

variable {U V Y Z : Type} [Fintype U] [Fintype V] [Fintype Y] [Fintype Z]
  (μ : Law U) (ν : Law V) {n : ℕ}

abbrev Sample (U V : Type) (n : ℕ) := Fin n → World U V

def indicators (w : Sample U V n) : Word n := fun i => xor (w i).1.1 (w i).2.1

def total (w : Sample U V n) : Fin (n+1) := tally (indicators w)

def reports (n : ℕ) : Channel Noise (Sample U V n) ℝ :=
  ⟨fun x => ((law x μ ν).iid n).p⟩

def archive (s : Sample U V n → Y) := record (fun x => (law x μ ν).iid n) s

theorem full (n : ℕ) :
    ((conditional μ ν).power n).comp (disagreements.iid n) = reports μ ν n := by
  ext x w
  have e := congrArg (fun K : Channel (Fin n → Noise) (Sample U V n) ℝ =>
    K (fun _ => x) w) (disagreements.power_comp (conditional μ ν) n)
  simp only [Channel.power_apply,restore_world] at e
  exact e.symm

theorem seen (s : Sample U V n → Y) [DecidableEq Y] :
    (Channel.ofDet s).comp (reports μ ν n) = archive μ ν s := by
  ext x y
  simp [Channel.comp_apply,archive,reports,record_apply,Law.mass,mul_ite,eq_comm]

open Classical in
def encode (s : Sample U V n → Y) := (Channel.ofDet s).comp ((conditional μ ν).power n)

theorem measured (s : Sample U V n → Y) :
    (encode μ ν s).comp (disagreements.iid n) = archive μ ν s := by
  classical
  rw [encode,Channel.comp_assoc,full,seen]

theorem emits (s : Sample U V n → Y) (w : Sample U V n) :
    0 < encode μ ν s (indicators w) (s w) := by
  classical
  rw [encode,Channel.comp_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f:=fun v =>
    (conditional μ ν).power n (indicators w) v * Channel.ofDet (R:=ℝ) s v (s w))
    (fun v _ => mul_nonneg (((conditional μ ν).power n (indicators w)).nonneg v)
      ((Channel.ofDet s v).nonneg _)) (Finset.mem_univ w))
  simp only [Channel.power_apply,Channel.ofDet_apply,ite_true,mul_one]
  refine Finset.prod_pos fun i _ => ?_
  simp only [conditional,indicators,ite_true]
  exact half_pos (mul_pos (μ.pos _) (ν.pos _))

theorem produces (s : Sample U V n → Y) {v : Word n} {y : Y}
    (hy : 0 < encode μ ν s v y) : ∃ w, s w = y ∧ indicators w = v := by
  classical
  rw [encode,Channel.comp_apply] at hy
  obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.ne'
  have he : s w = y := by
    by_contra ne
    simp [Ne.symm ne] at hw
  refine ⟨w,he,?_⟩
  funext i
  by_contra ne
  have hz : (conditional μ ν).power n v w = 0 := by
    rw [Channel.power_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right ne)
  exact hw (by rw [hz,zero_mul])

theorem count_iff (s : Sample U V n → Y) :
    Retains (encode μ ν s) ↔ Function.FactorsThrough total s := by
  constructor
  · exact fun h w v e => h (emits μ ν s w) (e.symm ▸ emits μ ν s v)
  intro h w v y hw hv
  obtain ⟨a,rfl,rfl⟩ := produces μ ν s hw
  obtain ⟨b,hb,rfl⟩ := produces μ ν s hv
  exact h hb.symm

end Rati.Condensation.NoisyParity.Masks.Frozen.Block
