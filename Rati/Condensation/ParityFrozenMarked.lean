/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenDisagreement
import Rati.Condensation.ParityFrozenBudget
import Rati.Condensation.ParityDisclosure
import Rati.Learning.BothOutcomes

/-!
# A public gate with a rare extra mark

A mark certifies disagreement. The original gate remains available
on every record, including records where the selection coin failed.
Both private masks are independent draws from one binary law.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader
open SampleConversion Filter Topology Channel.MixtureBudget CountSimulation

structure Selection where
  rate : ℝ
  pos : 0 < rate
  small : rate ≤ 1 / 2

namespace Selection

variable (s : Selection)

abbrev Input := World Bool Bool

def mask := coin s.rate s.pos (by linarith only [s.small])

def base (x : Noise) := law x s.mask s.mask

def fire : Input → Bool := gate true ∘ bits

def mark (w : Input) : Bool := xor w.1.1 w.2.1 && w.1.2

def label (w : Input) := (fire w,mark w)

def archive := record s.base label

theorem entries (x : Noise) :
    s.archive x (true,false) = (1-x.p) / 2 ∧
    s.archive x (false,true) = s.rate * x.p ∧
    s.archive x (false,false) = (1+x.p) / 2 - s.rate * x.p ∧
    s.archive x (true,true) = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp [archive, record_apply, base, Law.mass, Fintype.sum_prod_type, law_apply, label,
      mark, fire, gate, bits, mask, coin, cell] <;> ring

theorem mark_mass (x : Noise) : (s.base x).mass mark true = s.rate * x.p := by
  simp [base, Law.mass, Fintype.sum_prod_type, law_apply, mark, mask, coin, cell]
  ring

theorem keep_gate (D : Device) : s.archive.BlackwellDominates D.gates := by
  have hs (x) : (s.base x).Push (square x) bits :=
    fun v => bits_mass (s.base x).push_id v.1 v.2
  rw [← D.gate_record true,← push_record hs]
  exact coarser s.base (fun _ _ h => (Prod.mk.inj h).1)

theorem affine : JointlyAffine s.archive disagreements := by
  intro x y t ht
  obtain ⟨D⟩ := devices
  obtain ⟨z,_,hz⟩ := D.affine x y t ht
  have hu := hz true
  simp only [Device.gates, D.gate_yes] at hu
  have h : z.p = (1-t)*x.p + t*y.p := by linarith only [hu]
  refine ⟨z,?_,?_⟩
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> simp only [(s.entries _).1, (s.entries _).2.1,
      (s.entries _).2.2.1, (s.entries _).2.2.2,h] <;> ring
  intro b
  cases b <;> simp only [yes,no,h]
  ring

theorem tables (b : Bool) : Table s.archive disagreements b (1 / s.rate) := by
  have h := s.pos
  have hb : 2 ≤ 1 / s.rate := (le_div_iff₀ h).mpr (by linarith only [s.small])
  cases b
  · refine ⟨fun z => if z.1 then 2 else 0,fun z => ?_,fun x => ?_⟩
    · dsimp only; split <;> constructor <;> linarith
    simp [ProbDist.expect, Fintype.sum_prod_type, (s.entries x).1,(s.entries x).2.2.2,no]
  refine ⟨fun z => if z.2 then 1 / s.rate else 0,fun z => ?_,fun x => ?_⟩
  · dsimp only; split <;> constructor <;> linarith
  simp [ProbDist.expect, Fintype.sum_prod_type,(s.entries x).2.1,(s.entries x).2.2.2,yes]
  field_simp

theorem lower {r : ℝ} (h : Boundary s.archive disagreements r) : 1 / s.rate ≤ r := by
  rcases h true with ⟨d,hd,he⟩|⟨f,hf,he⟩
  · obtain ⟨x,hx⟩ := small_noise (n:=1) one_pos
      (lt_min (half_pos hd) (by norm_num)) (min_le_right _ (1/4))
    have hl := he x
    rw [yes] at hl
    linarith only [hl,hx,min_le_left (d/2) (1/4),hd]
  have eq (x : Noise) := he x
  simp only [ProbDist.expect,Fintype.sum_prod_type,Fintype.sum_bool,(s.entries _).1,
    (s.entries _).2.1,(s.entries _).2.2.1,(s.entries _).2.2.2,yes,zero_mul,zero_add] at eq
  have h₁ := eq ⟨1/4,by norm_num,by norm_num⟩
  have h₂ := eq ⟨1/8,by norm_num,by norm_num⟩
  dsimp only at h₁ h₂
  have hz : f (false,false) = 0 := by
    linarith only [h₁,h₂,(hf (true,false)).1,(hf (false,false)).1]
  rw [hz,mul_zero] at h₁ h₂
  have hw : s.rate * f (false,true) = 1 := by linarith only [h₁,h₂]
  rw [div_le_iff₀' s.pos,← hw]
  exact mul_le_mul_of_nonneg_left (hf _).2 s.pos.le

/-- Equality at the rate is allowed. No limiting ratio is assumed. -/
theorem sharp {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Vanishing s.archive disagreements M N ↔ AtLeast M N (1 / s.rate) := by
  refine ⟨fun h c hc hs => h.exceeds s.affine hn hc (fun hb => hs.not_ge (s.lower hb)),?_⟩
  have hb : Boundary s.archive disagreements (1 / s.rate) := fun b => Or.inr (s.tables b)
  have : Nonempty Noise := ⟨crossingNoise⟩
  exact hb.sufficient s.affine (comparison_of_tables s.tables) (one_div_pos.mpr s.pos).le hn

end Selection

end Rati.Condensation.NoisyParity.Masks.Frozen
