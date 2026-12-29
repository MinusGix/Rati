/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenExchange
import Rati.Learning.RareOverlap

/-!
# A new user asks for samples of actual disagreement

The encoder remains fixed while the noise varies. Each optimal
one-pair record identifies the noise, but a uniform simulation of
N independent disagreement bits needs more than any fixed multiple
of N squared input records.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader
open SampleConversion Filter Topology Channel.MixtureBudget CountSimulation

/-- The new user sees fresh disagreement bits, with no private masks. -/
def disagreements := record square (fun w => xor w.1 w.2)

theorem yes (x : Noise) : disagreements x true = x.p := by
  simp [disagreements,record_apply,Law.mass,Fintype.sum_prod_type,square,cell]

theorem no (x : Noise) : disagreements x false = 1 - x.p := by rw [complement,yes]

theorem small_noise {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) (hv : u ≤ 1 / 4) :
    ∃ x : Noise, n * x.p = u := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < (n:ℝ) := by positivity
  refine ⟨⟨u/n,by positivity,(div_lt_iff₀ h2).mpr (by linarith only [hv,h1])⟩,?_⟩
  exact mul_div_cancel₀ u h2.ne'

namespace Device

variable (D : Device) {M N : ℕ → ℕ}

theorem gate_moment (x y : Noise) :
    Rare.secondMoment (D.gates x) (D.gates y) = 1 + (x.p - y.p) ^ 2 / (1 - y.p ^ 2) := by
  simp only [Rare.secondMoment,Fintype.sum_bool,gates,D.gate_yes,D.gate_no]
  have h1 : 0 < 1 - y.p := by linarith only [y.small]
  have h2 : 0 < 1 + y.p := by linarith only [y.pos]
  rw [show 1 - y.p ^ 2 = (1-y.p)*(1+y.p) by ring]
  field_simp
  ring

theorem gates_necessary (hn : Tendsto N atTop atTop)
    (h : Vanishing D.gates disagreements M N) : Superquadratic M N := by
  apply h.superquadratic hn true
  intro n hpos ε he hu
  obtain ⟨x,hx⟩ := small_noise hpos (by norm_num) (le_refl (1 / 4))
  obtain ⟨y,hy⟩ := small_noise hpos he hu
  refine ⟨x,y,by rwa [yes],by rw [yes,hy],?_,?_⟩
  · intro b
    cases b <;> simp only [gates,D.gate_yes,D.gate_no] <;> linarith only [y.small,y.pos]
  rw [D.gate_moment]
  apply add_le_add_right
  have hd : 0 < 1 - y.p ^ 2 := by nlinarith only [y.small,y.pos]
  rw [div_le_div_iff₀ hd (by positivity),← mul_pow, mul_comm _ (n:ℝ),mul_sub,hx,hy]
  nlinarith only [y.small,y.pos,he,hu]

theorem gates_sufficient (hn : Tendsto N atTop atTop) (hs : Superquadratic M N) :
    Vanishing D.gates disagreements M N := by
  refine signed_sufficient (fun b => if b then -1 else 1) (fun x => ?_) hn hs
  simp [ProbDist.expect,gates,D.gate_yes,D.gate_no,yes]
  ring

theorem ordered_sufficient (a : Design) (hn : Tendsto N atTop atTop)
    (hs : Superquadratic M N) : Vanishing (D.ordered a) disagreements M N := by
  let f (z : Bool × Bool) : ℝ :=
    1 + ((if z.2 then 2 else 0) - a.r) / a.sensitivity
  refine signed_sufficient f (fun x => ?_) hn hs
  have h := a.valid.1
  simp [ProbDist.expect,Fintype.sum_prod_type,ordered,gates,D.gate_yes,D.gate_no,
    Design.post,Design.draw,f,yes]
  field_simp
  ring

variable {D} {Y : Type} [Fintype Y] {t : Noise} {K : Channel Noise Y ℝ}

theorem Fitted.from_gates (h : D.Fitted t K) : D.gates.BlackwellDominates K := by
  rcases h with ⟨_,e⟩|⟨ht,e⟩
  · exact e.2
  exact (show D.gates.BlackwellDominates (D.ordered ⟨t,ht⟩) from ⟨_,rfl⟩).trans e.2

/-- Applies to every finite shared alphabet, including labelings
of an extension of the original experiment. -/
theorem Fitted.disagreements_iff (h : D.Fitted t K) (hn : Tendsto N atTop atTop) :
    Vanishing K disagreements M N ↔ Superquadratic M N := by
  refine ⟨fun hv => D.gates_necessary hn (hv.preprocess h.from_gates),fun hs => ?_⟩
  rcases h with ⟨_,e⟩|⟨ht,e⟩
  · exact (D.gates_sufficient hn hs).preprocess e.1
  exact (D.ordered_sufficient ⟨t,ht⟩ hn hs).preprocess e.1

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
