/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRiseTransfer

/-!
# Growth of a saving with fixed private mask laws

This conclusion concerns every finite extension and allows the two
mask distributions to be different.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

variable {n m : Noise} {U V P Q : Type} [Fintype U] [Fintype V] [Fintype P] [Fintype Q]
  {μ : Law U} {ν : Law V}

theorem near_crossing (low : star.p ≤ n.p) (high : n.p ≤ 0.16011) : Rise.Window n :=
  ⟨(show (0.15895 : ℝ) ≤ pLo by norm_num [pLo]).trans (star.noise.1.le.trans low),high⟩

theorem near_strict (up : n.p < m.p) (high : m.p ≤ 0.16011) : n.target < m.target := by
  rw [target_eq m (by linarith),target_eq n (by linarith)]
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn
    ⟨n.pos.le,by linarith⟩ ⟨m.pos.le,by linarith⟩ up) (by norm_num)

private theorem carry_label {E S : Type} [Fintype E]
    {ρ : Law E} {proj : E → World U V} {s : E → S}
    (h : Rise.Window n) (g : Rise.Window m) (up : n.p ≤ m.p)
    (push : ρ.Push (law n μ ν) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ n.target)
    (heavy : Rise.Heavy n ρ s) :
    fixedValue m μ ν ≤ objective ρ (fun i => obs i ∘ proj) s +
      19 / 20 * (m.target - n.target) := by
  refine (fixed_le (Rise.move_push push m)
    (raw_decodes (fun i => obs i ∘ proj) s)).trans ?_
  rw [raw_worst]
  exact Rise.transfer h g up push cheap heavy

/-- Within the crossing interval a strict saving with fixed masks
grows by at least a twentieth of the rise in the gate budget. -/
theorem fixed_saving_growth (win : fixedValue n μ ν < n.target)
    (up : n.p ≤ m.p) (cap : m.p ≤ 0.16011) :
    n.target - fixedValue n μ ν + (m.target - n.target) / 20 ≤
      m.target - fixedValue m μ ν := by
  have lo := (high_of_saving (fixed_lt_iff.mp win)).le
  obtain ⟨E,inst,ρ,proj,S,s,_,push,_,eq⟩ := fixed_minimum n μ ν
  rw [raw_worst] at eq
  have cheap := eq.trans_lt win
  have h := carry_label (near_crossing lo (up.trans cap)) (near_crossing (lo.trans up) cap)
    up push cheap.le (Rise.heavy_of_lt push cheap)
  linarith only [eq,h]

theorem Weak.CanSave.later (win : Weak.CanSave n μ ν)
    (up : n.p < m.p) (cap : m.p ≤ 0.16011) : Weak.CanSave m μ ν := by
  rw [← fixed_lt_iff] at win ⊢
  linarith only [fixed_saving_growth win up.le cap,win,near_strict up cap]

/-- Read a closed table witness on the actual positive support. -/
theorem Table.heavy_of_contender (f : U ↪ P) (g : V ↪ Q)
    (matchAt : Table.contender n.p (μ.mass f) (ν.mass g)) (h : Rise.Window n) :
    ∃ (E : Type) (_ : Fintype E) (ρ : Law E) (proj : E → World U V) (S : Type) (s : E → S),
      ρ.Push (law n μ ν) proj ∧ objective ρ (fun i => obs i ∘ proj) s ≤ n.target ∧
      Rise.Heavy n ρ s := by
  rw [Table.contender,← Table.rename_mass] at matchAt
  obtain ⟨z,hz,loss,l,heavy⟩ := matchAt
  obtain ⟨_,_,ρ,proj,a,push,d,score,mass⟩ :=
    Seed.readout obs (law n μ ν) (Table.rename f g) hz obs (Table.same f g)
  rw [overrun_eq push d] at score
  have cheap := (TwoReader.lower ρ d).trans ((score.trans_le loss).trans_eq h.budget.symm)
  rw [← mass] at heavy
  obtain ⟨w,e⟩ := (ρ.mass_pos_iff (a Finset.univ) l).mp ((Real.exp_pos _).trans_le heavy)
  exact ⟨_,_,ρ,proj,_,a Finset.univ,push,cheap,w,by rw [e]; exact heavy⟩

/-- At a boundary point a frequent tie is sufficient. The two
injections let the table include atoms of weight zero. -/
theorem Table.saving_of_contender (f : U ↪ P) (g : V ↪ Q)
    (matchAt : Table.contender n.p (μ.mass f) (ν.mass g))
    (low : star.p ≤ n.p) (up : n.p ≤ m.p) (cap : m.p ≤ 0.16011) :
    (m.target - n.target) / 20 ≤ m.target - fixedValue m μ ν := by
  have h := near_crossing low (up.trans cap)
  obtain ⟨_,_,_,_,_,_,push,cheap,heavy⟩ := Table.heavy_of_contender f g matchAt h
  have q := carry_label h (near_crossing (low.trans up) cap) up push cheap heavy
  linarith only [q,cheap]

end Rati.Condensation.NoisyParity.Masks
