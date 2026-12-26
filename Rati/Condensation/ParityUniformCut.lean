/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformLower
import Rati.Condensation.ParityVetoWindow

/-!
# A two-integer window for the least useful uniform size

The saving sizes form an upper interval. A possible exception to
the explicit veto cutoff can only occur at its immediate predecessor.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Rati.Learning

variable {n : Noise} {U : Type} [Fintype U] [Nonempty U]

/-- From this real size onward, the veto or a one-sided mark helps. -/
def vetoCut (n : Noise) := sizeCenter n - 1 - 5 / (4 * depth n)

theorem center_large (weak : corr n ≤ 1 / 32) :
    4 ≤ sizeCenter n := by
  rw [sizeCenter,le_div_iff₀ (by linarith only [(scale_mem n).1])]
  linarith only [VeryHigh.small weak]

theorem cut_lower (weak : corr n ≤ 1 / 32) :
    sizeCenter n / 2 ≤ vetoCut n := by
  have c : 5 / (4 * depth n) ≤ 1 := by
    rw [div_le_iff₀ (by linarith only [depth_pos n])]
    linarith only [VeryHigh.deep weak]
  rw [vetoCut]
  linarith only [center_large weak,c]

theorem cut_pos (weak : corr n ≤ 1 / 32) : 0 < vetoCut n := by
  linarith only [center_large weak,cut_lower weak]

theorem Veto.window_of_size (weak : corr n ≤ 1 / 32) {a : ℝ} (p : 0 < a)
    (left : vetoCut n ≤ 1 / (2 * a)) (right : 1 / (2 * a) ≤ sizeCenter n) :
    Veto.Window n a := by
  have q := (scale_mem n).1
  have d := depth_pos n
  have h := (cut_lower weak).trans left
  unfold sizeCenter at h right
  field_simp at h right
  refine ⟨⟨weak,by linarith only [right],by linarith only [h]⟩,?_⟩
  unfold vetoCut sizeCenter at left
  field_simp at left
  rw [info_depth]
  linarith only [left]

theorem uniform_save (weak : corr n ≤ 1 / 32)
    (large : vetoCut n ≤ (Fintype.card U : ℝ)) : CanSave n (uniform U) (uniform U) := by
  rcases le_total (Fintype.card U : ℝ) (sizeCenter n) with h|h
  · rw [← report_reciprocal U] at large h
    have b := Veto.window_of_size weak (reportMass_pos U) large h
    let i := Classical.arbitrary U
    have m : (uniform U).mass (mark i) true = 2 * reportMass U := by
      rw [mark_mass]
      simp [uniform,reportMass]
      ring
    exact saves _ _ weak m m b.first b.penalty.2 b.joint
  apply save_of_card weak
  rw [max_self,mul_comm]
  exact (div_le_iff₀ (by linarith only [(scale_mem n).1])).mp h

theorem saving_of_ge_cut (weak : corr n ≤ 1 / 32) {k : ℕ} (large : vetoCut n ≤ k) :
    k ∈ savingSizes n := by
  have p : 0 < k := by exact_mod_cast ((cut_pos weak).trans_le large)
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp p
  exact ⟨Fin k,inferInstance,inferInstance,Fintype.card_fin _,
    uniform_save weak (by simpa only [Fintype.card_fin] using large)⟩

/-- The least useful common uniform size lies within a shrinking
fraction of one rounding step. -/
theorem uniformSize_window (weak : corr n ≤ 1 / 32) :
    sizeCenter n - 1 - 3 / depth n < (uniformSize n : ℝ) ∧
      uniformSize n ≤ ⌈vetoCut n⌉₊ :=
  ⟨uniformSize_lower weak,Nat.sInf_le (saving_of_ge_cut weak (Nat.le_ceil _))⟩

theorem cut_gap (n : Noise) :
    sizeCenter n - 1 - 3 / depth n = vetoCut n - 7 / (4 * depth n) := by
  unfold vetoCut
  have d := depth_pos n
  field_simp
  ring

/-- If the first uniform size justified by the construction fails to be
minimal, its immediate predecessor is minimal. -/
theorem uniformSize_two (weak : corr n ≤ 1 / 32) :
    uniformSize n = ⌈vetoCut n⌉₊ ∨ uniformSize n + 1 = ⌈vetoCut n⌉₊ := by
  obtain ⟨l,r⟩ := uniformSize_window weak
  rw [cut_gap] at l
  have b : 7 / (4 * depth n) < 1 := by
    rw [div_lt_iff₀ (by linarith only [depth_pos n])]
    linarith only [VeryHigh.deep weak]
  have u : ⌈vetoCut n⌉₊ ≤ uniformSize n + 1 := by
    rw [Nat.ceil_le]
    push_cast
    linarith only [l,b]
  omega

/-- Help is monotone in uniform alphabet size here, including when
the smaller alphabet does not divide the larger one. -/
theorem savingSizes_iff (weak : corr n ≤ 1 / 32) {k : ℕ} :
    k ∈ savingSizes n ↔ uniformSize n ≤ k := by
  refine ⟨fun h => Nat.sInf_le h,fun h => ?_⟩
  rcases h.eq_or_lt with e | gt
  · exact e ▸ uniformSize_mem weak
  have b := uniformSize_two weak
  exact saving_of_ge_cut weak (Nat.ceil_le.mp (by omega))

open TwoReader
variable {V : Type} [Fintype V] [Nonempty V]

theorem CanSave.uniform_equiv (h : CanSave n (uniform U) (uniform U)) (e : U ≃ V) :
    CanSave n (uniform V) (uniform V) := by
  let g := Equiv.prodCongr (Equiv.refl Bool) e
  let f : World U U ≃ World V V := Equiv.prodCongr g g
  have lift : (law n (uniform U) (uniform U)).Push (law n (uniform V) (uniform V)) f := by
    intro y
    rw [Law.mass,Finset.sum_eq_single (f.symm y)]
    · rw [ite_eq_left (f.apply_symm_apply y),law_apply,law_apply]
      simp [uniform,Fintype.card_congr e,g,f]
    · intro x _ ne
      exact ite_eq_right (fun h => ne (f.injective (h.trans (f.apply_symm_apply y).symm)))
    simp
  obtain ⟨E,_,ρ,proj,Y,a,push,dec,win⟩ := h
  let s := a Finset.univ
  let t := f ∘ proj
  let x := fun i => obs i ∘ t
  have b := push.comp lift
  have eq (i : Bool) (u v : E) : (obs i ∘ proj) u = (obs i ∘ proj) v ↔
      (obs i ∘ t) u = (obs i ∘ t) v := by
    cases i <;> simp [obs,t,f]
  have c (i : Bool) : ρ.given s (obs i ∘ t) = ρ.given s (obs i ∘ proj) :=
    congrArg₂ (· - ·) (ρ.H_congr (by
      intro u v
      rw [Prod.mk.injEq,Prod.mk.injEq,eq])) (ρ.H_congr fun u v => (eq i u v).symm)
  refine ⟨E,_,ρ,t,_,raw x s,b,raw_decodes x s,?_⟩
  change worst ρ x (raw x s) < _
  have z : objective ρ (fun i => obs i ∘ proj) s < n.target :=
    (TwoReader.lower ρ dec).trans_lt win
  rw [raw_worst,objective,show x = (fun i => obs i ∘ t) by rfl,info_reports b,c,c]
  rw [objective,info_reports push] at z
  exact z

/-- Exact threshold for any chosen uniform alphabet. -/
theorem uniform_canSave_iff (weak : corr n ≤ 1 / 32) :
    CanSave n (uniform U) (uniform U) ↔ uniformSize n ≤ Fintype.card U := by
  rw [← savingSizes_iff weak]
  refine ⟨fun h => ⟨U,_,_,rfl,h⟩,?_⟩
  rintro ⟨W,_,_,e,k⟩
  exact k.uniform_equiv (Fintype.equivOfCardEq e)

end Rati.Condensation.NoisyParity.Masks.Weak
