/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCoarseMasks
import Rati.Condensation.ParityBudget

/-!
# When fixed masks can help

Matching necessary and sufficient atom sizes for any gain, and the
full equality case for masks with only large atoms.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open TwoReader
variable {n : Noise} {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V} {s : E → S}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}

theorem target_of_weak (weak : corr n ≤ 1 / 32) : n.target = information n :=
  min_eq_right (by change information n ≤ _; linarith only [info_regime weak])

theorem constant_cost (push : ρ.Push (law n μ ν) proj) (const : ∃ z, ∀ w, s w = z) :
    objective ρ (fun i => obs i ∘ proj) s = information n := by
  obtain ⟨z,h⟩ := const
  have g (i : Bool) : ρ.given s (obs i ∘ proj) = 0 :=
    (ρ.given_zero_iff _ _).mpr fun u v _ => (h u).trans (h v).symm
  have k : ρ.H s = 0 := by rw [show s = fun _ => z from funext h,ρ.H_const]
  rw [objective,g,g,k,info_reports push,max_self,add_zero,add_zero,sub_zero]
  exact max_eq_right (info_pos n).le

theorem silence (push : ρ.Push (law n μ ν) proj) :
    let x := fun i => obs i ∘ proj
    Decodes x (raw x (fun _ => ())) ∧
      worst ρ x (raw x (fun _ => ())) = information n :=
  ⟨raw_decodes _ _,(raw_worst _ _ _).trans (constant_cost push ⟨(),fun _ => rfl⟩)⟩

namespace Coarse
variable (left : Coarse n μ) (right : Coarse n ν)
    (weak : corr n ≤ 1 / 32) (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a)
include left right weak push dec

theorem lower : information n ≤ worst ρ (fun i => obs i ∘ proj) a := by
  by_contra! lt
  have cheap := (TwoReader.lower ρ dec).trans_lt lt
  exact cheap.ne (constant_cost push (left.constant right weak push cheap.le))

/-- Silence is the unique shared partition. Each private record must
be a lossless recoding of its report, with no extra random bits. -/
theorem optimal_iff :
    worst ρ (fun i => obs i ∘ proj) a = information n ↔
      (∃ z, ∀ w, a Finset.univ w = z) ∧
      ∀ i, Function.FactorsThrough (a {i}) (obs i ∘ proj) := by
  have side (c : ∃ z, ∀ w, a Finset.univ w = z) (i : Bool) :
      0 ≤ ρ.score a {i} - ρ.H (obs i ∘ proj) ∧
      (0 = ρ.score a {i} - ρ.H (obs i ∘ proj) ↔
        Function.FactorsThrough (a {i}) (obs i ∘ proj)) := by
    obtain ⟨z,h⟩ := c
    have g : ρ.given (a Finset.univ) (obs i ∘ proj) = 0 :=
      (ρ.given_zero_iff _ _).mpr fun u v _ => (h u).trans (h v).symm
    have p := private_cost ρ dec i
    rw [g] at p
    exact ⟨p.1,p.2.trans ⟨fun k u v e =>
      k (Prod.ext ((h u).trans (h v).symm) e),fun k _ _ e => k (Prod.mk.inj e).2⟩⟩
  have joint (c : ∃ z, ∀ w, a Finset.univ w = z) :
      ρ.score a Finset.univ - ρ.joint (fun i => obs i ∘ proj) Finset.univ =
        information n + (ρ.score a {false} - ρ.H (obs false ∘ proj)) +
          (ρ.score a {true} - ρ.H (obs true ∘ proj)) := by
    obtain ⟨z,h⟩ := c
    have b := info_reports push
    rw [TwoReader.info] at b
    have zero : ρ.H (a Finset.univ) = 0 := by
      rw [show a Finset.univ = fun _ => z from funext h,ρ.H_const]
    unfold information
    linarith only [zero,accounting ρ a,b]
  constructor
  · intro eq
    have c := left.constant right weak push ((TwoReader.lower ρ dec).trans_eq eq)
    have j := (le_max_right _ _).trans_eq (show max _ _ = _ from eq)
    rw [joint c] at j
    refine ⟨c,fun i => (side c i).2.mp ?_⟩
    cases i <;> linarith only [j,(side c false).1,(side c true).1]
  rintro ⟨c,k⟩
  rw [worst,joint c,← (side c false).2.mpr (k false),← (side c true).2.mpr (k true),
    max_self,add_zero,add_zero,max_eq_right (info_pos n).le]

end Coarse

/-- A strict improvement on the fair binary value with these particular laws. -/
def CanSave (n : Noise) (μ : Law U) (ν : Law V) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (ρ : Law E) (proj : E → World U V)
    (Y : Finset Bool → Type) (a : (B : Finset Bool) → E → Y B),
    ρ.Push (law n μ ν) proj ∧ Decodes (fun i => obs i ∘ proj) a ∧
      worst ρ (fun i => obs i ∘ proj) a < n.target

theorem Coarse.no_saving (left : Coarse n μ) (right : Coarse n ν) (weak : corr n ≤ 1 / 32) :
    ¬ CanSave n μ ν := by
  rintro ⟨_,_,_,_,_,_,push,dec,lt⟩
  rw [target_of_weak weak] at lt
  exact lt.not_ge (left.lower right weak push dec)

open Priority in
/-- The exact cutoff for one-sided disclosure is the first inverse
at the full information budget. -/
theorem disclosure_iff (weak : corr n ≤ 1 / 32) {q : ℝ} (pos : 0 < q) (le : q ≤ 1) :
    Masks.cost n.p q < n.target ↔ q < firstMark n (information n) := by
  have b : information n ∈ budgets n := ⟨(info_pos n).le,by linarith only [info_regime weak]⟩
  have h := fill_le_iff n b zero_lt_one ⟨pos.le,le⟩
  rw [left_zero] at h
  rw [Masks.cost,target_of_weak weak,max_lt_iff,firstMark,← not_le,← h,not_le]
  exact and_iff_left (by unfold information; linarith only [side_lt n pos le])

theorem scale_affordable (weak : corr n ≤ 1 / 32) :
    2 * scale n < Priority.firstMark n (information n) := by
  have p := (scale_mem n).1
  have le : 2 * scale n ≤ 1 := by linarith [scale_sixth weak,info_small weak]
  apply (disclosure_iff weak (by positivity) le).mp
  apply cost_lt n (by change information n ≤ _; linarith only [info_regime weak])
    (by positivity) le
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact (entropy_bounds (Ioo_subset_Icc_self (scale_mem n))).2.trans_eq (scale_eq n)

private theorem atom_le (μ : Law U) (i : U) : μ.p i ≤ 1 :=
  (Finset.single_le_sum (fun u _ => μ.p.nonneg u) (Finset.mem_univ i)).trans_eq
    μ.p.sum_eq_one

/-- A rare atom on either side is enough. The other law plays no role. -/
theorem save_of_atom (weak : corr n ≤ 1 / 32)
    (small : (∃ i, μ.p i < Priority.firstMark n (information n)) ∨
      (∃ j, ν.p j < Priority.firstMark n (information n))) : CanSave n μ ν := by
  rcases small with ⟨i,h⟩|⟨j,h⟩
  · refine ⟨_,_,_,_,_,_,(law n μ ν).push_id,raw_decodes obs (flag (mark i)),?_⟩
    simp only [Function.comp_id]
    rw [flag_cost,mark_mass]
    exact (disclosure_iff weak (μ.pos i) (atom_le μ i)).mpr h
  let off := fun _ : U => false
  have z : μ.mass off true = 0 := by simp [Law.mass,off]
  refine ⟨_,_,_,_,_,_,(law n μ ν).push_id,raw_decodes obs (priority off (mark j)),?_⟩
  simp only [Function.comp_id]
  rw [Priority.worst_eq,z,mark_mass,Priority.cost,Priority.joint,Priority.left_zero]
  have le := (disclosure_iff weak (ν.pos j) (atom_le ν j)).mpr h
  have r : 0 < n.target := (target_of_weak weak).symm ▸ info_pos n
  have e : Priority.entropy n.p 0 (ν.p j) = binEntropy (ν.p j / 2) := by
    simp [Priority.entropy,Priority.second,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have zero : side n.p 0 = 0 := by simp [side]
  rw [e,zero,add_zero]
  rw [cost,max_lt_iff] at le
  exact max_lt (max_lt le.1 r) le.2

theorem save_of_small (weak : corr n ≤ 1 / 32)
    (small : (∃ i, μ.p i ≤ 2 * scale n) ∨ (∃ j, ν.p j ≤ 2 * scale n)) :
    CanSave n μ ν := by
  apply save_of_atom weak
  exact small.imp (fun ⟨i,m⟩ => ⟨i,m.trans_lt (scale_affordable weak)⟩)
    (fun ⟨j,m⟩ => ⟨j,m.trans_lt (scale_affordable weak)⟩)

theorem CanSave.atom (h : CanSave n μ ν) (weak : corr n ≤ 1 / 32) :
    (∃ i, (1 - 96 * information n) * μ.p i < 2 * scale n) ∨
      (∃ j, (1 - 96 * information n) * ν.p j < 2 * scale n) := by
  by_contra! bad
  exact Coarse.no_saving bad.1 bad.2 weak h

end Rati.Condensation.NoisyParity.Masks.Weak
