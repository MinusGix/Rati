/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WeightLayers

/-!
# Distinct words of prescribed weights

Choose an ordered pair of different letters. Take t copies,
pad with repeated copies of the heaviest letter and insert
the reversed pair as a movable marker. Moving this marker
does not change the weight.
-/

noncomputable section
namespace Rati.Condensation.Law.Allocation
open Function

variable {E : Type} {k : ℕ}

abbrev Pair (E : Type) := {p : E × E // p.1 ≠ p.2}

def pairWeight (W : E → ℕ) (p : Pair E) := W p.val.1 * W p.val.2

def run (e : E) (p : Pair E) (t : Fin (k + 1)) (j : Fin k) :=
  if j.val < t.val then p.val else (e,e)

def track (e : E) (p : Pair E) (t i : Fin (k + 1)) : Fin (k+1) → E × E :=
  i.insertNth (α := fun _ => E × E) p.val.swap (run e p t)

private theorem run_ne (e : E) (p : Pair E) (t : Fin (k + 1)) (j : Fin k) :
    run e p t j ≠ p.val.swap := by
  unfold run
  split
  · exact fun a => p.property (congrArg Prod.fst a)
  intro a
  exact p.property ((congrArg Prod.snd a).symm.trans (congrArg Prod.fst a))

private theorem run_count (t : Fin (k + 1)) :
    (Finset.univ.filter (fun j : Fin k => j.val < t.val)).card = t.val := by
  have a : Finset.univ.filter (fun j : Fin (k+1) => j.val < t.val) = Finset.Iio t := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    rfl
  have b : (Finset.univ.filter (fun j : Fin (k+1) => j.val < t.val)).card = t.val := by
    rw [a,Fin.card_Iio]
  have u : ∑ j : Fin (k+1), (if j.val < t.val then (1:ℕ) else 0) = t.val := by
    simpa only [Finset.sum_boole,Nat.cast_id] using b
  rw [Fin.sum_univ_castSucc] at u
  simpa only [Fin.val_castSucc,Fin.val_last,ite_eq_right (show ¬ k < t.val by omega),
    add_zero,Finset.sum_boole,Nat.cast_id] using u

theorem track_eq {e : E} {p : Pair E} {t t' i i' : Fin (k + 1)}
    (a : track e p t i = track e p t' i') : t = t' ∧ i = i' := by
  have b : i = i' := by
    by_contra ne
    obtain ⟨j,w⟩ := Fin.exists_succAbove_eq ne
    have h := congrFun a i
    unfold track at h
    rw [Fin.insertNth_apply_same,← w,Fin.insertNth_apply_succAbove] at h
    exact run_ne e p t' j h.symm
  subst i'
  have z (j : Fin k) : run e p t j = run e p t' j := by
    simpa only [track,Fin.insertNth_apply_succAbove] using congrFun a (i.succAbove j)
  have u : Finset.univ.filter (fun j : Fin k => j.val < t.val) =
      Finset.univ.filter (fun j : Fin k => j.val < t'.val) := by
    refine Finset.filter_congr fun j _ => ?_
    have l := z j
    have m : p.val ≠ (e,e) :=
      fun d => p.property ((congrArg Prod.fst d).trans (congrArg Prod.snd d).symm)
    by_cases q : j.val < t.val <;> by_cases r : j.val < t'.val <;>
      simp [run,q,r,m,m.symm] at l ⊢
  exact ⟨Fin.ext ((run_count t).symm.trans ((congrArg Finset.card u).trans (run_count t'))),rfl⟩

theorem track_weight (e : E) (W : E → ℕ) (p : Pair E) (t i : Fin (k + 1)) :
    ∏ j, ((W (track e p t i j).1 : ℤ) * W (track e p t i j).2) =
      (pairWeight W p : ℤ) * ((pairWeight W p : ℤ)^t.val *
        ((W e : ℤ)^2)^(k-t.val)) := by
  rw [Fin.prod_univ_succAbove _ i]
  simp only [track,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Prod.fst_swap,
    Prod.snd_swap]
  let b := fun j : Fin k => j.val < t.val
  have u (j) : (W (run e p t j).1 : ℤ) * W (run e p t j).2 =
      if b j then (pairWeight W p : ℤ) else (W e : ℤ)^2 := by
    by_cases h : j.val < t.val <;> simp [b,run,h,pairWeight,sq]
  have c := Finset.card_filter_add_card_filter_not (s := Finset.univ) b
  rw [show (Finset.univ.filter b).card = t.val from run_count t,Finset.card_univ,
    Fintype.card_fin] at c
  have v : (Finset.univ.filter fun j => ¬ b j).card = k - t.val := by omega
  simp only [u,Finset.prod_ite,Finset.prod_const,v,
    show (Finset.univ.filter b).card = t.val from run_count t]
  simp [pairWeight,mul_comm]

end Rati.Condensation.Law.Allocation
