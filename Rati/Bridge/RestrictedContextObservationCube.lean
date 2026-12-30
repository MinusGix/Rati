/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextObservationUpper

/-!
# The two parity classes as latent tables

For even and odd Boolean assignments, every proper subset of the bits has
the same law. Flipping a missing bit identifies the two classes. Flipping
two bits inside the even class shows that each bit has mean one half.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset
namespace Parity

variable {m : ℕ}

/-- The support of the true bits in one profile. -/
def ones (x : Fin m → Bool) : Finset (Fin m) := univ.filter fun i => x i = true

def odd (x : Fin m → Bool) : Bool := decide ((ones x).card % 2 = 1)

abbrev Cube (m : ℕ) (b : Bool) := {x : Fin m → Bool // odd x = b}

def origin (m : ℕ) : Cube m false :=
  ⟨fun _ => false, by simp [odd, ones]⟩

def flip (i : Fin m) (x : Fin m → Bool) (j : Fin m) : Bool :=
  if j = i then !(x i) else x j

theorem flip_twice (i : Fin m) (x : Fin m → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip]
  simp [flip, h]

theorem odd_flip (i : Fin m) (x : Fin m → Bool) : odd (flip i x) = !(odd x) := by
  have step (y : Fin m → Bool) (h : y i = false) :
      (ones (flip i y)).card = (ones y).card + 1 := by
    have add : ones (flip i y) = insert i (ones y) := by
      ext j
      by_cases e : j = i
      · subst j; simp [ones, flip, h]
      simp [ones, flip, e]
    rw [add, card_insert_of_notMem (by simp [ones, h])]
  have jump : (ones (flip i x)).card = (ones x).card + 1 ∨
      (ones x).card = (ones (flip i x)).card + 1 := by
    cases h : x i with
    | false => exact Or.inl (step x h)
    | true => exact Or.inr (by
        simpa only [flip_twice] using step (flip i x) (by simp [flip, h]))
  rw [Bool.eq_iff_iff]
  simp only [odd, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Flipping an unobserved bit preserves every observed answer. -/
def swap (i : Fin m) : Cube m false ≃ Cube m true where
  toFun x := ⟨flip i x.val, by rw [odd_flip, x.property]; rfl⟩
  invFun x := ⟨flip i x.val, by rw [odd_flip, x.property]; rfl⟩
  left_inv x := Subtype.ext (flip_twice i x.val)
  right_inv x := Subtype.ext (flip_twice i x.val)

theorem cardinal (pos : 0 < m) (b : Bool) : Fintype.card (Cube m b) = 2 ^ (m - 1) := by
  have eq := Fintype.card_congr (swap ⟨0, pos⟩)
  have sum : Fintype.card (Cube m true) + Fintype.card (Cube m false) = 2 ^ m := by
    simp only [Cube, Fintype.card_subtype]
    have full := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Bool)))
      (fun x => odd x = true)
    simpa only [Bool.not_eq_true, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] using full
  have pow : 2 ^ m = 2 ^ (m - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel pos]
  cases b <;> omega

theorem mass_half (hm : 2 ≤ m) (i : Fin m) :
    (∑ x : Cube m false, bit (x.val i)) = (Fintype.card (Cube m false) : ℚ) / 2 := by
  let j : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have ne : i ≠ j := by
    rw [Ne, Fin.ext_iff]
    unfold j
    split <;> simp only <;> omega
  let e := (swap i).trans (swap j).symm
  have neg (x : Cube m false) : bit ((e x).val i) = 1 - bit (x.val i) := by
    change bit (flip j (flip i x.val) i) = _
    cases h : x.val i <;> norm_num [flip, ne, bit, h]
  have sum := e.sum_comp fun x => bit (x.val i)
  simp only [neg, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at sum
  linarith

theorem count_bits (x : Fin m → Bool) :
    (∑ i, bit (x i)) = ((ones x).card : ℚ) := by
  simp [bit, ones]

theorem odd_positive (x : Cube m true) : 1 ≤ (ones x.val).card := by
  have h := x.property
  simp only [odd, decide_eq_true_eq] at h
  omega

/-- At least one odd assignment is strictly above the unit lower bound. -/
theorem odd_large (hm : 3 ≤ m) : ∃ x : Cube m true, 1 < (ones x.val).card := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin m := ⟨2, by omega⟩
  let S : Finset (Fin m) := {a, b, c}
  let row := fun i => decide (i ∈ S)
  have three : (ones row).card = 3 := by
    have eq : ones row = S := Finset.ext (by simp [ones, row])
    rw [eq]
    have ab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have ac : a ≠ c := by simp [a, c, Fin.ext_iff]
    have bc : b ≠ c := by simp [b, c, Fin.ext_iff]
    rw [show S = insert a (insert b {c}) from rfl,
      card_insert_of_notMem (by simp [ab, ac]), card_insert_of_notMem (by simp [bc]),
      card_singleton]
  exact ⟨⟨row, by simp [odd, three]⟩, by change 1 < (ones row).card; omega⟩

end Parity
end Rati.Bridge.RestrictedContext.Observation
