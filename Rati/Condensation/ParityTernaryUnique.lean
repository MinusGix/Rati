/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTernaryMinimum

/-!
# Recover the canonical projection from the partition
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}
open Ternary
variable {hi : star.p ≤ n.p} {i c : Bool} {proj : E → Space}

theorem Experiment.cross (e : Experiment n μ x b) (j : Bool) (w v : E) :
    ∃ t, x j t = x j w ∧ x (!j) t = x (!j) v := by
  cases j
  · exact e.rectangle w v
  obtain ⟨t,l,r⟩ := e.rectangle v w
  exact ⟨t,r,l⟩

namespace Ternary

def flag (proj : E → Space) (j : Bool) := fires ∘ report j ∘ proj

variable (h : Projection n μ x b hi i c proj)

include h

theorem Projection.visible (j : Bool) : Function.FactorsThrough (flag proj j) (x j) :=
  fun _ _ eq => congrArg fires (h.small j eq)

theorem Projection.both (j : Bool) (a : Bool) : ∃ w, flag proj j w = a := by
  obtain ⟨w,hw⟩ := (h.push.comp (marginal n hi i c j)).surjective (some a)
  exact ⟨w,congrArg fires hw⟩

theorem Projection.first_bit {w : E} {j : Bool} (a : flag proj j w = true) :
    Words.read j (b w) = c := by
  rw [← h.bits]
  have eq : Words.read j (bitsOf c (proj w)) = bit c (report j (proj w)) := by cases j <;> rfl
  rw [eq]
  change fires (report j (proj w)) = true at a
  rcases h' : report j (proj w) with _|(_|_) <;> simp [h',fires] at a; rfl

/-- A local report fixes the whole announcement exactly when it is
a hit for the reader with priority. This recognizes the first flag
without knowing the marked value or the names of the labels. -/
theorem Projection.constant_iff (e : Experiment n μ x b) (j : Bool) (w : E) :
    (∀ v, x j v = x j w → win i (proj v) = win i (proj w)) ↔
      j = i ∧ flag proj i w = true := by
  have eq (v : E) : win i (proj v) = announce (flag proj i) (flag proj (!i)) v := rfl
  constructor
  · intro same
    obtain ⟨v,hv⟩ := h.both (!j) (!(flag proj (!j) w))
    obtain ⟨t,l,r⟩ := e.cross j w v
    have a := same t l
    have z := (h.visible (!j) r).trans hv
    rw [eq,eq] at a
    rcases show j = i ∨ j = !i by cases j <;> cases i <;> decide with rfl|rfl
    · refine ⟨rfl,?_⟩
      by_contra! bad
      have no : flag proj j w = false := Bool.eq_false_of_not_eq_true bad
      simp [announce,h.visible j l,no,z] at a
    simp only [Bool.not_not] at z
    simp [announce,z] at a
  rintro ⟨rfl,hit⟩ v k
  simp [eq,announce,h.visible _ k,hit]

omit h in
private theorem letter_ext {a d : Letter} (eq : bit c a = bit c d)
    (f : fires a = fires d) : a = d := by
  cases c <;> rcases a with _|(_|_) <;> rcases d with _|(_|_) <;> simp_all [bit,fires]

theorem Projection.unique (e : Experiment n μ x b) {j d : Bool} {q : E → Space}
    (k : Projection n μ x b hi j d q)
    (cells : ∀ w v, win i (proj w) = win i (proj v) ↔ win j (q w) = win j (q v)) :
    i = j ∧ c = d ∧ proj = q := by
  have a (w : E) : flag proj i w = true ↔ i = j ∧ flag q j w = true := by
    rw [← k.constant_iff e,← and_iff_right (rfl : i = i) (b := flag proj i w = true),
      ← h.constant_iff e]
    exact forall_congr' fun v => imp_congr_right fun _ => cells v w
  obtain ⟨w,hw⟩ := h.both i true
  obtain ⟨rfl,hw'⟩ := (a w).mp hw
  obtain rfl := (h.first_bit hw).symm.trans (k.first_bit hw')
  have first (v) : flag proj i v = flag q i v := by
    simpa using a v
  have second (v) : flag proj (!i) v = flag q (!i) v := by
    obtain ⟨u,no⟩ := h.both i false
    obtain ⟨t,l,r⟩ := e.cross i u v
    have clear := (h.visible i l).trans no
    obtain ⟨o,ho⟩ := h.push.surjective (none,none)
    have zero (j : Bool) : flag proj j o = false := by cases j <;> simp [flag,ho,report,fires]
    have no' (j : Bool) : flag q j o = false := by
      by_contra! ne
      have bitHit := k.first_bit (Bool.eq_true_of_not_eq_false ne)
      rw [← h.bits,ho] at bitHit
      cases j <;> simp [bitsOf,bit,Words.read] at bitHit
    have eq := cells t o
    change announce (flag proj i) (flag proj (!i)) t =
      announce (flag proj i) (flag proj (!i)) o ↔
      announce (flag q i) (flag q (!i)) t = announce (flag q i) (flag q (!i)) o at eq
    simpa [announce,zero,no',← first,clear,h.visible _ r,k.visible _ r] using eq
  have equal (j : Bool) (v) : report j (proj v) = report j (q v) := by
    apply letter_ext (c := c)
    · have same := (h.bits v).trans (k.bits v).symm
      cases j
      · exact congrArg Prod.fst same
      exact congrArg Prod.snd same
    rcases show j = i ∨ j = !i by cases j <;> cases i <;> decide with rfl|rfl
    · exact first v
    exact second v
  exact ⟨rfl,rfl,funext fun v => Prod.ext (equal false v) (equal true v)⟩

end Ternary

end Rati.Condensation.NoisyParity.Refined
