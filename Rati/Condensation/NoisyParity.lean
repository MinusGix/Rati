/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Canonical
import Rati.Condensation.Correspondence

/-! # Parity with a noisy link and two independent private masks

Each report is the original pair of bits. A disagreement of their XORs has
probability p. All sixteen pairs are supported as soon as p is positive.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity
open Rati.Learning

abbrev Report := Bool × Bool
abbrev World := Report × Report

def bit (a : Report) := xor a.1 a.2
def left (w : World) := bit w.1
def right (w : World) := bit w.2
def obs (i : Bool) (w : World) := if i then w.2 else w.1

structure Noise where
  p : ℝ
  pos : 0 < p
  small : p < 1 / 2

namespace Noise

theorem p_injective : Function.Injective Noise.p := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl
  rfl

variable (n : Noise)

def weight (w : World) := if left w = right w then (1 - n.p) / 8 else n.p / 8

def law : Law World where
  p := {
    prob := n.weight
    nonneg := by
      intro x
      unfold weight
      split <;> linarith [n.pos, n.small]
    sum_eq_one := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num [weight, left, right, bit]
      ring }
  pos := by
    intro x
    change 0 < n.weight x
    unfold weight
    split <;> linarith [n.pos, n.small]

theorem connected (x y : World) : part obs Finset.univ x = part obs Finset.univ y :=
  (visible obs Finset.univ (i := false) (Finset.mem_univ _)
    (show obs false x = obs false (x.1, y.2) from rfl)).trans
    (visible obs Finset.univ (i := true) (Finset.mem_univ _) rfl)

theorem constant {S : Type} {s : World → S}
    (h : ∀ i, Function.FactorsThrough s (obs i)) (x y : World) : s x = s y :=
  (universal obs Finset.univ s).mpr (fun i _ => h i) (connected x y)

theorem left_mass (a : Report) : n.law.mass Prod.fst a = 1 / 4 := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;>
    norm_num [Law.mass, law, weight, left, right, bit, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    ring

theorem right_mass (a : Report) : n.law.mass Prod.snd a = 1 / 4 := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;>
    norm_num [Law.mass, law, weight, left, right, bit, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    ring

/-- The masks cannot rescue exact perfection. The Markov identity at the
all-zero reports alone would force p = 1/2. -/
theorem no_perfect : ¬ HasPerfect obs n.law := by
  intro h
  have perf := canonical_iff.mp h
  obtain ⟨dec, read, mk⟩ := (perfect_iff _ _ _).mp perf
  let t := fun i => block (part obs) (cone {i})
  let z := block (part obs) (cone {false} ∩ cone {true})
  have eq (i : Bool) (x y : World) : t i x = t i y ↔ obs i x = obs i y :=
    ⟨fun e => dec i e, fun e => read i e⟩
  have same (x y : World) : z x = z y := by
    apply constant
    intro i a b e
    cases i
    · exact block_mono _ Finset.inter_subset_left (read false e)
    · exact block_mono _ Finset.inter_subset_right (read true e)
  let o : World := ((false,false),(false,false))
  have test := mk _ _ (upper_cone (Finset.singleton_nonempty false))
    (upper_cone (Finset.singleton_nonempty true)) o o rfl
  have mz : n.law.mass z (z o) = 1 := by
    rw [Law.mass, ← n.law.p.sum_eq_one]
    exact Finset.sum_congr rfl fun w _ => ite_eq_left (same w o)
  have mt (i : Bool) : n.law.mass (t i) (t i o) = 1 / 4 := by
    have hm : n.law.mass (t i) (t i o) = n.law.mass (obs i) (obs i o) := by
      simp only [Law.mass, eq]
      apply Finset.sum_congr rfl
      intro w _
      by_cases e : obs i w = obs i o <;> simp [e]
    rw [hm]
    cases i
    · exact left_mass n _
    · exact right_mass n _
  have both : n.law.mass (fun w => (t false w, t true w)) (t false o, t true o) =
      (1 - n.p) / 8 := by
    have iff (w : World) : (t false w, t true w) = (t false o, t true o) ↔ w = o := by
      rw [Prod.mk.injEq, eq, eq]
      exact Prod.ext_iff.symm
    simp only [Law.mass, iff]
    simp [law, weight, left, right, o]
  change n.law.mass (fun w => (t false w, t true w)) (t false o, t true o) *
    n.law.mass z (z o) = n.law.mass (t false) (t false o) * n.law.mass (t true) (t true o) at test
  rw [both, mz, mt, mt] at test
  linarith [n.small]

end Noise
end Rati.Condensation.NoisyParity
