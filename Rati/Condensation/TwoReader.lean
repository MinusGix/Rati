/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderPrivate

/-! # Minimizing worst block excess for two readers

Keep the shared label fixed, replace each private slot by its own raw
report, and weakly improve the score on every block. The same argument
works on arbitrary finite extensions, including randomized labels.
-/

noncomputable section
namespace Rati.Condensation.TwoReader

variable {E X S : Type} [Fintype E] {Y : Finset Bool → Type}

omit [Fintype E] in
/-- If the shared record is deterministic on the base worlds and
private records add no information beyond it and the local reports,
then every nonempty slot is deterministic on those worlds. -/
theorem fixed_slot {F : Type} {π : E → F} {a : (B : Finset Bool) → E → Y B}
    {x : Bool → F → X} (shared : Function.FactorsThrough (a Finset.univ) π)
    (priv : ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, x i (π w))))
    {B : Finset Bool} (hb : B.Nonempty) : Function.FactorsThrough (a B) π := by
  intro u v he
  obtain ⟨i,hi⟩ := hb
  have mem : B ∈ cone {i} := mem_cone.mpr (Finset.singleton_subset_iff.mpr hi)
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact priv i (Prod.ext (shared he) (congrArg (x i) he))
  · exact shared he

variable (μ : Law E) (x : Bool → E → X) (a : (B : Finset Bool) → E → Y B) (s : E → S)

theorem canonical_single (i : Bool) : μ.score (part x) {i} = μ.H (x i) := by
  rw [single]
  exact μ.H_congr fun _ _ => ⟨fun h => canonical_decodes x i h,
    fun h => canonical_readable x i h⟩

/-- Maximum over the three nonempty observation blocks. -/
def worst : ℝ :=
  max (max (μ.score a {false} - μ.H (x false)) (μ.score a {true} - μ.H (x true)))
    (μ.score a Finset.univ - μ.joint x Finset.univ)

def info : ℝ := μ.H (x false) + μ.H (x true) - μ.joint x Finset.univ

def objective : ℝ :=
  max (max (μ.given s (x false)) (μ.given s (x true)))
    (info μ x + μ.given s (x false) + μ.given s (x true) - μ.H s)

/-- First singleton, second singleton and joint excess, ordered componentwise. -/
def excesses : ℝ × ℝ × ℝ :=
  (μ.score a {false} - μ.H (x false), μ.score a {true} - μ.H (x true),
    μ.score a Finset.univ - μ.joint x Finset.univ)

/-- Least possible excesses for a fixed shared partition. -/
def sharedCosts : ℝ × ℝ × ℝ :=
  (μ.given s (x false), μ.given s (x true),
    info μ x + μ.given s (x false) + μ.given s (x true) - μ.H s)

def maxExcess (v : ℝ × ℝ × ℝ) := max (max v.1 v.2.1) v.2.2

theorem maxExcess_mono : Monotone maxExcess :=
  fun _ _ le => max_le_max (max_le_max le.1 le.2.1) le.2.2

theorem maxExcess_le {v : ℝ × ℝ × ℝ} {t : ℝ} : maxExcess v ≤ t ↔ v ≤ (t,t,t) := by
  rw [maxExcess,max_le_iff,max_le_iff,and_assoc]
  rfl

theorem worst_eq_maxExcess : worst μ x a = maxExcess (excesses μ x a) := rfl

theorem objective_eq_maxExcess : objective μ x s = maxExcess (sharedCosts μ x s) := rfl

section

variable {x a}

/-- The two surpluses generate all three deviations from raw costs. -/
theorem excesses_eq (dec : Decodes x a) :
    let c := sharedCosts μ x (a Finset.univ)
    let d := privateSurplus μ x a
    excesses μ x a = (c.1 + d false, c.2.1 + d true, c.2.2 + d false + d true) := by
  refine Prod.ext (price_private μ dec false) (Prod.ext (price_private μ dec true) ?_)
  simp only [excesses,sharedCosts,info]
  linarith only [accounting μ a,price_private μ dec false,price_private μ dec true]

theorem worst_le_iff (dec : Decodes x a) (t : ℝ) :
    let c := sharedCosts μ x (a Finset.univ)
    let d := privateSurplus μ x a
    worst μ x a ≤ t ↔
      d false ≤ t - c.1 ∧ d true ≤ t - c.2.1 ∧ d false + d true ≤ t - c.2.2 := by
  rw [worst_eq_maxExcess,excesses_eq μ dec]
  simp only [maxExcess,max_le_iff,and_assoc,add_assoc]
  simp only [le_sub_iff_add_le']

theorem sharedCosts_le (dec : Decodes x a) :
    sharedCosts μ x (a Finset.univ) ≤ excesses μ x a := by
  rw [excesses_eq μ dec]
  have h (i) := surplus_nonneg μ x a i
  exact ⟨le_add_of_nonneg_right (h _),le_add_of_nonneg_right (h _),
    (le_add_of_nonneg_right (h _)).trans (le_add_of_nonneg_right (h _))⟩

theorem no_surplus (dec : Decodes x a)
    (k : ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, x i w))) :
    excesses μ x a = sharedCosts μ x (a Finset.univ) := by
  have z (i) : privateSurplus μ x a i = 0 := (surplus_zero μ i).mpr (k i)
  rw [excesses_eq μ dec]
  simp [z]

end

variable {x a} in
theorem lower (d : Decodes x a) : objective μ x (a Finset.univ) ≤ worst μ x a :=
  maxExcess_mono (sharedCosts_le μ d)

def raw (B : Finset Bool) (w : E) : S ⊕ X :=
  if B = Finset.univ then .inl (s w) else .inr (x (decide (true ∈ B)) w)

omit [Fintype E] in
theorem raw_bundle (i : Bool) (u v : E) :
    block (raw x s) (cone {i}) u = block (raw x s) (cone {i}) v ↔
      (s u, x i u) = (s v, x i v) := by
  have he (w : E) : raw x s {i} w = .inr (x i w) := by
    have ne : ({i} : Finset Bool) ≠ Finset.univ := by cases i <;> decide
    rw [raw, ite_eq_right ne]
    cases i <;> rfl
  have top (w : E) : raw x s Finset.univ w = .inl (s w) := by simp [raw]
  rw [pair, block_eq, Prod.mk.injEq]
  simp [-Fintype.univ_bool, he, top, and_comm]

omit [Fintype E] in
theorem raw_decodes : Decodes x (raw x s) :=
  fun i _ _ e => congrArg Prod.snd ((raw_bundle x s i _ _).mp e)

theorem raw_excesses : excesses μ x (raw x s) = sharedCosts μ x s := by
  have one (i : Bool) : μ.score (raw x s) {i} =
      μ.H (fun w => (s w, x i w)) := by
    rw [single]
    exact μ.H_congr (raw_bundle x s i)
  have top : μ.H (raw x s Finset.univ) = μ.H s := μ.H_congr (by simp [raw])
  have c := accounting μ (raw x s)
  rw [top,one,one] at c
  rw [excesses,sharedCosts,one,one]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [info, Law.given]
  linarith only [c]

theorem raw_worst : worst μ x (raw x s) = objective μ x s :=
  congrArg maxExcess (raw_excesses μ x s)

end Rati.Condensation.TwoReader
