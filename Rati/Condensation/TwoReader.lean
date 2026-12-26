/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Canonical
import Rati.Condensation.Correspondence

/-! # Minimizing worst block excess for two readers

Keep the shared label fixed, replace each private slot by its own raw
report, and weakly improve the score on every block. The same argument
works on arbitrary finite extensions, including randomized labels.
-/

noncomputable section
namespace Rati.Condensation.TwoReader

variable {E X S : Type} [Fintype E] {Y : Finset Bool → Type}

theorem pair (i : Bool) : cone {i} = {{i}, Finset.univ} := by cases i <;> decide

theorem single {Y : Finset Bool → Type} (μ : Law E)
    (a : (B : Finset Bool) → E → Y B) (i : Bool) :
    μ.score a {i} = μ.joint a (cone {i}) := by
  have ne : ({i} : Finset Bool) ≠ Finset.univ := by cases i <;> decide
  have erase : (cone {i}).erase {i} = {Finset.univ} := by cases i <;> decide
  have top : cone (Finset.univ : Finset Bool) = {Finset.univ} := by decide
  rw [Law.score, touch_one, Rank.cost, pair,
    Finset.sum_insert (by simpa only [Finset.mem_singleton] using ne),
    Finset.sum_singleton, Rank.charge, Rank.charge, erase, top, Finset.erase_singleton]
  change μ.joint a (cone {i}) - μ.joint a {Finset.univ} +
      (μ.joint a {Finset.univ} - μ.joint a ∅) = _
  rw [Law.joint_empty, sub_zero, sub_add_cancel, pair]

theorem accounting {Y : Finset Bool → Type} (μ : Law E)
    (a : (B : Finset Bool) → E → Y B) :
    μ.score a Finset.univ + μ.H (a Finset.univ) = μ.score a {false} + μ.score a {true} := by
  have cost := (μ.profile a).cost_modular (touch {false}) (touch {true})
  rw [show touch {false} ∪ touch {true} = touch (Finset.univ : Finset Bool) by decide,
    show touch {false} ∩ touch {true} = {Finset.univ} by decide] at cost
  have both : (μ.profile a).cost {Finset.univ} = μ.H (a Finset.univ) := by
    rw [Rank.cost, Finset.sum_singleton, Rank.charge,
      show cone (Finset.univ : Finset Bool) = {Finset.univ} by decide, Finset.erase_singleton]
    change μ.joint a {Finset.univ} - μ.joint a ∅ = _
    rw [Law.joint_empty, sub_zero, Law.joint_singleton]
  rw [both] at cost
  exact cost

/-- A private record pays no extra entropy exactly when the observation
and shared record together determine it. -/
theorem private_cost {x : Bool → E → X} {a : (B : Finset Bool) → E → Y B} (μ : Law E)
    (dec : Decodes x a) (i : Bool) :
    μ.given (a Finset.univ) (x i) ≤ μ.score a {i} - μ.H (x i) ∧
    (μ.given (a Finset.univ) (x i) = μ.score a {i} - μ.H (x i) ↔
      Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, x i w))) := by
  have h : Function.FactorsThrough (fun w => (a Finset.univ w, x i w)) (block a (cone {i})) :=
    fun _ _ he => Prod.ext ((block_eq a).mp he _ (mem_cone.mpr (Finset.subset_univ _))) (dec i he)
  rw [Law.given, single, Law.joint, sub_le_sub_iff_right, sub_left_inj]
  refine ⟨μ.H_mono h, (μ.H_eq_iff h).trans ?_⟩
  constructor
  · exact fun k _ _ he => (block_eq a).mp (k he) {i} (mem_cone.mpr (Finset.Subset.refl _))
  · intro k u v he
    apply (block_eq a).mpr
    rw [pair]
    intro B hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact k he
    · exact (Prod.mk.inj he).1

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

variable {x a} in
theorem lower (d : Decodes x a) : objective μ x (a Finset.univ) ≤ worst μ x a := by
  have le (i : Bool) := (private_cost μ d i).1
  unfold objective worst info
  apply max_le_max (max_le_max (le false) (le true))
  linarith only [le false, le true, accounting μ a]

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

theorem raw_worst : worst μ x (raw x s) = objective μ x s := by
  have one (i : Bool) : μ.score (raw x s) {i} =
      μ.H (fun w => (s w, x i w)) := by
    rw [single]
    exact μ.H_congr (raw_bundle x s i)
  have top : μ.H (raw x s Finset.univ) = μ.H s := by
    apply μ.H_congr
    simp [raw]
  have c := accounting μ (raw x s)
  rw [top, one, one] at c
  unfold worst objective info Law.given
  rw [one, one]
  exact congrArg (max _) (by linarith only [c])

end Rati.Condensation.TwoReader
