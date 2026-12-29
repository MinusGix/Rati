/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Activation

/-!
# When do optional signals leave the value of a trigger unchanged?

Fix the trigger T and allow any subset of a disjoint set U to be added.
With nonnegative fees one can test equality of all completion values by
checking just singletons and pairs. A singleton checks its gross gain against unpaid fees.
A pair detects a positive fee that the two singletons would pay twice.

Equality of decisions on observed requests is a separate condition.
-/

namespace Rati.Bridge.ActivationSupport

open Finset Activation

variable {S B : Type} [DecidableEq S] [Fintype B]
    (seen : B → Finset S) (p : S → ℚ) (cost : B → ℚ) {T U C : Finset S}

/-- Fees remaining after the base trigger has fired. -/
def unpaid (T : Finset S) (b : B) : ℚ :=
  if ∃ s ∈ T, s ∈ seen b then 0 else cost b

theorem unpaid_eq_zero_iff (hc : ∀ b, 0 ≤ cost b) (T : Finset S) (b : B) :
    unpaid seen cost T b = 0 ↔ (0 < cost b → b ∈ active seen T) := by
  rw [unpaid, mem_active]
  split
  · rename_i hit
    exact iff_of_true rfl (fun _ => hit)
  · rename_i miss
    exact ⟨fun eq pos => (pos.ne' eq).elim,
      fun h => le_antisymm (le_of_not_gt fun pos => miss (h pos)) (hc b)⟩

private theorem union_value [DecidableEq B] {A D : Finset S} (h : Disjoint A D) :
    net seen p cost (A ∪ D) = net seen p cost A + net seen p cost D +
      ∑ b ∈ active seen A ∩ active seen D, cost b := by
  have gap := complementarity seen p cost A D
  rw [disjoint_iff_inter_eq_empty.mp h, net_empty,
    show active seen ∅ = ∅ by ext; simp, sdiff_empty] at gap
  linarith

/-- The gain from a disjoint extension is another activation problem
with fees zeroed on blocks already reached. Fees may be signed here. -/
theorem contract (h : Disjoint T C) :
    net seen p cost (T ∪ C) - net seen p cost T =
      net seen p (unpaid seen cost T) C := by
  classical
  have eq : active seen T ∩ active seen C =
      (active seen C).filter (fun b => ∃ s ∈ T, s ∈ seen b) := by
    ext b
    simp [and_comm]
  have fees : ∑ b ∈ active seen C, unpaid seen cost T b =
      ∑ b ∈ active seen C, cost b - ∑ b ∈ active seen T ∩ active seen C, cost b := by
    rw [eq, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold unpaid
    split <;> simp
  rw [union_value seen p cost h]
  unfold net
  rw [fees]
  ring

/-- If no two signals share a nonzero fee, the whole value separates
into singleton values. This direction also works with signed fees. -/
theorem sum_singletons
    (separate : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → ∀ b, s ∈ seen b → t ∈ seen b → cost b = 0)
    (sub : C ⊆ U) :
    net seen p cost C = ∑ s ∈ C, net seen p cost {s} := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert s D hs ih =>
    obtain ⟨su, du⟩ := insert_subset_iff.mp sub
    have free : ∑ b ∈ active seen {s} ∩ active seen D, cost b = 0 := by
      apply sum_eq_zero
      intro b hb
      obtain ⟨hit, other⟩ := mem_inter.mp hb
      obtain ⟨t, ht, ht'⟩ := (mem_active _ _ _).mp other
      exact separate s su t (du ht) (fun e => hs (e ▸ ht)) b (by simpa using hit) ht'
    rw [sum_insert hs, ← singleton_union, union_value seen p cost (by simpa using hs),
      free, add_zero, ih du]

/-- Given two neutral singleton extensions, their joint extension is
neutral exactly when every positive shared fee was already paid. -/
theorem pair_iff (hc : ∀ b, 0 ≤ cost b) {s t : S} (hs : s ∉ T) (ht : t ∉ T) (ne : s ≠ t)
    (one : net seen p cost (T ∪ {s}) = net seen p cost T)
    (two : net seen p cost (T ∪ {t}) = net seen p cost T) :
    net seen p cost (T ∪ {s, t}) = net seen p cost T ↔
      ∀ b, s ∈ seen b → t ∈ seen b → 0 < cost b → b ∈ active seen T := by
  classical
  have nn (b : B) : 0 ≤ unpaid seen cost T b := by
    unfold unpaid
    split
    · exact le_rfl
    · exact hc b
  rw [← sub_eq_zero, contract seen p cost (by simp [hs])] at one
  rw [← sub_eq_zero, contract seen p cost (by simp [ht])] at two
  rw [← sub_eq_zero, contract seen p cost (by simp [hs, ht]),
    ← singleton_union, union_value seen p _ (by simp [ne]), one, two, zero_add, zero_add,
    sum_eq_zero_iff_of_nonneg (fun b _ => nn b)]
  simp [unpaid_eq_zero_iff seen cost hc]

/-- Exact constancy criterion. A positive shared fee is harmless precisely
when the base trigger has already reached its block. No finiteness of the
ambient signal type is needed. -/
theorem constant_iff (hc : ∀ b, 0 ≤ cost b) (d : Disjoint T U) :
    (∀ C ⊆ U, net seen p cost (T ∪ C) = net seen p cost T) ↔
      (∀ s ∈ U, net seen p cost (T ∪ {s}) = net seen p cost T) ∧
      (∀ s ∈ U, ∀ t ∈ U, s ≠ t → ∀ b, s ∈ seen b → t ∈ seen b →
        0 < cost b → b ∈ active seen T) := by
  constructor
  · intro all
    have one (s) (hs : s ∈ U) := all {s} (singleton_subset_iff.mpr hs)
    refine ⟨one, fun s hs t ht ne => ?_⟩
    exact (pair_iff seen p cost hc (disjoint_right.mp d hs) (disjoint_right.mp d ht)
      ne (one s hs) (one t ht)).mp
      (all {s, t} (insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩))
  · rintro ⟨one, apart⟩ D sub
    have separate : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → ∀ b, s ∈ seen b → t ∈ seen b →
        unpaid seen cost T b = 0 :=
      fun s hs t ht ne b sb tb =>
        (unpaid_eq_zero_iff seen cost hc T b).mpr (apart s hs t ht ne b sb tb)
    rw [← sub_eq_zero, contract seen p cost (d.mono_right sub),
      sum_singletons seen p _ separate sub]
    refine sum_eq_zero fun s hs => ?_
    rw [← contract seen p cost (d.mono_right (singleton_subset_iff.mpr (sub hs)))]
    exact sub_eq_zero.mpr (one s (sub hs))

/-- Testing all singleton and pair completions suffices even when a
single fee can be shared by arbitrarily many optional signals. -/
theorem constant_iff_singletons_pairs (hc : ∀ b, 0 ≤ cost b) (d : Disjoint T U) :
    (∀ C ⊆ U, net seen p cost (T ∪ C) = net seen p cost T) ↔
      (∀ s ∈ U, net seen p cost (T ∪ {s}) = net seen p cost T) ∧
      (∀ s ∈ U, ∀ t ∈ U, s ≠ t → net seen p cost (T ∪ {s, t}) = net seen p cost T) := by
  constructor
  · intro all
    exact ⟨fun s hs => all {s} (singleton_subset_iff.mpr hs),
      fun s hs t ht _ => all {s, t} (insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩)⟩
  · rintro ⟨one, pairs⟩
    refine (constant_iff seen p cost hc d).mpr ⟨one, fun s hs t ht ne => ?_⟩
    exact (pair_iff seen p cost hc (disjoint_right.mp d hs) (disjoint_right.mp d ht)
      ne (one s hs) (one t ht)).mp (pairs s hs t ht ne)

omit [Fintype B] in
/-- Decisions agree on every observed signal for every completion exactly
when all optional signals are absent. This is independent of payoff. -/
theorem decisions_iff (d : Disjoint T U) :
    (∀ C ⊆ U, ∀ b s, s ∈ seen b → (s ∈ T ∪ C ↔ s ∈ T)) ↔
      ∀ s ∈ U, ∀ b, s ∉ seen b := by
  constructor
  · intro same s hs b sb
    exact disjoint_right.mp d hs ((same U Subset.rfl b s sb).mp (mem_union_right _ hs))
  · intro absent D sub b s sb
    exact ⟨fun h => (mem_union.mp h).elim id fun hs => (absent s (sub hs) b sb).elim,
      mem_union_left _⟩

/-- Unobserved signals with zero gross leave both the active blocks and
the total payoff unchanged, even for signed fees. -/
theorem absent (miss : ∀ s ∈ U, ∀ b, s ∉ seen b) (zero : ∀ s ∈ U, p s = 0)
    (T : Finset S) (sub : C ⊆ U) :
    active seen (T ∪ C) = active seen T ∧ net seen p cost (T ∪ C) = net seen p cost T := by
  have blocks : active seen (T ∪ C) = active seen T := by
    ext b
    rw [mem_active, mem_active]
    constructor
    · rintro ⟨s, h, sb⟩
      exact ⟨s, (mem_union.mp h).elim id fun hs => (miss s (sub hs) b sb).elim, sb⟩
    · rintro ⟨s, h, sb⟩
      exact ⟨s, mem_union_left _ h, sb⟩
  have margin : ∑ s ∈ T, p s = ∑ s ∈ T ∪ C, p s :=
    sum_subset subset_union_left fun s h out => zero s (sub ((mem_union.mp h).resolve_left out))
  exact ⟨blocks, by rw [net, net, blocks, margin]⟩

/-- On an actual trace, absence already implies zero gross. No conditions
on the individual gains, block probabilities or fees are needed. -/
theorem absent_trace {I : B → Type} [∀ b, Fintype (I b)]
    (μ : Rati.Learning.ProbDist B ℚ) (signal : ∀ b, I b → S) (gain : ∀ b, I b → ℚ)
    (miss : ∀ b i, signal b i ∉ U) (T : Finset S) (sub : C ⊆ U) :
    active (signals signal) (T ∪ C) = active (signals signal) T ∧
      net (signals signal) (gross μ signal gain) cost (T ∪ C) =
      net (signals signal) (gross μ signal gain) cost T := by
  refine absent _ _ _ ?_ ?_ T sub
  · intro s hs b hit
    obtain ⟨i, _, rfl⟩ := mem_image.mp hit
    exact miss b i hs
  · intro s hs
    unfold gross Rati.Learning.ProbDist.expect
    refine sum_eq_zero fun b _ => ?_
    have no (i) : signal b i ≠ s := fun e => miss b i (e.symm ▸ hs)
    simp [no]

/-- Paying one to gain one is neutral despite a change of decision. -/
theorem tie :
    let hits : Unit → Finset Bool := fun _ => {true}
    net hits (fun _ => 1) (fun _ => 1) {true} = net hits (fun _ => 1) (fun _ => 1) ∅ ∧
      active hits {true} ≠ active hits ∅ := by
  decide +kernel

/-- Nonnegativity matters. Charge one on the triple and credit one on
each pair. All singleton and pair checks pass, yet the triple loses one. -/
theorem signed_counterexample :
    let hits : Option (Fin 3) → Finset (Fin 3) := fun b => b.elim univ (fun s => univ.erase s)
    let value := net hits (fun _ => -1) (fun b => b.elim 1 (fun _ => -1))
    (∀ s, value {s} = 0) ∧ (∀ s t, value {s, t} = 0) ∧ value univ = -1 := by
  decide +kernel

end Rati.Bridge.ActivationSupport
