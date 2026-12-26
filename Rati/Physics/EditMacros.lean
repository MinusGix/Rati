/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.EditFactors

/-!
# When does introducing a macro preserve an independent split?

Each new instruction expands to an old edit word. Every old edit remains
available. A proposed division of the new instructions works exactly when
it works on the old edits and every instruction is invisible on the other side
in all contexts. In particular, a redundant instruction can fuse factors.
-/

@[expose] public section

namespace Rati.Physics.EditFactors

variable {I J X : Type}

/-- Execute the expanded word. The macro itself leaves no extra record. -/
def extend (run : List I → X) (code : J → List I) (w : List J) : X :=
  run (w.flatMap code)

/-- Can the A replay ever detect the insertion of this word? Prefixes vary
the starting point and suffixes can expose a latent difference. -/
def Invisible (run : List I → X) (A : Set I) (word : List I) : Prop :=
  ∀ p q, run (keep A (p ++ word ++ q)) = run (keep A (p ++ q))

variable {run : List I → X} {code : J → List I} {old : I → J} {A : Set I} {B : Set J}

private theorem keep_map (old : I → J) (B : Set J) (w : List I) :
    keep B (w.map old) = (keep (old ⁻¹' B) w).map old := by
  rw [keep, List.filter_map]
  rfl

theorem expand_old (base : ∀ i, code (old i) = [i]) (u : List I) :
    (u.map old).flatMap code = u := by
  induction u <;> simp_all

/-- The set of possible results cannot change. -/
theorem range_extend (run : List I → X) (base : ∀ i, code (old i) = [i]) :
    Set.range (extend run code) = Set.range run := by
  ext x
  exact ⟨fun ⟨w, hw⟩ => ⟨w.flatMap code, hw⟩,
    fun ⟨u, hu⟩ => ⟨u.map old, by rw [extend, expand_old base, hu]⟩⟩

theorem Cut.restrict (h : Cut (extend run code) B) (base : ∀ i, code (old i) = [i]) :
    Cut run (old ⁻¹' B) := by
  intro u v
  simpa only [keep_map, extend, expand_old base, Set.preimage_compl] using
    h (u.map old) (v.map old)

theorem Cut.invisible (h : Cut (extend run code) B) (base : ∀ i, code (old i) = [i])
    (j : J) (hj : j ∉ B) : Invisible run (old ⁻¹' B) (code j) := by
  intro p q
  have same : extend run code ((p ++ code j ++ q).map old) =
      extend run code (p.map old ++ [j] ++ q.map old) := by
    simp only [extend, List.flatMap_append, expand_old base, List.flatMap_singleton]
  have proj := ((h _ _).mp same).1
  simp only [keep_map, keep_append, drop_one hj, List.append_nil] at proj
  simpa only [extend, List.flatMap_append, expand_old base, keep_append] using proj

private theorem erase (silent : ∀ j ∉ B, Invisible run A (code j)) (w : List J)
    (p : List I) :
    run (keep A (p ++ w.flatMap code)) =
      run (keep A (p ++ (keep B w).flatMap code)) := by
  induction w generalizing p with
  | nil => rfl
  | cons j w ih =>
    rw [List.flatMap_cons, ← List.append_assoc]
    by_cases hj : j ∈ B
    · have eq : keep B (j :: w) = j :: keep B w := by simp [keep, hj]
      rw [eq, List.flatMap_cons, ← List.append_assoc, ih]
    · have eq : keep B (j :: w) = keep B w := by simp [keep, hj]
      rw [eq, silent j hj p _, ih]

private theorem replay (ha : Cut run A)
    (outside : ∀ j ∉ B, Invisible run A (code j))
    (inside : ∀ j ∈ B, Invisible run Aᶜ (code j)) (w : List J) :
    run (keep A (w.flatMap code)) = extend run code (keep B w) := by
  apply (ha _ _).mpr
  constructor
  · rw [keep_keep, Set.inter_self]
    simpa only [List.nil_append] using erase outside w []
  · rw [keep_keep, Set.compl_inter_self, keep_empty]
    have h := erase (B := Bᶜ) (A := Aᶜ) (code := code) (run := run)
      (fun j hj => inside j (by simpa using hj)) (keep B w) []
    simpa only [List.nil_append, keep_keep, Set.compl_inter_self, keep_empty,
      List.flatMap_nil, keep_nil] using h.symm

/-- Exact criterion for a proposed cut after introducing arbitrary many macros.
An instruction may mention edits from both sides if its net effect is local. -/
theorem cut_extend_iff (run : List I → X) (base : ∀ i, code (old i) = [i]) (B : Set J) :
    Cut (extend run code) B ↔ Cut run (old ⁻¹' B) ∧
      (∀ j ∉ B, Invisible run (old ⁻¹' B) (code j)) ∧
      (∀ j ∈ B, Invisible run (old ⁻¹' B)ᶜ (code j)) := by
  constructor
  · intro h
    refine ⟨h.restrict base, h.invisible base, fun j hj => ?_⟩
    simpa only [Set.preimage_compl] using h.compl.invisible base j (by simpa using hj)
  · rintro ⟨ha, outside, inside⟩ u v
    have other (w : List J) := replay (B := Bᶜ) ha.compl
      (fun j hj => inside j (by simpa using hj))
      (fun j hj => by rw [compl_compl]; exact outside j hj) w
    rw [← replay ha outside inside u, ← replay ha outside inside v, ← other u, ← other v]
    exact ha _ _

/-- An effective edit changes the result somewhere, possibly after a later probe. -/
def Effective (run : List I → X) (i : I) : Prop :=
  ∃ p q, run (p ++ [i] ++ q) ≠ run (p ++ q)

private theorem visible {i : I} (h : Cut run A) (hi : i ∈ A) (eff : Effective run i)
    {w : List I} (hw : keep A w = [i]) : ¬ Invisible run A w := by
  obtain ⟨p, q, diff⟩ := eff
  intro inv
  apply diff
  apply (h _ _).mpr
  constructor
  · simpa only [keep_append, keep_one hi, hw] using inv p q
  · rw [keep_append, keep_append, drop_one (A := Aᶜ) (by simpa using hi),
      List.append_nil, keep_append]

/-- Naming the composite of two effective edits as one indivisible instruction
forces them into a common block, even if their effects commute. -/
theorem macro_fuses (base : ∀ i, code (old i) = [i]) {i j : I} {m : J}
    (hi : Effective run i) (hj : Effective run j) (macroEq : code m = [i, j]) :
    old j ∈ component (extend run code) (old i) := by
  have forward (B) (h : Cut (extend run code) B) (inB : old i ∈ B) : old j ∈ B := by
    by_contra out
    obtain ⟨cut, left, right⟩ := (cut_extend_iff run base B).mp h
    have ii : i ∈ old ⁻¹' B := inB
    have jj : j ∉ old ⁻¹' B := out
    by_cases hm : m ∈ B
    · apply visible cut.compl jj hj _ (right m hm)
      rw [macroEq, show [i, j] = [i] ++ [j] from rfl, keep_append]
      simp [ii, jj]
    · apply visible cut ii hi _ (left m hm)
      rw [macroEq, show [i, j] = [i] ++ [j] from rfl, keep_append]
      simp [ii, jj]
  intro B h
  exact ⟨forward B h, fun hj' => by
    by_contra hi'
    exact forward Bᶜ h.compl hi' hj'⟩

end Rati.Physics.EditFactors
