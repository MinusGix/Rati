/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlRequests
public import Rati.Physics.ControlWidth

/-!
# How a shared register changes the independent parts of a service

Rows are requests and columns are contexts. Each row must be a possible
suffix behavior. At one slot all rows coincide. With enough slots the rows
can be selected independently for each distinguishable signal. At every
intermediate finite capacity all variable entries form one component.
-/

@[expose] public section

namespace Rati.Physics.ControlFactors

variable {Q E T M : Type} {V : E → Type} {R : Set ((e : E) → V e)}
  {signal : Q → T} {B : Set (Q × E)}

/-- Input pairs need not be directly accessible to the program. -/
abbrev Responses (Q : Type) (V : E → Type) := (p : Q × E) → V p.2

def rows (f : Responses Q V) (q : Q) (e : E) : V e := f (q, e)

/-- Independent choice of one available response per distinguishable signal. -/
def freeTables (signal : Q → T) (R : Set ((e : E) → V e)) : Set (Responses Q V) :=
  {f | (∀ q, rows f q ∈ R) ∧ Function.FactorsThrough (rows f) signal}

/-- One register is shared by all columns of all requests. -/
def tables (M : Type) (signal : Q → T) (R : Set ((e : E) → V e)) : Set (Responses Q V) :=
  {f | f ∈ freeTables signal R ∧ Width M (rows f)}

theorem tables_of_room (room : Width M signal ∨ Nonempty (R ↪ M)) :
    tables M signal R = freeTables signal R := by
  refine Set.ext fun f => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases room with enough | small
  · exact enough.of_factors id h.2
  · obtain ⟨e⟩ := small
    have sub : Set.range (rows f) ⊆ R := by
      rintro _ ⟨q, rfl⟩
      exact h.1 q
    exact ⟨(Set.embeddingOfSubset _ _ sub).trans e⟩

theorem tables_of_one [Unique M] :
    tables M signal R = freeTables (fun _ : Q => ()) R := by
  refine Set.ext fun f => ⟨fun h => ⟨h.1.1, ?_⟩, fun h => ?_⟩
  · obtain ⟨e⟩ := h.2
    intro i j _
    exact congrArg Subtype.val (e.injective
      (Subsingleton.elim (e (Set.rangeFactorization (rows f) i))
        (e (Set.rangeFactorization (rows f) j))))
  · refine ⟨⟨h.1, fun _ _ _ => h.2 rfl⟩, ⟨⟨fun _ => default, ?_⟩⟩⟩
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ _
    exact Subtype.ext (@h.2 i j rfl)

private def sectionAt (B : Set (Q × E)) (q : Q) : Set E := {e | (q, e) ∈ B}

private theorem rows_splice (B : Set (Q × E)) (f g : Responses Q V) (q : Q) :
    rows (splice B f g) q = splice (sectionAt B q) (rows f q) (rows g q) := by
  classical
  funext e
  by_cases a : (q, e) ∈ B <;> simp [rows, splice, sectionAt, a]

/-- A column with at least two different available values. -/
def Varies (R : Set ((e : E) → V e)) (e : E) : Prop := ∃ x y : R, x.val e ≠ y.val e

private theorem fixed {e : E} (h : ¬ Varies R e) {x y} (hx : x ∈ R) (hy : y ∈ R) :
    x e = y e := by
  by_contra ne
  exact h ⟨⟨x, hx⟩, ⟨y, hy⟩, ne⟩

/-- With enough room, choose a cut of the suffix menu at each signal.
Forced entries have no effect on the test. -/
theorem cut_freeTables_iff :
    Cut (freeTables signal R) B ↔
      (∀ q, Cut R {e | (q, e) ∈ B}) ∧
      ∀ i j, signal i = signal j → ∀ e, Varies R e → ((i, e) ∈ B ↔ (j, e) ∈ B) := by
  classical
  constructor
  · intro cut
    have together (x y : R) :
        (fun p : Q × E => if p ∈ B then x.val p.2 else y.val p.2) ∈ freeTables signal R :=
      cut (fun p => x.val p.2) ⟨fun _ => x.property, fun _ _ _ => rfl⟩
        (fun p => y.val p.2) ⟨fun _ => y.property, fun _ _ _ => rfl⟩
    constructor
    · intro q x hx y hy
      have h := (together ⟨x, hx⟩ ⟨y, hy⟩).1 q
      unfold rows at h
      exact h
    · rintro i j eq e ⟨x, y, ne⟩
      have h := congrFun ((together x y).2 eq) e
      by_cases a : (i, e) ∈ B <;> by_cases b : (j, e) ∈ B <;>
        simp [rows, a, b, ne, Ne.symm ne] at h ⊢
  · rintro ⟨cuts, same⟩ f hf g hg
    constructor
    · intro q
      rw [rows_splice]
      exact cuts q _ (hf.1 q) _ (hg.1 q)
    · intro i j eq
      rw [rows_splice, rows_splice, hf.2 eq, hg.2 eq]
      funext e
      by_cases active : Varies R e
      · by_cases b : (j, e) ∈ B <;> simp [splice, sectionAt, same i j eq e active, b]
      · simp [splice, fixed active (hf.1 j) (hg.1 j)]

private theorem repeat_row [Nonempty M] (x : R) :
    (fun p : Q × E => x.val p.2) ∈ tables M signal R := by
  obtain ⟨m⟩ := ‹Nonempty M›
  exact ⟨⟨fun _ => x.property, fun _ _ _ => rfl⟩,
    Width.of_cover (fun _ => x.val) (fun _ => ⟨m, rfl⟩)⟩

private theorem from_signals (f : Set.range signal → R) (h : Width M f) :
    (fun p : Q × E => (f (Set.rangeFactorization signal p.1)).val p.2)
      ∈ tables M signal R :=
  ⟨⟨fun q => (f (Set.rangeFactorization signal q)).property, fun a b eq => by
    have same : Set.rangeFactorization signal a = Set.rangeFactorization signal b := Subtype.ext eq
    exact congrArg (fun i => (f i).val) same⟩,
    h.of_factors (Set.rangeFactorization signal) (fun _ _ eq => congrArg Subtype.val eq)⟩

private theorem section_splice (B : Set (Q × E)) (q : Q) (x y z w : (e : E) → V e) :
    splice (sectionAt B q) (splice (sectionAt B q) x y) (splice (sectionAt B q) z w) =
      splice (sectionAt B q) x w := by
  funext e
  by_cases a : e ∈ sectionAt B q <;> simp [a]

/-- Apply rigidity to the splices on whole suffix behaviors at representatives
of the observed signals. Equal signals force equal splices on all rows. -/
private theorem projection [Finite M] [Nontrivial M]
    (many : Nonempty (Option M ↪ Set.range signal)) (rich : Nonempty (Option M ↪ R))
    (cut : Cut (tables M signal R) B) :
    (∀ q (x y : R), splice (sectionAt B q) x.val y.val = x.val) ∨
      ∀ q (x y : R), splice (sectionAt B q) x.val y.val = y.val := by
  let rep := Set.rangeSplitting signal
  have hit (i : Set.range signal) : Set.rangeFactorization signal (rep i) = i :=
    Subtype.ext (Set.apply_rangeSplitting _ _)
  have mix (x y : R) := cut _ (repeat_row x) _ (repeat_row y)
  have inside (q : Q) (x y : R) : splice (sectionAt B q) x.val y.val ∈ R := by
    have e := (mix x y).1.1 q
    rw [rows_splice] at e
    exact e
  let d (i : Set.range signal) (x y : R) : R :=
    ⟨splice (sectionAt B (rep i)) x.val y.val, inside _ _ _⟩
  have atRow (q : Q) (x y : R) :
      splice (sectionAt B q) x.val y.val = (d (Set.rangeFactorization signal q) x y).val := by
    have h := (mix x y).1.2 (Set.apply_rangeSplitting signal (Set.rangeFactorization signal q))
    rw [rows_splice, rows_splice] at h
    exact h.symm
  have ok : Width.Preserves M d := by
    intro f g hf hg
    have w := (cut _ (from_signals f hf) _ (from_signals g hg)).2
    apply w.of_factors rep
    intro i j eq
    apply Subtype.ext
    simp only [Function.comp_apply, rows_splice] at eq
    change splice _ (f (Set.rangeFactorization signal (rep i))).val
      (g (Set.rangeFactorization signal (rep i))).val =
        splice _ (f (Set.rangeFactorization signal (rep j))).val
          (g (Set.rangeFactorization signal (rep j))).val at eq
    rw [hit, hit] at eq
    exact eq
  have diag (t) (x : R) : d t x x = x :=
    Subtype.ext (funext fun e => by simp [d, splice])
  have rect (t) (x y z w : R) : d t (d t x y) (d t z w) = d t x w :=
    Subtype.ext (section_splice B _ _ _ _ _)
  rcases ok.projection diag many rich rect with left | right
  · exact .inl fun q x y => (atRow q x y).trans (congrArg Subtype.val (left _ _ _))
  · exact .inr fun q x y => (atRow q x y).trans (congrArg Subtype.val (right _ _ _))

/-- When capacity binds, an independent cut must put all variable cells
on the same side. Only entries forced by the plant can be split off. -/
theorem cut_tables_iff [Finite M] [Nontrivial M]
    (many : Nonempty (Option M ↪ Set.range signal)) (rich : Nonempty (Option M ↪ R)) :
    Cut (tables M signal R) B ↔
      (∀ q e, Varies R e → (q, e) ∈ B) ∨ ∀ q e, Varies R e → (q, e) ∉ B := by
  constructor
  · intro h
    rcases projection many rich h with left | right
    · left
      rintro q e ⟨x, y, ne⟩
      by_contra out
      exact ne ((congrFun (left q x y) e).symm.trans (splice_outside out))
    · right
      rintro q e ⟨x, y, ne⟩ inside
      have h := congrFun (right q x y) e
      rw [splice_inside (show e ∈ sectionAt B q from inside)] at h
      exact ne h
  · rintro (inside | outside) f hf g hg
    · suffices splice B f g = f by rwa [this]
      funext ⟨q, e⟩
      by_cases a : (q, e) ∈ B
      · exact splice_inside a
      · exact (splice_outside a).trans (fixed (mt (inside q e) a) (hg.1.1 q) (hf.1.1 q))
    · suffices splice B f g = g by rwa [this]
      funext ⟨q, e⟩
      by_cases a : (q, e) ∈ B
      · exact (splice_inside a).trans
          (fixed (fun v => outside q e v a) (hf.1.1 q) (hg.1.1 q))
      · exact splice_outside a

end Rati.Physics.ControlFactors

namespace Rati.Physics.Embedded.Plant

open ControlFactors

variable {S O A Q E : Type} {V : E → Type} {t : ℕ}
  (P : Plant S O A) (p : Plan O A t) (load : Q → E → S)
  (read : (e : E) → S → V e) (M : Type) (n : ℕ)

/-- Tables of answers that a single installed program can serve. -/
def services : Set (Responses Q V) :=
  {f | P.Serves p load read (rows f) M n}

variable [Nonempty E] [Nonempty A] [Nonempty M] {start : E → S} {signal : Q → List O}
  (clean : ∀ q e, p.run P (load q e) = start e)
  (hidden : ∀ q e, p.readings P (load q e) = signal q)

include clean hidden in
/-- The two boundary cases are given by tables_of_one and tables_of_room. -/
theorem services_eq :
    P.services p load read M n = tables M signal (P.menu n start read) := by
  ext f
  exact (P.serves_iff p load read (rows f) M n clean hidden).trans and_assoc.symm

include clean hidden in
/-- A binding shared register couples every response that can vary,
regardless of how many independent parts the suffix plant has. -/
theorem service_cut_iff [Finite M] [Nontrivial M]
    (many : Nonempty (Option M ↪ Set.range signal))
    (rich : Nonempty (Option M ↪ P.menu n start read)) (B : Set (Q × E)) :
    Cut (P.services p load read M n) B ↔
      (∀ q e, Varies (P.menu n start read) e → (q, e) ∈ B) ∨
      ∀ q e, Varies (P.menu n start read) e → (q, e) ∉ B := by
  rw [P.services_eq p load read M n clean hidden]
  exact cut_tables_iff many rich

end Rati.Physics.Embedded.Plant
