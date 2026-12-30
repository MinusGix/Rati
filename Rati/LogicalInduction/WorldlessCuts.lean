/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Worldless

/-!
# Representation by worlds of decided cuts

A coherent system of weak portfolio bounds can be completed to a world
deciding every comparison. Closing the lower cuts forces no new strict
inequalities. A missing weak bound on a closed system can therefore be
refuted by a completed world.

All arguments stay in the ordered field. A world need not assign any
field element to an individual claim. Compactness across time is expressed
by the closed union of all dated evidence.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A weak lower bound follows if all smaller bounds hold. -/
def ArchClosed (C : QuoteCone Φ R) : Prop :=
  ∀ q b, (∀ a < b, (q, a) ∈ C) → (q, b) ∈ C

/-- Each direction has some finite lower bound. Apply this to the negative
portfolio for an upper bound. The constants can depend on the portfolio. -/
def OrderUnit (C : QuoteCone Φ R) : Prop := ∀ q, ∃ b, (q, b) ∈ C

/-- Evidence is consistent, closed under weak limits of bounds, and locally bounded. -/
structure Regular (C : QuoteCone Φ R) : Prop where
  ok : Coherent C
  closed : ArchClosed C
  unit : OrderUnit C

/-- Complete only the weak endpoints of the lower cuts. -/
def close (C : QuoteCone Φ R) : QuoteCone Φ R :=
  {z | ∀ t < z.2, (z.1, t) ∈ C}

variable {C D : QuoteCone Φ R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem OrderUnit.mono (unit : OrderUnit C) (sub : C ⊆ D) : OrderUnit D := by
  intro q
  obtain ⟨b, hb⟩ := unit q
  exact ⟨b, sub hb⟩

theorem subset_close (ok : Coherent C) : C ⊆ close C :=
  fun _ h _ lt => ok.weaken h lt.le

omit [IsStrictOrderedRing R] in
theorem ArchClosed.contains (closed : ArchClosed D) (sub : C ⊆ D) : close C ⊆ D :=
  fun z h => closed z.1 z.2 (fun t ht => sub (h t ht))

theorem closed_close (C : QuoteCone Φ R) : ArchClosed (close C) := by
  intro q b h t ht
  obtain ⟨a, ta, ab⟩ := exists_between ht
  exact h a ab t ta

theorem coherent_close (ok : Coherent C) : Coherent (close C) where
  cash b := by
    refine ⟨fun h => ?_, fun le => subset_close ok ((ok.cash _).mpr le)⟩
    by_contra! pos
    obtain ⟨t, ht, tb⟩ := exists_between pos
    exact ht.not_ge ((ok.cash t).mp (h t tb))
  add := by
    intro q r a b h k t ht
    change t < a + b at ht
    obtain ⟨x, tx, xa⟩ := exists_between (sub_lt_iff_lt_add.mpr ht)
    have mem := ok.add (h x xa) (k (t-x) (by change t-x < b; linarith))
    rwa [add_sub_cancel] at mem
  scale := by
    intro q b h a ha
    rcases ha.eq_or_lt with eq | pos
    · subst a
      rw [zero_smul, zero_mul]
      exact subset_close ok ((ok.cash _).mpr le_rfl)
    intro t ht
    have mem := ok.scale (h (t/a) ((div_lt_iff₀' pos).mpr ht)) a ha
    rwa [mul_div_cancel₀ _ pos.ne'] at mem

theorem regular_close (ok : Coherent C) (unit : OrderUnit C) : Regular (close C) :=
  ⟨coherent_close ok, closed_close _, unit.mono (subset_close ok)⟩

/-- A completed world decides every comparison, including in an incomplete field. -/
structure CutWorld (Φ R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] where
  cone : QuoteCone Φ R
  regular : Regular cone
  decides : Decides cone

/-- A world is possible if it respects all evidence. -/
def cutModels (C : QuoteCone Φ R) : Set (CutWorld Φ R) := {w | C ⊆ w.cone}

/-- Bounds shared by a family of completed worlds. -/
def cutBounds (s : Set (CutWorld Φ R)) : QuoteCone Φ R := {z | ∀ w ∈ s, z ∈ w.cone}

theorem cutModels_nonempty (ok : Coherent C) (unit : OrderUnit C) :
    (cutModels C).Nonempty := by
  obtain ⟨D, sub, hd, full⟩ := ok.decide
  have inc := subset_close hd
  exact ⟨⟨close D, regular_close hd (unit.mono sub), fun q b => (full q b).imp
    (fun h => inc h) (fun h => inc h)⟩, sub.trans inc⟩

/-- Refute a missing weak inequality with slack before deciding the
remaining directions. The slack survives closure. -/
theorem Regular.separate (reg : Regular C) {q : Portfolio Φ R} {b : R}
    (missing : (q, b) ∉ C) :
    ∃ w ∈ cutModels C, ∃ t < b, (-q, -t) ∈ w.cone := by
  obtain ⟨t, lt, absent⟩ : ∃ t < b, (q, t) ∉ C := by
    by_contra! h
    exact missing (reg.closed q b h)
  obtain ⟨D, ok, sub, mem⟩ := reg.ok.extend (q := -q) (b := -t) (by simpa using absent)
  obtain ⟨w, hw⟩ := cutModels_nonempty ok (reg.unit.mono sub)
  exact ⟨w, sub.trans hw, t, lt, hw mem⟩

theorem Regular.represent (reg : Regular C) : cutBounds (cutModels C) = C := by
  apply Set.Subset.antisymm
  · rintro ⟨q, b⟩ h
    by_contra missing
    obtain ⟨w, hw, _, lt, mem⟩ := reg.separate missing
    exact lt.not_ge (w.regular.ok.compare (h w hw) mem)
  exact fun _ h _ hw => hw h

variable (A : ℕ → QuoteCone Φ R)

/-- A single space of completed worlds supports all the dates. -/
def cutStream (mono : Monotone A) : WorldStream (CutWorld Φ R) where
  atDay n := cutModels (A n)
  anti := by intro _ _ h _ hw; exact Set.Subset.trans (mono h) hw

theorem cutStream_exact (mono : Monotone A) (reg : ∀ n, Regular (A n)) (n : ℕ) :
    cutBounds ((cutStream A mono).atDay n) = A n := (reg n).represent

omit [IsStrictOrderedRing R] in
theorem coherent_union (mono : Monotone A) (ok : ∀ n, Coherent (A n)) :
    Coherent (⋃ n, A n) where
  cash b := by
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨n, h⟩ => ((ok n).cash _).mp h, fun h => ⟨0, ((ok 0).cash _).mpr h⟩⟩
  add h k := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp k
    exact Set.mem_iUnion.mpr ⟨max i j, (ok _).add (mono (le_max_left i j) hi)
      (mono (le_max_right i j) hj)⟩
  scale h a ha := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i, (ok i).scale hi a ha⟩

theorem regular_limit (mono : Monotone A) (ok : ∀ n, Coherent (A n)) (unit : OrderUnit (A 0)) :
    Regular (close (⋃ n, A n)) :=
  regular_close (coherent_union A mono ok) (unit.mono (Set.subset_iUnion A 0))

theorem cutStream_limit (mono : Monotone A) (ok : ∀ n, Coherent (A n)) :
    (cutStream A mono).limit = cutModels (close (⋃ n, A n)) := by
  ext w
  rw [WorldStream.limit, Set.mem_iInter]
  constructor
  · intro h
    exact w.regular.closed.contains (Set.iUnion_subset fun i => h i)
  intro h n z hz
  exact h (subset_close (coherent_union A mono ok) (Set.mem_iUnion.mpr ⟨n, hz⟩))

/-- No compactness or survival condition is imposed on an original model
stream. The completed stream always has a surviving cut world. -/
theorem compact (mono : Monotone A) (ok : ∀ n, Coherent (A n)) (unit : OrderUnit (A 0)) :
    (cutStream A mono).limit.Nonempty ∧
      cutBounds (cutStream A mono).limit = close (⋃ n, A n) := by
  rw [cutStream_limit A mono ok]
  have reg := regular_limit A mono ok unit
  exact ⟨cutModels_nonempty reg.ok reg.unit, reg.represent⟩

theorem regular_cutBounds {s : Set (CutWorld Φ R)} (live : s.Nonempty)
    (unit : OrderUnit (cutBounds s)) : Regular (cutBounds s) where
  ok := {
    cash := by
      intro b
      obtain ⟨w, hw⟩ := live
      exact ⟨fun h => (w.regular.ok.cash _).mp (h w hw),
        fun h v _ => (v.regular.ok.cash _).mpr h⟩
    add := fun h k w hw => w.regular.ok.add (h w hw) (k w hw)
    scale := fun h a ha w hw => w.regular.ok.scale (h w hw) a ha }
  closed q b h w hw := w.regular.closed q b (fun a ha => h a ha w hw)
  unit := unit

/-- Exact representation over arbitrary ordered fields. A world carries
bounds rather than a scalar payoff. Each direction is uniformly bounded
over the initial population, with a separate bound for each direction. -/
theorem cut_representation_iff :
    (Monotone A ∧ ∀ n, Regular (A n)) ↔
    ∃ W : WorldStream (CutWorld Φ R), (∀ n, (W.atDay n).Nonempty) ∧
      OrderUnit (cutBounds (W.atDay 0)) ∧ ∀ n, cutBounds (W.atDay n) = A n := by
  constructor
  · rintro ⟨mono, reg⟩
    have eq := cutStream_exact A mono reg
    exact ⟨cutStream A mono, fun n => cutModels_nonempty (reg n).ok (reg n).unit,
      by rw [eq]; exact (reg 0).unit, eq⟩
  rintro ⟨W, live, unit, eq⟩
  have mono : Monotone (fun n => cutBounds (W.atDay n)) :=
    fun _ _ h _ mem w hw => mem w (W.anti h hw)
  rw [← funext eq]
  exact ⟨mono, fun n => regular_cutBounds (live n) (unit.mono (mono (Nat.zero_le n)))⟩

end Rati.LogicalInduction.Worldless
