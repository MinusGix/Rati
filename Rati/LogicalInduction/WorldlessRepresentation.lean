/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessCuts

/-!
# When the worlds have ordinary scalar payoffs

The bounds of a nonempty set of profiles form a coherent closed cone.
The order-unit condition is equivalent to each claim being bounded on
the profiles, separately. Over a field with suprema, these conditions
also suffice to recover exactly the original bounds.

The canonical set of profiles consists of *all* evaluations satisfying
the bounds. It can add worlds and can restore survival at the limit.
Every trader's exploitation verdict remains unchanged.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {s : Set World} (eval : World → Φ → R)

theorem coherent_bounds (live : s.Nonempty) : Coherent (bounds s eval) where
  cash b := by
    obtain ⟨w, hw⟩ := live
    exact ⟨fun h => by simpa using (mem_bounds.mp h w hw),
      fun h _ _ => by simpa using h⟩
  add := by
    intro q r a b h k
    rw [mem_bounds]
    intro w hw
    rw [value_add]
    exact add_le_add (h w hw) (k w hw)
  scale := by
    intro q b h a ha
    rw [mem_bounds]
    intro w hw
    rw [value_smul]
    exact mul_le_mul_of_nonneg_left (h w hw) ha

theorem closed_bounds (s : Set World) : ArchClosed (bounds s eval) := by
  intro q b h
  rw [mem_bounds]
  intro w hw
  by_contra! lt
  obtain ⟨t, low, hi⟩ := exists_between lt
  exact low.not_ge (h t hi w hw)

theorem orderUnit_iff :
    OrderUnit (bounds s eval) ↔ ∀ x, ∃ B, ∀ w ∈ s, |eval w x| ≤ B := by
  constructor
  · intro h x
    obtain ⟨a, low⟩ := h (Finsupp.single x 1)
    obtain ⟨b, hi⟩ := h (-Finsupp.single x 1)
    simp only [mem_bounds, value_neg, value_single, one_mul] at low hi
    refine ⟨max (-a) (-b), fun w hw => abs_le.mpr ⟨?_, ?_⟩⟩
    · exact (neg_le.mp (le_max_left (-a) (-b))).trans (low _ hw)
    exact le_trans (le_neg.mp (hi _ hw)) (le_max_right _ _)
  intro h q
  obtain ⟨B, lim⟩ := value_bounded h q
  exact ⟨-B, fun w hw => (abs_le.mp (lim w hw)).1⟩

theorem regular_bounds (live : s.Nonempty) (bounded : ∀ x, ∃ B, ∀ w ∈ s, |eval w x| ≤ B) :
    Regular (bounds s eval) :=
  ⟨coherent_bounds eval live, closed_bounds eval s, (orderUnit_iff eval).mpr bounded⟩

variable {C : QuoteCone Φ R}

/-- All field-valued profiles that satisfy the evidence. -/
def profiles (C : QuoteCone Φ R) : Set (Φ → R) :=
  {p | ∀ q b, (q, b) ∈ C → b ≤ value p q}

/-- A scalar solution of a decided closed system recovers it exactly. -/
theorem exact_of_decided (closed : ArchClosed C) (full : Decides C)
    {p : Φ → R} (hp : p ∈ profiles C) (q : Portfolio Φ R) (b : R) :
    (q, b) ∈ C ↔ b ≤ value p q := by
  refine ⟨hp q b, fun le => closed q b (fun a ha => (full q a).resolve_right ?_)⟩
  intro h
  have lt := hp _ _ h
  rw [value_neg, neg_le_neg_iff] at lt
  exact (ha.trans_le le).not_ge lt

/-- A decided bounded cut world can be read as an ordinary profile
when every nonempty bounded-above set has a least upper bound. -/
theorem CutWorld.realize (w : CutWorld Φ R) (lub : HasSuprema R) :
    ∃ p : Φ → R, ∀ q b, (q, b) ∈ w.cone ↔ b ≤ value p q := by
  obtain ⟨p, fit⟩ := w.regular.ok.price
  refine ⟨p, exact_of_decided w.regular.closed w.decides ?_⟩
  intro q b mem
  obtain ⟨_, hi⟩ := w.regular.unit (-q)
  obtain ⟨x, mark⟩ := w.regular.ok.has_mark w.decides lub mem hi
  rw [fit q x mark]
  exact mark.le w.regular.ok mem

theorem Regular.nonempty (reg : Regular C) (lub : HasSuprema R) :
    (profiles C).Nonempty := by
  obtain ⟨w, hw⟩ := cutModels_nonempty reg.ok reg.unit
  obtain ⟨p, exactPay⟩ := w.realize lub
  exact ⟨p, fun q b h => (exactPay q b).mp (hw h)⟩

theorem Regular.refute (reg : Regular C) (lub : HasSuprema R) {q : Portfolio Φ R} {b : R}
    (missing : (q, b) ∉ C) :
    ∃ p ∈ profiles C, value p q < b := by
  obtain ⟨w, hw, t, lt, high⟩ := reg.separate missing
  obtain ⟨p, exactPay⟩ := w.realize lub
  have le := (exactPay _ _).mp high
  rw [value_neg, neg_le_neg_iff] at le
  exact ⟨p, fun r a h => (exactPay _ _).mp (hw h), le.trans_lt lt⟩

theorem Regular.scalar (reg : Regular C) (lub : HasSuprema R) : bounds (profiles C) id = C := by
  apply Set.Subset.antisymm
  · rintro ⟨q, b⟩ h
    by_contra missing
    obtain ⟨p, hp, lt⟩ := reg.refute lub missing
    exact lt.not_ge (h p hp)
  exact fun ⟨q, b⟩ h _ hp => hp q b h

variable (A : ℕ → QuoteCone Φ R)

/-- The same profile type and evaluation work at every date. -/
def models (mono : Monotone A) : WorldStream (Φ → R) where
  atDay n := profiles (A n)
  anti := by
    intro _ _ h _ hp q b mem
    exact hp q b (mono h mem)

theorem models_exact (mono : Monotone A) (reg : ∀ n, Regular (A n)) (lub : HasSuprema R) :
    cuts (models A mono) id = A :=
  funext fun n => (reg n).scalar lub

/-- Full converse with field-valued worlds. The nonempty and bounded
requirements on worlds correspond to the cash and order-unit conditions. -/
theorem representation_iff (lub : HasSuprema R) :
    (Monotone A ∧ ∀ n, Regular (A n)) ↔
    ∃ W : WorldStream (Φ → R), (∀ n, (W.atDay n).Nonempty) ∧
      (∀ x, ∃ B, ∀ p ∈ W.atDay 0, |p x| ≤ B) ∧ cuts W id = A := by
  constructor
  · rintro ⟨mono, reg⟩
    refine ⟨models A mono, fun n => (reg n).nonempty lub, ?_, models_exact A mono reg lub⟩
    apply (orderUnit_iff id).mp
    exact (reg 0).scalar lub ▸ (reg 0).unit
  rintro ⟨W, live, bounded, rfl⟩
  refine ⟨monotone_cuts _ _, fun n => regular_bounds id (live n) (fun x => ?_)⟩
  obtain ⟨B, h⟩ := bounded x
  exact ⟨B, fun p hp => h p (W.anti (Nat.zero_le n) hp)⟩

/-- The canonical scalar worlds surviving every date respect precisely
the closed union of all dated constraints. -/
theorem models_limit (mono : Monotone A) (ok : ∀ n, Coherent (A n)) :
    (models A mono).limit = profiles (close (⋃ n, A n)) := by
  ext p
  rw [WorldStream.limit, Set.mem_iInter]
  constructor
  · intro h q b mem
    by_contra! lt
    obtain ⟨a, pa, ab⟩ := exists_between lt
    obtain ⟨n, ha⟩ := Set.mem_iUnion.mp (mem a ab)
    exact pa.not_ge (h n q a ha)
  intro h n q b mem
  exact h q b (subset_close (coherent_union A mono ok) (Set.mem_iUnion.mpr ⟨n, mem⟩))

theorem scalar_compact (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (unit : OrderUnit (A 0)) (lub : HasSuprema R) :
    (models A mono).limit.Nonempty ∧
      bounds (models A mono).limit id = close (⋃ n, A n) := by
  rw [models_limit A mono ok]
  have reg := regular_limit A mono ok unit
  exact ⟨reg.nonempty lub, reg.scalar lub⟩

omit [IsStrictOrderedRing R] in
/-- Starting from explicit worlds, adding every profile that satisfies
the evidence preserves all bounds, even over incomplete fields. -/
theorem saturate (W : WorldStream World) :
    cuts (models (cuts W eval) (monotone_cuts W eval)) id = cuts W eval := by
  funext n
  apply Set.Subset.antisymm
  · rintro ⟨q, b⟩ h w hw
    exact h (eval w) (fun _ _ valid => valid w hw)
  rintro ⟨q, b⟩ h p hp
  exact hp q b h

/-- An initially bounded, always live stream admits an enlargement
with a survivor over a complete field. The enlargement preserves every
trader class, even if no original world was permanently plausible. -/
theorem with_survivor (W : WorldStream World) (live : ∀ n, (W.atDay n).Nonempty)
    (bounded : ∀ x, ∃ B, ∀ w ∈ W.atDay 0, |eval w x| ≤ B) (lub : HasSuprema R) :
    ∃ V : WorldStream (Φ → R), V.limit.Nonempty ∧
      (∀ n, ∀ w ∈ W.atDay n, eval w ∈ V.atDay n) ∧ cuts V id = cuts W eval ∧
      ∀ P traders, IsLogicalInductorStream V id traders P ↔
        IsLogicalInductorStream W eval traders P := by
  have alive := (scalar_compact (cuts W eval) (monotone_cuts W eval)
    (fun n => coherent_bounds eval (live n)) ((orderUnit_iff eval).mpr bounded) lub).1
  exact ⟨_, alive, fun _ _ hw _ _ mem => mem _ hw, saturate eval W,
    fun P traders => transfer_class P _ id W eval (saturate eval W) traders⟩

end Rati.LogicalInduction.Worldless
