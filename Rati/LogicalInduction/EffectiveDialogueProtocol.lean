/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveDialogueCover

/-!
# Finite observations as stopping procedures

For any countable promise a choice is locally determined precisely
when it can be made by searching a sequence of finite patterns and
returning at the first match. An arbitrary number of questions may
precede a match. If all answers must be handled, a finite set chosen
before receiving any answers suffices.
-/

namespace Rati.LogicalInduction.Universal.Effective.Dialogue

open Adaptive Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {A : Set (ι → Bool)} {r : (ι → Bool) → Policy Φ}

variable {α : Type*}

open Finset

/-- Each row specifies a finite pattern and an output. Only the
coordinates of the row's answer vector in its support are read. -/
structure Table (ι α : Type*) where
  ask : ℕ → Finset ι
  row : ℕ → ι → Bool
  out : ℕ → α

/-- Search rows in order, using only finitely many questions through
the first match. No computability condition is imposed on the table. -/
def Table.computes (t : Table ι α) (A : Set (ι → Bool)) (f : (ι → Bool) → α) : Prop :=
  ∀ v ∈ A, ∃ n : ℕ, Match (t.ask n) v (t.row n) ∧
    (∀ m < n, ¬ Match (t.ask m) v (t.row m)) ∧ t.out n = f v

theorem Table.determined {t : Table ι α} {f : (ι → Bool) → α}
    (run : t.computes A f) (v : ι → Bool) (hv : v ∈ A) :
    ∃ S : Finset ι, ∀ w ∈ A, Match S w v → f w = f v := by
  classical
  obtain ⟨n, yes, no, out⟩ := run v hv
  refine ⟨(range (n+1)).biUnion t.ask, fun w hw eq => ?_⟩
  have agree (m : ℕ) (le : m ≤ n) :
      Match (t.ask m) w (t.row m) ↔ Match (t.ask m) v (t.row m) := by
    have same : Match (t.ask m) w v := eq.mono fun _ hj =>
      mem_biUnion.mpr ⟨m, mem_range.mpr (Nat.lt_succ_of_le le), hj⟩
    exact ⟨fun ok j hj => (same j hj).symm.trans (ok j hj),
      fun ok j hj => (same j hj).trans (ok j hj)⟩
  obtain ⟨m, hit, earlier, result⟩ := run w hw
  rcases lt_trichotomy m n with lt | rfl | gt
  · exact (no m lt ((agree m lt.le).mp hit)).elim
  · exact result.symm.trans out
  exact (earlier n gt ((agree n le_rfl).mpr yes)).elim

theorem CountableSubcover.table_iff (cover : CountableSubcover A) (f : (ι → Bool) → α) :
    (∃ t : Table ι α, t.computes A f) ↔
      ∀ v ∈ A, ∃ S : Finset ι, ∀ w ∈ A, Match S w v → f w = f v := by
  classical
  constructor
  · rintro ⟨t, run⟩
    exact Table.determined run
  intro localData
  choose ask hit using fun v : A => localData v v.property
  obtain ⟨seq, stop⟩ := cover ask
  refine ⟨⟨fun n => ask (seq n), fun n => seq n, fun n => f (seq n)⟩, fun v hv => ?_⟩
  have reaches := stop ⟨v, hv⟩
  have matchAt := Nat.find_spec reaches
  exact ⟨Nat.find reaches, matchAt, fun m hm => Nat.find_min reaches hm, (hit _ _ hv matchAt).symm⟩

theorem finishes_iff_tables (cover : CountableSubcover A) :
    Finishes A r ↔ ∀ n h, ∃ t : Table ι (DayStrategy Φ ℚ),
      t.computes A (fun v => (r v).day n h) := by
  simp only [Finishes, cover.table_iff]

theorem finishes_univ_iff :
    Finishes Set.univ r ↔ ∀ n h, ∃ S : Finset ι, ∀ v w, Match S v w →
      (r v).day n h = (r w).day n h := by
  unfold Finishes
  simp only [Set.mem_univ, forall_const]
  exact forall_congr' fun n => forall_congr' fun h =>
    total_iff_finite (fun v => (r v).day n h)

/-- A reader first fixes a finite set for each past, and uses the
corresponding entries of the answer vector. -/
def fromReader (x : Reader ι Φ) (v : ι → Bool) : Policy Φ where
  day n h := x.orders n h ((x.ask n h).filter fun i => v i)
  causal n h := x.rank n h _

theorem fromReader_finishes (x : Reader ι Φ) : Finishes A (fromReader x) := by
  intro n h v _
  refine ⟨x.ask n h, fun w _ same => congrArg (x.orders n h) ?_⟩
  exact filter_congr fun i hi => by rw [same i hi]

theorem fromReader_trade (x : Reader ι Φ) (P : Market Φ ℚ) :
    Signal.execute (answers test) claim (fromReader x) P = x.trade test claim P := rfl

/-- On all streams, a procedure that handles every tape is equivalent
to a reader asking a finite set of questions in one batch. -/
theorem toReader (done : Finishes Set.univ r) :
    ∃ x : Reader ι Φ, ∀ v n h, (fromReader x v).day n h = (r v).day n h := by
  classical
  choose ask same using finishes_univ_iff.mp done
  let x : Reader ι Φ := ⟨ask, fun n h b => (r (fun i => decide (i ∈ b))).day n h,
    fun n h _ => Policy.causal _ n h⟩
  refine ⟨x, fun v n h => same n h _ _ ?_⟩
  intro i hi
  simp [x, hi]

theorem univ_iff :
    Dialogue.Protects W eval test claim Set.univ ↔ Reader.Protects W eval test claim := by
  classical
  constructor
  · intro can C count
    obtain ⟨P, prices, safe⟩ := can _ (count.image fromReader)
      (by rintro _ ⟨x, _, rfl⟩; exact fromReader_finishes _)
    refine ⟨P, prices, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact safe _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  intro can C count done
  have : Countable C := Set.countable_coe_iff.mpr count
  choose x eq using fun f : C => toReader (done f f.property)
  obtain ⟨P, prices, safe⟩ := can _ (Set.countable_range x)
  refine ⟨P, prices, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  refine safe _ ⟨_, ⟨⟨f, hf⟩, rfl⟩, ?_⟩
  dsimp only
  rw [← fromReader_trade]
  funext n
  simp only [Signal.execute, Policy.toTrader, eq]

end Rati.LogicalInduction.Universal.Effective.Dialogue
