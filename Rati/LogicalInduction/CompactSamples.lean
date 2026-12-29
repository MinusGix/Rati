/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactTable

/-!
# Sampling individual worlds

To test one possible gain, either bound it or exhibit a specified
loss. It is enough for each candidate loss to be one fixed world on
a fixed date. Only the observation at the tested world has to depend
on finitely many coordinates. A whole date can depend on infinitely
many coordinates.
-/

namespace Rati.LogicalInduction.Compact

open Finset

variable {C V I World R : Type*} [LinearOrder R] [Neg R]
variable {T : Table C V I World R} {menu : C → Finset V} {b : I → R}
  {L : I → R → Set (ℕ × World)} {x : C → V}

def observe (T : Table C V I World R) (i : I) (z : ℕ × World) (x : C → V) :=
  (z.2 ∈ (T i z.1 x).live, (T i z.1 x).mark z.2)

def Pointwise (T : Table C V I World R) : Prop := ∀ i z, Reads (observe T i z)

theorem reject {q : Test I World R} {y : C → V} (fail : ¬ Pass T b L q x)
    (same : observe T q.who (q.date, q.world) x = observe T q.who (q.date, q.world) y)
    (loss : ∀ z ∈ L q.who q.budget, observe T q.who z x = observe T q.who z y) :
    ¬ Pass T b L q y := by
  intro ok
  apply fail
  intro live
  obtain ⟨a, v⟩ := Prod.mk.inj same
  rcases ok (a.mp live) with cap | ⟨z, hz, yes, lt⟩
  · exact .inl (v.trans_le cap)
  obtain ⟨u, w⟩ := Prod.mk.inj (loss z hz)
  exact .inr ⟨z, hz, u.mpr yes, w.trans_lt lt⟩

theorem sampled (read : Pointwise T) (finite : ∀ i a, (L i a).Finite) (ok : Trials menu T b L) :
    ∃ x, Allowed menu x ∧ Safe T x := by
  classical
  refine safe_of_trials ok fun q x _ fail => ?_
  let region := finite q.who q.budget
  obtain ⟨F, good⟩ := Reads.finite (read q.who)
    (insert (q.date, q.world) region.toFinset) x
  exact ⟨F, fun y eq => reject fail (good y eq _ (mem_insert_self ..))
    fun z hz => good y eq z (mem_insert_of_mem (region.mem_toFinset.mpr hz))⟩

variable [Zero R]

/-- The result includes empty world streams. A trader with bounded
upside need never name a loss, even when there are no worlds. -/
theorem samples_iff (read : Pointwise T) :
    (∃ x, Allowed menu x ∧ Safe T x) ↔
      ∃ (b : I → R) (F : I → R → Finset (ℕ × World)),
        (∀ i a, (F i a).card ≤ 1) ∧ Trials menu T b (fun i a => F i a) := by
  constructor
  · rintro ⟨x, legal, safe⟩
    obtain ⟨b, F, one, ok⟩ := safe.samples
    exact ⟨b, F, one, trials_of_pass legal ok⟩
  rintro ⟨b, F, _, ok⟩
  exact sampled read (fun i a => (F i a).finite_toSet) ok

end Rati.LogicalInduction.Compact
