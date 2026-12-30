/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalProbe

/-!
# Finite transcripts and disappearing evidence

On a countable language each finite adaptive transcript on truthful
answers is fixed by finitely many prices along that run. After evidence
has become inconsistent the safety condition is vacuous on the tail,
whereas agreement in units of current spread requires exact equality.
No single question per day can identify the unconstrained tail.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R} {m : ℕ}
  {probe : Probe ℕ R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Choose the support bound along the actual transcript. Competing
price paths then receive exactly the same adaptive questions. -/
theorem Probe.truthful_local (probe : Probe ℕ R) (P : Market ℕ R) (i : ℕ) :
    ∃ k, ∀ Q : Market ℕ R, (∀ d ≤ i, ∀ j < k, P d j = Q d j) → ∀ d ≤ i,
      probe.truthful P d = probe.truthful Q d := by
  let size (d : ℕ) := (probe.questions (probe.truthful P) d).support.sup Nat.succ
  refine ⟨(range (i + 1)).sup size, fun Q same d hd => ?_⟩
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have asked : probe.questions (probe.truthful P) d =
        probe.questions (probe.truthful Q) d := by
      unfold Probe.questions
      apply congrArg (probe.ask d)
      funext j
      exact ih j j.isLt (j.isLt.le.trans hd)
    rw [Probe.truthful_eq, Probe.truthful_eq, ← asked]
    refine value_congr fun j hj => same d hd j ?_
    have inside : j < size d := le_sup (f := Nat.succ) hj
    exact inside.trans_le (le_sup (f := size) (mem_range.mpr (Nat.lt_succ_of_le hd)))

theorem safe_of_empty [Archimedean R] (gone : ¬ (W.atDay m).Nonempty)
    (bounded : ∀ j, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w j| ≤ b) (P : Market Φ R) :
    IsLogicalInductorStream W eval Set.univ P := by
  refine (all_traders_iff bounded).mpr ⟨⟨m, 1, le_rfl, fun i hi _ _ w hw => ?_⟩,
    ⟨m, 0, fun i hi live => ?_⟩⟩
  · exact (gone ⟨w, W.anti hi hw⟩).elim
  exact (gone (live.mono (W.anti hi))).elim

theorem Approaches.same_of_empty (near : Approaches W eval P Q)
    (gone : ¬ (W.atDay m).Nonempty) : ∃ n, ∀ i ≥ n, P i = Q i := by
  obtain ⟨n, h⟩ := near 1 zero_lt_one
  refine ⟨max m n, fun i hi => ?_⟩
  funext j
  have zero := h i ((le_max_right ..).trans hi) (Finsupp.single j 1) 0 le_rfl
    (fun w hw => (gone ⟨w, W.anti ((le_max_left ..).trans hi) hw⟩).elim)
  simpa [sub_eq_zero] using zero

/-- On an empty tail a different unasked coordinate on each day is
enough to defeat even a zero-tolerance observer. -/
theorem Probe.Identifies.live [Archimedean R] {eval : World → ℕ → R}
    (identify : probe.Identifies W eval) (valid : probe.Valid)
    (bounded : ∀ j, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w j| ≤ b) (m : ℕ) :
    (W.atDay m).Nonempty := by
  by_contra gone
  let y := probe.truthful 0
  let ask := probe.questions y
  let j (i : ℕ) := (ask i).support.sup Nat.succ
  let Q : Market ℕ R := fun i => Pi.single (j i) 1
  have accepts : probe.Accepts Q y := by
    intro i
    have eq : value (Q i) (ask i) = value (0 : ℕ → R) (ask i) := by
      refine value_congr fun x hx => ?_
      have lt : x < j i := le_sup (f := Nat.succ) hx
      exact Pi.single_eq_of_ne lt.ne _
    change |y i - value (Q i) (ask i)| ≤ _
    rw [eq]
    exact valid.accepts 0 i
  have near := identify _ _ (safe_of_empty gone bounded 0) (safe_of_empty gone bounded Q)
    y (valid.accepts 0) accepts
  obtain ⟨n, same⟩ := near.same_of_empty gone
  have eq := congrFun (same n le_rfl) (j n)
  simp [Q] at eq

end Rati.LogicalInduction.Universal
