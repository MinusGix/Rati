/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalBatch
import Rati.LogicalInduction.UniversalReadoutField

/-!
# All the reports at once versus any finite batch per date

In an incomplete field even a countable dictionary which uniquely
specifies each feasible price may lose that power when only finitely
many entries can be read each day. In a complete field there is no
such gap for a countable dictionary of bounded reports.
-/

namespace Rati.LogicalInduction.Universal.Dictionary

section

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [Archimedean R] {W : WorldStream World} {eval : World → Φ → R}
  {P : Market Φ R} {books : ℕ → Portfolio Φ R}

theorem Exact.scan (test : Exact W eval books) (lub : HasSuprema R)
    (live : ∀ i, (W.atDay i).Nonempty) (safe : IsLogicalInductorStream W eval Set.univ P)
    (bounded : ∀ i, BoundedPayoff W eval (books i)) :
    (Probe.scan books).Identifies W eval :=
  Probe.scan_identifies live bounded ((exact_iff_dense lub live safe).mp test |>.determines live)

end

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

namespace ExactGap

theorem bounded (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (q : Portfolio ℕ R) : BoundedPayoff (stream R) eval q := by
  obtain ⟨b, h⟩ := value_bounded (s := (stream R).atDay 0) (eval := eval)
    (fun j => ⟨1, fun _ hw => hw j⟩) q
  refine ⟨0, 2 * |b|, by positivity, fun w hw z hz => ?_⟩
  linarith [(abs_le.mp (h w hw)).2, (abs_le.mp (h z hz)).1, le_abs_self b]

/-- No finite sequence of readings per day can certify even a single
reference market. All the tested positions may be chosen in hindsight. -/
theorem no_batches (gap : ¬ HasSuprema R) {P : Market ℕ R}
    (safe : IsLogicalInductorStream (stream R) eval Set.univ P) :
    ¬ Probe.Pins (stream R) eval (Set.range (books gap)) P := by
  rintro ⟨size, tests, certify⟩
  have index (i : ℕ) (j : Fin (size i)) : ∃ k, books gap k = (tests i j).val :=
    (tests i j).property
  choose f eq using index
  have missing := mt (determines_iff (.inl inferInstance) live safe).mp (not_dense gap)
  obtain ⟨Q, qsafe, far, pass⟩ := finite_challenge live (fun j => bounded _ _) safe missing
    (fun i => Finset.univ.image (f i))
  apply far
  apply certify Q qsafe
  intro i j
  rw [← eq]
  exact pass i _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

theorem no_probe (gap : ¬ HasSuprema R) (probe : Probe ℕ R)
    (use : probe.Uses (Set.range (books gap))) (valid : probe.Valid) :
    ¬ probe.Identifies (stream R) eval :=
  fun test => no_batches gap zero_safe (test.pins valid use zero_safe)

end ExactGap

/-- Restricting to the cube and the zero reference still characterizes
order completeness. -/
theorem batch_detection_iff_complete :
    (∀ books : ℕ → Portfolio ℕ R, Exact (ExactGap.stream R) ExactGap.eval books →
      Probe.Pins (ExactGap.stream R) ExactGap.eval (Set.range books) 0) ↔ HasSuprema R := by
  constructor
  · intro all
    by_contra gap
    exact ExactGap.no_batches gap ExactGap.zero_safe (all _ (ExactGap.exact gap))
  intro lub books h
  have test := h.scan lub ExactGap.live ExactGap.zero_safe (fun _ => ExactGap.bounded R _)
  exact test.pins (Probe.scan_valid books)
    (Probe.scan_uses fun j => Set.mem_range_self j) ExactGap.zero_safe

end Rati.LogicalInduction.Universal.Dictionary
