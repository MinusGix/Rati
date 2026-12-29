/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramShuffle
import Rati.Condensation.WordBag

/-!
# The exact number of labels required for statistical reuse

Every unordered sample requires a different label. Conversely a
single deterministic encoder reaches the stars and bars count.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E Y : Type} [Fintype E] [Fintype Y] {n : ℕ} {P Q : ProbDist E ℝ}

omit [Fintype E] in
theorem bag_eq (w v : Sample E n) : bag w = bag v ↔ counts n w = counts n v := by
  classical
  rw [Sym.ext_iff,Multiset.ext,funext_iff]
  exact forall_congr' fun a => by
    rw [count_bag,count_bag,Fin.ext_iff]
    simp [counts]

theorem Retains.card {K : Channel (Sample E n) Y ℝ} (h : Retains K) :
    Nat.choose (Fintype.card E + n - 1) n ≤ Fintype.card Y := by
  classical
  have pos (w : Sample E n) : ∃ y, 0 < K w y := by
    by_contra! e
    have g := Finset.sum_nonpos (s := Finset.univ) (fun y _ => e y)
    rw [(K w).sum_eq_one] at g
    exact not_le.mpr zero_lt_one g
  choose f hf using pos
  obtain ⟨r,hr⟩ := (bag_surjective E n).hasRightInverse
  have inj : Function.Injective (f ∘ r) := by
    intro u v e
    change f (r u) = f (r v) at e
    have l : 0 < K (r u) (f (r v)) := by rw [← e]; exact hf (r u)
    exact (hr u).symm.trans (((bag_eq _ _).mpr (h l (hf (r v)))).trans (hr v))
  rw [← Sym.card_sym_eq_choose (α := E)]
  exact Fintype.card_le_of_injective _ inj

/-- This many labels suffice even for the whole simplex. -/
theorem compact_archive (E : Type) [Fintype E] [Nonempty E] (n : ℕ) :
    ∃ s : Sample E n → Fin (Nat.choose (Fintype.card E + n - 1) n),
      ∃ D, ∀ P, Restores (Channel.ofDet s) D P := by
  classical
  let e := Fintype.equivFinOfCardEq (Sym.card_sym_eq_choose (α := E) n)
  refine ⟨e ∘ bag,((retains_det _).mpr ?_).restore⟩
  exact fun w v h => (bag_eq w v).mp (e.injective h)

/-- Two fixed test laws already force the full alphabet, even with
randomization at both the encoder and the decoder. -/
theorem Separates.archive_size (h : Separates P Q) (n : ℕ) :
    IsLeast {m : ℕ | ∃ K : Channel (Sample E n) (Fin m) ℝ,
      ∃ D, Restores K D P ∧ Restores K D Q} (Nat.choose (Fintype.card E + n - 1) n) := by
  have : Nonempty E := (show Law E from ⟨P,h.1⟩).nonempty
  obtain ⟨s,D,b⟩ := compact_archive E n
  refine ⟨⟨_,D,b P,b Q⟩,?_⟩
  rintro m ⟨K,F,g,k⟩
  simpa using (h.retains g k).card

end Rati.Condensation.TwoReader.Histogram
