/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryMinimum
import Rati.Condensation.ParityBinaryForms
import Rati.Condensation.ParityBinaryPaid

/-!
# Every common binary optimizer, including at the crossing

Below the crossing only a gate is possible. Above it one has the
priority record, the pair of flags or a single disagreement split.
The crossing admits all four possibilities.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority Priority.Diagonal TwoReader

namespace Binary

variable {n : Noise} {μ : Law Bool} {E S : Type} [Fintype E]
    {ρ : Law E} {proj : E → World Bool Bool} {s : E → S}

def Optimal (n : Noise) (μ : Law Bool) (proj : E → World Bool Bool) (s : E → S) :=
  (n.p ≤ crossing.p ∧ GateShared proj s) ∨ (crossing.p ≤ n.p ∧ Form n μ proj s)

omit [Fintype E] in
theorem Optimal.deterministic (form : Optimal n μ proj s) : Function.FactorsThrough s proj := by
  rcases form with ⟨_,g⟩|⟨_,f⟩
  · exact g.deterministic
  exact f.deterministic

variable (push : ρ.Push (law n μ μ) proj)
include push

theorem Optimal.saturated (form : Optimal n μ proj s) :
    Saturated ρ (fun i => obs i ∘ proj) s (value n) := by
  rcases form with ⟨lo,g⟩|⟨hi,f⟩
  · rw [← side_bias,bias_before n lo,(gateMark_spec n).2]
    exact ⟨g.cost push,Or.inl (g.budgets push).2⟩
  exact f.saturated push hi

theorem optimal_of_le (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ value n) :
    Optimal n μ proj s := by
  rcases lt_or_ge n.p star.p with early|after
  · have lo := early.le.trans (binaryOnset_bounds.1.le.trans_eq binaryOnset_eq_crossing)
    have e : value n = pinScore n := by
      rw [pinScore_before n early.le,← side_bias,bias_before n lo,(gateMark_spec n).2]
    rcases TiesOnFour.shared_of_le (tiesOnFour n) push (cheap.trans_eq e) with ⟨_,g⟩|⟨h,_⟩
    · exact Or.inl ⟨lo,g⟩
    exact (early.not_ge h).elim
  rcases le_or_gt n.p crossing.p with low|high
  · by_cases heavy : Rise.Heavy n ρ s
    · have c := binary_lower (near_crossing after (low.trans Anchor.narrow.2.le))
        push (cheap.trans (le_target n)) heavy
      rw [binaryOnset_eq_crossing] at c
      exact Or.inr ⟨c,form_of_heavy c push cheap heavy⟩
    refine Or.inl ⟨low,gate_at_budget push (low.trans before_17.le) ?_ (cheap.trans (mem n).2)⟩
    intro w
    have k := log_lt_log (ρ.mass_pos s w) (lt_of_not_ge fun h => heavy ⟨w,h⟩)
    rw [log_exp] at k
    linarith only [k]
  have strict := (value_lt_iff n).mpr ((Priority.Diagonal.sign n).mpr high)
  exact Or.inr ⟨high.le,form_of_heavy high.le push cheap
    (Rise.heavy_of_lt push (cheap.trans_lt strict))⟩

end Binary

variable {n : Noise} {μ : Law Bool} {E S : Type} [Fintype E]
    {ρ : Law E} {proj : E → World Bool Bool} {s : E → S}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (law n μ μ) proj)
include push

theorem binary_shared_iff :
    objective ρ (fun i => obs i ∘ proj) s = commonValue Bool n.p ↔ Binary.Optimal n μ proj s := by
  rw [binary_value_all]
  exact ⟨fun e => Binary.optimal_of_le push e.le,fun h => (h.saturated push).1⟩

/-- The complete classification for a common binary law. All private
slots are equivalent given the shared label and the reader's report. -/
theorem binary_records_iff (dec : Decodes (fun i => obs i ∘ proj) a) :
    worst ρ (fun i => obs i ∘ proj) a = commonValue Bool n.p ↔
      Binary.Optimal n μ proj (a Finset.univ) ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, obs i (proj w))) := by
  rw [binary_value_all]
  exact optimal_of_saturation dec (Binary.optimal_of_le push) (Binary.Optimal.saturated push)

/-- Every charged slot is a function of the reports, even if the
encoder had additional randomness. -/
theorem binary_strict_of_random (dec : Decodes (fun i => obs i ∘ proj) a)
    {B : Finset Bool} (hb : B.Nonempty) (random : ¬ Function.FactorsThrough (a B) proj) :
    commonValue Bool n.p < worst ρ (fun i => obs i ∘ proj) a := by
  refine lt_of_le_of_ne (common_le Bool le_rfl push dec) fun e => ?_
  obtain ⟨g,h⟩ := (binary_records_iff push dec).mp e.symm
  exact random (fixed_slot (x := obs) g.deterministic h hb)

end Rati.Condensation.NoisyParity.Masks
