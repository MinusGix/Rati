/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ConfidenceSequence
import Rati.Learning.LocalMenu
import Rati.Learning.SampleContinuity

/-!
# Limits to resolving a question with time-uniform error control

Even if the alternatives change as the neighborhood shrinks, every
finite deadline sees them through the same finite collection of events.
The bound passes to the probability of ever resolving the question.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {K : Channel Θ E ℝ} {f : Θ → A} {C : Regions E A} {p : ProbDist E ℝ}
  {δ : ℝ} {m k : ℕ}

theorem Confidence.byTime (h : Confidence K f C δ) (hm : m < k)
    (hk : ¬ LocalMenu K f p (k-1)) (n : ℕ) :
    ((k : ℝ) - m) * (p.iid n).chance ((C.narrows m).byTime n) ≤ k * δ := by
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hm)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨d,hd,hc⟩ := chance_near p n (div_pos hε hp)
  obtain ⟨s,hs,ha⟩ := near_answers hk hd
  have hb := C.excluded_chance p s n m (hs.symm ▸ hm.le)
  rw [hs] at hb
  refine hb.trans (le_trans (Finset.sum_le_sum
    (g := fun _ => δ + ε / k) ?_) ?_)
  · intro a hmem
    obtain ⟨θ,rfl,hl⟩ := ha a hmem
    exact (hc _ hl _).trans (add_le_add_left
      (((C.excludes (f θ)).byTime_le _ _).trans (h θ)) _)
  rw [Finset.sum_const,hs,nsmul_eq_mul,mul_add,mul_div_cancel₀ _ hp.ne']

/-- If every neighborhood has `k` possible answers, reaching `m`
possibilities even once costs at least the fraction `(k - m) / k`
of that event's probability in the worst-case error budget. -/
theorem Confidence.resolution_le (h : Confidence K f C δ) (hm : m < k)
    (hk : ¬ LocalMenu K f p (k-1)) :
    ((k : ℝ) - m) * C.resolution p m ≤ k * δ :=
  le_of_tendsto (((C.narrows m).tendsto_byTime p).const_mul _)
    (Eventually.of_forall (h.byTime hm hk))

theorem Confidence.resolution_le_succ (h : Confidence K f C δ)
    (hk : ¬ LocalMenu K f p m) :
    C.resolution p m ≤ ((m : ℝ) + 1) * δ := by
  simpa using h.resolution_le (Nat.lt_succ_self m) hk

/-- An unbounded number of nearby answers leaves at most the error
budget itself, even for a large fixed list. -/
theorem Confidence.resolution_le_of_infinite (h : Confidence K f C δ)
    (hk : ∀ j, ¬ LocalMenu K f p j) (m : ℕ) :
    C.resolution p m ≤ δ := by
  by_contra! hl
  obtain ⟨k,hk'⟩ := exists_nat_gt (max (m : ℝ) (m * C.resolution p m /
    (C.resolution p m - δ)))
  obtain ⟨hm,he⟩ := max_lt_iff.mp hk'
  have hv := (div_lt_iff₀ (sub_pos.mpr hl)).mp he
  have h' := h.resolution_le (show m < k by exact_mod_cast hm) (hk (k-1))
  linarith only [hv,h']

/-- The same obstruction holds if the procedure chooses the list size
itself, with no bound on that size across times or streams. -/
theorem Confidence.finite_le (h : Confidence K f C δ)
    (hk : ∀ j, ¬ LocalMenu K f p j) :
    p.stream.real {x | ∃ n, (C n (samplePrefix n x)).Nonempty ∧
      (C n (samplePrefix n x)).Finite} ≤ δ := by
  let S (m : ℕ) := (C.narrows m).ever
  have hm : Monotone S := by
    intro i j hij
    exact PrefixEvent.ever_mono _ fun _ _ hs => Short.mono hs hij
  have he : {x | ∃ n, (C n (samplePrefix n x)).Nonempty ∧
      (C n (samplePrefix n x)).Finite} ⊆ ⋃ m, S m := by
    rintro x ⟨n,hn,hf⟩
    exact mem_iUnion.mpr ⟨hf.toFinset.card,n,hn,hf.toFinset,le_rfl,by simp⟩
  apply (measureReal_mono (μ := p.stream) he).trans
  have ht := tendsto_measure_iUnion_atTop (μ := p.stream) hm
  exact le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht)
    (Eventually.of_forall (h.resolution_le_of_infinite hk))

end Rati.Learning.Classification
