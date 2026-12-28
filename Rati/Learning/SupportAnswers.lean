/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PossibleAnswers
import Rati.Learning.LastError
import Rati.Learning.LocalMenu

/-!
# Zero-error resolution depends on containment of supports

Under the true law, the minimal confidence set eventually consists of
exactly the labels whose laws can generate every letter of the true
support. The probability of any later discrepancy decays exponentially.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}
  {p q : ProbDist E ℝ} {n m : ℕ}

theorem SupportLE.word (h : SupportLE p q) {w : Fin n → E} (hw : (p.iid n) w ≠ 0) :
    (q.iid n) w ≠ 0 := by
  rw [iid_apply, Finset.prod_ne_zero_iff] at hw ⊢
  exact fun i hi he => hw i hi (h _ he)

/-- All labels that no finite observation from this support can exclude. -/
def supportAnswers (K : Channel Θ E ℝ) (f : Θ → A) (p : ProbDist E ℝ) : Set A :=
  {a | ∃ θ, f θ = a ∧ SupportLE p (K θ)}

theorem mem_supportAnswers (K : Channel Θ E ℝ) (f : Θ → A) (θ : Θ) :
    f θ ∈ supportAnswers K f (K θ) :=
  ⟨θ,rfl,fun _ h => h⟩

theorem support_subset {w : Fin n → E} (hw : (p.iid n) w ≠ 0) :
    supportAnswers K f p ⊆ possible K f n w := by
  rintro _ ⟨θ,rfl,hθ⟩
  exact ⟨θ,rfl,hθ.word hw⟩

theorem localMenu_of_support (h : Short m (supportAnswers K f p)) : LocalMenu K f p m := by
  obtain ⟨_,s,hs,ht⟩ := h
  obtain ⟨d,hd,h⟩ := support_radius p
  exact ⟨d,hd,s,hs,fun θ hθ => ht ⟨θ,rfl,h _ hθ⟩⟩

theorem possible_eq_support [NeZero n] {w : Fin n → E}
    (hw : (p.iid n) w ≠ 0) (hs : SameSupport (empirical w) p) :
    possible K f n w = supportAnswers K f p := by
  refine Subset.antisymm ?_ (support_subset hw)
  rintro _ ⟨θ,rfl,hθ⟩
  exact ⟨θ,rfl,fun e he => (hs e).mp (empirical_zero (K θ) hθ he)⟩

theorem possible_exponential (K : Channel Θ E ℝ) (f : Θ → A) (p : ProbDist E ℝ) :
    PrefixEvent.Exponential (fun n w => possible K f n w = supportAnswers K f p) p := by
  obtain ⟨d,hd,hs⟩ := empirical_support p
  have hr : min d 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hd one_pos,min_le_right _ _⟩
  obtain ⟨b,hb,he⟩ := errorBound_geometric E hr.1
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_gt_atTop 0,he] with n hn h
  let : NeZero n := ⟨hn.ne'⟩
  apply le_trans _ ((p.empirical_tail n hr).trans h)
  apply chance_mono_support
  exact fun w hw he => le_of_not_gt fun hl =>
    he (possible_eq_support hw (hs n w hw (hl.trans_le (min_le_left _ _))))

end Rati.Learning.Classification
