/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.FirstPassage
import Rati.Learning.SequentialDecision

/-!
# When can we safely give a final answer?

For an error budget strictly between zero and one half, safe termination
at a population requires local constancy among *all* model laws. A single
procedure terminates with an exponential tail everywhere this is possible.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A : Type*}

namespace Decision

variable (D : Decision E A)

open Classical in
/-- The first definite answer, if there is one. -/
def firstAnswer (x : ℕ → E) :=
  if h : ∃ n, D.answers n (samplePrefix n x) then
    D (Nat.find h) (samplePrefix (Nat.find h) x)
  else none

theorem firstAnswer_none (x : ℕ → E) :
    D.firstAnswer x = none ↔ x ∉ D.answers.ever := by
  classical
  unfold firstAnswer PrefixEvent.ever
  split
  · rename_i h
    exact ⟨fun he => (Nat.find_spec h he).elim,fun hn => (hn h).elim⟩
  rename_i h
  exact iff_of_true rfl h

theorem firstAnswer_eq {x : ℕ → E} {n : ℕ} (h : D.answers.first x = n) :
    D.firstAnswer x = D n (samplePrefix n x) := by
  classical
  unfold firstAnswer
  unfold PrefixEvent.first at h
  split
  · rename_i he
    rw [dite_eq_left he] at h
    have hn : Nat.find he = n := WithTop.coe_injective h
    rw [hn]
  rename_i he
  rw [dite_eq_right he] at h
  simp at h

end Decision

variable [Fintype E] [MeasurableSpace E] {K : Channel Θ E ℝ} {f : Θ → A}
  {D : Decision E A} {δ : ℝ}

theorem Safe.firstAnswer (h : Safe K f D δ) (θ : Θ) :
    (K θ).stream.real {x | ∃ a, D.firstAnswer x = some a ∧ a ≠ f θ} ≤ δ := by
  classical
  apply le_trans _ (h θ)
  refine measureReal_mono ?_
  rintro x ⟨a,ha,hn⟩
  unfold Decision.firstAnswer at ha
  split at ha
  · rename_i he
    exact ⟨Nat.find he,a,ha,hn⟩
  simp at ha

variable [MeasurableSingletonClass E]

/-- At laws where termination is possible, wrong answers and timeouts
together still cost at most `δ`. -/
theorem Safe.error (h : Safe K f D δ) (θ : Θ) (ht : D.coverage (K θ) = 1) :
    (K θ).stream.real {x | D.firstAnswer x ≠ some (f θ)} ≤ δ := by
  have ha := (D.answers.first_ae_iff (K θ)).mpr ht
  have he : {x | D.firstAnswer x ≠ some (f θ)} =ᵐ[(K θ).stream]
      {x | ∃ a, D.firstAnswer x = some a ∧ a ≠ f θ} := by
    filter_upwards [ha] with x hx
    have hx' : D.firstAnswer x ≠ none := fun hn =>
      (D.firstAnswer_none x).mp hn ((D.answers.first_lt_top x).mp hx)
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hx'
    simp [ha]
  rw [measureReal_congr he]
  exact h.firstAnswer θ

def Dyadic.decision (K : Channel Θ E ℝ) (f : Θ → A) (δ : ℝ) : Decision E A :=
  (Dyadic.regions K f δ).decide

theorem Dyadic.safe (K : Channel Θ E ℝ) (f : Θ → A) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    Safe K f (Dyadic.decision K f δ) δ :=
  (Dyadic.confidence K f hδ).safe

theorem LocalMenu.answers {θ : Θ} (h : LocalMenu K f (K θ) 1) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    (Dyadic.decision K f δ).answers.Exponential (K θ) := by
  rw [Dyadic.decision,Regions.decide_answers]
  exact h.exponential hδ (subset_closure ⟨θ,rfl⟩)

/-- Realized laws only. At each one, the allowable neighborhood can
depend on that law. -/
theorem safe_stopping_iff (K : Channel Θ E ℝ) (f : Θ → A)
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    (∃ D : Decision E A, Safe K f D δ ∧
      ∀ θ, ∀ᵐ x ∂(K θ).stream, D.answers.first x < ⊤) ↔
    ∀ θ, ∃ d > 0, ∀ u, dist (K θ).prob (K u).prob < d → f θ = f u := by
  have hd : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1,by linarith [hδ.2]⟩
  simp_rw [← localMenu_one]
  constructor
  · rintro ⟨D,h,hD⟩ θ
    by_contra hn
    have h1 : D.coverage (K θ) = 1 := (D.answers.first_ae_iff _).mp (hD θ)
    linarith only [h1,h.coverage_le hn,hδ.2]
  intro h
  exact ⟨_,Dyadic.safe K f hd,fun θ => (PrefixEvent.first_ae_iff _ _).mpr
    ((h θ).answers hd).ever⟩

end Rati.Learning.Classification
