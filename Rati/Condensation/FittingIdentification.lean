/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingScale
import Rati.Condensation.FittingContact

/-!
# Limits of almost touching scores

The comparison laws in a smaller neighborhood within a face are
eventually admissible along every approximating sequence.
Thus the limiting score touches the price from below and must
agree with any tangent on the letters that remain.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

variable {ν : ℕ → Law E} {s : ℕ → E → ℝ} {v : E → ℝ}

theorem eventually_allowed (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i)))
    (b : ∀ i, Q i ≤ 3 / 2 * P i) : ∀ᶠ j in atTop, ∀ i, Q i ≤ 2 * (ν j).p i := by
  refine eventually_all.mpr fun i => ?_
  rcases (P.nonneg i).eq_or_lt with h|h
  · exact Eventually.of_forall fun j => by linarith only [h,b i,(ν j).p.nonneg i]
  exact (((t i).const_mul (2:ℝ)).eventually
    (lt_mem_nhds (show Q i < 2 * P i by linarith only [b i,h]))).mono fun _ h => h.le

theorem minor_limit (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i)))
    (c : ∀ j, Score f (ν j) (s j))
    (k : ∀ Q : ProbDist E ℝ, (∀ i, Q i ≤ 2 * P i) →
        Tendsto (fun j => Q.expect (s j)) atTop (𝓝 (Q.expect l))) :
    ∀ Q : ProbDist E ℝ, (∀ i, Q i ≤ 3 / 2 * P i) →
      Q.expect l ≤ f Q + 3 * chi Q.prob P.prob := by
  intro Q b
  have e (i) : Q i ≤ 2 * P i := by linarith only [b i,P.nonneg i]
  refine le_of_tendsto_of_tendsto (k Q e) (((chi_limit t e).const_mul 3).const_add (f Q)) ?_
  exact (eventually_allowed t b).mono fun j h => (c j).minor Q h

theorem contact_limit (h : Envelope f)
    (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i)))
    (c : ∀ j, Score f (ν j) (s j))
    (b : Tendsto (fun j => f (ν j).p - (ν j).p.expect (s j)) atTop (𝓝 0))
    (u : ∀ i, Tendsto (fun j => scale (ν j) (s j) i) atTop (𝓝 (v i))) :
    ∃ l, Contact f P l ∧ ∀ i, v i = √(P i) * l i := by
  obtain ⟨l,m,a,k⟩ := score_limit t u
  have r := minor_limit t c k
  have y : P.expect l = f P := by
    refine le_antisymm ?_ ?_
    · simpa only [chi_same,mul_zero,add_zero] using
        r P (fun j => by linarith only [P.nonneg j])
    have v := chi_vanish t
    have q := ((b.add m).add (v.mul_const (9 * Fintype.card E : ℝ)).sqrt).add v
    simp only [zero_add,zero_mul,sqrt_zero,add_zero] at q
    refine ge_of_tendsto q (Eventually.of_forall fun j => ?_)
    simpa only [sub_add_cancel] using h.lower (ν j) P
  refine ⟨l,⟨y,3,by norm_num,r⟩,fun i => ?_⟩
  rcases (P.nonneg i).eq_or_lt with e|e
  · have z := t i
    rw [← e] at z ⊢
    simpa using tendsto_nhds_unique (u i) (bounded_vanish c i z)
  exact a i e

theorem unique_limit (h : Envelope f) (d : Tangent f P g)
    (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i)))
    (c : ∀ j, Score f (ν j) (s j))
    (b : Tendsto (fun j => f (ν j).p - (ν j).p.expect (s j)) atTop (𝓝 0))
    (u : ∀ i, Tendsto (fun j => scale (ν j) (s j) i) atTop (𝓝 (v i))) (i : E) :
    v i = √(P i) * g i := by
  rcases (P.nonneg i).eq_or_lt with e|e
  · have z := t i
    rw [← e] at z ⊢
    simpa using tendsto_nhds_unique (u i) (bounded_vanish c i z)
  obtain ⟨l,k,q⟩ := contact_limit h t c b u
  rw [q,d.contact k i e]

end Rati.Condensation.TwoReader.Histogram.Fitting
