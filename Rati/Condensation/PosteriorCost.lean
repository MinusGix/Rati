/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LocalLikelihood
import Rati.Condensation.LocalIndependence
import Rati.Condensation.LocalSignal
import Rati.Condensation.TaggedSignals

/-!
# A pointwise lower bound on the surprise of a message

The law given a message is dominated by the original law divided
by the mass of the message. Its relative entropy against a product
source covers the sum of the individual relative entropies.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

variable {E F S : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {μ : Law E} {ν : Law F} {z : F → Fin n → E} {s : F → S}
    {A : Finset (Fin n)} {i : Fin n}

theorem posterior_bound {x : F → E} (h : ν.Push μ x) (s : F → S) (v : F) :
    mean μ (ν.posterior x s (s v)) ≤ -log (ν.mass s (s v)) := by
  obtain ⟨A,j,ρ,p,e,m⟩ := ν.slice_at s v
  rw [m,mean_mass]
  let f := x ∘ p
  have b (a : A) : ν.mass s (s v) * ρ.mass f (f a) ≤ μ.p (f a) := by
    change ν.mass s (s v) * ρ.mass (x ∘ p) (f a) ≤ _
    rw [← m,ν.posterior_weight,← h (f a)]
    apply Finset.sum_le_sum
    intro w _
    split
    · next q => rw [ite_eq_left (congrArg Prod.fst q)]
    split <;> simp [ν.p.nonneg]
  have t (a : A) :
      -log (μ.p (f a)) - -log (ρ.mass f (f a)) ≤ -log (ν.mass s (s v)) := by
    have u := ν.mass_pos s v
    have l := ρ.mass_pos f a
    have y := log_le_log (mul_pos u l) (b a)
    rw [log_mul u.ne' l.ne'] at y
    linarith
  have g := ρ.p.expect_mono t
  rw [ProbDist.expect_const,ProbDist.expect_sub] at g
  exact g

omit [Fintype E] in
theorem subadd (ν : Law F) (z : F → Fin n → E) : ν.H z ≤ ∑ i, ν.H (fresh z i) := by
  have a {T : Type} (u : F → T) : ν.given u (fun _ => ()) = ν.H u := by
    rw [given,H_const,sub_zero]
    exact ν.H_congr (by simp)
  have h := ν.given_word_le (fun _ => ()) z
  simp_rw [a] at h
  exact h

theorem sum_mean (μ : Law E) (ν : Law F) (z : F → Fin n → E) :
    (∑ i, mean μ (ν.mass (fresh z i))) ≤ mean (μ.iid n) (ν.mass z) := by
  simp_rw [mean_mass]
  rw [Finset.sum_sub_distrib,sum_expect]
  refine sub_le_sub (le_of_eq (ν.p.expect_congr fun v => ?_)) (subadd ν z)
  rw [iid_apply,log_prod fun i _ => (μ.pos _).ne',Finset.sum_neg_distrib]
  rfl

def post (ν : Law F) (z : F → Fin n → E) (s : F → S) (v : F) (i : Fin n) :=
  ν.posterior (fresh z i) s (s v)

theorem individual_bound (h : ν.Push (μ.iid n) z) (s : F → S) (v : F) :
    (∑ i, mean μ (post ν z s v i)) ≤ -log (ν.mass s (s v)) := by
  refine le_trans ?_ (posterior_bound h s v)
  obtain ⟨A,j,ρ,p,_,m⟩ := ν.slice_at s v
  simp only [post,m]
  exact sum_mean μ ρ (z ∘ p)

end Rati.Condensation.Law.Local
