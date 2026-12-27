/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLatentRecord
import Rati.Condensation.MomentVariation
import Rati.Condensation.ParityOrderCompact

/-!
# Transferring a small defect through a short supplement

A continuous one-letter statistic can change by at most a
chosen tolerance plus a multiple of total variation. Apply it
to all posteriors and sum the cost of the exceptional set.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Latent
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

open Relative

variable (p : Noise) {F S T U Y : Type} [Fintype F] {ν : Law F}
    {n r : ℕ} {z : F → Fin n → State} {s : F → S} {t : F → T}
    {x : F → State} {A : Finset (Fin n)} {i : Fin n} {C ε δ : ℝ}
    {B : Finset (Fin n)} {b : F → Fin n → Bool} {τ : ℝ}
    {L M u : ℝ}

open Marginal

def total (ν : Law F) (z : F → Fin n → State) (s : F → S) :=
  ∑ i, single p ν (fresh z i) s

theorem single_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ {F S : Type} [Fintype F]
      (ν : Law F) (x : F → State) (s : F → S), single p ν x s ≤ M := by
  have a : (Seed.weights State).Nonempty := ⟨_,Seed.in_weights (square p) id⟩
  obtain ⟨b,w,h⟩ := (Seed.weights_compact _).exists_isMaxOn a (continuous_defect p).continuousOn
  refine ⟨defect p b + 1,add_pos_of_nonneg_of_pos (defect_zero p w).1 zero_lt_one,
    fun {F S} _ ν x s => ?_⟩
  rw [← single_eq]
  exact (ν.p.expect_mono (g := fun _ => defect p b) (fun v => h
    (ν.posterior_simplex x s v))).trans ((ν.p.expect_const _).trans_le
      (le_add_of_nonneg_right zero_le_one))

def Transfer (ε L : ℝ) := ∀ {F S T : Type} [Fintype F] (ν : Law F)
    (x : F → State) (s : F → S) (t : F → T),
  single p ν x s ≤ single p ν x (fun v => (t v, s v)) + ε +
    L * ν.p.expect (fun v => tvDist (atMessage ν x s v) (atMessage ν x (fun w => (t w,s w)) v))

theorem transfer (e : 0 < ε) : ∃ L, 0 < L ∧ Transfer p ε L := by
  let f := fun x : (State → ℝ) × (State → ℝ) => (1/2:ℝ) * ∑ i, |x.1 i - x.2 i|
  let g := fun x : (State → ℝ) × (State → ℝ) => defect p x.1 - defect p x.2 - ε
  have u : Continuous f := by unfold f; fun_prop
  have v : Continuous g :=
    ((continuous_defect p |>.comp continuous_fst).sub
      ((continuous_defect p).comp continuous_snd)).sub continuous_const
  have a (x : (State → ℝ) × (State → ℝ)) : 0 ≤ f x := by unfold f; positivity
  have z (x : (State → ℝ) × (State → ℝ)) (b : f x = 0) : g x < 0 := by
    have k := (mul_eq_zero.mp b).resolve_left (by norm_num : (1/2:ℝ) ≠ 0)
    have h : x.1 = x.2 := funext fun i => sub_eq_zero.mp (abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).mp k i (Finset.mem_univ _)))
    simp only [g,h,sub_self,zero_sub,neg_lt_zero,e]
  have c := Seed.weights_compact State
  obtain ⟨L,l,d⟩ := compact_comparison (c.prod c) u v (fun x _ => a x) (fun x _ => z x)
  refine ⟨L,l,fun {F S T} _ ν x s t => ?_⟩
  let b := fun v => (t v, s v)
  have r := ν.p.expect_mono fun w => d (ν.posterior x s (s w),ν.posterior x b (b w))
    ⟨ν.posterior_simplex x s w,ν.posterior_simplex x b w⟩
  simp only [g,ProbDist.expect_sub,single_eq,ProbDist.expect_const,
    ProbDist.expect_const_mul] at r
  rw [sub_le_iff_le_add,sub_le_iff_le_add] at r
  exact r.trans_eq (by unfold b f tvDist atMessage; ring)

theorem total_bound (d : Transfer p τ L)
    (j : ∀ i, single p ν (fresh z i) (fun v => (t v, s v)) ≤ M)
    (w : 0 < τ)
    (e : ∀ i ∉ A, single p ν (fresh z i) (fun v => (t v, s v)) ≤ 3 * τ) :
    total p ν z s ≤ n * (4 * τ) + A.card * M +
      L * ν.p.expect (fun v => ∑ i, movement ν z s t v i) := by
  let g := fun i => single p ν (fresh z i) (fun v => (t v, s v))
  have a : ∑ i, g i ≤ n * (3 * τ) + A.card * M := by
    have b (i) : g i ≤ 3 * τ + if i ∈ A then M else 0 := by
      split
      · exact (j i).trans (le_add_of_nonneg_left (by positivity))
      · next l => exact (e i l).trans (le_add_of_nonneg_right le_rfl)
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => b i
    simpa [Finset.sum_add_distrib,← Finset.sum_filter] using h
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => d ν (fresh z i) s t
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at b
  rw [expect_partial]
  unfold total movement
  unfold g at a
  linarith only [a,b]

end Rati.Condensation.NoisyParity.Words.Latent
