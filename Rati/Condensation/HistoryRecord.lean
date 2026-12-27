/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ForecastTest
import Rati.Condensation.SupplementPrice

/-!
# A short record of predictions based on the joint past

For each possible state, ask one binary question per position.
Select a subset of the answers by charging a fixed price per bit.
The answers predict the others, so they detect most of the shift
in probability caused by seeing the past.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local
variable {E F X S : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    {n : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {C τ ε : ℝ}

def shift (ν : Law F) (z : F → Fin n → E) (s : F → S) (a : E) :=
  ∑ i : Fin n, ν.p.expect (fun v =>
    |ν.posterior (fresh z i) (history (fun j => fresh z j) s i.val)
      (history (fun j => fresh z j) s i.val v) a - ν.posterior (fresh z i) s (s v) a|)

private theorem list_bound {Y : Type} (ν : Law F) (b : F → Fin n → Bool)
    (y : F → Y) (g : Fin n → ℝ) (k : ∀ i, ν.given (fresh b i) y ≤ τ + C * g i)
    (nn : ∀ i, 0 ≤ g i) (c : 0 ≤ C) (A : Finset (Fin n)) :
    ν.given (atSet b A) y ≤ A.card * τ + C * ∑ i, g i := by
  have e : ν.given (atSet b A) y ≤ ∑ i ∈ A, (τ + C*g i) := by
    induction A using Finset.induction_on with
    | empty => simp only [Local.empty,Finset.sum_empty,le_refl]
    | @insert i A h ih =>
      rw [step,Finset.sum_insert h]
      exact add_le_add ((ν.given_le _ (fun _ _ j => congrArg Prod.snd j)).trans (k i)) ih
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at e
  exact e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun i _ _ => nn i) c))

theorem short_list (e : 0 < ε) (u : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E F X S : Type} [Fintype E] [Fintype F] {n : ℕ} (ν : Law F)
      (z : F → Fin n → E) (x : Bool → E → X) (s : F → S) (a : E),
      ∃ (b : F → Fin n → Bool) (A : Finset (Fin n)),
        let t := atSet b A
        ε^2 * A.card ≤ ν.given t s ∧
        (∀ i, sideCost ν (fun j => words n x j ∘ z) s t i ≤
          A.card * τ + C * historyLoss ν z (x i) s) ∧
        shift ν z s a ≤ ν.p.expect (fun v => ∑ i, movement ν z s t v i) + n * (3*ε) := by
  classical
  obtain ⟨C,c,w⟩ := Forecast.question e u
  refine ⟨C,c,fun {E F X S} _ _ {n} ν z x s a => ?_⟩
  let p (i : Fin n) := history (fun j => fresh z j) s i.val
  choose r m g using fun i => w ν (fresh z i) s (p i) a
  let b := fun v i => Forecast.above (r i)
    (ν.posterior (fresh z i) (p i) (p i v) a - ν.posterior (fresh z i) s (s v) a)
  obtain ⟨A,_,k,f⟩ := Forecast.select Finset.univ (fun A => ν.given (atSet b A) s)
    (Local.empty _ _ _) (ε^2)
  let t := atSet b A
  refine ⟨b,A,k,fun j => ?_,?_⟩
  · let y := fun v => (words n x j (z v),s v)
    let l (i : Fin n) := history (fun i v => x j (z v i)) s i.val
    have sub (i) : FactorsThrough (l i) (p i) :=
      history_mono _ _ (fun _ _ _ h => congrArg (x j) h) _
    have see (i) : FactorsThrough (l i) y := by
      intro v v' h
      exact (history_eq _ _ _ v v').mpr ⟨(Prod.mk.inj h).2,
        fun m _ => congrFun (Prod.mk.inj h).1 m⟩
    refine list_bound ν b y (fun i =>
      ν.given (fresh z i) (l i) - ν.given (fresh z i) (p i)) (fun i => ?_)
      (fun i => sub_nonneg.mpr (ν.given_le _ (sub i))) c.le A
    exact (ν.given_le _ (see i)).trans (g i (l i) (fun _ _ h => congrArg Prod.fst h) (sub i))
  have j (i) : ν.given (fresh b i) (fun v => (t v,s v)) ≤ ε^2 := by
    have a := f i (Finset.mem_univ _)
    rw [step,add_sub_cancel_right,max_eq_left (sq_nonneg _)] at a
    exact a
  have h (i) := Forecast.witness (ν := ν) (fresh z i) s (p i) t a
    (fun _ _ h => congrArg Prod.fst h) (m i) (b := fresh b i) rfl e (j i)
  have q (i) (v) : |ν.posterior (fresh z i) (fun w => (t w,s w)) (t v,s v) a -
      ν.posterior (fresh z i) s (s v) a| ≤ movement ν z s t v i := by
    rw [abs_sub_comm]
    simpa only [Finset.sum_singleton] using!
      abs_event_sub_le_tvDist (atMessage ν (fresh z i) s v)
        (atMessage ν (fresh z i) (fun w => (t w,s w)) v) {a}
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (h i).trans (add_le_add (ν.p.expect_mono (q i)) le_rfl)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm]

end Rati.Condensation.TwoReader.Experiment
