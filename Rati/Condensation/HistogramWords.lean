/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramTrial
import Rati.Condensation.HistogramPrices

/-!
# A deterministic competitor from any finite auxiliary

Use the histogram-preserving cover on the auxiliary words.
It keeps each reference charge, even under a change of the
distribution of the source words. The chosen deterministic
representative can therefore be used on every component.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E F X B : Type} [Fintype E] [Fintype F]
    (μ : Law E) (x : Bool → E → X) (s : E → B) (n : ℕ)

theorem word_surprise (y : E → X) (w : Fin n → E) :
    surprise (μ.iid n) (word n y) w = ∑ i, surprise μ y (w i) := by
  rw [surprise,iid_mass]
  unfold word surprise
  rw [log_prod (fun i _ => (μ.mass_pos y (w i)).ne'),Finset.sum_neg_distrib]

theorem pair_surprise (w : Fin n → E) :
    surprise (μ.iid n) (reports (words n x)) w = ∑ i, surprise μ (reports x) (w i) := by
  rw [← word_surprise]
  unfold surprise mass
  congr 2
  apply Finset.sum_congr rfl
  intro v _
  have h : word n (reports x) v = word n (reports x) w ↔
      reports (words n x) v = reports (words n x) w := word_pair_iff n (x false) (x true) v w
  by_cases b : word n (reports x) v = word n (reports x) w
  · rw [ite_eq_left b,ite_eq_left (h.mp b)]
  rw [ite_eq_right b,ite_eq_right (mt h.mpr b)]

def bills (i : Bool) := (μ.iid n).charge (word n (x i)) (word n s)

theorem expectation :
    (μ.iid n).p.expect (net (μ.iid n) (words n x) (bills μ x s n)) ≤
      n * (tension μ x s - commonRate μ x s) + 2 * √(n * (Fintype.card E:ℝ)) := by
  refine le_trans (le_of_eq (expect_congr _ (fun w => ?_))) (mean_max μ x s n)
  rw [net,pair_surprise]
  simp only [bills,words,word_surprise,iid_charge,side,both,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

theorem cover [Fintype B] :
    ∃ f : (Fin n → E) → Fin n → B,
      (μ.iid n).H f ≤ n * commonRate μ x s +
        Law.overhead (Fintype.card E) (Fintype.card B) n ∧
      Private (words n x) f (bills μ x s n) := by
  obtain ⟨e,h,b⟩ := μ.word_reassign n (reports x) s
  refine ⟨word n s ∘ e,b,?_⟩
  intro A _ τ z i
  have same : word n (x i) ∘ e = word n (x i) := by
    funext w j
    have a : word n (reports x) (e w) = word n (reports x) w := congrArg Prod.fst (h w)
    cases i
    · exact congrArg Prod.fst (congrFun a j)
    exact congrArg Prod.snd (congrFun a j)
  have price : bills μ x s n i ∘ e = bills μ x s n i :=
    funext fun w => μ.counts_charge n (x i) s (congrArg Prod.snd (h w))
  have a := (μ.iid n).given_le_charge τ (e ∘ z) (word n (x i)) (word n s)
  rw [← Function.comp_assoc,same] at a
  refine a.trans_eq ?_
  exact congrArg τ.p.expect (congrArg (· ∘ z) price)

variable {μ} {ν : Law F} {p : F → E}

theorem competitor [Fintype B] (push : ν.Push μ p) (q : F → B) :
    ∃ r, Trial (μ.iid n) (words n x) (Fin n → B) r ∧
      (μ.iid n).p.expect r ≤ n * tension ν (fun i => x i ∘ p) q +
        Law.overhead (Fintype.card F) (Fintype.card B) n + 2 * √(n * (Fintype.card F:ℝ)) := by
  let y := fun i => x i ∘ p
  obtain ⟨s,b,pr⟩ := cover ν y q n
  obtain ⟨r,h,c⟩ := trial (push.iid n) (words n x) s (d:=bills ν y q n) pr
  refine ⟨r,h,c.trans ((add_le_add b (expectation ν y q n)).trans_eq ?_)⟩
  unfold y
  ring

end Rati.Condensation.TwoReader.Histogram
