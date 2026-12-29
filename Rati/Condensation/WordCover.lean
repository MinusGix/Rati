/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CoverInformation
import Rati.Condensation.WordEntropy

/-!
# Exact private words and a short shared record

Apply the compatible selection to the observation word together
with the histogram. A reassignment preserving the histogram preserves
every additive charge, including those used to bound the private costs.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E X Y Z B : Type} [Fintype E] [Fintype B]
    (μ : Law E) (n : ℕ)

open Classical in
/-- The histogram of the underlying letters. -/
def counts (w : Fin n → E) (a : E) : Fin (n+1) :=
  ⟨(Finset.univ.filter fun i => w i = a).card,Nat.lt_succ_of_le
    ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem counts_sum (w : Fin n → E) (f : E → ℝ) :
    (∑ a, ((counts n w a).val : ℝ) * f a) = ∑ i, f (w i) := by
  classical
  have h (a : E) : ((counts n w a).val : ℝ) * f a = ∑ i, if w i = a then f a else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    simp [counts]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

theorem counts_charge (x : E → X) (y : E → Y) {v w : Fin n → E}
    (h : counts n v = counts n w) :
    (μ.iid n).charge (word n x) (word n y) v =
      (μ.iid n).charge (word n x) (word n y) w := by
  rw [iid_charge,iid_charge,← counts_sum,← counts_sum n w,h]

theorem counts_entropy :
    (μ.iid n).H (counts (E := E) n) ≤ Fintype.card E * log (n+1) := by
  classical
  rw [← entropy_map]
  exact (entropy_le_log_card _).trans_eq (by simp [log_pow])

theorem H_pair_le (x : E → X) (y : E → Y) :
    μ.H (fun w => (x w,y w)) ≤ μ.H x + μ.H y := by
  have h := (μ.submodular_iff (f := x) (g := y) (z := fun _ => ())
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1
  rwa [H_const,add_zero] at h

/-- The cost of keeping the histogram as a constraint on the cover. -/
def overhead (m k n : ℕ) := m * log (n+1 : ℝ) + Cover.overhead (k^n)

/-- Reassign labels while preserving both the observations and
the entire histogram. Conditional charges remain valid when
the resulting table is later used with a different input law. -/
theorem word_reassign (z : E → Z) (q : E → B) :
    ∃ e : (Fin n → E) → Fin n → E,
      (∀ w, (word n z (e w),counts n (e w)) = (word n z w,counts n w)) ∧
      (μ.iid n).H (word n q ∘ e) ≤ n * (μ.H z - μ.given z q) +
        overhead (Fintype.card E) (Fintype.card B) n := by
  classical
  let d := fun w => (word n z w,counts n w)
  obtain ⟨e,h,b⟩ := Cover.reassign (μ.iid n) d (word n q)
  refine ⟨e,h,?_⟩
  have up : (μ.iid n).H d ≤ n * μ.H z + Fintype.card E * log (n+1) := by
    refine ((μ.iid n).H_pair_le (word n z) (counts n)).trans ?_
    rw [iid_H]
    exact add_le_add le_rfl (μ.counts_entropy n)
  have low : n * μ.given z q ≤ (μ.iid n).given d (word n q) := by
    rw [← iid_given,given,given]
    refine sub_le_sub ?_ le_rfl
    apply (μ.iid n).H_mono
    exact fun _ _ h => congrArg (fun p => (p.1.1,p.2)) h
  have swap := (μ.iid n).given_swap d (word n q)
  rw [Fintype.card_fun,Fintype.card_fin] at b
  unfold overhead
  linarith only [up,low,swap,b]

/-- Choose a shared label for the whole word. Every report readable
from z has conditional entropy at most its single-letter target times n.
The label price uses mutual information plus a logarithmic remainder.
All additive losses of the supplied decoder are preserved exactly. -/
theorem word_cover_losses (z : E → Z) (q : E → B) :
    ∃ s : (Fin n → E) → Fin n → B,
      (μ.iid n).H s ≤ n * (μ.H z - μ.given z q) +
        overhead (Fintype.card E) (Fintype.card B) n ∧
      (∀ loss : Z → B → ℝ,
        (μ.iid n).p.expect (fun w => ∑ i, loss (word n z w i) (s w i)) =
          n * μ.p.expect (fun a => loss (z a) (q a))) ∧
      ∀ {X : Type} (x : E → X), Function.FactorsThrough x z →
        (μ.iid n).given (word n x) s ≤ n * μ.given x q := by
  obtain ⟨e,h,b⟩ := μ.word_reassign n z q
  refine ⟨word n q ∘ e,b,?_,?_⟩
  · intro loss
    let f := fun a => loss (z a) (q a)
    refine Eq.trans ?_ (μ.iid_expect_sum n f)
    apply ProbDist.expect_congr
    intro w
    have eq : word n z w = word n z (e w) := (congrArg Prod.fst (h w)).symm
    rw [eq]
    change (∑ i, f (e w i)) = ∑ i, f (w i)
    rw [← counts_sum,← counts_sum n w,show counts n (e w) = counts n w from
      congrArg Prod.snd (h w)]
  intro X x readable
  have eq : word n x ∘ e = word n x := by
    funext w i
    exact readable (congrFun (congrArg Prod.fst (h w)) i)
  have cost := (μ.iid n).given_le_charge (μ.iid n) e (word n x) (word n q)
  have k : (μ.iid n).charge (word n x) (word n q) ∘ e =
      (μ.iid n).charge (word n x) (word n q) :=
    funext fun w => μ.counts_charge n x q (congrArg Prod.snd (h w))
  rw [eq,k,expect_charge,iid_given] at cost
  exact cost

/-- The entropy bounds with the additive-loss conclusion omitted. -/
theorem word_cover (z : E → Z) (q : E → B) :
    ∃ s : (Fin n → E) → Fin n → B,
      (μ.iid n).H s ≤ n * (μ.H z - μ.given z q) +
        overhead (Fintype.card E) (Fintype.card B) n ∧
      ∀ {X : Type} (x : E → X), Function.FactorsThrough x z →
        (μ.iid n).given (word n x) s ≤ n * μ.given x q := by
  obtain ⟨s,h,_,k⟩ := μ.word_cover_losses n z q
  exact ⟨s,h,k⟩

end Rati.Condensation.Law
