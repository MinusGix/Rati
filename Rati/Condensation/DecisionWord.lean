/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DecisionRows
import Rati.Learning.ProductError

/-!
# Deterministic decisions at the average divergence price

The source words may be arbitrarily dependent and the trial
decision at each position can have its own law. Each of the
prescribed binary losses is bounded in expectation separately.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning ProbDist

variable {B X J : Type} [Fintype B] [Fintype X] [Fintype J] {n : ℕ}

def varied (p : Fin n → Law B) : Law (Fin n → B) where
  p := pi (Y:=fun _ => B) (fun i => (p i).p)
  pos w := Finset.prod_pos (s:=Finset.univ) (fun i _ => (p i).pos (w i))

theorem kl_varied (q : Fin n → Law B) (p : Law B) :
    klDiv (varied q).p (p.iid n).p = ∑ i, klDiv (q i).p p.p := by
  simp_rw [kl_as_cost]
  have eq (w : Fin n → B) : log ((varied q).p w) - log ((p.iid n).p w) =
      ∑ i, (log ((q i).p (w i)) - log (p.p (w i))) := by
    simp only [varied,pi_apply,iid_apply,log_prod (fun i _ => ((q i).pos (w i)).ne'),
      log_prod (fun i _ => (p.pos (w i)).ne'),Finset.sum_sub_distrib]
  simp_rw [eq]
  exact expect_pi_sum (Y:=fun _ => B) (fun i => (q i).p)
    (fun i b => log ((q i).p b) - log (p.p b))

/-- Charge for the possible mistake counts and the exceptional inputs. -/
def wordOverhead (n b j : ℕ) := decisionOverhead ((n+1)^j) (b^n) j

theorem decision_word_map {D : Type} [Finite D] (μ : Law X) (q : X → Fin n → Law B) (p : Law B)
    (read : B → D) (d : J → X → Fin n → D → ℝ)
    (binary : ∀ j a i b, d j a i b = 0 ∨ d j a i b = 1)
    (best : X → Fin n → D) (ok : ∀ j a i, d j a i (best a i) = 0) :
    ∃ f : X → Fin n → D,
      μ.H f ≤ μ.p.expect (fun a => ∑ i, klDiv (q a i).p p.p) +
        wordOverhead n (Fintype.card B) (Fintype.card J) ∧
      ∀ j, μ.p.expect (fun a => ∑ i, d j a i (f a i)) ≤
        μ.p.expect (fun a => ∑ i, (q a i).p.expect (fun b => d j a i (read b))) := by
  classical
  let z (a : X) (v : Fin n → D) (j : J) : Fin (n+1) :=
    ⟨(Finset.univ.filter fun i => d j a i (v i) = 1).card,Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans (by simp))⟩
  let r (j : J) (w : J → Fin (n+1)) := ((w j).val : ℝ)
  have eq (j : J) (a : X) (v : Fin n → D) :
      r j (z a v) = ∑ i, d j a i (v i) := by
    have hb (i : Fin n) : d j a i (v i) = if d j a i (v i) = 1 then (1:ℝ) else 0 := by
      rcases binary j a i (v i) with h|h <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => hb i),Finset.sum_boole]
  have safe (j a v) : r j (z a (best a)) ≤ r j (z a v) := by
    rw [eq,eq]
    apply Finset.sum_le_sum
    intro i _
    rw [ok]
    rcases binary j a i (v i) with h|h <;> simp [h]
  obtain ⟨f,h,hd⟩ := μ.decision_rows_map (fun a => varied (q a)) (p.iid n)
    (fun v i => read (v i)) z r best safe
  refine ⟨f,?_,fun j => ?_⟩
  · simpa only [kl_varied,Fintype.card_fun,Fintype.card_fin,wordOverhead] using h
  specialize hd j
  simp_rw [eq] at hd
  refine hd.trans_eq (expect_congr _ (fun a => ?_))
  exact expect_pi_sum (Y:=fun _ => B) (fun i => (q a i).p) (fun i b => d j a i (read b))

theorem decision_word (μ : Law X) (q : X → Fin n → Law B) (p : Law B)
    (d : J → X → Fin n → B → ℝ)
    (binary : ∀ j a i b, d j a i b = 0 ∨ d j a i b = 1)
    (best : X → Fin n → B) (ok : ∀ j a i, d j a i (best a i) = 0) :
    ∃ f : X → Fin n → B,
      μ.H f ≤ μ.p.expect (fun a => ∑ i, klDiv (q a i).p p.p) +
        wordOverhead n (Fintype.card B) (Fintype.card J) ∧
      ∀ j, μ.p.expect (fun a => ∑ i, d j a i (f a i)) ≤
        μ.p.expect (fun a => ∑ i, (q a i).p.expect (d j a i)) :=
  μ.decision_word_map q p id d binary best ok

end Rati.Condensation.Law
