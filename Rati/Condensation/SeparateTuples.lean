/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OrthogonalBlocks
import Rati.Condensation.TapeArray
import Rati.Condensation.IsolatedDraw
import Rati.Condensation.TupleSlots

/-!
# Inspecting input and output positions separately

The two words can have different lengths. The independence condition
uses one budget for the input positions and one for the outputs.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset BitPoly

variable {E D : Type} [Fintype E] [Fintype D] {μ : Law E} {κ : Law D}
    {n m r k s b : ℕ} {f : (Fin m → E) → Fin n → D}

def SeparateTuples (μ : Law E) (κ : Law D) (r s : ℕ)
    (f : (Fin m → E) → Fin n → D) : Prop :=
  ∀ ⦃A : Finset (Fin n)⦄, A.card ≤ s → ∀ g, Uses A g →
    OrthogonalBelow μ (r+1) (fun w => g (f w) - (κ.iid n).p.expect g)

theorem SeparateTuples.mono (h : SeparateTuples μ κ r s f) (a : k ≤ r) (c : b ≤ s) :
    SeparateTuples μ κ k b f :=
  fun _ l _ g => (h (l.trans c) _ g).mono (Nat.succ_le_succ a)

theorem SeparateTuples.extend (h : SeparateTuples μ κ r s f) (l : m ≤ k) :
    ∃ v : (Fin k → E) → Fin n → D, SeparateTuples μ κ r s v := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨fun x => f (x ∘ firstBlock m u),fun _ l _ e => (h l _ e).pad u⟩

theorem mean_hit_of_push {v : E → D} (h : μ.Push κ v) (d : D) :
    μ.p.expect (hit d ∘ v) = κ.p d := by
  classical
  rw [← h d]
  exact sum_congr rfl fun x _ => by by_cases a : v x = d <;> simp [hit,a]

/-- Testing the first k outputs leaves an entire isolated word. -/
theorem SeparateTuples.first (h : SeparateTuples μ κ r s f) (l : k ≤ n) (v : k ≤ s) :
    IsolatedDraw μ (κ.iid k) r (fun w => view (Fin.castLE l) (f w)) := by
  intro y
  let j := Fin.castLE l
  have e : (κ.iid n).Push (κ.iid k) (view j) :=
    tensor_view (fun _ => κ) (Fin.castLE_injective l)
  have x : (κ.iid n).p.expect (hit y ∘ view j) = (κ.iid k).p y :=
    mean_hit_of_push e y
  have a := h ((view_card j).trans v) _ ((uses_view j).comp (hit y))
  rw [x] at a
  exact below_succ.mp a

/-- A joint tuple test implies separate independence when the sizes
of the two queried sets add up to at most the original order. -/
theorem separate_of_pairs {f : (Fin n → E) → Fin n → D}
    (h : Tuples (μ.iid n) (fun w i => (w i, f w i)) (μ.prod κ) id k)
    (l : r + s ≤ k) : SeparateTuples μ κ r s f := by
  intro A a u c B b v d
  let g (w : Fin n → E × D) := u (Prod.snd ∘ w) * v (Prod.fst ∘ w)
  have y : Degree k g := by
    refine .term (s := A ∪ B) ((card_union_le A B).trans ?_)
      ((c.word Prod.snd).mul (d.word Prod.fst))
    omega
  have e : (μ.iid n).p.expect (fun w => u (f w) * v w) =
      ((μ.prod κ).iid n).p.expect g := h.degree y
  rw [← Tape.expect_pair] at e
  simp only [g,Tape.join,comp_def,ProbDist.expect_mul_const,ProbDist.expect_const_mul] at e
  simpa only [sub_mul,ProbDist.expect_sub,ProbDist.expect_const_mul,sub_eq_zero] using e

/-- Matching the two inspected sets gives the original product test. -/
theorem SeparateTuples.pairs {f : (Fin n → E) → Fin n → D}
    (h : SeparateTuples μ κ r r f) :
    Tuples (μ.iid n) (fun w i => (w i, f w i)) (μ.prod κ) id r := by
  intro k j i a
  apply SameLaw.of_expect
  intro u
  let t (x : Fin k → E) (y : Fin k → D) := u (Tape.join (x,y))
  let v (x : Fin k → E) (w : Fin n → E) := hit x (view j w)
  have l := (view_card j).trans a
  have fact (x : Fin k → E) :
      (μ.iid n).p.expect (fun w => t x (view j (f w)) * v x w) =
        (κ.iid k).p.expect (t x) * (μ.iid k).p x := by
    have g := h l _ ((uses_view j).comp (t x)) (Nat.lt_succ_of_le l) _ ((uses_view j).comp (hit x))
    have z : (κ.iid n).Push (κ.iid k) (view j) := tensor_view (fun _ => κ) i
    have q : (μ.iid n).Push (μ.iid k) (view j) := tensor_view (fun _ => μ) i
    have p : (μ.iid n).p.expect (hit x ∘ view j) = (μ.iid k).p x :=
      mean_hit_of_push q x
    have r : (κ.iid n).p.expect (t x ∘ view j) = (κ.iid k).p.expect (t x) := z.mean (t x)
    rw [r] at g
    simp only [sub_mul,ProbDist.expect_sub,ProbDist.expect_const_mul,p,sub_eq_zero] at g
    exact g
  have e (w : Fin n → E) : u (view j (fun i => (w i, f w i))) =
      ∑ x, t x (view j (f w)) * v x w := by
    classical
    simp only [v,hit,mul_ite,mul_one,mul_zero,sum_ite_eq,Finset.mem_univ,↓reduceIte]
    rfl
  change (μ.iid n).p.expect (fun w => u (view j (fun i => (w i, f w i)))) =
    ((μ.prod κ).iid k).p.expect u
  rw [← Tape.expect_pair]
  simp only [e,ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  exact (fact x).trans (mul_comm _ _)

end Rati.Condensation.Law.Marginal
