/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.MeanLetters
import Rati.Condensation.DeterministicFile

/-!
# A cover for dependent words

Keep the input and the histogram of the extension fixed while
selecting a sparse list of auxiliary words. This preserves every
additive decision score, and provides private bounds for any
number of readers.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

variable {E D F B : Type} [Fintype E] [Fintype D] [Fintype F] [Fintype B]
    {n : ℕ} {ρ : Law D} {μ : Law E} {ν : Law F} {p : F → E} {u : D → Fin n → E}

theorem constrained_cover {S A : Type} (ν : Law F) (x : F → S) (s : F → B) (t : F → A) :
    ∃ e : F → F, (∀ w, x (e w) = x w) ∧ (∀ w, t (e w) = t w) ∧
      ν.H (s ∘ e) ≤ ν.H s - ν.given s x + ν.H t + Cover.overhead (Fintype.card B) := by
  let g w := (x w,t w)
  obtain ⟨e,eq,b⟩ := Cover.reassign ν g s
  refine ⟨e,fun w => congrArg Prod.fst (eq w),fun w => congrArg Prod.snd (eq w),b.trans ?_⟩
  have low : ν.given x s ≤ ν.given g s := by
    rw [given,given]
    exact sub_le_sub (ν.H_mono (fun _ _ a => congrArg (fun v => (v.1.1,v.2)) a)) le_rfl
  have up : ν.H g ≤ ν.H x + ν.H t := ν.H_pair_le _ _
  linarith only [up,low,ν.given_swap s x,ν.given_swap s g]

theorem MeanLetters.cover (a : MeanLetters ρ u μ) (h : ν.Push μ p) (q : F → B) :
    ∃ (G : Type) (_ : Fintype G) (ξ : Law G) (z : G → D) (s : G → Fin n → B),
      ξ.Push ρ z ∧
      ξ.H s ≤ n * (μ.H id - ν.given p q) + overhead (Fintype.card F) (Fintype.card B) n ∧
      (∀ {X : Type} (x : E → X), ξ.given (word n x ∘ u ∘ z) s ≤ n * ν.given (x ∘ p) q) ∧
      ∀ loss : E → B → ℝ, ξ.p.expect (fun w => ∑ i, loss (u (z w) i) (s w i)) =
        n * ν.p.expect (fun w => loss (p w) (q w)) := by
  classical
  obtain ⟨G,_,ξ,z,y,k,same,b,c⟩ := a.transport h
  let s := word n q ∘ y
  let t := counts n ∘ y
  obtain ⟨e,keep,fix,cost⟩ := constrained_cover ξ z s t
  have input (w : G) : word n p (y (e w)) = u (z w) := by rw [same,keep]
  have avg : MeanLetters ξ (y ∘ e) ν := by
    refine fun g => Eq.trans ?_ (b g)
    exact ξ.p.expect_congr fun w => by
      rw [comp_apply,← counts_sum,← counts_sum n (y w),
        show counts n (y (e w)) = counts n (y w) from fix w]
  refine ⟨G,_,ξ,z,s ∘ e,k,cost.trans ?_,fun {X} x => ?_,fun loss => ?_⟩
  · have small : ξ.H t ≤ Fintype.card F * log (n+1 : ℝ) :=
      (ξ.H_card t).trans_eq (by simp [log_pow])
    have w : ν.H p = μ.H id := h.H id
    unfold s overhead
    rw [Fintype.card_fun,Fintype.card_fin,c]
    linarith only [b.entropy q,small,congrArg ((n:ℝ) * ·) (ν.given_swap q p),
      congrArg ((n:ℝ) * ·) w]
  · have eq : word n (x ∘ p) ∘ y ∘ e = word n x ∘ u ∘ z :=
      funext fun w => congrArg (word n x) (input w)
    rw [← eq]
    refine ((ν.iid n).given_le_charge ξ (y ∘ e) (word n (x ∘ p)) (word n q)).trans_eq ?_
    simp only [comp_def,iid_charge]
    exact (avg _).trans (congrArg ((n:ℝ) * ·) (ν.expect_charge _ _))
  simp_rw [← input]
  exact avg (fun w => loss (p w) (q w))

theorem MeanLetters.deterministic (a : MeanLetters ρ u μ) (h : ν.Push μ p) (q : F → B)
    {J : Type} [Fintype J] {X : J → Type} (x : (i : J) → E → X i)
    {C : Type} (label : D ↪ C) :
    ∃ f : D → C, ρ.H f ≤ n * (μ.H id - ν.given p q) +
      overhead (Fintype.card F) (Fintype.card B) n + log (Fintype.card J + 1 : ℝ) ∧
      ∀ i, ρ.given (word n (x i) ∘ u) f ≤ n * ν.given (x i ∘ p) q := by
  obtain ⟨G,_,ξ,z,s,k,l,r,_⟩ := a.cover h q
  obtain ⟨f,g,t⟩ := k.deterministic_reports s (fun i => word n (x i) ∘ u) label
  exact ⟨f,g.trans (add_le_add l le_rfl),fun i => (t i).trans (r _)⟩

end Rati.Condensation.Law
