/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLatentCost
import Rati.Condensation.ParityRigidityCost
import Rati.Condensation.ParityOrderChannel
import Rati.Condensation.ExactRefinement

/-!
# Finite price for a target inequivalent to the bit

The converse depends only on the target's expected support
defect. It applies even to experiments outside the limiting region.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Latent
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

open Experiment Marginal Shell

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S}
    {D Y : Type} [Fintype S] [Fintype D] {K : Channel State D ℝ}
    {h : ν.Push ((square p).iid n) z} {d : F → Fin n → D} {y : Bool → F → Y}

/-- A fixed nonzero mean defect forces a logarithmic cost per inspected
letter. The experiments can differ at different positions. -/
theorem mean_lower {δ : ℝ} (u : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n → ∀ {F S Y : Type} [Fintype F]
      {ν : Law F} {z : F → Fin n → State} {s : F → S} {y : Bool → F → Y},
      ν.Push ((square p).iid n) z →
      (∀ i, Function.FactorsThrough (words n read i ∘ z) (y i)) →
      info ν y ≤ info ((square p).iid n) (words n read) →
      Independent ν z s r → δ * n ≤ total p ν z s →
      n * (binaryRate p.p + c * modulus (r / (n : ℝ))) ≤ objective ν y s := by
  obtain ⟨b,l,a⟩ := Rigidity.universal_log p
  obtain ⟨B,w,j⟩ := hidden_cost p (show 0 < δ / 8 by positivity)
  refine ⟨min b B,lt_min l w,fun {n r} k y {F S Y} _ {ν z s x} h f g m q => ?_⟩
  have v : 0 < n := k.trans y
  have i : (0 : ℝ) < n := Nat.cast_pos.mpr v
  rw [mul_add,mul_left_comm (n:ℝ) (min _ _)]
  rcases k.eq_or_lt with t|t
  · subst r
    rw [Nat.cast_one,logSize_mul v]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (zero_le_one.trans (logSize_one v)))).trans (a v h f g s)
  rw [add_comm,← le_sub_iff_add_le]
  have r' := (modulus_mem (t := (r:ℝ)/n) ⟨div_pos (Nat.cast_pos.mpr k) i,
    (div_le_one i).mpr (Nat.cast_le.mpr y)⟩).1
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_pos i r').le).trans ?_
  exact (j t y m (by linarith only [q])).trans (bills p h f g s).1

theorem letter_total (a : h.ExactViews s d K r) (u : 1 ≤ r) :
    total p ν z s = channelDefect p K * n := by
  have k (i) : single p ν (fresh z i) s = channelDefect p K :=
    (single_eq p ν (fresh z i) s).symm.trans (a.statistic u i _)
  simp [total,k,mul_comm]

def Lower (K : Channel State D ℝ) (c : ℝ) :=
  ∀ {n r : ℕ}, 1 ≤ r → r ≤ n → ∀ {F S Y : Type} [Fintype F] [Fintype S]
    {ν : Law F} {z : F → Fin n → State} {s : F → S} {d : F → Fin n → D}
    {y : Bool → F → Y} {h : ν.Push ((square p).iid n) z}, h.ExactViews s d K r →
    (∀ i, Function.FactorsThrough (words n read i ∘ z) (y i)) →
    info ν y ≤ info ((square p).iid n) (words n read) →
    n * (binaryRate p.p + c * modulus (r / (n : ℝ))) ≤ objective ν y s

theorem lower (e : K.decisions ≠ (bitChannel p).decisions) :
    ∃ c, 0 < c ∧ Lower p K c := by
  obtain ⟨v,w⟩ := channelDefect_spec p K
  obtain ⟨c,b,g⟩ := mean_lower p (v.lt_of_ne (Ne.symm (mt w.mp e)))
  refine ⟨c,b,?_⟩
  intro n r l k F S Y _ _ ν z s d y h a f j
  exact g l k h f j (a.independent l) (letter_total p a l).symm.le

variable {c v : ℝ}

theorem Lower.on (j : Lower p K c) (a : ExactCodeOn h y K r v) (l : 1 ≤ r) (b : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    binaryRate p.p + c * modulus (r / (n : ℝ)) ≤ v := by
  obtain ⟨G,S,i,t,ρ,x,s,d,w,u,m⟩ := a
  have q := j l b (y := fun i => y i ∘ x) m (fun i _ _ e => f i e)
    ((info_pull w _).trans_le g)
  exact le_of_mul_le_mul_left (q.trans u) (Nat.cast_pos.mpr (l.trans b))

theorem Lower.plain (j : Lower p K c) (a : ExactCode (square p) read K n r v)
    (l : 1 ≤ r) (b : r ≤ n) : binaryRate p.p + c * modulus (r / (n : ℝ)) ≤ v := by
  obtain ⟨F,S,i,t,ρ,z,s,d,h,u,m⟩ := a
  have q := j l b (y := fun i => words n read i ∘ z) m (fun _ _ _ e => e) (info_pull h _).le
  exact le_of_mul_le_mul_left (q.trans u) (Nat.cast_pos.mpr (l.trans b))

end Rati.Condensation.NoisyParity.Words.Latent
