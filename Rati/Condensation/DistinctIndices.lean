/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic.Linarith

/-!
# Positivity survives restriction to distinct indices

A fixed number of random indices are distinct with probability
tending to one. The estimate is uniform over all scores bounded
above by the same constant.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Sampling
open Finset Function

open Filter Topology Asymptotics

private theorem collisions (m : ℕ) (C : ℝ) {ε : ℝ} (a : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ)^m - n.descFactorial m) * C < ε * (n : ℝ)^m := by
  have z : ∀ᶠ n : ℕ in atTop, (n : ℝ)^m ≠ 0 :=
    (eventually_gt_atTop 0).mono fun n h => by positivity
  have l := (isEquivalent_iff_tendsto_one z).mp (isEquivalent_descFactorial m)
  have t : Tendsto (fun n : ℕ => (1 - (n.descFactorial m : ℝ) / (n : ℝ)^m) * C)
      atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul,Pi.div_apply] using
      (tendsto_const_nhds (x := (1:ℝ)) |>.sub l).mul_const C
  filter_upwards [t.eventually (gt_mem_nhds a),eventually_gt_atTop 0] with n h p
  have b : 0 < (n : ℝ)^m := by positivity
  rw [← div_lt_iff₀ b, mul_div_right_comm,sub_div,div_self b.ne']
  exact h

theorem positive_distinct (m : ℕ) (C : ℝ) {ε : ℝ} (a : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin m → Fin n) → ℝ, (∀ i, f i ≤ C) →
      ε * (n : ℝ)^m ≤ ∑ i, f i → 0 < ∑ i : Fin m ↪ Fin n, f i := by
  classical
  filter_upwards [collisions m C a] with n h
  intro f v w
  let e : (Fin m ↪ Fin n) ↪ (Fin m → Fin n) :=
    ⟨fun i => i,fun _ _ l => Embedding.ext (congrFun l)⟩
  let S := univ.map e
  have t := sum_le_sum (s := univ \ S) (g := fun _ => C) (fun i _ => v i)
  have c : S.card = n.descFactorial m := by
    rw [show S = univ.map e from rfl,card_map,card_univ,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_fin]
  have l : S ⊆ univ := subset_univ _
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset l,Nat.cast_sub (card_le_card l),c,
    card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow] at t
  rw [← sum_sdiff l] at w
  have : 0 < ∑ i ∈ S, f i := by linarith only [t,h,w]
  rwa [show S = univ.map e from rfl,sum_map] at this

end Rati.Condensation.Law.Marginal.Arithmetic.Sampling
