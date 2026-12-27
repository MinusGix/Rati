/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FractionPrice
import Rati.Condensation.ExactRegion
import Rati.Condensation.ExactIndependence

/-!
# A cost gap uniform in private masks

Transfer the bound on a particular message to richer reports.
The information shared by the reports must remain unchanged.
No decoding or public observation hypothesis is needed.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Filter Topology
variable {E F X S D Y : Type} [Fintype E] [Fintype F] [Fintype D] {μ : Law E} {ν : Law F}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

theorem word_message_gap (no : ¬ HasPerfect x μ) (hn : 0 < n) (h : ν.Push (μ.iid n) z)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (g : info ν y ≤ info (μ.iid n) (words n x)) (s : F → S) :
    n * singleRate μ x + retained μ x *
      (objective ν (fun i => words n x i ∘ z) s - n * singleRate μ x) ≤
        objective ν y s := by
  let u := fun i => words n x i ∘ z
  have b := message_gap ν u s f (g.trans_eq (info_pull h _).symm)
  have a : singleRate ν u = n * singleRate μ x :=
    (singleRate_refinement _ (words n x) h (fun _ _ _ e => e) (info_pull h _).le).trans
      (singleRate_words μ x n)
  have d : privateSum ν u = n * privateSum μ x :=
    (congrArg₂ (· + ·) (h.given (words n x true) (words n x false))
      (h.given (words n x false) (words n x true))).trans (privateSum_words μ x n)
  rw [a,d,← mul_add,mul_assoc,mul_left_comm _ (n : ℝ)] at b
  have pos := add_pos_of_pos_of_nonneg (singleRate_pos μ x no) (privateSum_nonneg μ x)
  rw [retained,← le_sub_iff_add_le',div_mul_eq_mul_div,div_le_iff₀ pos]
  exact le_of_mul_le_mul_left b (Nat.cast_pos.mpr hn)

theorem fraction_refined (no : ¬ HasPerfect x μ) {τ : ℝ} (u : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n → n * τ ≤ r →
      ∀ {F S Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        {s : F → S} {y : Bool → F → Y}, ν.Push (μ.iid n) z →
      (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
      info ν y ≤ info (μ.iid n) (words n x) → Independent ν z s r →
      n * (singleRate μ x + c) ≤ objective ν y s := by
  obtain ⟨c,p,k⟩ := fraction_price μ x (singleRate_pos μ x no) u
  have m := retained_pos μ x no
  refine ⟨retained μ x * c,mul_pos m p,
    fun {n r} l a b {F S Y} _ {ν z s y} h f g j => ?_⟩
  have d := k l a b h s j
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left d m.le])
    (word_message_gap no (by omega) h f g s)

def IndependentCode (μ : Law E) (x : Bool → E → X) (n r : ℕ) (v : ℝ) : Prop :=
  ∃ (F S Y : Type) (_ : Fintype F) (ν : Law F) (z : F → Fin n → E)
      (s : F → S) (y : Bool → F → Y),
    ν.Push (μ.iid n) z ∧ (∀ i, FactorsThrough (words n x i ∘ z) (y i)) ∧
    info ν y ≤ info (μ.iid n) (words n x) ∧
    Independent ν z s r ∧ objective ν y s ≤ n * v

theorem ExactCode.independentCode (a : ExactCode μ x K n r v) (b : 1 ≤ r) :
    IndependentCode μ x n r v := by
  obtain ⟨F,S,j,_,ν,z,s,d,h,c,w⟩ := a
  exact ⟨F,S,_,j,ν,z,s,fun i => words n x i ∘ z,h,fun _ _ _ u => u,
    (info_pull h _).le,w.independent b,c⟩

theorem ExactCodeOn.independentCode {h : ν.Push (μ.iid n) z}
    (a : ExactCodeOn h y K r v) (b : 1 ≤ r)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (g : info ν y ≤ info (μ.iid n) (words n x)) : IndependentCode μ x n r v := by
  obtain ⟨G,S,j,_,ρ,u,s,d,w,c,l⟩ := a
  exact ⟨G,S,Y,j,ρ,z ∘ u,s,fun i => y i ∘ u,w.comp h,fun i _ _ e => f i e,
    (info_pull w _).trans_le g,l.independent b,c⟩

theorem order_vanishes (no : ¬ HasPerfect x μ) (k : ℕ → ℕ) (q : ∀ᶠ n in atTop, k n ≤ n)
    (a : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, IndependentCode μ x n (k n) (singleRate μ x + ε)) :
    Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun l h => Eventually.of_forall (fun n => h.trans_le
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))),?_⟩
  intro τ t
  obtain ⟨η,e,d⟩ := fraction_refined no t
  filter_upwards [q,a _ (half_pos e),eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/τ))] with n b w u j
  have g : (0:ℝ) < n := Nat.cast_pos.mpr u
  apply (div_lt_iff₀ g).mpr
  by_contra! l
  have m : 2 ≤ k n := by exact_mod_cast le_trans ((div_le_iff₀' t).mp j) l
  obtain ⟨F,S,Y,_,ν,z,s,y,h,f,o,i,c⟩ := w
  have z' := (d m b (by linarith only [l]) h f o i).trans c
  linarith only [(le_of_mul_le_mul_left z' g),e]

end Rati.Condensation.TwoReader.Experiment
