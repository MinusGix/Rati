/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWindowPrice

/-!
# A least-entropy law for every requested shortfall

Use weights t/2, t/4, …, t/2^k followed by t/2^k − δ. One
idle outcome absorbs all remaining mass. This one law realizes
both lower bounds, for any real target up to one half.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

open EventGrid

variable {δ t : ℝ} {k : ℕ}

private def amount {A : Type} [Fintype A] (w : A → ℝ) (f : A → Bool) :=
  ∑ i, if f i then w i else 0

private theorem split_amount {A : Type} [Fintype A] (w : A → ℝ) (f : A → Bool)
    (u : ℝ) (b : Bool) :
    amount (fun i : Option A => i.elim u w) (fun i => i.elim b f) =
      (if b then u else 0) + amount w f := by
  rw [amount,Fintype.sum_option]
  rfl

theorem ending_step (t δ : ℝ) (k : ℕ) :
    ending t δ (k + 1) = negMulLog (t / 2) + ending (t / 2) δ k := by
  unfold ending
  rw [geometric_step t,pow_succ',← div_div]
  ring

/-- The positive part that can be used to pay for events.
It is convenient to normalize only after adding the idle atom. -/
private theorem tail_weights (d : 0 ≤ δ) (g : Cut t δ k) :
    ∃ (A : Type) (_ : Fintype A) (w : A → ℝ), (∀ i, 0 < w i) ∧
      (∑ i, w i) = t - δ ∧ (∑ i, negMulLog (w i)) = ending t δ k ∧
      Fintype.card A = k + 1 ∧
      ∀ x ∈ Icc 0 t, ∃ f, amount w f ≤ x ∧ x - amount w f ≤ δ := by
  induction k generalizing t with
  | zero =>
    simp only [Cut,Nat.zero_add,pow_one,pow_zero,div_one] at g
    refine ⟨Unit,inferInstance,fun _ => t - δ,fun _ => sub_pos.mpr g.1,by simp,
      by simp [ending],by simp,?_⟩
    intro x hx
    rcases le_or_gt x δ with l|l
    · exact ⟨fun _ => false,by simpa [amount] using hx.1,by simpa [amount] using l⟩
    refine ⟨fun _ => true,?_,?_⟩ <;> simp [amount] <;> linarith only [hx.2,l,g.2]
  | succ k ih =>
    have g' : Cut (t/2) δ k := by simpa only [Cut,pow_succ' _ k,pow_succ' _ (k+1),
      ← div_div] using g
    have tp : 0 < t/2 := pos_of_mul_pos_left
      (by rw [← div_eq_mul_inv]; exact d.trans_lt g'.1 : 0 < t/2 * (2^k)⁻¹)
      (by positivity)
    obtain ⟨A,_,w,p,a,b,c,ok⟩ := ih g'
    refine ⟨Option A,inferInstance,fun i => i.elim (t/2) w,?_,?_,?_,?_,?_⟩
    · rintro (_|i)
      · exact tp
      exact p i
    · rw [Fintype.sum_option]
      change t/2 + (∑ i, w i) = _
      rw [a]
      ring
    · rw [Fintype.sum_option,ending_step,← b]
      rfl
    · rw [Fintype.card_option,c]
    intro x hx
    rcases le_or_gt x (t/2) with l|l
    · obtain ⟨f,h,q⟩ := ok x ⟨hx.1,l⟩
      refine ⟨fun i => i.elim false f,?_⟩
      simpa only [split_amount,Bool.false_eq_true,↓reduceIte,zero_add] using And.intro h q
    obtain ⟨f,h,q⟩ := ok (x-t/2) ⟨sub_nonneg.mpr l.le,by linarith only [hx.2]⟩
    refine ⟨fun i => i.elim true f,?_⟩
    simp only [split_amount,↓reduceIte]
    constructor <;> linarith only [h,q]

/-- An explicit simultaneous minimizer for Shannon entropy and size. -/
theorem optimal_window (d : 0 < δ) (small : t ≤ 1 / 2) (g : Cut t δ k) :
    ∃ (A : Type) (_ : Fintype A) (α : Law A), Window α t δ ∧
      Fintype.card A = k + 2 ∧ α.H id = windowPrice t δ k ∧
      ∀ {U : Type} [Fintype U] (μ : Law U), Window μ t δ →
        Fintype.card A ≤ Fintype.card U ∧ α.H id ≤ μ.H id := by
  obtain ⟨A,_,w,p,a,b,c,ok⟩ := tail_weights d.le g
  have ht : t ∈ Icc (0:ℝ) (1/2) :=
    ⟨by
      have a := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp (d.trans g.1)
      simpa using a.le,small⟩
  let α : Law (Option A) := {
    p := {
      prob := fun i => i.elim (1-(t-δ)) w
      nonneg := by
        rintro (_|i)
        · change 0 ≤ 1-(t-δ)
          linarith only [small,d]
        exact (p i).le
      sum_eq_one := by
        rw [Fintype.sum_option]
        change 1-(t-δ) + (∑ i, w i) = 1
        rw [a,sub_add_cancel] }
    pos := by
      rintro (_|i)
      · change 0 < 1-(t-δ)
        linarith only [small,d]
      exact p i }
  have card : Fintype.card (Option A) = k+2 := by rw [Fintype.card_option,c]
  have e : α.H id = windowPrice t δ k := by
    rw [Law.H_id_eq,Fintype.sum_option,windowPrice,← b]
    rfl
  refine ⟨Option A,inferInstance,α,?_,card,e,?_⟩
  · intro x hx
    obtain ⟨f,l,u⟩ := ok x hx
    have paid : Weak.HasEvent α (amount w f) := by
      refine ⟨fun i => i.elim false f,?_⟩
      simp only [Law.mass,Fintype.sum_option,Option.elim_none,Option.elim_some,
        Bool.false_eq_true,↓reduceIte,zero_add,amount,α]
      apply Finset.sum_congr rfl
      intro i _
      by_cases a : f i = true <;> simp [a]
    exact ⟨_,⟨(event_bounds paid).1,l⟩,paid,u⟩
  intro U _ μ h
  exact ⟨card.trans_le (h.size ht g),e.trans_le (h.entropy ht g)⟩

end Rati.Condensation.NoisyParity.Masks.Stability
