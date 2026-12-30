/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReaderPublish

/-!
# Translating readers into ordinary adaptive policies

Before the current price vector appears, choose the order list for
the dense pattern. Replace references to the past by their published
values and substitute the affine blend for each new price. The
resulting quantities are continuous expressions in the current row.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

namespace Compile

abbrev Feature (Φ : Type*) := ExpressibleFeature Φ ℚ

variable {n i : ℕ} {A : Market Φ ℚ}

def translate (p : Φ → ℚ) (c : ℚ) (A : Market Φ ℚ) (n : ℕ) : Feature Φ → Feature Φ
  | .const x => .const x
  | .price i j => if i < n then .const (A i j)
    else .add (.const ((1-c) * p j)) (.mul (.const c) (.price i j))
  | .add f g => .add (translate p c A n f) (translate p c A n g)
  | .mul f g => .mul (translate p c A n f) (translate p c A n g)
  | .max f g => .max (translate p c A n f) (translate p c A n g)
  | .safeInv f => .safeInv (translate p c A n f)

theorem translate_rank (p : Φ → ℚ) (c : ℚ) (A : Market Φ ℚ) (n : ℕ)
    (f : Feature Φ) : (translate p c A n f).rank ≤ f.rank := by
  induction f with
  | const => exact le_rfl
  | price i j => rw [translate]; split <;> simp [ExpressibleFeature.rank]
  | add _ _ h g | mul _ _ h g | max _ _ h g => exact max_le_max h g
  | safeInv _ h => exact h

def combine (Q P : Market Φ ℚ) (n : ℕ) : Market Φ ℚ :=
  fun i => if i < n then Q i else P i

theorem translate_eval (p : Φ → ℚ) (c : ℚ) (P : Market Φ ℚ)
    (pre : ∀ i < n, A i = Q i) (f : Feature Φ) :
    (translate p c A n f).eval P = f.eval (combine Q (blend p c P) n) := by
  induction f with
  | price i j =>
    rw [translate, ExpressibleFeature.eval, combine]
    split
    · next lt => rw [pre _ lt]; rfl
    rfl
  | _ => simp only [translate, ExpressibleFeature.eval, *]

def orders (p : Φ → ℚ) (c : ℚ) (A : Market Φ ℚ) (n : ℕ) (s : DayStrategy Φ ℚ) :
    DayStrategy Φ ℚ := ⟨s.orders.map (fun o => (o.1, translate p c A n o.2))⟩

theorem orders_rank (p : Φ → ℚ) (c : ℚ) (A : Market Φ ℚ) (n : ℕ) (s : DayStrategy Φ ℚ) :
    (orders p c A n s).rank ≤ s.rank := by
  obtain ⟨l⟩ := s
  unfold DayStrategy.rank orders
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact max_le_max (translate_rank p c A n a.2) ih

theorem orders_eval (p : Φ → ℚ) (c : ℚ) (P : Market Φ ℚ)
    (pre : ∀ i < n, A i = Q i) (s : DayStrategy Φ ℚ) :
    (orders p c A n s).toPortfolio P = s.toPortfolio (combine Q (blend p c P) n) := by
  obtain ⟨l⟩ := s
  unfold DayStrategy.toPortfolio orders
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, translate_eval p c P pre, ih]

/-- For a fixed published past, one perturbation radius controls all
registered portfolios. -/
theorem portfolio_error (book : ℕ → DayStrategy Φ ℚ) (le : i ≤ n)
    (rank : (book i).rank ≤ n) (published : UnitPrices Q) (unit : UnitPrices P)
    (near : ∀ j, |Q n j - P n j| ≤ radius n book)
    {w : World} (hw : ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1) :
    |portfolioProfit Q eval ((book i).toPortfolio Q) w n -
      portfolioProfit P eval ((book i).toPortfolio (combine Q P n)) w n| ≤ (1/2 : ℚ)^n := by
  classical
  let V := combine Q P n
  have unitV : UnitPrices V := by
    intro t j
    by_cases lt : t < n
    · simpa [V, combine, lt] using published t j
    simpa [V, combine, lt] using unit t j
  have agree (t : ℕ) (lt : t < n) : Q t = V t := by simp [V, combine, lt]
  have today : V n = P n := by simp [V, combine]
  have price := (book i).abs_profit_sub_le n (eval w) hw published unitV
    rank agree (radius_pos n book).le (fun j _ => by rw [today]; exact near j)
  unfold portfolioProfit at price ⊢
  rw [today] at price
  exact price.trans (radius_le book le)

end Compile

namespace Engine

variable (e : Engine ι Φ) {n i : ℕ}

open Compile

noncomputable def policy (i : ℕ) : Adaptive.Policy Φ where
  day n h := Compile.orders e.ref e.c (e.view.decode n h) n
    (menu e.readers e.rich n (fun j => e.view.decode n h j.val) i)
  causal _ _ := (orders_rank ..).trans (menu_rank ..)

theorem policy_eq (P : Market Φ ℚ) (i n : ℕ) :
    (e.policy i).toTrader P n =
      (menu e.readers e.rich n (e.view.tape P n) i).toPortfolio
        (combine (e.view.output P) (blend e.ref e.c P) n) := by
  have eq : (fun j : Fin n => e.view.past P n j.val) = e.view.tape P n :=
    funext fun j => e.view.past_eq P j.isLt
  change (Compile.orders e.ref e.c (e.view.past P n) n
    (menu e.readers e.rich n (fun j => e.view.past P n j.val) i)).toPortfolio P = _
  rw [eq]
  exact orders_eval _ _ _ (fun _ lt => e.view.past_eq P lt) _

theorem error (unit : UnitPrices P) (le : i ≤ n)
    {w : World} (hw : ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1) :
    |dayProfit (e.view.output P) eval ((e.readers i).trade e.test e.claim (e.view.output P)) w n -
      dayProfit (blend e.ref e.c P) eval ((e.policy i).toTrader P) w n| ≤ (1/2 : ℚ)^n := by
  rw [dayProfit, dayProfit, trade, e.answers unit le, e.policy_eq]
  exact portfolio_error _ le (menu_rank ..) (e.output_unit unit) (e.blend_unit unit)
    (e.output_near unit n) hw

end Engine

end Rati.LogicalInduction.Universal.Effective.Reader
