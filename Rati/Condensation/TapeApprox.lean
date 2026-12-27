/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeReader
import Rati.Condensation.ScoreLayers
import Rati.Condensation.LayerCost

/-!
# Combining approximate representations of the state law

At every layer the label and tape marginals are exact. Only
the induced law of the full state word needs a final correction.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {j : Fin n → J} {d : J → F → U → E → ℝ}
    {v e : Draw (LabelRow F U n)} {η m R : ℝ} {b : (Fin n → F) → ℝ}
    {Q X : Type} {q : J → F → U → Q} {D : ℝ}
    {a : (Fin n → F) → (Fin n → U) → ℝ} {good : LabelRow F U n → Prop}
    {L V W B B' C' C₀ : ℝ}

def Near (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E)
    (j : Fin n → J) (r : ℕ) (ε : ℝ) (good : LabelRow F U n → Prop)
    (p : (Fin n → E) → ℝ) (T : ℝ) : Prop :=
  ∃ v : Draw (LabelRow F U n), Matched w (fun _ => κ) r v ∧ (∀ i, good (v.get i)) ∧
    v.cost ≤ T ∧ ∀ x, |(p x - total z j v x) / (μ.iid n).p x| ≤ ε

variable {p p' : (Fin n → E) → ℝ} {ε T T' : ℝ}

theorem Near.mono (l : Near w κ μ z j r ε good p T) (b : T ≤ T') :
    Near w κ μ z j r ε good p T' := by
  obtain ⟨v,h,g,c,t⟩ := l
  exact ⟨v,h,g,c.trans b,t⟩

theorem Near.half (l : Near w κ μ z j r ε good p T) (u : Near w κ μ z j r ε good p' T') :
    Near w κ μ z j r ε good (fun x => (p x + p' x) / 2) (log 2 + (T + T') / 2) := by
  obtain ⟨v,h,g,c,t⟩ := l
  obtain ⟨v',h',g',c',t'⟩ := u
  have b : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  refine ⟨v.mix v' b,h.mix h' b,Draw.mix_all v v' b g g',
    (v.mix_cost_le v' b).trans (by linarith only [c,c']),fun x => ?_⟩
  have y : total z j (v.mix v' b) x =
      1/2 * total z j v x + (1-1/2) * total z j v' x := Draw.mix_eval _ _ _ _
  rw [y]
  obtain ⟨t₁,t₂⟩ := abs_le.mp (t x)
  obtain ⟨u₁,u₂⟩ := abs_le.mp (t' x)
  simp only [div_eq_mul_inv] at t₁ t₂ u₁ u₂ ⊢
  rw [abs_le]
  constructor <;> linarith only [t₁,t₂,u₁,u₂]

def target (w : Law F) (κ : Law U) (z : J → F → U → E) (j : Fin n → J)
    (b : (Fin n → F) → ℝ) (a : (Fin n → F) → (Fin n → U) → ℝ) :=
  mix w z j (fun y u => b y * ((κ.iid n).p u * a y u))

theorem target_one (h : Source w κ μ z) (j : Fin n → J) :
    target w κ z j (fun _ => 1) (fun _ _ => 1) = (μ.iid n).p.prob := by
  funext x
  simpa only [target,mul_one,one_mul] using base h j x

omit [Fintype E] in
theorem target_label {b' : (Fin n → F) → ℝ} :
    target w κ z j (fun y => (b y + b' y) / 2) a =
      fun x => (target w κ z j b a x + target w κ z j b' a x) / 2 := by
  funext x
  simp only [target,mix,ProbDist.expect,div_mul_eq_mul_div,← mul_div_assoc,add_mul,
    mul_add,Finset.sum_add_distrib,← Finset.sum_div]

omit [Fintype E] in
theorem target_tape {a' : (Fin n → F) → (Fin n → U) → ℝ} :
    target w κ z j b (averagePortions a a') =
      fun x => (target w κ z j b a x + target w κ z j b a' x) / 2 := by
  funext x
  simp only [target,mix,averagePortions,ProbDist.expect,div_mul_eq_mul_div,← mul_div_assoc,
    add_mul,mul_add,Finset.sum_add_distrib,← Finset.sum_div]

end Rati.Condensation.Law.Marginal.Tape
