/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeStage

/-!
# Sampling under a rescaled density bound

The two independent choices of portion can increase the state
density by the product of their ceilings. Restoring the original
accuracy costs only the logarithm of this product.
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

theorem sample_near (h : Matched w (fun _ => κ) r v) (o : 0 ≤ R) (c : 1 ≤ C)
    (t : η ∈ Ioc (0 : ℝ) (1 / 2)) (g : ∀ i, good (v.get i))
    (l : ∀ i x, atom z j (v.get i) x ≤ R * (μ.iid n).p x)
    (k : 1 ≤ M) (f : ∀ x, total z j v x ≤ M * (μ.iid n).p x) :
    Near w κ μ z j r (precision r n C η) good (total z j v)
      (log (R + 1) + Cover.sampleCost (Fintype.card E ^ n) (precision r n C η) + 2 * log M +
        listCost (Fintype.card F) n r) := by
  have p := zero_lt_one.trans_le k
  have q : 1 / M ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity,(div_le_one p).mpr k⟩
  have s : η / M ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos t.1 p,(div_le_self t.1.le k).trans t.2⟩
  have u (x) : 1 / M * total z j v x ≤ (μ.iid n).p x := by
    rw [one_div,inv_mul_le_iff₀ p]
    exact f _
  obtain ⟨e,b,d,i,y⟩ := sample h o q c s g l u
  have j₁ := zero_lt_one.trans_le (lift_one (n := n) (r := r) c)
  have j₂ := t.1
  have e₁ : 0 < precision r n C η := by unfold precision; positivity
  have e₂ : 0 < precision r n C (η / M) := by unfold precision; positivity
  have e₃ : precision r n C η = M * precision r n C (η / M) := by
    unfold precision
    field_simp
  have m := sample_more _ (pow_pos (Fintype.card_pos_iff.mpr μ.nonempty) n)
    e₂ k e₁ e₃.le
  refine ⟨e,b,d,i.trans (by linarith only [m]),fun x => ?_⟩
  rw [e₃]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (y x) p.le)
  rw [← abs_of_pos p,← abs_mul]
  apply le_of_eq
  congr 1
  rw [abs_of_pos p]
  field_simp

def overhead (M N n r : ℕ) (C η : ℝ) :=
  log 2 + Cover.sampleCost (N ^ n) (precision r n C η) + listCost M n r

theorem stage_near (s : Scale n r η) (c : 1 ≤ C) (c' : 1 ≤ C') (c₀ : 1 ≤ C₀)
    (h : 1 ≤ V) (k : 1 ≤ W)
    (l : PortionScore w (labelScore w κ μ z q j) r V (cutoff n η B C V) b)
    (u : ∀ y, PortionScore κ (tapeScore κ μ z q j y) r W (cutoff n η B' C' W) (a y))
    (m : Source w κ μ z) :
    Near w κ μ z j r (precision r n C₀ η) (list q j r) (target w κ z j b a)
      (expected w κ μ z q j + overhead (Fintype.card F) (Fintype.card E) n r C₀ η +
        scoreFee n η B C V + scoreFee n η B' C' W) := by
  obtain ⟨v,t,y,f⟩ := stage h k l u
  have p : 1 ≤ 2*V := by linarith only [h]
  have p' : 1 ≤ 2*W := by linarith only [k]
  have z₁ := zero_lt_one.trans_le p
  have z₂ := zero_lt_one.trans_le p'
  have e := target_le m h l u
  rw [← f] at e ⊢
  apply (sample_near t (mul_nonneg z₂.le (exp_pos _).le) c₀ s.mem (fun i => (y i).1)
    (fun i => (y i).2) (one_le_mul_of_one_le_of_one_le p p') e).mono
  let T := expected w κ μ z q j + cutoff n η B C V + cutoff n η B' C' W
  have d : 0 ≤ T := by
    have d₁ := expected_nonneg w κ μ z q j
    have d₂ := zero_le_two.trans (level_two c h)
    have d₃ := zero_le_two.trans (level_two c' k)
    unfold T cutoff deviation
    positivity
  have g : log (2*W * exp T + 1) ≤ log 2 + (log (2*W) + T) := by
    have a := one_le_mul_of_one_le_of_one_le p' (one_le_exp d)
    have b := log_le_log (by positivity : 0 < 2*W * exp T + 1)
      (by linarith only [a] : 2*W * exp T + 1 ≤ 2 * (2*W * exp T))
    rwa [log_mul (by norm_num) (by positivity),log_mul z₂.ne' (exp_pos T).ne',log_exp] at b
  rw [log_mul z₁.ne' z₂.ne']
  unfold T at g
  unfold scoreFee overhead
  linarith only [g,log_nonneg p]

end Rati.Condensation.Law.Marginal.Tape
