/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityGridLaw
import Rati.Condensation.ParityEventTails

/-!
# The least Shannon entropy of a mask supplying all grid probabilities
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Weak Rati.Learning

namespace EventGrid

variable {U : Type} [Fintype U] {μ : Law U} {d k : ℕ}

theorem half_units (m d : ℕ) :
    ((m/2 : ℕ) : ℝ) / d + ((m/2 : ℕ) : ℝ) / d ≤ (m : ℝ) / d := by
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m/2 + m/2 ≤ m))
    (by positivity)

theorem Covers.tail_bound (h : Covers μ d) (hd : 0 < d) :
    μ.TailBound (fun k => ((d / 2^k : ℕ) : ℝ) / d) := by
  refine tail_of_events (by simp [hd.ne']) (by intro k; positivity) ?_
  intro k
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  exact ⟨_,h _ ((Nat.div_le_self _ 2).trans (Nat.div_le_self d _)),le_rfl,half_units _ _⟩

/-- After deleting *any* k atoms, at least floor(d/2^k) units of
mass remain. This holds even for laws with additional event sizes. -/
theorem Covers.tail (h : Covers μ d) (hd : 0 < d) (s : Finset U) (k : ℕ)
    (size : s.card + k = Fintype.card U) :
    ((d / 2^k : ℕ) : ℝ) / d ≤ ∑ i ∈ s, μ.p i :=
  (h.tail_bound hd).mass s k size

/-- Evaluate a sum over the normalized weights. -/
def cost (d : ℕ) (f : ℝ → ℝ) := halves (fun x => f (x / d)) d

theorem halves_step (f : ℝ → ℝ) (h : f 0 = 0) (m : ℕ) :
    halves f m = f ↑(m - m/2) + halves f (m/2) := by
  by_cases e : m = 0
  · simp [e,h]
  rw [halves,dite_eq_right e]

/-- The same calculation prices a full grid and a shorter initial segment. -/
theorem halves_certificate (m : ℕ) (hd : 0 < d) {f : ℝ → ℝ} (zero : f 0 = 0) :
    let F := fun k : ℕ => halves (fun x => f (x / d)) (m / 2^k)
    let R := fun k : ℕ => ((m / 2^k : ℕ) : ℝ) / d
    (∀ k, R k = 0 → F k ≤ 0) ∧ (∀ k, F k ≤ f (R k - R (k + 1)) + F (k + 1)) := by
  dsimp only
  constructor
  · intro k e
    have z : m / 2^k = 0 := by
      by_contra gt
      have pos := Nat.pos_of_ne_zero gt
      exact (by positivity : (0:ℝ) < ((m / 2^k : ℕ) : ℝ) / d).ne' e
    rw [z,halves]
    simp
  intro k
  rw [halves_step _ (by simp [zero]),Nat.cast_sub (Nat.div_le_self _ _),sub_div,
    pow_succ,← Nat.div_div_eq_div_mul]

theorem Covers.cost_le (h : Covers μ d) (hd : 0 < d)
    (f a : ℝ → ℝ) (zero : f 0 = 0) (anti : AntitoneOn a (Ioi 0))
    (line : ∀ x y, 0 < x → 0 ≤ y → f y + a x * (x - y) ≤ f x) :
    cost d f ≤ ∑ i, f (μ.p i) := by
  obtain ⟨stop,shift⟩ := halves_certificate d hd zero
  simpa [cost] using (h.tail_bound hd).cost_le f a anti line stop shift

theorem id_entropy (μ : Law U) : μ.H id = ∑ i, negMulLog (μ.p i) := μ.H_id_eq

theorem Covers.entropy (h : Covers μ d) (hd : 0 < d) :
    cost d negMulLog ≤ μ.H id := by
  rw [id_entropy]
  exact h.cost_le hd negMulLog (fun t => -log t - 1) (by simp)
    (fun _ hx _ _ lt => sub_le_sub (neg_le_neg (log_le_log hx lt)) le_rfl) Law.TailBound.tangent

/-- A single law achieves both minima. The lower bounds hold among
all laws covering the grid, even if extra event sizes are allowed. -/
theorem optimal (hd : 0 < d) :
    ∃ (U : Type) (_ : Fintype U) (μ : Law U), EventGrid μ d ∧
      (∀ k : ℕ, Fintype.card U ≤ k ↔ d < 2 ^ k) ∧ μ.H id = cost d negMulLog := by
  obtain ⟨U,i,μ,g,h,a⟩ := construct d hd
  refine ⟨U,i,μ,g,fun k => ⟨fun l => (g.covers.card hd).trans_le
    (Nat.pow_le_pow_right (by decide) l),h k⟩,?_⟩
  rw [id_entropy,cost,← a]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

theorem scaled (m d : ℕ) :
    halves (fun x => negMulLog (x / d)) m =
      (m / (d : ℝ)) * cost m negMulLog + negMulLog (m / (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [halves]
    simp
  obtain ⟨U,_,μ,_,_,a⟩ := construct m hm
  rw [cost,← a,← a,Finset.mul_sum]
  have total : negMulLog (m / (d : ℝ)) =
      ∑ i, μ.p i * negMulLog (m / (d : ℝ)) := by
    rw [← Finset.sum_mul,μ.p.sum_eq_one,one_mul]
  rw [total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_div_cancel_left₀ _ (by positivity : (m : ℝ) ≠ 0),mul_div_right_comm,negMulLog_mul]
  ring

theorem entropy_step (hd : 0 < d) :
    let t := (↑(d/2 : ℕ) : ℝ) / d
    cost d negMulLog = binEntropy t + t * cost (d/2) negMulLog := by
  dsimp only
  rw [cost]
  rw [halves_step _ (by simp),scaled,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [Nat.cast_sub (Nat.div_le_self _ _),sub_div,div_self (by positivity : (d : ℝ) ≠ 0)]
  ring

/-- The mask itself always costs less than two bits of Shannon
entropy, independently of how fine a grid is requested. -/
theorem entropy_lt_two (d : ℕ) : cost d negMulLog < 2 * log 2 := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with e|hd
    · subst d
      rw [cost,halves]
      simpa only [↓reduceDIte] using mul_pos (by norm_num : (0 : ℝ) < 2) pos
    have a := ih (d/2) (by omega)
    let t := (↑(d/2 : ℕ) : ℝ) / d
    have ht : t ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (d : ℝ) > 0)]
      linarith only [show 2 * (↑(d/2 : ℕ) : ℝ) ≤ d by exact_mod_cast
        (show 2 * (d/2) ≤ d by omega)]
    have b : t * cost (d/2) negMulLog < log 2 := by
      rcases (show 0 ≤ t from by unfold t; positivity).eq_or_lt with e|lt
      · rwa [← e,zero_mul]
      exact (mul_lt_mul_of_pos_left a lt).trans_le (by nlinarith only [ht,pos])
    rw [entropy_step hd]
    exact (add_lt_add_of_le_of_lt binEntropy_le_log_two b).trans_eq (by ring)

end EventGrid

end Rati.Condensation.NoisyParity.Masks
