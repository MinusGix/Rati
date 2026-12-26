/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityGridLaw

/-!
# The least Shannon entropy of a mask supplying all grid probabilities
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Weak Rati.Learning

namespace EventGrid

variable {U : Type} [Fintype U] {μ : Law U} {d k : ℕ}

/-- If every atom outside s is larger than an available amount,
only atoms in s can pay for it. -/
private theorem inside {x : ℝ} (e : HasEvent μ x) (s : Finset U)
    (h : ∀ i ∉ s, x < μ.p i) : x ≤ ∑ i ∈ s, μ.p i := by
  classical
  obtain ⟨u,rfl⟩ := e
  have eq : μ.mass u true = ∑ i ∈ Finset.univ.filter (fun i => u i = true), μ.p i := by
    rw [Law.mass,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases u i <;> simp
  rw [eq] at h ⊢
  have sub : Finset.univ.filter (fun i => u i = true) ⊆ s := by
    intro i hi
    by_contra no
    apply (h i no).not_ge
    exact Finset.single_le_sum (fun j _ => μ.p.nonneg j) hi
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => μ.p.nonneg i)

/-- After deleting *any* k atoms, at least floor(d/2^k) units of
mass remain. This holds even for laws with additional event sizes. -/
theorem Covers.tail (h : Covers μ d) (hd : 0 < d) (s : Finset U) (k : ℕ)
    (size : s.card + k = Fintype.card U) :
    ((d / 2^k : ℕ) : ℝ) / d ≤ ∑ i ∈ s, μ.p i := by
  classical
  induction k generalizing s with
  | zero =>
    have e : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using size)
    simp [e,μ.p.sum_eq_one,div_self (by positivity : (d : ℝ) ≠ 0)]
  | succ k ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    let m := d / 2^k
    rcases em (∀ i ∉ s, ((m/2 : ℕ) : ℝ) / d < μ.p i) with high|low
    · exact inside (h _ ((Nat.div_le_self m 2).trans (Nat.div_le_self d _))) s high
    push Not at low
    obtain ⟨i,out,hi⟩ := low
    have a := ih (insert i s) (by rw [Finset.card_insert_of_notMem out]; omega)
    rw [Finset.sum_insert out] at a
    have b : ((m/2 : ℕ) : ℝ) / d + ((m/2 : ℕ) : ℝ) / d ≤ (m : ℝ) / d := by
      rw [← add_div,← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m/2 + m/2 ≤ m))
        (by positivity)
    change (m : ℝ) / d ≤ _ at a
    change ((m/2 : ℕ) : ℝ) / d ≤ _
    linarith only [a,b,hi]

/-- Evaluate a sum over the normalized weights. -/
def cost (d : ℕ) (f : ℝ → ℝ) := halves (fun x => f (x / d)) d

private theorem step (f : ℝ → ℝ) (h : f 0 = 0) (m : ℕ) :
    halves f m = f ↑(m - m/2) + halves f (m/2) := by
  by_cases e : m = 0
  · simp [e,h]
  rw [halves,dite_eq_right e]

/-- A supporting line at each positive mass suffices. Remove a largest
atom, apply the bound to the rest, and charge the remaining excess
mass at the current slope. -/
private theorem partial_cost (h : Covers μ d) (hd : 0 < d)
    (f a : ℝ → ℝ) (zero : f 0 = 0) (anti : AntitoneOn a (Ioi 0))
    (line : ∀ x y, 0 < x → 0 ≤ y → f y + a x * (x - y) ≤ f x)
    (s : Finset U) (k : ℕ) (size : s.card + k = Fintype.card U)
    (t : ℝ) (bound : ∀ i ∈ s, t ≤ a (μ.p i)) :
    halves (fun x => f (x / d)) (d / 2^k) +
        t * ((∑ i ∈ s, μ.p i) - ((d / 2^k : ℕ) : ℝ) / d) ≤ ∑ i ∈ s, f (μ.p i) := by
  classical
  induction s using Finset.strongInductionOn generalizing k t with
  | _ s ih =>
    have tail := h.tail hd s k size
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      have eq : d / 2^k = 0 := by
        by_contra! gt
        have pos := Nat.pos_of_ne_zero gt
        simp only [Finset.sum_empty] at tail
        exact tail.not_gt (by positivity)
      rw [eq,halves]
      simp
    obtain ⟨i,hi,top⟩ := Finset.exists_max_image s μ.p ne
    have rest := ih (s.erase i) (Finset.erase_ssubset hi) (k+1)
      (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ne; omega)
      (a (μ.p i)) (fun j hj => anti (μ.pos j) (μ.pos i) (top j (Finset.mem_of_mem_erase hj)))
    rw [pow_succ,← Nat.div_div_eq_div_mul] at rest
    have shift := mul_le_mul_of_nonneg_right (bound i hi) (sub_nonneg.mpr tail)
    have at_i := line (μ.p i) (↑(d / 2^k - d / 2^k / 2) / (d : ℝ)) (μ.pos i) (by positivity)
    rw [Nat.cast_sub (Nat.div_le_self _ _),sub_div] at at_i
    rw [step _ (by simp [zero]),Nat.cast_sub (Nat.div_le_self _ _),sub_div]
    rw [← Finset.sum_erase_add s _ hi] at shift
    rw [← Finset.sum_erase_add s _ hi,← Finset.sum_erase_add s (fun j => f (μ.p j)) hi]
    linarith only [at_i,shift,rest]

theorem Covers.cost_le (h : Covers μ d) (hd : 0 < d)
    (f a : ℝ → ℝ) (zero : f 0 = 0) (anti : AntitoneOn a (Ioi 0))
    (line : ∀ x y, 0 < x → 0 ≤ y → f y + a x * (x - y) ≤ f x) :
    cost d f ≤ ∑ i, f (μ.p i) := by
  have b := partial_cost h hd f a zero anti line Finset.univ 0 (by simp)
    (a 1) (fun i hi => anti (μ.pos i) (show (0 : ℝ) < 1 from one_pos) (by
      rw [← μ.p.sum_eq_one]
      exact Finset.single_le_sum (fun j _ => μ.p.nonneg j) hi))
  simpa [cost,μ.p.sum_eq_one,div_self (by positivity : (d : ℝ) ≠ 0)] using b

private theorem tangent (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    negMulLog y + (-log x - 1) * (x - y) ≤ negMulLog x := by
  rcases hy.eq_or_lt with rfl|pos
  · simp only [negMulLog]
    linarith only [hx]
  have a := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hx pos)) pos.le
  rw [log_div hx.ne' pos.ne',sub_mul,sub_mul,div_mul_cancel₀ _ pos.ne'] at a
  simp only [negMulLog]
  linarith only [a]

theorem id_entropy (μ : Law U) : μ.H id = ∑ i, negMulLog (μ.p i) := by
  classical
  simp [Law.H,Law.mass,negMulLog]

theorem Covers.entropy (h : Covers μ d) (hd : 0 < d) :
    cost d negMulLog ≤ μ.H id := by
  rw [id_entropy]
  exact h.cost_le hd negMulLog (fun t => -log t - 1) (by simp)
    (fun _ hx _ _ lt => sub_le_sub (neg_le_neg (log_le_log hx lt)) le_rfl) tangent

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

private theorem scaled (m d : ℕ) :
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
  rw [step _ (by simp),scaled,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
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
