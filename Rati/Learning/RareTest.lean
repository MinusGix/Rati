/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SingleArrival

/-!
# An observable test for vanishing cells

An occurrence anywhere in the requested sample is an event the
simulator must match. This yields a nonnegative score bounded by
the input count divided by the output count.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.Rare
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {Θ A B : Type*} [Fintype A] [Fintype B] {n m : ℕ} {s t ε : ℝ}
    {K : Channel Θ A ℝ} {L : Channel Θ B ℝ}

def seen (n : ℕ) (t : ℝ) := 1 - (1-t)^n

theorem seen_bound (n : ℕ) (ht : t ∈ Icc (0 : ℝ) 1) :
    seen n t ≤ n * t ∧ n * t - (n*t)^2 ≤ seen n t := by
  have hn := ht.1
  have hi := sub_nonneg.mpr ht.2
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    have he : seen (n + 1) t = seen n t + t * (1-t)^n := by
      unfold seen
      rw [pow_succ]
      ring
    have hu : (1-t)^n ≤ 1 := pow_le_one₀ hi (sub_le_self _ ht.1)
    have hl : 1 - n*t ≤ (1-t)^n := by
      have h := ih.1
      unfold seen at h
      linarith
    rw [he, Nat.cast_succ]
    constructor <;> linarith only [ih.1, ih.2, mul_le_mul_of_nonneg_left hu hn,
      mul_le_mul_of_nonneg_left hl hn, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg t),
      sq_nonneg t]

theorem seen_mix (P Q R : ProbDist B ℝ) (b : B) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : R b = (1 - s) * P b + s * Q b) (n : ℕ) :
    |seen n (R b) - n*s*Q b| ≤ n*P b + (n*s)^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr hs.2) (P.nonneg b)
  have hu : s * Q b ≤ R b := by linarith only [h,hp]
  have hv := seen_bound n (show s * Q b ∈ Icc (0:ℝ) 1 from
    ⟨mul_nonneg hs.1 (Q.nonneg b),hu.trans (R.le_one b)⟩)
  have hw : seen n (s * Q b) ≤ seen n (R b) :=
    sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr (R.le_one b))
      (sub_le_sub_left hu 1) n) _
  have ht : (n * (s * Q b))^2 ≤ (n*s)^2 := by
    rw [← mul_assoc]
    exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.1) (Q.nonneg b))
      (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hs.1) (Q.le_one b)) 2
  have hh : R b ≤ P b + s * Q b := by linarith only [h, mul_nonneg hs.1 (P.nonneg b)]
  rw [abs_le]
  constructor <;> linarith only [ht,hw,hv.2,
    (seen_bound n ⟨R.nonneg b,R.le_one b⟩).1, mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg (α:=ℝ) n),mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (P.nonneg b),
    sq_nonneg ((n:ℝ)*s)]

theorem test (h : (K.iid m).Simulates (L.iid n) ε) (b : B) :
    ∃ g : (Fin m → A) → ℝ, (∀ w, g w ∈ Icc (0 : ℝ) 1) ∧
      ∀ x, |seen n (L x b) - ((K x).iid m).expect g| ≤ ε := by
  classical
  obtain ⟨G,hG⟩ := h
  let a (j : B) : ℝ := 1 - (if j = b then 1 else 0)
  let z (w : Fin n → B) := 1 - ∏ i, a (w i)
  have hz (w) : z w ∈ Icc (0:ℝ) 1 := by
    have hu (j) : a j ∈ Icc (0:ℝ) 1 := by unfold a; split <;> norm_num
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀
      (fun i _ => (hu (w i)).1) (fun i _ => (hu (w i)).2)),
      sub_le_self _ (Finset.prod_nonneg (fun i _ => (hu (w i)).1))⟩
  refine ⟨fun w => (G w).expect z,fun w => average_mem _ hz,fun x => ?_⟩
  have hm : (L x).expect a = 1 - L x b := by
    unfold a
    rw [expect_sub,expect_const]
    simp [expect]
  have he : (L.iid n x).expect z = seen n (L x b) := by
    change ((L x).iid n).expect z = _
    unfold z iid
    rw [expect_sub,expect_const,expect_pi_prod _ (fun _ => a)]
    simp [hm,seen]
  have ht := (abs_expect_sub_le_tvDist _ _ z (fun w => (hz w).1)
    (fun w => (hz w).2)).trans (hG x)
  rw [he, Channel.comp, expect_bind] at ht
  exact ht

/-- A simultaneous, finite-sample bound on the score error. -/
theorem score (ha : JointlyAffine K L) (h : (K.iid m).Simulates (L.iid n) ε)
    (hn : 0 < n) (b : B) (z : Θ) :
    ∃ f : A → ℝ, (∀ i, f i ∈ Icc (0:ℝ) (m/n)) ∧
      ∀ x s, s ∈ Icc (0 : ℝ) 1 →
        n*s * |(K x).expect f - L x b| ≤ 2*(ε + n*L z b) + (m*s)^2 + (n*s)^2 := by
  obtain ⟨g,hg,he⟩ := test h b
  obtain ⟨f,hf,hb⟩ := first_order (K z) g hg
  have hp : 0 < (n:ℝ) := by positivity
  refine ⟨fun i => f i / n,fun i => ⟨div_nonneg (hf i).1 hp.le,
    div_le_div_of_nonneg_right (hf i).2 hp.le⟩,fun x s hs => ?_⟩
  obtain ⟨u,hu,hu'⟩ := ha z x s hs
  have hx := hb (K x) s hs
  rw [show mix s hs.1 hs.2 (K z) (K x) = K u by ext i; exact (hu i).symm] at hx
  have h₁ := abs_le.mp (he u)
  have h₂ := abs_le.mp hx
  have h₃ := abs_le.mp (seen_mix (L z) (L x) (L u) b hs (hu' b) n)
  have h₄ := (abs_le.mp (he z)).1
  have h₅ := (seen_bound n ⟨(L z).nonneg b,(L z).le_one b⟩).1
  have h₆ : (K x).expect (fun i => f i / (n:ℝ)) = (K x).expect f / n := by
    simp only [div_eq_mul_inv,expect_mul_const]
  rw [h₆, ← abs_of_nonneg (mul_nonneg hp.le hs.1), ← abs_mul, mul_sub,
    mul_comm (n:ℝ) s, mul_assoc, mul_div_cancel₀ _ hp.ne', sq_abs, abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄,h₅]

end Rati.Learning.SampleConversion.Rare
