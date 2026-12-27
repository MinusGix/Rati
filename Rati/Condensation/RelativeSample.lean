/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordChain

/-!
# A small empirical average with simultaneous relative accuracy

Each coordinate is nonnegative, has mean one and is bounded by
R. A finite exponential potential gives a sample of size linear
in R and logarithmic in the number of coordinates.
-/

noncomputable section
namespace Rati.Condensation.Cover
open Real Set Rati.Learning Law

variable {A I : Type} [Fintype A] [Fintype I] (μ : Law A) {R t ε : ℝ}

private theorem exp_bound {x : ℝ} (p : 0 ≤ x) (q : x ≤ R) (u : t * x ≤ 1 / 2) :
    exp (t * x) ≤ (t + 2 * t ^ 2 * R) * x + 1 := by
  have a : (1 - t * x) * exp (t * x) ≤ 1 := by
    rw [← le_div_iff₀ (exp_pos _),one_div,← exp_neg]
    linarith only [add_one_le_exp (-(t * x))]
  have b := mul_le_mul_of_nonneg_left (show x ≤ 2 * R * (1 - t * x) by
    nlinarith only [q,mul_le_mul_of_nonneg_left u (p.trans q)]) (mul_nonneg (sq_nonneg t) p)
  apply le_of_mul_le_mul_left _ (show 0 < 1 - t * x by linarith)
  exact a.trans (by linarith only [b])

private theorem mgf (f : A → ℝ) (p : ∀ a, f a ∈ Icc 0 R) (m : μ.p.expect f = 1)
    (u : t * R ≤ 1 / 2) (b : ℝ) :
    μ.p.expect (fun a => exp (t * f a - b)) ≤ exp (t + 2 * t ^ 2 * R - b) := by
  have h (a) : exp (t * f a) ≤ (t + 2 * t ^ 2 * R) * f a + 1 := by
    apply exp_bound (p a).1 (p a).2
    rcases le_total 0 t with k|k
    · exact (mul_le_mul_of_nonneg_left (p a).2 k).trans u
    exact (mul_nonpos_of_nonpos_of_nonneg k (p a).1).trans (by norm_num)
  have e := μ.p.expect_mono h
  rw [ProbDist.expect_add,ProbDist.expect_const_mul,m,ProbDist.expect_const,mul_one] at e
  simp_rw [sub_eq_add_neg _ b,add_comm _ (-b),exp_add (-b)]
  rw [ProbDist.expect_const_mul]
  exact mul_le_mul_of_nonneg_left (e.trans (add_one_le_exp _)) (exp_pos _).le

private theorem tail (k : ℕ) (f : A → ℝ) (p : ∀ a, f a ∈ Icc 0 R)
    (m : μ.p.expect f = 1) (u : t * R ≤ 1 / 2) (b : ℝ) :
    (μ.iid k).p.expect (fun w => exp (t * (∑ j, f (w j)) - k * b)) ≤
      exp (k * (t + 2 * t ^ 2 * R - b)) := by
  have e (w : Fin k → A) : t * (∑ j, f (w j)) - k * b =
      ∑ j, (t * f (w j) - b) := by simp [Finset.sum_sub_distrib,Finset.mul_sum]
  simp_rw [e,exp_sum]
  rw [μ.iid_factor k (fun _ a => exp (t * f a - b)),Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun a _ =>
    mul_nonneg (μ.p.nonneg _) (exp_pos _).le) (mgf μ f p m u b) _

private theorem small_all {B : Type} [Fintype B] (g : A → B → ℝ)
    (h : ∀ a i, 0 ≤ g a i) {r : ℝ}
    (e : ∀ i, μ.p.expect (fun a => g a i) ≤ r) (s : Fintype.card B * r < 1) :
    ∃ a, ∀ i, g a i < 1 := by
  have m : μ.p.expect (fun a => ∑ i, g a i) < 1 := by
    rw [ProbDist.expect]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)).trans_lt
      (by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using s)
  by_contra! bad
  apply m.not_ge
  rw [← μ.p.expect_const 1]
  apply μ.p.expect_mono
  intro a
  obtain ⟨i,u⟩ := bad a
  exact u.trans (Finset.single_le_sum (fun j _ => h a j) (Finset.mem_univ i))

theorem relative_sample (f : I → A → ℝ) (p : ∀ i a, f i a ∈ Icc 0 R)
    (m : ∀ i, μ.p.expect (f i) = 1) (r : 0 < R) (e : ε ∈ Ioc (0 : ℝ) 1)
    (k : ℕ) (s : 2 * Fintype.card I * exp (-(k * ε ^ 2 / (8 * R))) < 1) :
    ∃ w : Fin k → A, ∀ i, (∑ j, f i (w j)) ∈ Icc (k * (1 - ε)) (k * (1 + ε)) := by
  let t := ε / (4 * R)
  have a : 0 < t := div_pos e.1 (by positivity)
  let u := fun b : Bool => if b then t else -t
  let g := fun (w : Fin k → A) (v : I × Bool) =>
    exp (u v.2 * (∑ j, f v.1 (w j)) - k * (u v.2 + t * ε))
  have b (v : I × Bool) :
      (μ.iid k).p.expect (fun w => g w v) ≤ exp (-(k * ε ^ 2 / (8 * R))) := by
    have y : t * R = ε / 4 := by unfold t; field_simp
    have z : u v.2 * R ≤ 1 / 2 := by
      unfold u
      split <;> linarith only [y,e.1,e.2]
    refine (tail μ k _ (p v.1) (m v.1) z (u v.2 + t * ε)).trans_eq ?_
    congr 1
    unfold u t
    split <;> field_simp <;> ring
  obtain ⟨w,h⟩ := small_all (μ.iid k) g (fun _ _ => (exp_pos _).le) b
    (by simpa [mul_comm] using s)
  have hi := h
  simp only [g,exp_lt_one_iff] at hi
  refine ⟨w,fun i => ?_⟩
  have x := hi (i,false)
  have y := hi (i,true)
  simp only [u,Bool.false_eq_true,↓reduceIte] at x y
  exact ⟨le_of_mul_le_mul_left (by linarith only [x]) a,
    le_of_mul_le_mul_left (by linarith only [y]) a⟩

def sampleCost (d : ℕ) (ε : ℝ) := log (1 + 8 * (1 + log (2 * d)) / ε ^ 2)

/-- A deterministic list of low entropy when read with a uniform index. -/
theorem sample_list [Nonempty I] (f : I → A → ℝ) (p : ∀ i a, f i a ∈ Icc 0 R)
    (m : ∀ i, μ.p.expect (f i) = 1) (r : 1 ≤ R) (e : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ (k : ℕ) (_ : NeZero k) (w : Fin k → A),
      log k ≤ log R + sampleCost (Fintype.card I) ε ∧
      ∀ i, (position k).p.expect (f i ∘ w) ∈ Icc (1 - ε) (1 + ε) := by
  have rp : 0 < R := lt_of_lt_of_le zero_lt_one r
  have d : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  let l := log (2 * Fintype.card I)
  have pl : 0 ≤ l := log_nonneg (by linarith only [d])
  have pe := e.1
  let a := 8 * R * (1 + l) / ε ^ 2
  have ap : 0 < a := by unfold a; positivity
  let k := ⌈a⌉₊
  have b : a ≤ (k:ℝ) := Nat.le_ceil a
  have kp := ap.trans_le b
  have nz : NeZero k := ⟨(Nat.cast_pos (α := ℝ) |>.mp kp).ne'⟩
  have h : 2 * Fintype.card I * exp (-(k * ε ^ 2 / (8 * R))) < 1 := by
    have g := (div_le_iff₀ (sq_pos_of_pos pe)).mp b
    rw [exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _),← log_lt_iff_lt_exp (by linarith only [d])]
    exact (lt_div_iff₀ (by positivity)).mpr (by change l * _ < _; linarith only [g,rp])
  obtain ⟨w,t⟩ := relative_sample μ f p m rp e k h
  refine ⟨k,nz,w,?_,?_⟩
  · unfold sampleCost
    rw [← log_mul rp.ne' (by change 1 + 8 * (1 + l) / ε ^ 2 ≠ 0; positivity)]
    apply log_le_log kp
    exact (Nat.ceil_lt_add_one ap.le).le.trans (by
      change a + 1 ≤ R * (1 + 8 * (1 + l) / ε ^ 2)
      refine (add_le_add le_rfl r).trans_eq ?_
      unfold a
      ring)
  intro i
  have u : (k : ℝ) * (position k).p.expect (f i ∘ w) = ∑ j, f i (w j) := by
    simp [ProbDist.expect,position,ProbDist.uniform_apply,← Finset.mul_sum,kp.ne']
  exact ⟨le_of_mul_le_mul_left ((t i).1.trans_eq u.symm) kp,
    le_of_mul_le_mul_left (u.trans_le (t i).2) kp⟩

end Rati.Condensation.Cover
