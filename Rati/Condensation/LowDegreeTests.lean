/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TruncatedBinomial

/-!
# How large can a sum of local tests be?

The maximum absolute value is bounded by a polynomial times
the expected absolute value. Replacing one letter and subtracting
reduces the degree by one.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open Function

variable {n r : ℕ} {E : Type} {f g : (Fin n → E) → ℝ}

/-- A finite sum of functions, each depending on at most r letters. -/
inductive Degree (r : ℕ) : ((Fin n → E) → ℝ) → Prop where
  | term {s : Finset (Fin n)} {u} (l : s.card ≤ r) (h : Uses s u) : Degree r u
  | add {u v} (h : Degree r u) (k : Degree r v) : Degree r (fun x => u x + v x)

theorem Degree.const (a : ℝ) : Degree r (fun _ : Fin n → E => a) :=
  .term (s := ∅) (by simp) (fun _ _ _ => rfl)

theorem Degree.sum {A : Type} (s : Finset A) {u : A → (Fin n → E) → ℝ}
    (h : ∀ k ∈ s, Degree r (u k)) : Degree r (fun x => ∑ k ∈ s, u k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Degree.const (E := E) (n := n) (r := r) 0)
  | @insert i t e ih =>
    simp only [Finset.sum_insert e]
    exact .add (h i (by simp)) (ih fun j a => h j (Finset.mem_insert_of_mem a))

theorem Degree.zero (h : Degree 0 f) (x y) : f x = f y := by
  induction h with
  | @term s u l a =>
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero l)] at a
    exact a (by simp)
  | add _ _ a b => exact congrArg₂ (· + ·) a b

theorem Degree.replace (h : Degree (r + 1) f) (i : Fin n) (a b : E) :
    Degree r (fun x => f (update x i a) - f (update x i b)) := by
  induction h with
  | @term s u l e =>
    by_cases v : i ∈ s
    · refine .term (s := s.erase i) ?_ (fun _ _ t => congrArg₂ (· - ·)
        (e.fix i a t) (e.fix i b t))
      rw [Finset.card_erase_of_mem v]
      omega
    simp only [e.update_other v,sub_self]
    exact .const _
  | add _ _ u v =>
    simp only [add_sub_add_comm]
    exact u.add v

variable [Fintype E] {p : Fin n → Law E} {C : ℝ}

theorem fixed_bound (c : 0 ≤ C) (l : ∀ i a, 1 ≤ C * (p i).p a)
    (f : (Fin n → E) → ℝ) (i : Fin n) (a : E) :
    (tensor p).p.expect (fun x => |f (update x i a)|) ≤
      C * (tensor p).p.expect (fun x => |f x|) := by
  rw [← avg_expect p i (fun x => |f x|),← ProbDist.expect_const_mul]
  refine ProbDist.expect_mono _ fun x => ?_
  have u := mul_le_mul_of_nonneg_right (l i a) (abs_nonneg (f (update x i a)))
  rw [one_mul,mul_assoc] at u
  exact u.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun v =>
    (p i).p v * |f (update x i v)|) (fun v _ => mul_nonneg ((p i).p.nonneg _) (abs_nonneg _))
    (Finset.mem_univ a)) c)

def degreeCost (r n : ℕ) (C : ℝ) := count (2*C) n r

theorem degree_one (c : 0 ≤ C) : 1 ≤ degreeCost r n C :=
  count_one (by positivity) _ _

theorem Degree.averaged (h : Degree r f) (p : Fin n → Law E) (i : Fin n) :
    Degree r (avg p i f) := by
  induction h with
  | term l u => exact .term (Finset.card_erase_le.trans l) (u.avg p i)
  | @add u v _ _ a b =>
    rw [show avg p i (fun x => u x + v x) = fun x => avg p i u x + avg p i v x from
      funext fun x => (p i).p.expect_add (fun z => u (update x i z)) (fun z => v (update x i z))]
    exact a.add b

private theorem mean_abs (p : Fin n → Law E) (i : Fin n) (f : (Fin n → E) → ℝ) :
    (tensor p).p.expect (fun x => |avg p i f x|) ≤ (tensor p).p.expect (fun x => |f x|) := by
  rw [← avg_expect p i (fun x => |f x|)]
  apply ProbDist.expect_mono
  intro x
  unfold avg ProbDist.expect
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul,abs_of_nonneg ((p i).p.nonneg _)]

private theorem aux (c : 0 ≤ C) (l : ∀ i a, 1 ≤ C * (p i).p a)
    (s : Finset (Fin n)) (h : Degree r f) (u : Uses s f) (x) :
    |f x| ≤ degreeCost r s.card C * (tensor p).p.expect (fun y => |f y|) := by
  let q := (tensor p).p
  have const {g : (Fin n → E) → ℝ} (a : ∀ y, g y = g x) :
      (tensor p).p.expect (fun y => |g y|) = |g x| :=
    (q.expect_congr (g := fun _ => |g x|) fun y => congrArg _ (a y)).trans (q.expect_const _)
  induction s using Finset.induction_on generalizing f r with
  | empty =>
    rw [const (g := f) (fun y => u (by simp)),Finset.card_empty,degreeCost,count,one_mul]
  | @insert i s a ih =>
    cases r with
    | zero => rw [const (g := f) (fun y => h.zero y x),degreeCost,count_zero,one_mul]
    | succ r =>
      let A := q.expect (fun y => |f y|)
      let B := degreeCost r s.card C
      have d : 0 ≤ B := zero_le_one.trans (degree_one c)
      have e : (insert i s).erase i = s := Finset.erase_insert a
      have v : |avg p i f x| ≤ degreeCost (r+1) s.card C * A :=
        (ih (h.averaged p i) (e ▸ u.avg p i)).trans (mul_le_mul_of_nonneg_left
          (mean_abs p i f) (zero_le_one.trans (degree_one c)))
      have k (w : E) : |f x - f (update x i w)| ≤ B * (2 * C * A) := by
        have z := ih (h.replace i (x i) w) (by
          rw [← e]
          exact fun _ _ m => congrArg₂ (· - ·) (u.fix i _ m) (u.fix i _ m))
        rw [update_eq_self] at z
        refine z.trans (mul_le_mul_of_nonneg_left ?_ d)
        refine (q.expect_mono (fun y => abs_sub (f (update y i (x i))) (f (update y i w)))).trans ?_
        rw [ProbDist.expect_add]
        exact (add_le_add (fixed_bound c l f i (x i)) (fixed_bound c l f i w)).trans_eq
          (by change C * A + C * A = _; ring)
      have g : |f x - avg p i f x| ≤ B * (2 * C * A) := by
        have t := (p i).p.expect_mono fun y => (abs_le.mp (k y)).1
        have m := (p i).p.expect_mono fun y => (abs_le.mp (k y)).2
        rw [ProbDist.expect_const,ProbDist.expect_sub,ProbDist.expect_const] at t m
        exact abs_le.mpr ⟨t,m⟩
      rw [Finset.card_insert_of_notMem a,degreeCost,count,add_mul]
      exact ((abs_sub_abs_le_abs_sub _ _).trans g |> sub_le_iff_le_add.mp).trans
        ((add_le_add le_rfl v).trans_eq (by
          change B * (2*C*A) + _ = _ * A + 2*C*B*A
          unfold degreeCost
          ring))

theorem Degree.bound (h : Degree r f) (c : 0 ≤ C) (l : ∀ i a, 1 ≤ C * (p i).p a) :
    ∀ x, |f x| ≤ degreeCost r n C * (tensor p).p.expect (fun y => |f y|) := by
  intro x
  simpa only [Finset.card_univ,Fintype.card_fin] using
    aux c l Finset.univ h (fun _ _ e => congrArg f (funext fun i => e i (Finset.mem_univ i))) x

end Rati.Condensation.Law.Marginal
