/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelShare
import Rati.Condensation.ViewComplexity

/-!
# Balancing several additive scores at once

Removing a finite union of large deviations still permits an
exact fractional correction of all small marginals. The constant
is uniform over words in any fixed finite family of laws.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F J : Type} [Fintype E] [Fintype F] [Fintype J] {n r : ℕ}
    {p : Fin n → Law E} {f : J → Fin n → E → ℝ} {η B C D : ℝ}

theorem Scale.tilt_many (s : Scale n r η) (c : 1 ≤ C) {N : ℝ} (j : 1 ≤ N) :
    tilt r n C (η / N) ≤ √(2 * C + 4 + N) * √(modulus η) := by
  have d := zero_le_one.trans c
  have m := zero_lt_one.trans_le j
  have l : 0 < degreeCost r n C := zero_lt_one.trans_le (degree_one d)
  rw [← sqrt_mul (by positivity),tilt]
  apply sqrt_le_sqrt
  rw [div_le_iff₀ (zero_lt_one.trans_le s.one_n),
    log_div (by positivity) (div_pos s.mem.1 m).ne',log_div s.mem.1.ne' m.ne',
    log_mul two_ne_zero l.ne',degreeCost]
  linarith only [s.log_two,s.log_t,s.log_count (C := 2 * C) (by positivity)
    (show r ≤ 2 * r by omega),log_le_sub_one_of_pos m,
    mul_le_mul_of_nonneg_left s.one m.le]

private theorem union_tail (z : ∀ j i, (p i).p.expect (f j i) = 0)
    (k : ∀ j i x, |f j i x| ≤ B) (t : 0 ≤ D)
    (bad : (Fin n → E) → ℝ) (h : ∀ x, bad x ≤ 1)
    (u : ∀ x, 0 < bad x → ∃ j, n * deviation B D ≤ ∑ i, f j i (x i)) :
    (tensor p).p.expect bad ≤ Fintype.card J * exp (-(n * D ^ 2)) := by
  let b := fun j (x : Fin n → E) => if n * deviation B D ≤ ∑ i, f j i (x i) then (1 : ℝ) else 0
  have l (j) : (tensor p).p.expect (b j) ≤ exp (-(n * D ^ 2)) := by
    apply tail p (f j) (z j) (k j) t _ (fun x => by unfold b; split <;> simp)
    intro x l
    unfold b at l
    split at l <;> first | assumption | exact (lt_irrefl _ l).elim
  have a (x) : bad x ≤ ∑ j, b j x := by
    have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ b i x := by unfold b; split <;> simp
    rcases le_or_gt (bad x) 0 with e|e
    · exact e.trans (Finset.sum_nonneg nn)
    obtain ⟨j,e⟩ := u x e
    exact (h x).trans ((show 1 = b j x by simp [b,e]).trans_le
      (Finset.single_le_sum nn (Finset.mem_univ _)))
  refine ((tensor p).p.expect_mono a).trans ?_
  rw [← sum_expect]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => l j)

structure Balanced (p : Fin n → Law E) (r : ℕ) (η : ℝ) (a : (Fin n → E) → ℝ) : Prop where
  range : ∀ x, a x ∈ Icc (0 : ℝ) (1 - η / 2)
  moments : Agree r (fun x => (tensor p).p x * a x) (fun x => (1 - η) * (tensor p).p x)

theorem balance_scores [Nonempty J] (s : Scale n r η) (c : 1 ≤ C)
    (l : ∀ i x, 1 ≤ C * (p i).p x) (z : ∀ j i, (p i).p.expect (f j i) = 0)
    (k : ∀ j i x, |f j i x| ≤ B) :
    ∃ a, Balanced p r η a ∧ ∀ x, 0 < a x → ∀ j, ∑ i, f j i (x i) ≤
      n * ((1 + 2 * B ^ 2) * √(2 * C + 4 + Fintype.card J)) * √(modulus η) := by
  classical
  have : NeZero n := ⟨by intro e; have := s.one_n; norm_num [e] at this⟩
  let N := (Fintype.card J : ℝ)
  have j : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have o := zero_lt_one.trans_le j
  let v := tilt r n C (η / N)
  let bad := fun x : Fin n → E => if ∀ j, ∑ i, f j i (x i) ≤ n * deviation B v then (0 : ℝ) else 1
  have b (x) : bad x ∈ Icc 0 1 := by unfold bad; split <;> simp
  have u (x) (t : 0 < bad x) : ∃ j, n * deviation B v ≤ ∑ i, f j i (x i) := by
    unfold bad at t
    split at t
    · exact (lt_irrefl _ t).elim
    rename_i h
    push Not at h
    obtain ⟨i,g⟩ := h
    exact ⟨i,g.le⟩
  have a := union_tail z k (show 0 ≤ v from sqrt_nonneg _) bad (fun x => (b x).2) u
  have y : η / N ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos s.mem.1 o,(div_le_self s.mem.1.le j).trans s.mem.2⟩
  have e := zero_le_one.trans c
  have q := mul_le_mul_of_nonneg_right a (zero_le_one.trans (degree_one (r := r) (n := n) e))
  rw [mul_assoc] at q
  have t := q.trans (mul_le_mul_of_nonneg_left (tilt_tail (n := n) (r := r) e y) o.le)
  change _ ≤ N * (η / N / 2) at t
  rw [← mul_div_assoc,mul_div_cancel₀ _ o.ne'] at t
  obtain ⟨a,m,h⟩ := balanced e l s.mem b t
  refine ⟨a,⟨fun x => ⟨(m x).1,(m x).2.trans (mul_le_of_le_one_right
    (by linarith only [s.mem.2]) (sub_le_self _ (b x).1))⟩,h⟩,fun x r i => ?_⟩
  have g := r.trans_le (m x).2
  unfold bad at g
  split at g
  · rename_i a'
    refine (a' i).trans ?_
    unfold deviation
    rw [mul_assoc (n : ℝ),mul_assoc (1 + 2 * B ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s.tilt_many c j)
      (by positivity)) (Nat.cast_nonneg _)
  simp at g

omit [Fintype F] in
theorem inverse_ceiling [Finite F] (q : F → Law E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i x, 1 ≤ C * (q i).p x := by
  obtain ⟨C,h⟩ := (Set.finite_range (fun t : F × E => 1 / (q t.1).p t.2)).bddAbove
  exact ⟨max 1 C,le_max_left _ _,fun i x => (div_le_iff₀ ((q i).pos x)).mp
    ((h (mem_range_self (i,x))).trans (le_max_right _ _))⟩

omit [Fintype F] [Fintype J] in
theorem balance_family [Finite F] [Finite J] [Nonempty J]
    (q : F → Law E) (g : J → F → E → ℝ) (h : ∀ j i, (q i).p.expect (g j i) = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η → ∀ y : Fin n → F,
      ∃ a, Balanced (q ∘ y) r η a ∧ ∀ x, 0 < a x → ∀ j, ∑ i, g j (y i) (x i) ≤
        n * D * √(modulus η) := by
  let _ := Fintype.ofFinite J
  obtain ⟨C,c,l⟩ := inverse_ceiling q
  obtain ⟨B,b⟩ := (Set.finite_range (fun t : J × F × E => |g t.1 t.2.1 t.2.2|)).bddAbove
  have := zero_lt_one.trans_le c
  refine ⟨(1 + 2 * B ^ 2) * √(2 * C + 4 + Fintype.card J),by positivity,fun s y => ?_⟩
  exact balance_scores (f := fun j i => g j (y i)) s c (fun i => l (y i))
    (fun j i => h j (y i)) (fun j i x => b (mem_range_self (j,y i,x)))

end Rati.Condensation.Law.Marginal
