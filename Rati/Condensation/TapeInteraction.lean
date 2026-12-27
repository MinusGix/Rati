/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeKernel

/-!
# Moving one interaction while preserving conditional tests

Averaging the correction given a state word reproduces the requested
change of density. At each fixed label word, all tests on at most r
coordinates of the random tape integrate to zero.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {s : Finset (Fin n)} {f : (Fin n → E) → ℝ} {j : Fin n → J}
    {d : J → F → U → E → ℝ}

def Repair (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E)
    (j : Fin n → J) (r : ℕ) (f : (Fin n → E) → ℝ) (B : ℝ) :=
  ∃ D : (Fin n → F) → (Fin n → U) → ℝ, (∀ y u, |D y u| ≤ B) ∧
    (∀ y, Centered (fun _ => κ) r (D y)) ∧ ∀ x, (w.iid n).p.expect (fun y =>
      (κ.iid n).p.expect (fun u => D y u * pointWeight (μ.iid n) x (project z j y u))) = f x

theorem Repair.add {g : (Fin n → E) → ℝ} {B : ℝ}
    (a : Repair w κ μ z j r f M) (b : Repair w κ μ z j r g B) :
    Repair w κ μ z j r (fun x => f x + g x) (M+B) := by
  obtain ⟨D,h,l,c⟩ := a
  obtain ⟨A,u,t,v⟩ := b
  refine ⟨fun y x => D y x + A y x,fun y x =>
    (abs_add_le _ _).trans (add_le_add (h y x) (u y x)),?_,fun x => ?_⟩
  · intro y s m g a
    simp only [add_mul,ProbDist.expect_add,l _ m _ a,t _ m _ a,add_zero]
  simp only [add_mul,ProbDist.expect_add,c,v]

private theorem vanish (a : Probes w κ μ z d C) {i : Fin n} (l : i ∈ s)
    (j : Fin n → J) (y : Fin n → F) (v : Fin n → E) (u : Fin n → U) :
    avg (fun _ => κ) i (fun b => ∏ k, kernel μ z d j s k (y k) (b k) (v k)) u = 0 := by
  let g := fun k b => kernel μ z d j s k (y k) b (v k)
  have e (a : U) : ∏ k, g k (Function.update u i a k) =
      g i a * ∏ k ∈ Finset.univ.erase i, g k (u k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun k m => by
      rw [Function.update_of_ne (Finset.mem_erase.mp m).1])
  have m : κ.p.expect (g i) = 0 := by
    simp only [g,kernel,l,↓reduceIte,ProbDist.expect_const_mul,a.mean,mul_zero]
  exact (κ.p.expect_congr e).trans (by rw [ProbDist.expect_mul_const,m,zero_mul])

theorem Probes.interaction (a : Probes w κ μ z d C) (h : Source w κ μ z)
    (j : Fin n → J) (p : ZeroOn μ s f) (b : r < s.card) (l : ∀ v, |f v| ≤ M) :
    Repair w κ μ z j r f (M * C^s.card) := by
  let A := fun (y : Fin n → F) (u : Fin n → U) (v : Fin n → E) =>
    ∏ i, kernel μ z d j s i (y i) (u i) (v i)
  let q := (μ.iid n).p
  let D := fun y u => q.expect (fun v => f v * A y u v)
  refine ⟨D,fun y u => ?_,fun y t k g e => ?_,fun x => ?_⟩
  · have m := (abs_nonneg _).trans (l (fun _ => Classical.choice μ.nonempty))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have c : (∑ v, |q v * (f v * A y u v)|) ≤ q.expect (fun v => M * |A y u v|) := by
      apply Finset.sum_le_sum
      intro v _
      rw [abs_mul,abs_of_nonneg (q.nonneg v),abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (l v) (abs_nonneg _))
        (q.nonneg v)
    exact c.trans ((q.expect_const_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (a.bound j s y u) m))
  · obtain ⟨i,o,z'⟩ := Finset.exists_mem_notMem_of_card_lt_card (k.trans_lt b)
    refine e.zero_of_avg _ z' fun u => ?_
    unfold avg D
    rw [swap_means]
    exact (q.expect_congr (g := fun _ => 0) fun v =>
      (κ.p.expect_const_mul _ _).trans (by
        rw [show κ.p.expect (fun u' => A y (Function.update u i u') v) = 0 from
          vanish a o j y v u,mul_zero])).trans (q.expect_const _)
  let L := fun y u => pointWeight (μ.iid n) x (project z j y u)
  have e (y : Fin n → F) : (κ.iid n).p.expect (fun u => D y u * L y u) =
      q.expect (fun v => f v * (κ.iid n).p.expect (fun u => A y u v * L y u)) := by
    unfold D
    simp only [← ProbDist.expect_mul_const,mul_assoc,← ProbDist.expect_const_mul]
    rw [swap_means]
  refine ((w.iid n).p.expect_congr e).trans ?_
  rw [swap_means]
  refine Eq.trans ?_ (reproduce p x)
  exact q.expect_congr fun v => (ProbDist.expect_const_mul _ _ _).trans
    (congrArg (f v * ·) (a.word h j s x v))

/-- The same counting argument works for positive conditional laws
and for arbitrary connected supports. -/
theorem Probes.repair (a : Probes w κ μ z d C) (h : Source w κ μ z)
    (l : 1 ≤ C) (j : Fin n → J) (p : Centered (fun _ => μ) r f)
    (m : 0 ≤ M) (v : ∀ x, |f x| ≤ M) :
    Repair w κ μ z j r f (M * liftCost r n C) := by
  apply InteractionBound.extend (T := Repair w κ μ z j r) _ l p m v
  refine ⟨fun {g B} k e => ?_,fun t u => t.add u,fun u b w => a.interaction h j u b w⟩
  exact ⟨fun _ _ => 0,fun _ _ => by simpa using e,fun _ _ _ _ _ => by simp,fun x => by simp [k x]⟩

end Rati.Condensation.Law.Marginal.Tape
