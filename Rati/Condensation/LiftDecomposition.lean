/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MarginalLift
import Rati.Condensation.TruncatedBinomial

/-!
# An exact correction preserving all small marginals

Successively average letters until each summand has zero mean
in at least r+1 directions. There are at most n^(r+1) summands.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {s : Finset (Fin n)}
    {f g : (Fin n → E) → ℝ} {M B C : ℝ}

theorem ZeroOn.avg_other (h : ZeroOn μ s f) {i : Fin n} :
    ZeroOn μ s (avg (fun _ => μ) i f) := by
  intro j a x
  rw [avg_comm]
  rw [show avg (fun _ => μ) j f = fun _ => 0 from funext (h j a)]
  exact μ.p.expect_const 0

theorem ZeroOn.difference (h : ZeroOn μ s f) {i : Fin n} :
    ZeroOn μ (insert i s) (fun x => f x - avg (fun _ => μ) i f x) := by
  let p := fun _ : Fin n => μ
  intro j a x
  change (p j).p.expect (fun v => f (Function.update x j v) -
    avg p i f (Function.update x j v)) = 0
  rw [ProbDist.expect_sub,sub_eq_zero]
  change avg p j f x = avg p j (avg p i f) x
  rcases Finset.mem_insert.mp a with rfl | b
  · rw [avg_idem]
  exact (h j b x).trans (h.avg_other j b x).symm

theorem avg_bound {p : Fin n → Law E} (u : ∀ x, |f x| ≤ M) (i : Fin n) (x) :
    |avg p i f x| ≤ M := by
  rw [abs_le]
  constructor
  · exact ((p i).p.expect_const (-M)).symm.trans_le
      ((p i).p.expect_mono fun _ => (abs_le.mp (u _)).1)
  exact ((p i).p.expect_mono (f := fun v => f (Function.update x i v))
    (fun _ => (abs_le.mp (u _)).2)).trans_eq ((p i).p.expect_const M)

/-- A bound proved on pure interactions and stable under addition
extends to arbitrary functions with zero small marginals. -/
structure InteractionBound (μ : Law E) (r : ℕ) (C : ℝ)
    (T : ((Fin n → E) → ℝ) → ℝ → Prop) : Prop where
  zero : ∀ {f B}, (∀ x, f x = 0) → 0 ≤ B → T f B
  add : ∀ {f g M B}, T f M → T g B → T (fun x => f x + g x) (M+B)
  pure : ∀ {s f M}, ZeroOn μ s f → r < s.card → (∀ x, |f x| ≤ M) → T f (M * C ^ s.card)

variable {T : ((Fin n → E) → ℝ) → ℝ → Prop}

private theorem lift_aux (a : InteractionBound μ r C T) (l : 1 ≤ C)
    (t : Finset (Fin n)) {k : ℕ} (y : s.card + k = r + 1) (d : Disjoint s t)
    (u : ZeroOn μ s f) (z : Centered (fun _ => μ) r f) (m : 0 ≤ M)
    (v : ∀ x, |f x| ≤ M) (j : Uses (s ∪ t) f) :
    T f (M * C ^ (r + 1) * count 2 t.card k) := by
  have done {s : Finset (Fin n)} {g : (Fin n → E) → ℝ} {M : ℝ} {n' : ℕ}
      (y : s.card + 0 = r + 1) (u : ZeroOn μ s g) (v : ∀ x, |g x| ≤ M) :
      T g (M * C ^ (r + 1) * count 2 n' 0) := by
    rw [Nat.add_zero] at y
    simpa only [y,count_zero,mul_one] using a.pure u (by omega : r < s.card) v
  induction t using Finset.induction_on generalizing s f k M with
  | empty =>
    cases k with
    | zero => exact done y u v
    | succ k =>
      rw [Finset.union_empty] at j
      refine a.zero (z.trivial (by omega : s.card ≤ r) j) ?_
      rw [Finset.card_empty,count]
      have := zero_lt_one.trans_le l
      positivity
  | @insert i t e ih =>
    cases k with
    | zero => exact done y u v
    | succ k =>
      have q : i ∉ s := fun h => Finset.disjoint_left.mp d h (by simp)
      let g := avg (fun _ => μ) i f
      have G : ∀ x, |g x| ≤ M := avg_bound v i
      have h : Uses (s ∪ t) g := by
        apply (j.avg _ i).mono
        intro a ha
        simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_insert] at ha ⊢
        tauto
      have p := ih y (d.mono_right (Finset.subset_insert _ _)) u.avg_other (z.avg i) m G h
      have D : Disjoint (insert i s) t :=
        Finset.disjoint_insert_left.mpr ⟨e,d.mono_right (Finset.subset_insert _ _)⟩
      have H : Uses (insert i s ∪ t) (fun x => f x - g x) := by
        rw [Finset.insert_union,← Finset.union_insert]
        exact fun x y b => congrArg₂ (· - ·) (j b)
          (h.mono (Finset.union_subset_union_right (Finset.subset_insert _ _)) b)
      have w := ih (k := k) (by rw [Finset.card_insert_of_notMem q]; omega) D
        u.difference (z.sub (z.avg i)) (add_nonneg m m)
        (fun x => (abs_sub _ _).trans (add_le_add (v x) (G x))) H
      rw [Finset.card_insert_of_notMem e,count]
      have sum := a.add p w
      rw [show M * C ^ (r+1) * count 2 t.card (k+1) +
          (M+M) * C ^ (r+1) * count 2 t.card k =
          M * C ^ (r+1) * (count 2 t.card (k+1) + 2 * count 2 t.card k) by ring] at sum
      simpa only [add_sub_cancel] using sum

def liftCost (r n : ℕ) (C : ℝ) := C ^ (r+1) * count 2 n (r+1)

theorem lift_one (l : 1 ≤ C) : 1 ≤ liftCost r n C :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ l) (count_one zero_le_two _ _)

theorem InteractionBound.extend (a : InteractionBound μ r C T) (l : 1 ≤ C)
    (z : Centered (fun _ => μ) r f) (m : 0 ≤ M) (v : ∀ x, |f x| ≤ M) :
    T f (M * liftCost r n C) := by
  have y : (∅ : Finset (Fin n)).card + (r+1) = r+1 := by simp
  have u : ZeroOn μ ∅ f := by intro i h; simp at h
  have j : Uses (∅ ∪ Finset.univ) f :=
    fun _ _ h => congrArg f (funext fun i => h i (by simp))
  have k := lift_aux a l Finset.univ y (by simp) u z m v j
  simpa only [Finset.card_univ,Fintype.card_fin,liftCost,mul_assoc] using k

/-- Move a bounded perturbation of the source density into the
individual posteriors with a polynomial loss in the bound. Every
test of at most r positions has exactly its old expectation. -/
theorem Centered.lift (z : Centered (fun _ => μ) r f) (a : Mixture w P μ)
    (l : 1 ≤ C) (b : ∀ v y, μ.p y / (P v).p y ≤ C)
    (m : 0 ≤ M) (v : ∀ x, |f x| ≤ M) :
    Lift w P μ r f (M * liftCost r n C) := by
  apply InteractionBound.extend (T := Lift w P μ r) _ l z m v
  refine ⟨fun {g B} h e => ?_,fun t u => t.add u,fun u j k => lift_interaction a b u j k⟩
  exact ⟨fun _ _ => 0,fun _ _ => by simpa using e,fun _ _ _ _ _ => by simp,fun x => by simp [h x]⟩

end Rati.Condensation.Law.Marginal
