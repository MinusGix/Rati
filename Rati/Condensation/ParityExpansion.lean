/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySquare
import Rati.Condensation.ProductEntropy

/-!
# Extending the square inequality to arbitrary independent masks

The entropy inequality survives giving one reader an independent mask.
Apply this twice, then realize any auxiliary randomization using one more
independent coordinate. Hiding the last coordinate can only raise costs.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real

variable {n : Noise} {E K S X Y : Type} [Fintype E] [Fintype K]

/-- The decrease in joint excess compared with a constant shared slot
when each reader stores its full report privately. -/
def gain (μ : Law E) (s : E → S) (x : E → X) (y : E → Y) :=
  μ.H s - (μ.given s x + μ.given s y)

private def Estimates (n : Noise) (μ : Law E) (s : E → S) (x : E → X) (y : E → Y) : Prop :=
  EntropyBound n (μ.H s) (μ.given s x) (μ.given s y) ∧
    ∀ price : S → ℝ, (∀ f : Bool × Bool → S, Set.range f ⊆ Set.range s →
      gain (square n) f Prod.fst Prod.snd ≤ (square n).p.expect (price ∘ f)) →
        gain μ s x y ≤ μ.p.expect (price ∘ s)

private theorem Estimates.flip {μ : Law E} {s : E → S} {x : E → X} {y : E → Y}
    (h : Estimates n μ s x y) : Estimates n μ s y x := by
  unfold Estimates EntropyBound gain at *
  rwa [add_comm (μ.given s y)]

private theorem extend_entropy (μ : Law E) (ν : Law K) (x : E → X) (y : E → Y)
    (s : E × K → S) (bound : ∀ k, EntropyBound n (μ.H (fun e => s (e, k)))
      (μ.given (fun e => s (e, k)) x) (μ.given (fun e => s (e, k)) y)) :
    EntropyBound n ((μ.prod ν).H s) ((μ.prod ν).given s (fun w => (x w.1, w.2)))
      ((μ.prod ν).given s (y ∘ Prod.fst)) := by
  let ρ := μ.prod ν
  let h := binEntropy n.p
  let L := log 2
  let A := ρ.given s (fun w => (x w.1, w.2))
  let B := ρ.given s (fun w => (y w.1, w.2))
  let gap := fun k => L * (μ.given (fun e => s (e, k)) x + μ.given (fun e => s (e, k)) y) -
    h * μ.H (fun e => s (e, k))
  have total : L * (A + B) - h * ρ.given s Prod.snd = ∑ k, ν.p k * gap k := by
    unfold A B ρ
    rw [Law.prod_given_pair, Law.prod_given_pair, Law.prod_given_snd]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold gap
    ring
  have terms (k : K) (_ : k ∈ Finset.univ) : 0 ≤ ν.p k * gap k :=
    mul_nonneg (ν.pos k).le (sub_nonneg.mpr (bound k).1)
  have avg := (Finset.sum_nonneg terms)
  rw [← total] at avg
  have upper : ρ.given s Prod.snd ≤ ρ.H s := by
    have t := (ρ.submodular_iff (f := s) (g := Prod.snd) (z := fun _ => ())
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1
    rw [Law.H_const] at t
    unfold Law.given
    linarith
  have pos : 0 < L - h :=
    sub_pos.mpr (binEntropy_lt_log_two.mpr (by linarith [n.small]))
  have change := mul_le_mul_of_nonneg_left (μ.prod_given_le ν s y)
    (log_pos (by norm_num : (1 : ℝ) < 2)).le
  have slack : (L - h) * (ρ.H s - ρ.given s Prod.snd) +
      (L * (A + B) - h * ρ.given s Prod.snd) ≤
      L * (A + ρ.given s (y ∘ Prod.fst)) - h * ρ.H s := by
    unfold B ρ L
    linarith only [change]
  have extra := mul_nonneg pos.le (sub_nonneg.mpr upper)
  refine ⟨sub_nonneg.mp ((add_nonneg extra avg).trans slack), ?_⟩
  intro tight
  have zero := le_antisymm (slack.trans (sub_nonpos.mpr tight)) (add_nonneg extra avg)
  have same : ρ.given s Prod.snd = ρ.H s := by
    have eq : (L - h) * (ρ.H s - ρ.given s Prod.snd) = 0 := by linarith only [zero, extra, avg]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left pos.ne')).symm
  have eq : ∑ k, ν.p k * gap k = 0 := by rw [← total]; linarith only [zero, extra, avg]
  obtain ⟨k⟩ : Nonempty K := by by_contra! empty; simpa using ν.p.sum_eq_one
  have at_k := (Finset.sum_eq_zero_iff_of_nonneg terms).mp eq k (Finset.mem_univ k)
  have close := sub_eq_zero.mp ((mul_eq_zero.mp at_k).resolve_left (ν.pos k).ne')
  rw [← μ.prod_H_of_given_eq ν s same k]
  exact (bound k).2 close.le

/-- The gain after adding an independent mask is bounded by the
average gain of the fixed-mask sections. -/
theorem gain_extend (μ : Law E) (ν : Law K) (x : E → X) (y : E → Y) (s : E × K → S) :
    gain (μ.prod ν) s (fun w => (x w.1, w.2)) (y ∘ Prod.fst) ≤
      ν.p.expect (fun k => gain μ (fun e => s (e, k)) x y) := by
  unfold gain Rati.Learning.ProbDist.expect
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Law.prod_given_snd, ← Law.prod_given_pair, ← Law.prod_given_pair]
  linarith only [μ.prod_given_le ν s y]

private theorem extend (μ : Law E) (ν : Law K) (x : E → X) (y : E → Y) (s : E × K → S)
    (bound : ∀ k, Estimates n μ (fun e => s (e, k)) x y) :
    Estimates n (μ.prod ν) s (fun w => (x w.1, w.2)) (y ∘ Prod.fst) := by
  refine ⟨extend_entropy μ ν x y s (fun k => (bound k).1), ?_⟩
  intro price check
  apply (gain_extend μ ν x y s).trans
  rw [Rati.Learning.ProbDist.expect, Rati.Learning.ProbDist.expect, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  have fixed := (bound k).2 price (fun f sub => check f (sub.trans (by
    rintro _ ⟨e, rfl⟩
    exact ⟨(e,k), rfl⟩)))
  apply (mul_le_mul_of_nonneg_left fixed (ν.pos k).le).trans_eq
  rw [Rati.Learning.ProbDist.expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Law.prod_apply, ← mul_assoc, mul_comm (ν.p k)]
  rfl

private theorem transport {ρ : Law K} {μ : Law E} {q : K → E}
    {X' Y' : Type} (push : ρ.Push μ q) (s : E → S)
    (x : E → X) (y : E → Y) (g : K → X') (f : K → Y')
    (l : Function.FactorsThrough (x ∘ q) g) (r : Function.FactorsThrough (y ∘ q) f)
    (h : Estimates n ρ (s ∘ q) g f) : Estimates n μ s x y := by
  have eq {A : Type} (a : E → A) : ρ.given (s ∘ q) (a ∘ q) = μ.given s a := by
    unfold Law.given
    rw [← push.H (fun w => (s w, a w)), ← push.H a]
    rfl
  have up := add_le_add (ρ.given_le (s ∘ q) l) (ρ.given_le (s ∘ q) r)
  rw [eq, eq] at up
  constructor
  · have le := mul_le_mul_of_nonneg_left up (log_pos (by norm_num : (1 : ℝ) < 2)).le
    have prev := h.1
    rw [push.H] at prev
    exact ⟨prev.1.trans le, fun e => prev.2 (le.trans e)⟩
  · intro price check
    have prev := h.2 price (fun b sub => check b (sub.trans (Set.range_comp_subset_range _ _)))
    unfold gain at prev ⊢
    rw [push.H] at prev
    exact (sub_le_sub_left up _).trans (prev.trans_eq (push.expect (price ∘ s)))

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}

/-- Group the two independent mask draws with their respective bits. -/
def regroup (w : ((Bool × Bool) × U) × V) : World U V :=
  ((w.1.1.1, w.1.2), (w.1.1.2, w.2))

theorem regroup_push : (((square n).prod μ).prod ν).Push (law n μ ν) regroup := by
  rintro ⟨⟨b, u⟩, c, v⟩
  rw [Law.mass, Finset.sum_eq_single (((b, c), u), v)]
  · simp only [regroup,↓reduceIte]
    rfl
  · intro w _ ne
    refine ite_eq_right (fun he => ne ?_)
    simpa [regroup, Prod.ext_iff, and_assoc, and_comm, and_left_comm] using he
  · simp

private theorem full (s : World U V → S) :
    Estimates n (law n μ ν) s (obs false) (obs true) := by
  have push := regroup_push (n := n) (μ := μ) (ν := ν)
  let x := fun w : (Bool × Bool) × U => (w.1.1, w.2)
  let y := fun w : (Bool × Bool) × U => w.1.2
  refine transport push s _ _ (x ∘ Prod.fst) (fun w => (y w.1, w.2))
    (fun _ _ e => congrArg Sum.inl e) (fun _ _ e => congrArg Sum.inr e) ?_
  apply Estimates.flip
  refine extend _ _ y x _ fun v => ?_
  apply Estimates.flip
  exact extend (square n) μ Prod.fst Prod.snd (fun w => s (regroup (w, v)))
    fun _ => ⟨square_bound n _, fun _ h => h _ (Set.Subset.refl _)⟩

private theorem estimates {ρ : Law E} {proj : E → World U V}
    (push : ρ.Push (law n μ ν) proj) (s : E → S) :
    Estimates n ρ s (obs false ∘ proj) (obs true ∘ proj) := by
  obtain ⟨K, _, κ, read, lift, base⟩ := push.independent_seed
  refine transport lift s _ _ (fun w => (obs false w.1, w.2)) (obs true ∘ Prod.fst) ?_ ?_ ?_
  · intro u v h
    simp only [Function.comp_apply, base]
    exact (Prod.mk.inj h).1
  · intro u v h
    simp only [Function.comp_apply, base]
    exact h
  · exact extend _ _ (obs false) (obs true) _ fun _ => full _

/-- The entropy inequality holds on arbitrary finite extensions, even if
the shared record is randomized and its alphabet is unrestricted. -/
theorem entropy_bound {ρ : Law E} {proj : E → World U V}
    (push : ρ.Push (law n μ ν) proj) (s : E → S) :
    EntropyBound n (ρ.H s) (ρ.given s (obs false ∘ proj)) (ρ.given s (obs true ∘ proj)) :=
  (estimates push s).1

/-- To upper-bound the gain over a constant by an expected price for
the observed labels, it suffices to check all deterministic assignments
of those labels to the four parity outcomes. -/
theorem gain_le {ρ : Law E} {proj : E → World U V}
    (push : ρ.Push (law n μ ν) proj) (s : E → S) (price : S → ℝ)
    (check : ∀ f : Bool × Bool → S, Set.range f ⊆ Set.range s →
      gain (square n) f Prod.fst Prod.snd ≤ (square n).p.expect (price ∘ f)) :
    gain ρ s (obs false ∘ proj) (obs true ∘ proj) ≤ ρ.p.expect (price ∘ s) :=
  (estimates push s).2 price check

end Rati.Condensation.NoisyParity.Masks
