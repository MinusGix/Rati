/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockRate
import Rati.Condensation.BinaryPrediction

/-!
# The decision content of the optimal binary auxiliary
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable {n : Noise} {E B : Type} [Fintype E] {μ : Law E} {z : E → Bool × Bool} {q : E → B}

private theorem named_push {d : E → Bool} (push : μ.Push (square n) z)
    (post : ∀ w, μ.posterior z d (d w) = spike n (d w)) :
    μ.Push (triple n) (fun a => ⟨d a,z a⟩) := by
  classical
  let joint := fun a => (z a,d a)
  have m (v : Bool × Bool) (b : Bool) :
      μ.mass joint (v,b) = μ.mass d b * spike n b v := by
    by_cases hit : ∃ a, d a = b
    · obtain ⟨a,rfl⟩ := hit
      have r := congrFun (post a) v
      rw [Law.posterior,div_eq_iff (μ.mass_pos d a).ne',mul_comm] at r
      exact r
    have none := not_exists.mp hit
    simp [Law.mass,joint,none]
  have add : μ.mass joint ((true,true),true) + μ.mass joint ((true,true),false) =
      cell n true true := by
    rw [← show μ.mass z (true,true) = cell n true true from push _,
      Law.mass,Law.mass,Law.mass,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    cases e : d a <;> by_cases h : z a = (true,true) <;> simp [joint,e,h]
  rw [m,m] at add
  norm_num [cell,spike] at add
  have all := μ.mass_sum d
  rw [Fintype.sum_bool] at all
  have half : (1-2*n.p)*(μ.mass d true-1/2) = 0 := by
    linarith only [add,congrArg (n.p * ·) all]
  have e := (mul_eq_zero.mp half).resolve_left (show 1-2*n.p ≠ 0 by linarith only [n.small])
  have fair (b : Bool) : μ.mass d b = (uniform Bool).p b := by
    norm_num [uniform,ProbDist.uniform_apply]
    cases b <;> linarith only [e,all]
  rintro ⟨b,v⟩
  change _ = (uniform Bool).p b * spike n b v
  rw [← fair,← m]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : d a = b <;> by_cases k : z a = v <;> simp [joint,h,k]

/-- Read off the preferred cell of every realized label. -/
theorem Extremal.names (ok : Extremal n μ z q) :
    ∃ d : B → Bool, ∀ a, μ.posterior z q (q a) = spike n (d (q a)) := by
  classical
  let d := fun b => decide (n.p/2 < μ.posterior z q b (true,true))
  have post (a) : μ.posterior z q (q a) = spike n (d (q a)) := by
    obtain ⟨b,h⟩ := ok a
    have e : d (q a) = b := by
      unfold d
      rw [h]
      cases b
      · simp [spike]
      simp [spike]
      linarith only [n.small]
    exact h.trans (congrArg (spike n) e.symm)
  exact ⟨d,post⟩

theorem Extremal.representation (ok : Extremal n μ z q) (push : μ.Push (square n) z) :
    ∃ d : B → Bool, μ.Push (triple n) (fun a => ⟨d (q a),z a⟩) ∧
      (∀ a, μ.posterior z q (q a) = spike n (d (q a))) ∧
      μ.given z q = μ.given z (d ∘ q) := by
  obtain ⟨d,post⟩ := ok.names
  have f : Function.FactorsThrough (d ∘ q) q := fun _ _ e => congrArg d e
  have eq : μ.given z q = μ.given z (d ∘ q) := by
    apply μ.given_eq_of_read _ f
    intro b a c e
    dsimp only
    rw [post,post,show d (q a) = d (q c) from e]
  refine ⟨d,named_push push ?_,post,eq⟩
  intro a
  funext b
  exact ((μ.given_eq_iff_posterior z f).mp eq a b).symm.trans (congrFun (post a) b)

/-- Every optimizer is a refinement of the same fair bit. This
decoder preserves the entire conditional law of the source pair. -/
theorem extremal_iff (push : μ.Push (square n) z) (q : E → B) :
    Extremal n μ z q ↔ ∃ d : B → Bool,
      μ.Push (triple n) (fun a => ⟨d (q a),z a⟩) ∧ μ.given z q = μ.given z (d ∘ q) := by
  constructor
  · intro ok
    obtain ⟨d,h,_,eq⟩ := ok.representation push
    exact ⟨d,h,eq⟩
  rintro ⟨d,h,eq⟩
  let r := fun a => (⟨d (q a),z a⟩ : Triple)
  have f : Function.FactorsThrough (d ∘ q) q := fun _ _ e => congrArg d e
  intro a
  obtain ⟨b,p⟩ := triple_extremal n (r a)
  refine ⟨b,?_⟩
  funext v
  rw [(μ.given_eq_iff_posterior z f).mp eq]
  refine Eq.trans ?_ (congrFun p v)
  rw [Law.posterior,Law.posterior,← h.mass (fun w => (source w,label w)),← h.mass label]
  rfl

/-- Either source bit can be predicted from the auxiliary bit at
crossover error. -/
theorem triple_error (n : Noise) (i : Bool) :
    (triple n).error (read i ∘ source) label id = n.p := by
  change ((uniform Bool).compound (raised n)).p.expect _ = _
  rw [Law.compound_expect]
  have each (b : Bool) :
      (raised n b).p.expect (fun v =>
        @ite ℝ (read i v = b) (Classical.propDecidable _) 0 1) = n.p := by
    have k := raised_side n b i (!b)
    simp only [side,Bool.not_eq_self,ite_false] at k
    refine Eq.trans ?_ k
    apply Finset.sum_congr rfl
    intro v _
    cases b <;> cases e : read i v <;> simp [e]
  rw [← (uniform Bool).p.expect_const n.p]
  apply ProbDist.expect_congr
  intro b
  exact each b

/-- Richer optimal alphabets cannot improve either prediction error. -/
theorem predicts (push : μ.Push (square n) z) (ok : Extremal n μ z q) :
    μ.Predicts (fun i => read i ∘ z) q (fun _ => n.p) := by
  obtain ⟨d,h,_⟩ := (extremal_iff push q).mp ok
  refine ⟨d,fun i => ⟨?_,?_⟩⟩
  · exact (h.error (read i ∘ source) label id).trans (triple_error n i)
  exact μ.binary_error_floor _ q n.small.le (ok.private_entropy i).ge

end Rati.Condensation.NoisyParity.Words
