/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortion

/-!
# One shared message for both prediction and private entropy
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

open Filter Topology

variable {E B : Type} [Fintype E] {μ : Law E} {z : E → Bool × Bool} {q : E → B}
    {t v : ℝ} {k : ℕ} (n : Noise)

/-- The entropy conditions force each separate error to equal the
mean. The forecasts are both Bayes optimal at the auxiliary. -/
theorem both_errors (ht : t ≤ 1 / 2) (d : B → Bool × Bool)
    (h : ∀ i, μ.given (read i ∘ z) q = binEntropy t)
    (e : μ.p.expect (fun a => loss (z a) (d (q a))) = t) (i : Bool) :
    μ.p.expect (fun a => Law.miss (read i (z a)) (read i (d (q a)))) = t := by
  have f (j) : t ≤ μ.error (read j ∘ z) q (read j ∘ d) :=
    μ.binary_error_floor _ _ ht (h j).ge _
  have b : (μ.error (read false ∘ z) q (read false ∘ d) +
      μ.error (read true ∘ z) q (read true ∘ d))/2 = t := (mean_error μ z q d).symm.trans e
  have u : μ.error (read i ∘ z) q (read i ∘ d) = t := by
    cases i <;> linarith only [b,f false,f true]
  refine Eq.trans ?_ u
  apply ProbDist.expect_congr
  intro a
  by_cases h : read i (z a) = read i (d (q a)) <;> simp [Law.miss,h]

private theorem overhead_le {m l : ℕ} (a : m ≤ 16) (b : l ≤ 4) (pos : 0 < l) (k : ℕ) :
    Law.overhead m l k ≤ Law.overhead 16 4 k := by
  unfold Law.overhead Cover.overhead
  have p : 0 < ((l^k : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos pos _)
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) (log_nonneg (by simp)))
    (add_le_add le_rfl (log_le_log (log_pos (lt_add_of_pos_right 1 p))
      (log_le_log (by positivity) (by gcongr))))

/-- Exactly recoverable words. The common message alone supports
both decisions, and also meets both private entropy budgets. -/
def Code (k : ℕ) (t v : ℝ) : Prop :=
  ∃ (E B : Type) (_ : Fintype E) (μ : Law E) (z : E → Fin k → Bool × Bool)
      (s : E → B) (d : B → Fin k → Bool × Bool),
    μ.Push ((square n).iid k) z ∧
    objective μ (fun i => words k read i ∘ z) s ≤ v ∧
    ∀ i, μ.mistakes (words k read i ∘ z) s (fun b => read i ∘ d b) = k * t ∧
      μ.given (words k read i ∘ z) s ≤ k * binEntropy t

/-- The overhead is uniform in p and t. It is paid once per word. -/
theorem finite_code (ht : t ∈ Icc 0 n.p) (k : ℕ) :
    Code n k t (k * cost n.p t + Law.overhead 16 4 k) := by
  obtain ⟨F,B,_,_,ν,z,q,d,c,m,p,e,h,l⟩ := witness n ht
  obtain ⟨s,_,bound,priv,act⟩ := cover_statistics ν (fun i => read i ∘ z) q k
  have ne : Nonempty B := ν.nonempty.map q
  rw [raw_worst,e] at bound
  refine ⟨_,_,_,_,_,s,fun w => d ∘ w,p.iid k,
    bound.trans (add_le_add le_rfl (overhead_le c m Fintype.card_pos k)),fun i => ⟨?_,?_⟩⟩
  · exact (act (fun a b => Law.miss (read i a) (read i (d b)))).trans
      (congrArg ((k : ℝ) * ·) (both_errors (ht.2.trans n.small.le) d h l i))
  exact (priv i).trans_eq (congrArg ((k : ℝ) * ·) (h i))

variable {n}

theorem Code.relax (ok : Code n k t v) {v' : ℝ} (h : v ≤ v') : Code n k t v' := by
  obtain ⟨E,B,_,μ,z,s,d,push,c,r⟩ := ok
  exact ⟨E,B,inferInstance,μ,z,s,d,push,c.trans h,r⟩

/-- A strict budget improvement at the limiting rate holds at all
sufficiently large finite lengths, with both losses exactly as prescribed. -/
theorem eventually_below (ht : t ∈ Icc 0 n.p) (lt : cost n.p t < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, Code n k t (k * (v-δ)) := by
  have h := half_pos (sub_pos.mpr lt)
  refine ⟨_,h,?_⟩
  filter_upwards [overhead_small 16 (k := 4) (by decide) h] with k small
  exact (finite_code n ht k).relax (by linarith only [small])

end Rati.Condensation.NoisyParity.Words.Distortion
