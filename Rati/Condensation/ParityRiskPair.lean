/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPrediction

/-!
# Computing binary losses from local test rates
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Risk
open Real Set Priority Weak Rati.Learning

variable {U V : Type} [Fintype U] [Fintype V]

def mix (p : ℝ) (g : Bool → ℝ) := p * g true + (1 - p) * g false

private theorem binary (α : Law U) (f : U → Bool) (g : Bool → ℝ) :
    ∑ i, α.p i * g (f i) = mix (α.mass f true) g := by
  have e : α.mass f false = 1 - α.mass f true := by
    rw [eq_sub_iff_add_eq,← α.p.sum_eq_one,Law.mass,Law.mass,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases f i <;> simp
  rw [← α.group_on f Finset.univ (fun _ => Finset.mem_univ _) g,Fintype.sum_bool,mix,e]

theorem paired (n : Noise) (μ : Law U) (ν : Law V)
    (u : Bool × U → Bool) (v : Bool × V → Bool)
    (g : Bool → Bool → Bool → Bool → ℝ) :
    (law n μ ν).p.expect (fun w => g w.1.1 w.2.1 (u w.1) (v w.2)) =
      ∑ b, ∑ c, cell n b c * mix (Local.onBit μ u b) (fun a =>
        mix (Local.onBit ν v c) (fun t => g b c a t)) := by
  rw [ProbDist.expect,Fintype.sum_prod_type]
  simp_rw [law_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  unfold Local.onBit
  rw [← binary,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← binary,mul_assoc,Finset.mul_sum]

def vote (b a : Bool) : ℝ := if a = b then 1 else 0

/-- Expected loss of an arbitrary vote after observing two local
Boolean tests. The reference bit fixes the sign of a vote. -/
theorem error_eq (n : Noise) (μ : Law U) (ν : Law V)
    (u : Bool × U → Bool) (v : Bool × V → Bool)
    (b i : Bool) (d : Bool → Bool → Bool) :
    (law n μ ν).error (parity i) (fun w => (u w.1,v w.2)) (Function.uncurry d) =
      ∑ x, ∑ y, cell n x y * mix (Local.onBit μ u x) (fun a =>
        mix (Local.onBit ν v y) (fun t =>
          if (if i then y else x) = b then 1 - vote b (d a t) else vote b (d a t))) := by
  let g (x y a t : Bool) : ℝ :=
    if (if i then y else x) = b then 1 - vote b (d a t) else vote b (d a t)
  refine Eq.trans ?_ (paired n μ ν u v g)
  apply ProbDist.expect_congr
  intro w
  have e (x y : Bool) : @ite ℝ (x = y) (Classical.propDecidable _) 0 1 =
      (if x = b then 1 - vote b y else vote b y) := by
    cases x <;> cases y <;> cases b <;> simp [vote]
  exact e (parity i w) (d (u w.1) (v w.2))

end Rati.Condensation.NoisyParity.Masks.Risk
