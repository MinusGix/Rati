/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockSupport
import Rati.Condensation.PosteriorBound

/-!
# All optimal auxiliaries for a pair of fair bits
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise) {E B : Type} [Fintype E] (μ : Law E) (z : E → Bool × Bool) (q : E → B)

/-- Every realized label names one of two posterior tables. -/
def Extremal : Prop := ∀ a, ∃ b, μ.posterior z q (q a) = spike n b

theorem Certificate.conditional (c : Certificate) (table : Bool → Law (Bool × Bool))
    (sides : ∀ b i j, (table b).mass (read i) j = side c.t b j)
    (fit : ∀ b w, c.kernel (side c.t b) (side c.t b) w = c.scale * (table b).p w) :
    let rhs := c.price * (μ.given (read false ∘ z) q + μ.given (read true ∘ z) q) +
      μ.p.expect (c.penalty ∘ z)
    μ.given z q ≤ rhs ∧ (μ.given z q = rhs ↔
      ∀ a, ∃ b, μ.posterior z q (q a) = (table b).p.prob) := by
  refine μ.conditional_bound z q (read false ∘ z) (read true ∘ z) c.price c.penalty
    (fun f => ∃ b, f = (table b).p.prob) ?_
  intro F _ ρ r
  have h := c.support ρ (read false ∘ z ∘ r) (read true ∘ z ∘ r) table sides fit
  exact ⟨h.1,h.2.trans (exists_congr fun b => ⟨fun p => funext p,fun e => congrFun e⟩)⟩

theorem support_given :
    let rhs := price n * (μ.given (read false ∘ z) q + μ.given (read true ∘ z) q) +
      μ.p.expect (penalty n ∘ z)
    μ.given z q ≤ rhs ∧ (μ.given z q = rhs ↔ Extremal n μ z q) :=
  (pinnedKernel n).conditional μ z q (raised n) (raised_side n) (kernel_spike n)

variable {n μ z q}

theorem Extremal.private_entropy (ok : Extremal n μ z q) (i : Bool) :
    μ.given (read i ∘ z) q = binEntropy n.p := by
  obtain ⟨K,_,w,A,_,ν,p,h,same,split⟩ := μ.decompose q
  rw [split]
  have each (k) : (ν k).H (fun a => read i (z (p ⟨k,a⟩))) = binEntropy n.p := by
    obtain ⟨u⟩ := (ν k).nonempty
    obtain ⟨b,e⟩ := ok (p ⟨k,u⟩)
    rw [w.posterior_compound ν μ z q h same] at e
    have law : (ν k).Push (raised n b) (fun a => z (p ⟨k,a⟩)) := congrFun e
    exact (law.H (read i)).trans (raised_entropy n b i)
  simp only [Function.comp_apply,each,ProbDist.expect_const]

/-- Value exposed by the sharp entropy support inequality. -/
def exposed (n : Noise) :=
  2*(1-price n)*binEntropy n.p - (square n).p.expect (penalty n)

theorem fair (n : Noise) (i : Bool) : (square n).H (read i) = log 2 := by
  have e : (square n).mass (read i) true = 1/2 := by
    cases i <;> norm_num [Law.mass,square,read,cell,Fintype.sum_prod_type] <;> ring
  rw [Law.H_binary,e,one_div,binEntropy_two_inv]

theorem pair_entropy (n : Noise) : (square n).H id = log 2 + binEntropy n.p := by
  have a : (square n).given Prod.snd Prod.fst = binEntropy n.p := by
    rw [edge_sum]; norm_num
  have b : (square n).H (fun w => (w.2,w.1)) = (square n).H id :=
    (square n).H_congr (by simp [Prod.ext_iff,and_comm])
  rw [Law.given,b,show (square n).H Prod.fst = log 2 from fair n false] at a
  linarith only [a]

theorem square_info (n : Noise) : info (square n) read = log 2 - binEntropy n.p := by
  rw [info,joint_reports,read_pair,fair,fair,pair_entropy]
  ring

theorem help_square (push : μ.Push (square n) z) (q : E → B) (i : Bool) :
    help μ (fun j => read j ∘ z) q i =
      μ.given (read i ∘ z) q + binEntropy n.p - μ.given z q := by
  have m : μ.H (reports (fun j => read j ∘ z)) = log 2 + binEntropy n.p :=
    (push.H id).trans (pair_entropy n)
  rw [help_rate,commonRate,push.H,fair,m,show reports (fun j => read j ∘ z) = z from rfl]
  ring

/-- A matching posterior law is both necessary and sufficient. -/
theorem tension_exposed (push : μ.Push (square n) z) (q : E → B) :
    let cost := tension μ (fun i => read i ∘ z) q
    exposed n ≤ cost ∧ (cost = exposed n ↔ Extremal n μ z q) := by
  let x := fun i => read i ∘ z
  have l : help μ x q false ≤ tension μ x q := (le_max_left _ _).trans (le_max_left _ _)
  have r : help μ x q true ≤ tension μ x q := (le_max_right _ _).trans (le_max_left _ _)
  have j : residualInfo μ x q ≤ tension μ x q := le_max_right _ _
  rw [help_square push] at l r
  rw [residualInfo,show reports x = z from rfl] at j
  have p := price_mem n
  have floor : (2*(1-price n)*binEntropy n.p +
      (price n * (μ.given (x false) q + μ.given (x true) q) - μ.given z q)) ≤ tension μ x q := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add l r) (sub_nonneg.mpr p.2.le),
      mul_le_mul_of_nonneg_left j (show 0 ≤ 2*price n-1 by linarith only [p.1])]
  have e : μ.p.expect (penalty n ∘ z) = (square n).p.expect (penalty n) := push.expect _
  obtain ⟨bound,iff⟩ := support_given n μ z q
  unfold exposed
  refine ⟨by linarith only [floor,bound,e],fun h => iff.mp (by linarith only [floor,h,e,bound]),?_⟩
  intro ok
  have d := iff.mpr ok
  rw [ok.private_entropy,ok.private_entropy,e] at d
  rw [tension,help_square push,help_square push,residualInfo,
    show reports (fun i => read i ∘ z) = z from rfl,ok.private_entropy,ok.private_entropy,d]
  simp only [max_self]
  ring

end Rati.Condensation.NoisyParity.Words
