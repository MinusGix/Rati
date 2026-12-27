/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveAlternating
import Rati.Condensation.ParityInteractiveRows
import Rati.Condensation.ParityInteractiveModel

/-!
# Exit times change both singleton costs and leave joint dependence fixed
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Alternating
open Real Set Priority Local Parallel TwoReader

variable {I J : Type} [Fintype I] [Fintype J] (n : Noise) {x : Axis I} {y : Axis J}
  {u w : I → Bool} {v : J → Bool} {a c b : ℝ}

private theorem distinguish (μ : Law I) {t : ℝ} (disjoint : ∀ i, u i = true → w i = false)
    (p : μ.mass u true = t * a) (q : μ.mass w true = t * b) :
    μ.H (fun i => if u i then none else some (w i)) =
      binEntropy (t*(a+b)) + t * pairEntropy a b := by
  let f i := if u i then none else some (w i)
  have left : μ.mass f none = t*a := by
    rw [← p]
    apply Finset.sum_congr rfl
    intro i _
    cases h : u i <;> simp [f,h]
  have right : μ.mass f (some true) = t*b := by
    rw [← q]
    apply Finset.sum_congr rfl
    intro i _
    cases h : u i
    · simp [f,h]
    simp [f,h,disjoint i h]
  have total : (∑ z, μ.mass f z) = 1 := by
    simpa [μ.p.sum_eq_one] using μ.group_on f Finset.univ (fun _ => Finset.mem_univ _) (fun _ => 1)
  simp only [Fintype.sum_option,Fintype.sum_bool,left,right] at total
  have e : μ.mass f (some false) = 1-t*(a+b) := by linarith only [total]
  change μ.H f = _
  rw [Law.H_sum,Fintype.sum_option,Fintype.sum_bool,left,right,e,← scale_pair,pairEntropy,
    ← mul_add,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

private def weight (n : Noise) (k : Bool) := if k then 1-n.p else n.p

private theorem cond (h : rate x u false = 0 ∧ rate x u true = a) (k : Bool) :
    (conditional n x k).mass u true = weight n k * a := by
  rw [mass_true]
  cases k <;> simp [Local.chance,mix,h.1,h.2,weight]

private theorem column (h : Tests x y u v w a c b) (j : J) :
    (conditional n x (y.bit j)).H (fun i => play u v w (i,j)) =
      if v j then binEntropy (weight n (y.bit j)*a)
      else binEntropy (weight n (y.bit j)*(a+b)) + weight n (y.bit j)*pairEntropy a b := by
  let μ := conditional n x (y.bit j)
  cases e : v j
  · simp only [Bool.false_eq_true,↓reduceIte]
    refine Eq.trans (μ.H_congr ?_) (distinguish μ h.disjoint
      (cond n h.early _) (cond n h.late _))
    intro i k
    cases t : u i <;> cases g : u k <;> simp [play,e,t,g]
  simp only [↓reduceIte]
  rw [← cond n h.early,← Law.H_binary]
  apply Law.H_congr
  intro i k
  cases t : u i <;> cases g : u k <;> simp [play,e,t,g]

private theorem by_cases_sum (y : Axis J) (v : J → Bool) (f g : Bool → ℝ) :
    (∑ j, y.marginal.p j * (if v j then f (y.bit j) else g (y.bit j))) =
      (rate y v false * f false + rate y v true * f true) / 2 +
      ((1-rate y v false) * g false + (1-rate y v true) * g true) / 2 := by
  rw [← rate_compl,← rate_compl y v true,← average,← average,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases v j <;> simp

theorem Tests.other (h : Tests x y u v w a c b) :
    (tableCosts n x y (play u v w)).2.1 =
      Priority.left n.p c (a+b) + surcharge n.p a c b := by
  rw [cost_flip,rows]
  simp only [Function.comp_apply,Prod.swap_prod_mk,column n h]
  rw [by_cases_sum y v (fun k => binEntropy (weight n k*a))
    (fun k => binEntropy (weight n k*(a+b)) + weight n k*pairEntropy a b),
    h.middle.1,h.middle.2]
  simp only [weight,↓reduceIte,Bool.false_eq_true,Priority.left,surcharge]
  ring

def costs (n : Noise) (a c b : ℝ) :=
  (Priority.left n.p a c, Priority.left n.p c (a+b) + surcharge n.p a c b, joint n.p c (a+b))

/-- The first and last marks together count as a single mark in
the residual. Only the singleton costs depend on the split. -/
theorem Tests.prices (h : Tests x y u v w a c b) :
    tableCosts n x y (play u v w) = costs n a c b := by
  have f := first u v w n x y
  rw [h.early.1,h.early.2,h.middle.1,h.middle.2,follow_pure] at f
  have g := h.other n
  simp only [tableCosts] at f g ⊢
  rw [f,g,h.entropy n,cancellation]
  rfl

/-- Two disjoint mask events on the starting side and one on the
other side are sufficient, with no extra randomness. -/
theorem available {U V : Type} [Fintype U] [Fintype V]
    {μ : Law U} {ν : Law V} {f g : U → Bool}
    (d : ∀ i, f i = true → g i = false) (e : μ.mass f true = a)
    (m : Weak.HasEvent ν c) (l : μ.mass g true = b) :
    costs n a c b ∈ (protocol 3).available n μ ν := by
  obtain ⟨j,q⟩ := m
  let u := fun k : Bool × U => k.1 && f k.2
  let v := fun k : Bool × V => k.1 && j k.2
  let w := fun k : Bool × U => k.1 && g k.2
  have h : Tests (Axis.ofMask μ) (Axis.ofMask ν) u v w a c b := by
    have rates {K : Type} [Fintype K] (ρ : Law K) (r : K → Bool) :
        rate (Axis.ofMask ρ) (fun k => k.1 && r k.2) false = 0 ∧
        rate (Axis.ofMask ρ) (fun k => k.1 && r k.2) true = ρ.mass r true := by
      constructor
      · simp [rate_ofMask,onBit,Law.mass]
      simp only [rate_ofMask,onBit,Bool.true_and]
    refine ⟨?_,e ▸ rates μ f,q ▸ rates ν j,l ▸ rates μ g⟩
    rintro ⟨k,i⟩
    simp only [u,w,Bool.and_eq_true]
    exact fun h => by simp [d i h.2]
  rw [← h.prices n]
  exact (protocol 3).sent n μ ν _ ⟨_,_,three u v w,fun _ _ => Iff.rfl⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.Alternating
