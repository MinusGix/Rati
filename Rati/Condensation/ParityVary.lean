/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ChangePrior
import Rati.Condensation.ParityDisclosure
import Rati.Condensation.ParityRecognition

/-!
# Moving the noise while keeping the conditional reports fixed

Change only the probability of disagreement. Each of the original
reports remains locally decodable, with the same marginal law.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Experiment
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
variable (e : Experiment n μ x b)

def flip (z : Bool × Bool) := decide (z.1 ≠ z.2)

def flips (n : Noise) := coin n.p n.pos (by linarith only [n.small])

theorem flip_push (n : Noise) : (square n).Push (flips n) flip := by
  rintro (_|_) <;> norm_num [mass,flip,flips,square,cell,coin,Fintype.sum_prod_type,
    Fintype.sum_bool]; ring

include e

theorem observed_flip : μ.Push (flips n) (flip ∘ b) :=
  e.push.comp (flip_push n)

/-- Preserve the full law of worlds conditional on the disagreement bit. -/
def vary (m : Noise) := e.observed_flip.replace (flips m)

omit e in
theorem flip_law (n : Noise) (a c : Bool) :
    (flips n).p (decide (a ≠ c)) = 2 * cell n a c := by
  cases a <;> cases c <;> norm_num [flips,coin,cell] <;> ring

theorem vary_pair (m : Noise) (i : Bool) (w v : E) :
    (e.vary m).mass (fun z => (x i z,x (!i) z)) (x i w,x (!i) v) =
      μ.mass (x i) (x i w) * μ.mass (x (!i)) (x (!i) v) *
        (4 * cell m (Words.read i (b w)) (Words.read (!i) (b v))) := by
  let l := Words.read i (b w)
  let r := Words.read (!i) (b v)
  have agree (z) (p : (x i z,x (!i) z) = (x i w,x (!i) v)) :
      (flip ∘ b) z = decide (l ≠ r) := by
    have a : Words.read i (b z) = l := e.reads i (Prod.mk.inj p).1
    have c : Words.read (!i) (b z) = r := e.reads (!i) (Prod.mk.inj p).2
    rw [← a,← c]
    cases i <;> simp [flip,Words.read,ne_comm]
  have h := orient_ratio e.ratio i w v
  have p := mul_pos (μ.mass_pos (x i) w) (μ.mass_pos (x (!i)) v)
  rw [likelihood,div_eq_iff p.ne'] at h
  rw [vary,Push.replace_mass _ _ _ _ _ agree,h,flip_law,flip_law]
  have pos : 0 < cell n l r := (square n).pos (l,r)
  change 4 * cell n l r * _ * (2 * cell m l r / (2 * cell n l r)) = _ * (4 * cell m l r)
  field_simp

omit e in
private theorem total_mass [DecidableEq X] (ν : Law E) (f g : E → X) (a : X) :
    ν.mass f a = ∑ j ∈ Finset.univ.image g, ν.mass (fun w => (f w,g w)) (a,j) := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (g w)]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]
  exact fun no => (no (Finset.mem_image_of_mem _ (Finset.mem_univ w))).elim

theorem vary_marginal (m : Noise) (i : Bool) (w : E) :
    (e.vary m).mass (x i) (x i w) = μ.mass (x i) (x i w) := by
  classical
  let l := Words.read i (b w)
  let bit := Function.extend (x (!i)) (Words.read (!i) ∘ b) (fun _ => false)
  have hit (z) : bit (x (!i) z) = Words.read (!i) (b z) :=
    congrFun ((e.reads (!i)).extend_comp _) z
  have h : (∑ j ∈ Finset.univ.image (x (!i)),
      μ.mass (x (!i)) j * (4 * cell m l (bit j))) = 1 := by
    rw [μ.group (x (!i)) (fun j => 4 * cell m l (bit j))]
    simp only [hit]
    refine (e.push.expect (fun z => 4 * cell m l (Words.read (!i) z))).trans ?_
    cases i <;> cases l <;> norm_num [square,cell,Words.read,Fintype.sum_prod_type,
      Fintype.sum_bool] <;> ring
  rw [total_mass _ _ (x (!i))]
  refine Eq.trans ?_ ((congrArg (μ.mass (x i) (x i w) * ·) h).trans (mul_one _))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
  rw [e.vary_pair,hit,mul_assoc]

theorem varying (m : Noise) : Experiment m (e.vary m) x b := by
  apply (experiment_iff_likelihood e.reads).mpr
  intro w v
  rw [likelihood,e.vary_marginal,e.vary_marginal,
    div_eq_iff (mul_pos (μ.mass_pos _ _) (μ.mass_pos _ _)).ne',mul_comm]
  exact e.vary_pair m false w v

/-- Even the entire world sample is Blackwell equivalent to the
disagreement sample when the data vary only through this parameter. -/
theorem equivalent (N : ℕ) :
    let full := (e.observed_flip.family flips).iid N
    let reduced := (⟨fun m => (flips m).p⟩ : Channel Noise Bool ℝ).iid N
    full.BlackwellDominates reduced ∧ reduced.BlackwellDominates full := by
  dsimp only
  rw [Push.family_iid]
  exact (e.observed_flip.iid N).equivalent (fun m => (flips m).iid N)

end Rati.Condensation.NoisyParity.Refined.Experiment
