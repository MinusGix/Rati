/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockFace

/-!
# The binary block formula and a symmetric three-bit optimizer
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

/-- Flip the common bit at this rate on agreement and use a fair bit
on disagreement. -/
def agreementFlip (p : ℝ) := p / (2*(1-p))

/-- Limiting excess in nats per pair. -/
def binaryRate (p : ℝ) :=
  binEntropy p - ((1-p)*binEntropy (agreementFlip p) + p*log 2)

abbrev Triple := Σ _ : Bool, Bool × Bool

def source (w : Triple) := w.2
def label (w : Triple) := w.1

variable (n : Noise)

/-- Choose a fair distinguished bit and use its extremal posterior. -/
def triple : Law Triple := (uniform Bool).compound (raised n)

theorem triple_push : (triple n).Push (square n) source := by
  rintro ⟨i,j⟩
  rw [triple,Law.compound_mass]
  have f (b) : (raised n b).mass (fun a => source ⟨b,a⟩) (i,j) = spike n b (i,j) :=
    (raised n b).push_id _
  change _ = cell n i j
  rw [ProbDist.expect,Fintype.sum_bool,f,f]
  cases i <;> cases j <;> norm_num [uniform,ProbDist.uniform_apply,spike,cell] <;> ring

theorem triple_extremal : Extremal n (triple n) source label := by
  intro a
  refine ⟨a.1,?_⟩
  have h := (uniform Bool).posterior_compound (raised n) (triple n) source label
    (triple n).push_id (fun _ _ => Iff.rfl) a
  exact h.trans (funext (raised n a.1).push_id)

theorem label_entropy : (triple n).H label = log 2 := by
  have m : (triple n).mass label true = 1/2 := by
    rw [show (triple n).mass label true = (uniform Bool).p true from
      (uniform Bool).compound_fst (raised n) _]
    norm_num [uniform,ProbDist.uniform_apply]
  rw [Law.H_binary,m,one_div,binEntropy_two_inv]

/-- Posterior of the auxiliary bit on the original four outcomes. -/
def announce (w : Bool × Bool) : ℝ := if w.1 = w.2 then
  if w.1 then 1 - agreementFlip n.p else agreementFlip n.p
  else 1/2

theorem label_mass (w : Bool × Bool) :
    (triple n).mass (fun a => (label a,source a)) (true,w) =
      (triple n).mass source w * announce n w := by
  have swap : (triple n).mass (fun a => (label a,source a)) (true,w) =
      (triple n).mass (fun a => (source a,label a)) (w,true) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : label a = true <;> by_cases e : source a = w <;> simp [h,e]
  have m : (triple n).mass (fun a => (source a,label a)) (w,true) =
      (uniform Bool).p true * spike n true w :=
    ((uniform Bool).compound_pair (raised n) source w true).trans
      (congrArg ((uniform Bool).p true * ·) ((raised n true).push_id w))
  rw [swap,m,triple_push n w]
  change _ = cell n w.1 w.2 * _
  have p : 0 < 1 - n.p := by linarith only [n.small]
  rcases w with ⟨_|_,_|_⟩ <;>
    norm_num [uniform,ProbDist.uniform_apply,spike,cell,announce,agreementFlip] <;>
    field_simp
  ring

theorem label_hidden :
    (triple n).given label source = (1-n.p)*binEntropy (agreementFlip n.p) + n.p*log 2 := by
  rw [Law.given_binary _ _ _ _ (label_mass n),Fintype.sum_prod_type]
  have h (u) : (triple n).mass source u = cell n u.1 u.2 := triple_push n u
  simp only [Fintype.sum_bool,h]
  simp [cell,announce,binEntropy_one_sub,one_div,binEntropy_two_inv]
  ring

theorem triple_cost :
    tension (triple n) (fun i => read i ∘ source) label = binaryRate n.p := by
  let x := fun i => read i ∘ source
  have side (i) := (triple_extremal n).private_entropy i
  have m : (triple n).H (x false) = log 2 :=
    ((triple_push n).H (read false)).trans (fair n false)
  have eq : tension (triple n) x label = help (triple n) x label false := by
    rw [tension,help_square (triple_push n),help_square (triple_push n),residualInfo]
    change max (max _ _) (_ + _ - (triple n).given source label) = _
    simp only [x,side,max_self]
  rw [eq,help,hiddenEntropy,show reports x = source from rfl,label_hidden,binaryRate]
  have k := (triple n).given_swap label (x false)
  linarith only [k,side false,m,label_entropy n]

theorem exposed_eq : exposed n = binaryRate n.p :=
  ((tension_exposed (triple_push n) label).2.mpr (triple_extremal n)).symm.trans (triple_cost n)

/-- Every auxiliary law is covered, including arbitrary finite
extensions of the original four cells. -/
theorem optimum_iff {E B : Type} [Fintype E] {μ : Law E} {z : E → Bool × Bool}
    (push : μ.Push (square n) z) (q : E → B) :
    let cost := tension μ (fun i => read i ∘ z) q
    binaryRate n.p ≤ cost ∧ (cost = binaryRate n.p ↔ Extremal n μ z q) := by
  rw [← exposed_eq n]
  exact tension_exposed push q

theorem rate_eq : singleRate (square n) read = binaryRate n.p := by
  refine le_antisymm ((singleRate_le read (triple_push n) label).trans_eq (triple_cost n)) ?_
  obtain ⟨F,_,ν,p,q,_,push,eq⟩ := singleRate_attained read (square n)
  exact (optimum_iff n push q).1.trans_eq eq

open Filter Topology in
theorem binary_limit :
    Tendsto (fun k : ℕ => blockValue (square n) read k / k) atTop (𝓝 (binaryRate n.p)) := by
  rw [← rate_eq n]
  exact block_limit _ _

end Rati.Condensation.NoisyParity.Words
