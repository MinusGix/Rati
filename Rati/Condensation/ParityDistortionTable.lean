/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockRate
import Rati.Condensation.WordPrediction

/-!
# The posterior table at a prescribed bit error
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

/-- Two guesses, one for each bit. -/
def loss (z a : Bool × Bool) := (Law.miss z.1 a.1 + Law.miss z.2 a.2) / 2

/-- When both guesses are equal this is the probability of flipping
the common bit, conditional on agreement. -/
def flip (p t : ℝ) := (t-p/2)/(1-p)

/-- The branch on which one guess is enough. -/
def shared (p t : ℝ) := binEntropy t - ((1-p)*binEntropy (flip p t) + p*log 2)

/-- Least limiting excess per pair for a bound t on the average
of the two prediction errors. The intended range is t ≥ 0. -/
def cost (p t : ℝ) :=
  if p ≤ t then binaryRate p
  else if 2*t*(1-t) ≤ p then binEntropy p - binEntropy t
  else shared p t

theorem shared_self (n : Noise) : shared n.p n.p = binaryRate n.p := by
  have a : 0 < 1-n.p := by linarith only [n.small]
  have e : flip n.p n.p = agreementFlip n.p := by unfold flip agreementFlip; field_simp; ring
  rw [shared,e,binaryRate]

/-- The range where the errors in the two guesses are positively
correlated, even after fixing the common guess. -/
structure Interior where
  n : Noise
  t : Noise
  corr : n.p < 2*t.p*(1-t.p)

namespace Interior

variable (u : Interior)

def hi := 1-u.t.p-u.n.p/2
def lo := u.t.p-u.n.p/2
def cross := u.n.p/2

theorem cross_pos : 0 < u.cross := half_pos u.n.pos
theorem lo_pos : 0 < u.lo := by
  unfold lo
  nlinarith only [u.corr,sq_nonneg u.t.p]

theorem hi_pos : 0 < u.hi := by
  unfold hi
  linarith only [u.t.small,u.n.small]

theorem total : u.hi + u.lo + 2*u.cross = 1 := by
  unfold hi lo cross
  ring

theorem low_side : u.lo + u.cross = u.t.p := by
  unfold lo cross
  ring

theorem high_side : u.hi + u.cross = 1-u.t.p := by
  unfold hi cross
  ring

theorem positive : u.cross^2 < u.lo*u.hi := by
  unfold hi lo cross
  linarith only [u.corr]

/-- The diagonal cells differ by 1-2t. The off-diagonal cells each
have the same mass as in the original source. -/
def entry (b : Bool) (z : Bool × Bool) :=
  if z.1 = z.2 then (if z.1 = b then u.hi else u.lo) else u.cross

theorem entry_pos (b : Bool) (z : Bool × Bool) : 0 < u.entry b z := by
  unfold entry
  split_ifs
  exacts [u.hi_pos,u.lo_pos,u.cross_pos]

def table (b : Bool) : Law (Bool × Bool) where
  p := {
    prob := u.entry b
    nonneg := fun z => (u.entry_pos b z).le
    sum_eq_one := by
      cases b <;> norm_num [entry,Fintype.sum_prod_type] <;> linarith only [u.total] }
  pos := u.entry_pos b

theorem sides (b i j : Bool) : (u.table b).mass (read i) j = side u.t b j := by
  cases b <;> cases i <;> cases j <;>
    norm_num [Law.mass,table,entry,read,side,Fintype.sum_prod_type] <;>
      linarith only [u.low_side,u.high_side]

theorem side_entropy (b i : Bool) : (u.table b).H (read i) = binEntropy u.t.p := by
  rw [Law.H_binary,u.sides]
  cases b <;> simp [side,binEntropy_one_sub]

def trial : Law Triple := (uniform Bool).compound u.table

theorem push : u.trial.Push (square u.n) source := by
  rintro ⟨i,j⟩
  rw [trial,Law.compound_mass]
  have e (b) : (u.table b).mass (fun z => source ⟨b,z⟩) (i,j) = u.entry b (i,j) :=
    (u.table b).push_id _
  change _ = cell u.n i j
  rw [ProbDist.expect,Fintype.sum_bool,e,e]
  cases i <;> cases j <;>
    norm_num [uniform,ProbDist.uniform_apply,entry,hi,lo,cross,cell] <;> ring

theorem private_entropy (i : Bool) :
    u.trial.given (read i ∘ source) label = binEntropy u.t.p := by
  change ((uniform Bool).compound u.table).given (read i ∘ source) Sigma.fst = _
  rw [Law.compound_given]
  exact ((uniform Bool).p.expect_congr (fun b => u.side_entropy b i)).trans
    ((uniform Bool).p.expect_const _)

theorem prediction :
    u.trial.p.expect (fun a => loss (source a) (label a,label a)) = u.t.p := by
  rw [trial,Law.compound_expect]
  have eq (b) : (u.table b).p.expect (fun z => loss z (b,b)) = u.t.p := by
    cases b <;>
      norm_num [loss,Law.miss,ProbDist.expect,table,entry,Fintype.sum_prod_type] <;>
        linarith only [u.low_side]
  exact ((uniform Bool).p.expect_congr eq).trans ((uniform Bool).p.expect_const _)

/-- The reverse channel only needs two probabilities. -/
def announce (w : Bool × Bool) : ℝ := if w.1 = w.2 then
  if w.1 then 1 - flip u.n.p u.t.p else flip u.n.p u.t.p
  else 1/2

theorem label_mass (w : Bool × Bool) :
    u.trial.mass (fun a => (label a,source a)) (true,w) =
      u.trial.mass source w * u.announce w := by
  have e : u.trial.mass (fun a => (label a,source a)) (true,w) =
      u.trial.mass (fun a => (source a,label a)) (w,true) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : label a = true <;> by_cases l : source a = w <;> simp [h,l]
  have m : u.trial.mass (fun a => (source a,label a)) (w,true) =
      (uniform Bool).p true * u.entry true w :=
    ((uniform Bool).compound_pair u.table source w true).trans
      (congrArg ((uniform Bool).p true * ·) ((u.table true).push_id w))
  rw [e,m,u.push w]
  change _ = cell u.n w.1 w.2 * _
  have p : 0 < 1 - u.n.p := by linarith only [u.n.small]
  rcases w with ⟨_|_,_|_⟩ <;>
    norm_num [uniform,ProbDist.uniform_apply,entry,hi,lo,cross,cell,announce,flip] <;>
    field_simp
  ring

theorem label_hidden :
    u.trial.given label source =
      (1-u.n.p)*binEntropy (flip u.n.p u.t.p) + u.n.p*log 2 := by
  rw [Law.given_binary _ _ _ _ u.label_mass,Fintype.sum_prod_type]
  have h (w) : u.trial.mass source w = cell u.n w.1 w.2 := u.push w
  simp only [Fintype.sum_bool,h]
  simp [cell,announce,binEntropy_one_sub,one_div,binEntropy_two_inv]
  ring

theorem joint :
    u.trial.given source label = binEntropy u.t.p + binEntropy u.n.p - shared u.n.p u.t.p := by
  have e : u.trial.H label = log 2 := by
    rw [Law.H_binary,show u.trial.mass label true = (uniform Bool).p true from
      (uniform Bool).compound_fst u.table _]
    norm_num [uniform,ProbDist.uniform_apply]
    rw [one_div,binEntropy_two_inv]
  have f : u.trial.H source = log 2 + binEntropy u.n.p :=
    (u.push.H id).trans (pair_entropy u.n)
  unfold shared
  linarith only [u.trial.given_swap label source,u.label_hidden,e,f]

theorem trial_cost (le : u.t.p ≤ u.n.p) :
    tension u.trial (fun i => read i ∘ source) label = shared u.n.p u.t.p := by
  have small := binEntropy_strictMonoOn.monotoneOn
    (show u.t.p ∈ Icc (0:ℝ) (2⁻¹) from ⟨u.t.pos.le,by linarith only [u.t.small]⟩)
    (show u.n.p ∈ Icc (0:ℝ) (2⁻¹) from ⟨u.n.pos.le,by linarith only [u.n.small]⟩) le
  rw [tension,help_square u.push,help_square u.push,residualInfo,
    show reports (fun i => read i ∘ source) = source from rfl,u.private_entropy,
    u.private_entropy,u.joint,max_self,max_eq_left (by linarith only [small])]
  ring

end Interior

end Rati.Condensation.NoisyParity.Words.Distortion
