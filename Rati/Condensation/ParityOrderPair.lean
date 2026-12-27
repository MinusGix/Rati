/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderRoot
import Rati.Condensation.PairEntropy

/-!
# Exact views on pairs of positions already cost square-root overhead

The disagreement indicator has the same law at both extremal
posteriors as under the source. Its covariance with the log
likelihood is nonzero. This supplies the shared statistic.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Marginal

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}
    {D Y : Type} [Fintype S] [Fintype D] {K : Channel State D ℝ}
    {h : ν.Push ((square p).iid n) z} {d : F → Fin n → D} {y : Bool → F → Y}

def countScore (x : State) := p.p - if x.1 = x.2 then 0 else 1

def scoreVariance := p.p * (1 - p.p)

theorem scoreVariance_pos : 0 < scoreVariance p :=
  mul_pos p.pos (by linarith only [p.small])

theorem common_pos : 0 < common p := by
  rw [← raised_mean p false,mean_law]
  have c : AbsCont (raised p false).p (square p).p := fun i _ => ((square p).pos i).ne'
  refine lt_of_le_of_ne (klDiv_nonneg c) (Ne.symm fun h => ?_)
  have e := congrArg (fun q : ProbDist State ℝ => q (true,true)) ((klDiv_eq_zero_iff c).mp h)
  simp [raised,spike,square,cell] at e
  linarith only [e,p.small]

def varLog (i : Bool) :=
  (raised p i).p.expect (fun x => (log ((raised p i).p x / (square p).p x) - common p)^2)

def boundLog := max (varLog p false) (varLog p true)

theorem count_stats (ρ : Law State)
    (d : ρ.p (true, false) + ρ.p (false, true) = p.p) :
    ρ.p.expect (countScore p) = 0 ∧ ρ.p.expect (fun x => countScore p x ^ 2) = scoreVariance p := by
  have a := ρ.p.sum_eq_one
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at a
  simp [ProbDist.expect,countScore,scoreVariance,Fintype.sum_prod_type]
  constructor <;> linarith only [a,d,congrArg (p.p * ·) a,congrArg (p.p^2 * ·) a,
    congrArg (p.p * ·) d]

theorem counts (i : Bool) :
    PairScore (square p) (raised p i) (countScore p) (common p) (scoreVariance p)
      (boundLog p) (p.p * common p) := by
  have h : (raised p i).p (true, false) + (raised p i).p (false, true) = p.p := by
    cases i <;> simp [raised,spike]
  obtain ⟨v,w⟩ := count_stats p (raised p i) h
  have y : klDiv (raised p i).p (square p).p = common p :=
    (mean_law _ _).symm.trans (raised_mean p i)
  refine ⟨y,v,w,?_,?_⟩
  · cases i
    · exact le_max_left _ _
    exact le_max_right _ _
  let f := fun x => log ((raised p i).p x / (square p).p x)
  have j (x) : countScore p x * (f x - common p) =
      p.p * f x - countScore p x * common p := by
    by_cases e : x.1 = x.2
    · rw [countScore,ite_eq_left e]
      ring
    have a : (raised p i).p x = (square p).p x := by
      change spike p i x = cell p x.1 x.2
      have u : x ≠ (i,i) := fun t => e (by rw [t])
      rw [spike,ite_eq_right u,cell,ite_eq_right e]
    have l : f x = 0 := by unfold f; rw [a,div_self ((square p).pos _).ne',log_one]
    rw [l]; ring
  change (raised p i).p.expect (fun x => countScore p x * (f x - common p)) = _
  have e : (raised p i).p.expect f = common p := y
  simp only [j,ProbDist.expect_sub,ProbDist.expect_const_mul,ProbDist.expect_mul_const,e,v,
    zero_mul,sub_zero]

def pairExtra :=
  pairGain (2 / p.p) (scoreVariance p) (boundLog p) (p.p * common p)

theorem pairExtra_pos : 0 < pairExtra p := pairGain_pos _ _ _ (scoreVariance_pos p)

omit [Fintype S] in
theorem two_entropy (h : ν.Push ((square p).iid n) z)
    (a : Local.Independent ν z s r) (e : ∀ i, Extremal p ν (fresh z i) s)
    (l : 2 ≤ r) (t : r ≤ n) :
    n * common p + pairExtra p * √n ≤ ν.H s := by
  obtain ⟨u,y⟩ := count_stats p (square p) (by simp [square,cell])
  have c : ∀ x, 1 ≤ 2 / p.p * (square p).p x := by
    rintro ⟨i,j⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ p.pos]
    change _ ≤ 2 * cell p i j
    unfold cell
    split <;> linarith only [p.small]
  refine a.pair_entropy l t h (div_nonneg zero_le_two p.pos.le) c u y (scoreVariance_pos p)
    (mul_pos p.pos (common_pos p)) ?_
  intro v i
  obtain ⟨j,m⟩ := e i v
  exact ⟨raised p j,m,counts p j⟩

def twoSlope := (2 * price p - 1) * pairExtra p / (2 * price p)

theorem twoSlope_pos : 0 < twoSlope p :=
  div_pos (mul_pos (coeff_pos p) (pairExtra_pos p)) (mul_pos zero_lt_two (price_pos p))

theorem two_bound (e : K.decisions = (bitChannel p).decisions)
    (a : h.ExactViews s d K r) (u : 2 ≤ r) (b : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    n * binaryRate p.p + twoSlope p * √n ≤ objective ν y s := by
  have l : 1 ≤ r := by omega
  have v := two_entropy p h (a.independent l) (local_extremal p l a e) u b
  have w := (bills p h f g s).2
  have j := total_nonneg p (ν := ν) (z := z) (s := s)
  rw [add_comm,← le_sub_iff_add_le,twoSlope,div_mul_eq_mul_div]
  apply (div_le_iff₀' (mul_pos zero_lt_two (price_pos p))).mpr
  linarith only [j,w,mul_le_mul_of_nonneg_left v (coeff_pos p).le]

end Rati.Condensation.NoisyParity.Words.Order
