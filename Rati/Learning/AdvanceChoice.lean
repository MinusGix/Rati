/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.CoordinateBit

/-!
# Choosing a rule before the payoff table is known

The draw is independent of the task. The observer knows the drawn
rule when making a decision. Payoffs can already include optimization
over that final decision.
-/

noncomputable section
namespace Rati.Learning.Choice

open Set

variable {I : Type*} [Fintype I] {S : Set I} {T : Set (I → ℝ)} {x y : I} {a b ε : ℝ}

/-- The lottery uses allowed rules and comes within ε of the best
rule one could choose after learning the task. -/
def Guarantees (S : Set I) (T : Set (I → ℝ)) (P : ProbDist I ℝ) (ε : ℝ) :=
  (∀ i, i ∉ S → P i = 0) ∧ ∀ u ∈ T, ∀ i ∈ S, u i ≤ P.expect u + ε

/-- A menu reduces to two competing rules if x can replace every
rule except y and each beats the other on some task. The two
directed losses a and b need not be equal. -/
structure Pair (S : Set I) (T : Set (I → ℝ)) (x y : I) (a b : ℝ) : Prop where
  first : x ∈ S
  second : y ∈ S
  distinct : x ≠ y
  replaces : ∀ u ∈ T, ∀ i ∈ S, i ≠ y → u i ≤ u x
  lossX : IsGreatest ((fun u : I → ℝ => u y - u x) '' T) a
  lossY : IsGreatest ((fun u : I → ℝ => u x - u y) '' T) b
  posX : 0 < a
  posY : 0 < b

/-- Probability assigned to the second rule. -/
def share (a b : ℝ) := a / (a+b)

/-- The same functional as the binary uncertainty in coordinate recovery. -/
def risk (a b : ℝ) := Coordinate.uncertainty (fun i => if i then b else a)

theorem risk_eq (a b : ℝ) : risk a b = a*b/(a+b) := rfl

/-- A lottery saves at most half the smaller loss. It saves exactly
half precisely when the two losses coincide and the draw is fair. -/
theorem half (p : 0 < a) (h : a ≤ b) : a/2 ≤ risk a b ∧ share a b ≤ 1/2 ∧
    (risk a b = a/2 ↔ a = b) ∧ (share a b = 1/2 ↔ a = b) := by
  have d := add_pos p (p.trans_le h)
  have le : share a b ≤ 1/2 := (div_le_iff₀ d).mpr (by linarith only [h])
  have e : share a b = 1/2 ↔ a = b := by
    rw [share,div_eq_iff d.ne']
    constructor <;> intro u <;> linarith only [u]
  have r : risk a b = (1-share a b)*a := by
    rw [risk_eq,share]
    field_simp
    ring
  rw [r]
  refine ⟨?_,le,?_,e⟩
  · nlinarith only [mul_le_mul_of_nonneg_right le p.le]
  rw [← e]
  constructor
  · intro f
    have q : (1-share a b)*a = 1/2*a := by linarith only [f]
    linarith only [mul_right_cancel₀ p.ne' q]
  intro f
  rw [f]
  ring

variable (g : Pair S T x y a b)
namespace Pair
include g

omit [Fintype I] in
theorem share_mem : share a b ∈ Ioo (0 : ℝ) 1 := by
  have r := add_pos g.posX g.posY
  exact ⟨div_pos g.posX r,(div_lt_one r).mpr (lt_add_of_pos_right _ g.posY)⟩

omit [Fintype I] in
theorem balance :
    (1-share a b)*a = risk a b ∧ share a b*b = risk a b := by
  have r := add_pos g.posX g.posY
  rw [risk_eq,share]
  constructor <;> field_simp
  ring

omit [Fintype I] in
theorem improves : 0 < risk a b ∧ risk a b < min a b := by
  have u := g.share_mem
  rw [← g.balance.1]
  refine ⟨mul_pos (sub_pos.mpr u.2) g.posX,
    lt_min (mul_lt_of_lt_one_left g.posX (sub_lt_self 1 u.1)) ?_⟩
  rw [g.balance.1,← g.balance.2]
  exact mul_lt_of_lt_one_left g.posY u.2


/-- Replacing every rule other than y by x cannot decrease payoff. -/
theorem replace {P : ProbDist I ℝ} (p : ∀ i, i ∉ S → P i = 0) {u : I → ℝ} (h : u ∈ T) :
    P.expect u ≤ (1-P y)*u x + P y*u y ∧
    ((1-P y)*u x + P y*u y ≤ P.expect u → ∀ i, i ≠ y → P i ≠ 0 → u i = u x) := by
  classical
  let v (i : I) := u x + if i = y then u y - u x else 0
  have e : P.expect v = (1-P y)*u x + P y*u y := by
    unfold v
    rw [ProbDist.expect_add,ProbDist.expect_const]
    simp [ProbDist.expect,mul_ite]
    ring
  have f (i) (w : P i ≠ 0) : i ∈ S := by
    by_contra k
    exact w (p i k)
  have k (i) (_ : i ∈ Finset.univ) : P i * u i ≤ P i * v i := by
    by_cases a : P i = 0
    · rw [a,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg _)
    by_cases z : i = y
    · subst i
      simp [v]
    simpa [v,z] using g.replaces u h i (f i a) z
  rw [← e]
  refine ⟨Finset.sum_le_sum k,fun lower i ne d => ?_⟩
  have eq := Finset.sum_eq_sum_iff_of_le k |>.mp ((Finset.sum_le_sum k).antisymm lower)
  have z := mul_left_cancel₀ d (eq i (Finset.mem_univ i))
  simpa [v,ne] using z

variable {P : ProbDist I ℝ}

theorem lower (r : Guarantees S T P ε) :
    (1-P y) * a ≤ ε ∧ P y * b ≤ ε := by
  obtain ⟨u,f,e⟩ := g.lossX.1
  obtain ⟨v,h,d⟩ := g.lossY.1
  constructor
  · rw [← e]
    dsimp only
    linarith only [r.2 u f _ g.second,(g.replace r.1 f).1]
  rw [← d]
  dsimp only
  linarith only [r.2 v h _ g.first,(g.replace r.1 h).1]

end Pair

/-- When one rule is best at every task, zero regret is possible
exactly for lotteries supported on equally good rules. -/
theorem zero_iff (g : x ∈ S) (top : ∀ u ∈ T, ∀ i ∈ S, u i ≤ u x) (P : ProbDist I ℝ) :
    Guarantees S T P 0 ↔ ∀ i, P i ≠ 0 → i ∈ S ∧ ∀ u ∈ T, u i = u x := by
  constructor
  · rintro ⟨h,t⟩ i d
    have p (j) (a : P j ≠ 0) : j ∈ S := by
      by_contra b
      exact a (h j b)
    refine ⟨p i d,fun u b => ?_⟩
    have k (j) (_ : j ∈ Finset.univ) : P j * u j ≤ P j * u x := by
      by_cases a : P j = 0
      · rw [a,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (top u b j (p j a)) (P.nonneg j)
    have r : P.expect (fun _ => u x) ≤ P.expect u := by
      simpa only [ProbDist.expect_const,add_zero] using t u b x g
    have eq := (Finset.sum_eq_sum_iff_of_le k).mp ((Finset.sum_le_sum k).antisymm r)
    exact mul_left_cancel₀ d (eq i (Finset.mem_univ i))
  intro h
  refine ⟨fun i n => by by_contra a; exact n (h i a).1,fun u b i p => ?_⟩
  have e : P.expect u = P.expect (fun _ => u x) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases a : P j = 0
    · simp [a]
    rw [(h j a).2 u b]
  rw [e,ProbDist.expect_const,add_zero]
  exact top u b i p

end Rati.Learning.Choice
