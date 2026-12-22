/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Rati.Learning.Channel

/-!
# What an objection can do

Someone wants a thing to exist and someone else wants it not to. Two questions are separate.

* If the agent is unsure whether we object, how should it weigh a strong objection it finds
  unlikely? A small fixed weight on the worst credible objection blocks horrors and lets mild
  dislikes pass, even when the agent is certain that nobody objects.
* If people really do object, what is their objection worth against others? It is worth what they
  would give up from their own share, so its price has a limit without any added rule.

What a bargain does with someone who dislikes everything depends on what happens if there is no
deal. See `docs/OBJECTIONS.md`.
-/

namespace Rati.Irrationality.Objections

open Rati.Learning Rati.Math Finset

/-! ### Unsure whether anyone objects -/

section Caution

variable {K : Type*} [Fintype K] [Nonempty K]

/-- How good it is to make something, compared with not making it. `change k` is its value by
picture `k` of what people want, `p` is the agent's credence, and a fixed weight `ε` is put on
the picture that objects most. -/
noncomputable def cautious (p : ProbDist K ℝ) (ε : ℝ) (change : K → ℝ) : ℝ :=
  (1 - ε) * p.expect change + ε * finMin change

/-- **Horrors are blocked at any credence.** No picture gains more than `g`, and some picture
objects by more than `(1 - ε) / ε * g`. The thing is not worth making, even if the agent gives
that picture no credence at all. -/
theorem horror_blocked (p : ProbDist K ℝ) {ε g h : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {change : K → ℝ} (hg : ∀ k, change k ≤ g) {k : K} (hk : change k ≤ -h)
    (hh : (1 - ε) * g < ε * h) : cautious p ε change < 0 := by
  have h1 : p.expect change ≤ g := by
    calc p.expect change ≤ ∑ k, p k * g :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hg k) (p.nonneg k)
      _ = g := by rw [← sum_mul, p.sum_eq_one, one_mul]
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hε1)
  have h3 := mul_le_mul_of_nonneg_left ((finMin_le change k).trans hk) hε
  unfold cautious
  linarith

/-- **Mild dislikes pass.** If the expected gain is at least `g` and nobody objects by more than
`(1 - ε) / ε * g`, the thing is worth making. -/
theorem mild_passes (p : ProbDist K ℝ) {ε g h : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {change : K → ℝ} (hg : g ≤ p.expect change) (hk : ∀ k, -h ≤ change k)
    (hh : ε * h ≤ (1 - ε) * g) : 0 ≤ cautious p ε change := by
  have h2 := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hε1)
  have h3 := mul_le_mul_of_nonneg_left (le_finMin_iff.mpr hk) hε
  unfold cautious
  linarith

/-- **Pure worst case needs unanimity.** With all weight on the worst picture, a thing is made
only if every picture approves. One that dislikes everything stops everything. -/
theorem worst_case_needs_unanimity (p : ProbDist K ℝ) (change : K → ℝ) :
    0 ≤ cautious p 1 change ↔ ∀ k, 0 ≤ change k := by
  simp [cautious, le_finMin_iff]

end Caution

/-! ### What an objection is worth -/

section Price

/-- Someone with share `s` would lose `h` from the thing existing, on a logarithmic scale. This
is the most they would pay to prevent it. -/
noncomputable def price (s h : ℝ) : ℝ := s * (1 - Real.exp (-h))

/-- They prefer paying `p` to living with the thing exactly when `p` is at most the price. -/
theorem will_pay_iff {s h p : ℝ} (hs : 0 < s) (hp : p < s) :
    Real.log s - h ≤ Real.log (s - p) ↔ p ≤ price s h := by
  have e : Real.log s - h = Real.log (s * Real.exp (-h)) := by
    rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [e, Real.log_le_log_iff (mul_pos hs (Real.exp_pos _)) (by linarith)]
  unfold price
  constructor <;> intro h <;> linarith

/-- **No objection is worth more than one's own share**, however strong it is. -/
theorem price_lt_share {s : ℝ} (hs : 0 < s) (h : ℝ) : price s h < s := by
  unfold price
  nlinarith [mul_pos hs (Real.exp_pos (-h))]

/-- Someone with share `m`, who gains `g` from making the thing, prefers being paid `p` for not
making it exactly when `p` covers their gain. -/
theorem will_accept_iff {m g p : ℝ} (hm : 0 < m) (hp : 0 ≤ p) :
    Real.log m + g ≤ Real.log (m + p) ↔ m * (Real.exp g - 1) ≤ p := by
  have e : Real.log m + g = Real.log (m * Real.exp g) := by
    rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [e, Real.log_le_log_iff (mul_pos hm (Real.exp_pos _)) (by linarith)]
  constructor <;> intro h <;> linarith

variable {I : Type*} [Fintype I]

/-- **When objectors can buy it off.** Payments exist that suit the maker and every objector
exactly when the objectors' prices together cover the maker's gain. -/
theorem deal_iff {s h : I → ℝ} {m g : ℝ} (hs : ∀ i, 0 < s i) (hh : ∀ i, 0 ≤ h i) (hm : 0 < m) :
    (∃ p : I → ℝ, (∀ i, 0 ≤ p i ∧ p i < s i) ∧
        (∀ i, Real.log (s i) - h i ≤ Real.log (s i - p i)) ∧
        Real.log m + g ≤ Real.log (m + ∑ i, p i)) ↔
      m * (Real.exp g - 1) ≤ ∑ i, price (s i) (h i) := by
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    exact ((will_accept_iff hm (sum_nonneg fun i _ => (hp i).1)).mp h2).trans
      (sum_le_sum fun i _ => (will_pay_iff (hs i) (hp i).2).mp (h1 i))
  · intro h0
    have hp : ∀ i, 0 ≤ price (s i) (h i) := fun i =>
      mul_nonneg (hs i).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hh i])))
    refine ⟨fun i => price (s i) (h i), fun i => ⟨hp i, price_lt_share (hs i) _⟩,
      fun i => (will_pay_iff (hs i) (price_lt_share (hs i) _)).mpr le_rfl,
      (will_accept_iff hm (sum_nonneg fun i _ => hp i)).mpr h0⟩

/-- **Outbid.** If the maker's gain is worth more than everything the objectors have together, no
deal prevents it, however strongly they object and on whoever's behalf. -/
theorem outbid [Nonempty I] {s : I → ℝ} {m g : ℝ} (hs : ∀ i, 0 < s i)
    (hbig : ∑ i, s i ≤ m * (Real.exp g - 1)) (h : I → ℝ) :
    ∑ i, price (s i) (h i) < m * (Real.exp g - 1) :=
  (sum_lt_sum_of_nonempty univ_nonempty fun i _ => price_lt_share (hs i) (h i)).trans_le hbig

/-- **Splitting buys nothing.** Dividing a share among several parts of one mind, or several
minds, gives them no more influence than one holder of the whole share who objects as strongly
as the strongest of them. -/
theorem splitting_buys_nothing {s h : I → ℝ} {H : ℝ} (hs : ∀ i, 0 ≤ s i) (hH : ∀ i, h i ≤ H) :
    ∑ i, price (s i) (h i) ≤ price (∑ i, s i) H := by
  unfold price
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [hH i])) 1) (hs i)

end Price

/-! ### What happens without a deal -/

section Default

variable {I O : Type*}

/-- Everyone is at least as well off as under the default `d`. -/
def Acceptable (u : I → O → ℝ) (d o : O) : Prop := ∀ i, u i d ≤ u i o

/-- **An empty default is a veto.** Suppose nothing is made until all agree. Someone who prefers
that to everything else stops everything, whatever their share. -/
theorem empty_default_is_veto {u : I → O → ℝ} {d o : O} {i : I}
    (hi : ∀ o ≠ d, u i o < u i d) (h : Acceptable u d o) : o = d := by
  by_contra hne
  exact absurd (h i) (not_le.mpr (hi o hne))

/-- **With own shares as the default, the worst mind costs its share.** Without them, person `i`
would have had `s / (1 - r)`, where `r` is the share of the mind that dislikes everything. Every
acceptable deal leaves `i` with at least a fraction `1 - r` of that. -/
theorem worst_mind_costs_its_share {u : I → O → ℝ} {d o : O} {i : I} {s r : ℝ} (hs : 0 < s)
    (hr : r < 1) (hd : u i d = Real.log s) (h : Acceptable u d o) :
    Real.log (s / (1 - r)) + Real.log (1 - r) ≤ u i o := by
  have h1 : 0 < 1 - r := by linarith
  rw [← Real.log_mul (div_pos hs h1).ne' h1.ne', div_mul_cancel₀ _ h1.ne', ← hd]
  exact h i

variable [Fintype I]

/-- `o` is a Nash bargain with weights `β`: everyone gains over the default, and the weighted
product of gains is as large as possible. -/
def NashBest (u : I → O → ℝ) (β : I → ℝ) (d o : O) : Prop :=
  (∀ i, u i d < u i o) ∧ ∀ o', (∀ i, u i d < u i o') →
    ∑ i, β i * Real.log (u i o' - u i d) ≤ ∑ i, β i * Real.log (u i o - u i d)

/-- **Being louder does not pay.** Multiplying everything someone cares about by a constant, or
shifting it, leaves the bargain unchanged. -/
theorem louder_does_not_pay (u : I → O → ℝ) (β : I → ℝ) (d o : O) {c b : I → ℝ}
    (hc : ∀ i, 0 < c i) : NashBest (fun i o => c i * u i o + b i) β d o ↔ NashBest u β d o := by
  have hlt (o' : O) (i : I) : c i * u i d + b i < c i * u i o' + b i ↔ u i d < u i o' := by
    rw [add_lt_add_iff_right, mul_lt_mul_iff_right₀ (hc i)]
  have hsum {o' : O} (h : ∀ i, u i d < u i o') :
      ∑ i, β i * Real.log (c i * u i o' + b i - (c i * u i d + b i)) =
        ∑ i, β i * Real.log (c i) + ∑ i, β i * Real.log (u i o' - u i d) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show c i * u i o' + b i - (c i * u i d + b i) = c i * (u i o' - u i d) by ring,
      Real.log_mul (hc i).ne' (sub_pos.mpr (h i)).ne']
    ring
  unfold NashBest
  simp only [hlt]
  refine and_congr_right fun ho => forall_congr' fun o' => forall_congr' fun h => ?_
  rw [hsum h, hsum ho, add_le_add_iff_left]

/-- **In a sum, being louder always works.** One person who prefers `y` to `x` gets it by caring
more intensely, whatever everyone else wants. -/
theorem louder_wins_a_sum [DecidableEq I] (u : I → O → ℝ) {i : I} {x y : O} (h : u i x < u i y) :
    ∃ c > 0, ∑ j, (if j = i then c else 1) * u j x < ∑ j, (if j = i then c else 1) * u j y := by
  set A := ∑ j ∈ univ.erase i, u j x
  set B := ∑ j ∈ univ.erase i, u j y
  have hd : 0 < u i y - u i x := sub_pos.mpr h
  have e (c : ℝ) (o : O) : ∑ j, (if j = i then c else 1) * u j o =
      c * u i o + ∑ j ∈ univ.erase i, u j o := by
    rw [← add_sum_erase _ _ (mem_univ i), ite_eq_left rfl]
    congr 1
    exact sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj), one_mul]
  refine ⟨(|A - B| + 1) / (u i y - u i x), by positivity, ?_⟩
  rw [e, e]
  have h1 : (|A - B| + 1) / (u i y - u i x) * (u i y - u i x) = |A - B| + 1 :=
    div_mul_cancel₀ _ hd.ne'
  have h2 := le_abs_self (A - B)
  change _ * u i x + A < _ * u i y + B
  linarith [mul_sub ((|A - B| + 1) / (u i y - u i x)) (u i y) (u i x)]

end Default

end Rati.Irrationality.Objections
