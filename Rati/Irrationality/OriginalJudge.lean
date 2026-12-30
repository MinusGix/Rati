/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Irrationality.SelfChange
import Rati.Modal.ProvabilityAlgebra
import Mathlib.Logic.Relation

/-!
# What keeps the original self in charge?

An agent stays near its first values if those values judge every later version. This file asks
what can make that so.

* As a term in the score, deference is only more weight on the old values. It can be dropped
  at no cost, and the rest drifts (`deference_fades`). Pinned in place, it guarantees a share
  (`pinned_deference`).
* A judge outside the score works exactly when it passes the office only to judges that do the
  same (`keeps_iff`). Checking behavior alone fails in two steps (`behavior_only_fails`).
* If the original judges *rules for changing*, the best rule is to learn (`rule_loss`), and
  weights may move as far as evidence warrants and little further (`original_in_charge`). A
  floor checked in every situation needs no probabilities (`floor_in_charge`).

See `docs/ORIGINAL_JUDGE.md`.
-/

namespace Rati.Irrationality.OriginalJudge

open Rati.Learning Rati.Irrationality.Geometric Rati.Irrationality.WrongValues
  Rati.Irrationality.SelfChange Finset Relation

variable {I : Type*} [Fintype I]

/-! ### Deference as part of the score -/

section Deference

/-- An agent with its own weights, which gives a fraction `defer` of its score to what the
original weights would say. -/
structure Deferring (I : Type*) [Fintype I] where
  own : ProbDist I ℝ
  defer : ℝ
  nonneg : 0 ≤ defer
  le_one : defer ≤ 1

/-- The weights that its whole score amounts to. -/
noncomputable def Deferring.total (a : Deferring I) (w : ProbDist I ℝ) : ProbDist I ℝ :=
  ProbDist.mix a.defer a.nonneg a.le_one a.own w

/-- **Deference in the score is only more weight on the old values.** -/
theorem deference_is_weight (a : Deferring I) (w : ProbDist I ℝ) (x : I → ℝ) :
    (1 - a.defer) * value a.own x + a.defer * value w x = value (a.total w) x := by
  unfold value Deferring.total
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ProbDist.mix_apply]; ring

/-- What `a` loses, by its own whole score, if `b` divides the budget in its place. -/
noncomputable def loss (w : ProbDist I ℝ) (a b : Deferring I) : ℝ :=
  value (a.total w) (a.total w) - value (a.total w) (b.total w)

/-- **Deference fades like any other weight.** However much an agent defers at first, some
chain of versions ends with no deference and any weights at all. Each version is judged by the
whole score of the one before, deference included, and the losses add up to at most `ε`. -/
theorem deference_fades [Nonempty I] {w u : ProbDist I ℝ} (hw : ∀ i, 0 < w i)
    (hu : ∀ i, 0 < u i) (a : Deferring I) (ha : ∀ i, 0 < a.own i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : ℕ → Deferring I), c 0 = a ∧ (c n).own = u ∧ (c n).defer = 0 ∧
      ∑ k ∈ range n, loss w (c k) (c (k + 1)) ≤ ε := by
  have hpos : ∀ i, 0 < a.total w i := by
    intro i
    simp only [Deferring.total, ProbDist.mix_apply]
    rcases a.le_one.eq_or_lt with h | h
    · rw [h]; simpa using hw i
    · nlinarith [mul_pos (sub_pos.mpr h) (ha i), mul_nonneg a.nonneg (hw i).le]
  obtain ⟨n, d, h0, hn, -, hsum⟩ := drift_is_free hpos hu hε
  let free : ProbDist I ℝ → Deferring I := fun v => ⟨v, 0, le_rfl, zero_le_one⟩
  have hfree : ∀ v, (free v).total w = v := fun v => by
    ext i; simp [free, Deferring.total]
  refine ⟨n + 1, fun k => k.casesOn a fun j => free (d j), rfl, hn, rfl, ?_⟩
  rw [sum_range_succ']
  change ∑ k ∈ range n, loss w (free (d k)) (free (d (k + 1))) + loss w a (free (d 0)) ≤ ε
  have h1 : loss w a (free (d 0)) = 0 := by rw [loss, hfree, h0, sub_self]
  rw [h1, add_zero]
  simpa only [loss, hfree] using hsum

/-- **Pinned in place, it guarantees a share.** If a fraction `r` of the score always belongs to
the original weights, then whatever the rest has become, the original keeps at least the
fraction `r` of the best available, for any convex options. -/
theorem pinned_deference {w : ProbDist I ℝ} (a : Deferring I) {S : Set (I → ℝ)} {x y : I → ℝ}
    (hr : 0 < a.defer) (hx : Chooses (a.total w) (fun _ => Real.log) S x) (hS : Convex ℝ S)
    (hx0 : ∀ i, 0 < x i) (hy : y ∈ S) (hy0 : ∀ i, 0 < y i) :
    value w y + Real.log a.defer ≤ value w x := by
  refine wrong_weights hx hS hx0 hy hy0 hr fun i => ?_
  simp only [Deferring.total, ProbDist.mix_apply]
  nlinarith [mul_nonneg (sub_nonneg.mpr a.le_one) (a.own.nonneg i)]

/-- **A charge on change itself does add up.** If each step costs at least `B` times the
distance moved, the total is at least `B` times the distance from the start. -/
theorem charge_adds_up {S : Type*} [PseudoMetricSpace S] {c : ℕ → S} {cost : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ k, B * dist (c k) (c (k + 1)) ≤ cost k) (n : ℕ) :
    B * dist (c 0) (c n) ≤ ∑ k ∈ range n, cost k := by
  refine (mul_le_mul_of_nonneg_left (dist_le_range_sum_dist c n) hB).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun k _ => h k

end Deference

/-! ### A judge outside the score -/

section Office

variable {B J : Type*} {accepts : J → B × J → Prop} {ok : B → Prop}

/-- A version is a behavior together with the judge that will rule on its replacement. One
version may follow another if that judge accepts it, new judge included. -/
def Follows (accepts : J → B × J → Prop) (s t : B × J) : Prop := accepts s.2 t

/-- Every version that can ever come about behaves acceptably. -/
def Secure (accepts : J → B × J → Prop) (ok : B → Prop) (s : B × J) : Prop :=
  ∀ t, ReflTransGen (Follows accepts) s t → ok t.1

/-- **Checking behavior alone fails in two steps.** The judge insists on acceptable behavior and
does not look at the next judge. If some judge would let a bad behavior through, it can be
installed without changing any behavior, and then the bad behavior follows. -/
theorem behavior_only_fails {j l k : J} {b bad : B} (hj : ∀ t, accepts j t ↔ ok t.1)
    (hb : ok b) (hl : accepts l (bad, k)) (hbad : ¬ ok bad) :
    accepts j (b, l) ∧ ¬ Secure accepts ok (b, j) :=
  ⟨(hj _).mpr hb, fun h =>
    hbad (h _ ((ReflTransGen.single (b := (b, l)) ((hj _).mpr hb)).tail hl))⟩

/-- **What a judge has to do.** From every acceptable start a judge keeps behavior acceptable
forever, exactly when it belongs to a circle of judges who accept only acceptable behavior and
hand the office only to each other. -/
theorem keeps_iff (hok : ∃ b, ok b) {j : J} :
    (∀ b, ok b → Secure accepts ok (b, j)) ↔
      ∃ T : Set J, j ∈ T ∧ ∀ i ∈ T, ∀ t, accepts i t → ok t.1 ∧ t.2 ∈ T := by
  constructor
  · intro h
    refine ⟨{i | ∀ b, ok b → Secure accepts ok (b, i)}, h, fun i hi t ht => ?_⟩
    obtain ⟨b, hb⟩ := hok
    have hs : ∀ s, ReflTransGen (Follows accepts) t s → ok s.1 := fun s hs =>
      hi b hb s (ReflTransGen.head (b := t) ht hs)
    refine ⟨hs t .refl, fun b' hb' s hs' => ?_⟩
    rcases hs'.cases_head with rfl | ⟨r, hr, hrs⟩
    · exact hb'
    · exact hs s (ReflTransGen.head (b := r) hr hrs)
  · rintro ⟨T, hj, hT⟩ b hb t ht
    have : ok t.1 ∧ t.2 ∈ T := by
      induction ht with
      | refl => exact ⟨hb, hj⟩
      | tail _ hst ih => exact hT _ ih.2 _ hst
    exact this.1

/-- The simplest such circle has one member: insist on acceptable behavior and on keeping
exactly the same judge. -/
theorem same_judge_keeps {j : J} (hj : ∀ t, accepts j t → ok t.1 ∧ t.2 = j) {b : B} (hb : ok b) :
    Secure accepts ok (b, j) :=
  (keeps_iff ⟨b, hb⟩).mpr ⟨{j}, rfl, by rintro i rfl t ht; exact hj t ht⟩ b hb

/-- **Looking far enough ahead protects the judge without being told to.** A judge who accepts
a version only if nothing that could follow it goes wrong is itself secure. -/
theorem foresight_keeps {j : J} (hj : ∀ t, accepts j t → Secure accepts ok t) {b : B}
    (hb : ok b) : Secure accepts ok (b, j) := by
  intro t ht
  rcases ht.cases_head with rfl | ⟨r, hr, hrt⟩
  · exact hb
  · exact hj r hr t hrt

end Office

/-- **It cannot vouch for its own equal by proof.** Suppose a judge accepts whatever a judge of
the same strength could prove, for every claim. By Löb's theorem it accepts every claim. -/
theorem cannot_vouch {α : Type*} [Rati.Modal.ProvabilityAlgebra α] :
    (∀ a : α, Rati.Modal.ProvabilityAlgebra.box a ≤ a) ↔ ∀ a : α, a = ⊤ := by
  constructor
  · exact fun h a => Rati.Modal.ProvabilityAlgebra.lob_rule (h a)
  · intro h a; rw [h a]; exact le_top

/-! ### Judging rules for changing -/

section Rules

variable {K E : Type*} [Fintype K] [Fintype E]

/-- What a rule for changing is worth to the original. It is unsure which picture `k` of its
values is right, and expects evidence `e` with chance `L k e`. The rule then divides by `g e`. -/
noncomputable def ruleValue (p : ProbDist K ℝ) (L : Channel K E ℝ) (W : K → ProbDist I ℝ)
    (g : E → ProbDist I ℝ) : ℝ := ∑ k, p k * ∑ e, L k e * value (W k) (g e)

/-- The rule that learns: after evidence `e`, use the average picture given `e`. -/
noncomputable def learn (p : ProbDist K ℝ) (L : Channel K E ℝ) (W : K → ProbDist I ℝ)
    (hL : ∀ e, 0 < L.marginal p e) (e : E) : ProbDist I ℝ := (L.posterior p e (hL e)).bind W

variable {p : ProbDist K ℝ} {L : Channel K E ℝ} {W : K → ProbDist I ℝ} {g : E → ProbDist I ℝ}

theorem ruleValue_eq (hL : ∀ e, 0 < L.marginal p e) :
    ruleValue p L W g = ∑ e, L.marginal p e * value (learn p L W hL e) (g e) := by
  unfold ruleValue
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [learn, ← expected_value, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Channel.posterior_apply]
  have := (hL e).ne'
  field_simp

/-- **By the original's lights, a rule loses exactly by departing from learning.** The loss is
the average, over what evidence may come, of the entropy between what should have been learned
and what the rule does. -/
theorem rule_loss (hL : ∀ e, 0 < L.marginal p e) (hg : ∀ e i, 0 < g e i) :
    ruleValue p L W (learn p L W hL) - ruleValue p L W g =
      ∑ e, L.marginal p e * klDiv (learn p L W hL e) (g e) := by
  rw [ruleValue_eq hL, ruleValue_eq hL, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← budget_loss (hg e)]; ring

private theorem kl_nonneg (hL : ∀ e, 0 < L.marginal p e) (hg : ∀ e i, 0 < g e i) (e : E) :
    0 ≤ L.marginal p e * klDiv (learn p L W hL e) (g e) :=
  mul_nonneg (hL e).le (klDiv_nonneg fun i _ => (hg e i).ne')

/-- **The original wants to be left behind, for reasons.** A rule is as good as learning, by the
first self's own judgment, only if it *is* learning. Never changing is worse whenever some
evidence would have taught something, and so is changing without evidence. -/
theorem learning_is_best (hL : ∀ e, 0 < L.marginal p e) (hg : ∀ e i, 0 < g e i) :
    ruleValue p L W (learn p L W hL) ≤ ruleValue p L W g ↔ g = learn p L W hL := by
  constructor
  · intro h
    have h1 := rule_loss (W := W) hL hg
    have h2 : ∑ e, L.marginal p e * klDiv (learn p L W hL e) (g e) = 0 :=
      le_antisymm (by linarith) (sum_nonneg fun e _ => kl_nonneg hL hg e)
    funext e
    have h3 := (sum_eq_zero_iff_of_nonneg fun e _ => kl_nonneg hL hg e).mp h2 e (mem_univ e)
    have h4 := (mul_eq_zero.mp h3).resolve_left (hL e).ne'
    exact ((klDiv_eq_zero_iff fun i _ => (hg e i).ne').mp h4).symm
  · rintro rfl; exact le_rfl

/-- If the original loses at most `δ` by a rule, then after evidence that had chance `q`, each
weight is within `√(δ / (2 q))` of what should have been learned. -/
theorem rule_keeps {δ : ℝ} (hL : ∀ e, 0 < L.marginal p e) (hg : ∀ e i, 0 < g e i)
    (h : ruleValue p L W (learn p L W hL) - δ ≤ ruleValue p L W g) (e : E) (i : I) :
    |learn p L W hL e i - g e i| ≤ Real.sqrt (δ / (2 * L.marginal p e)) := by
  have h1 := single_le_sum (fun e _ => kl_nonneg (W := W) hL hg e) (mem_univ e)
  rw [← rule_loss hL hg] at h1
  have h2 := abs_event_sub_le_tvDist (learn p L W hL e) (g e) {i}
  simp only [sum_singleton] at h2
  refine h2.trans ((tvDist_le_sqrt_klDiv _ _ fun i _ => (hg e i).ne').trans ?_)
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ two_pos (mul_pos two_pos (hL e))]
  nlinarith

/-- **The original in charge.** Each version is a rule for changing together with a judge. The
judge accepts a new version if the original would lose at most `δ` by its rule, and if it keeps
the same judge. Then after any number of replacements, whatever evidence arrives, each weight is
as close to what should have been learned as in `rule_keeps`. -/
theorem original_in_charge {J : Type*} {accepts : J → (E → ProbDist I ℝ) × J → Prop} {j : J}
    {δ : ℝ} (hL : ∀ e, 0 < L.marginal p e)
    (hj : ∀ t, accepts j t → ((∀ e i, 0 < t.1 e i) ∧
      ruleValue p L W (learn p L W hL) - δ ≤ ruleValue p L W t.1) ∧ t.2 = j)
    (hg : ∀ e i, 0 < g e i) (h0 : ruleValue p L W (learn p L W hL) - δ ≤ ruleValue p L W g)
    {t : (E → ProbDist I ℝ) × J} (ht : ReflTransGen (Follows accepts) (g, j) t) (e : E) (i : I) :
    |learn p L W hL e i - t.1 e i| ≤ Real.sqrt (δ / (2 * L.marginal p e)) := by
  have h := same_judge_keeps (ok := fun g : E → ProbDist I ℝ => (∀ e i, 0 < g e i) ∧
    ruleValue p L W (learn p L W hL) - δ ≤ ruleValue p L W g) hj ⟨hg, h0⟩ t ht
  exact rule_keeps hL h.1 h.2 e i

omit [Fintype E] in
/-- **A floor needs no probabilities.** Let `m e` be the weights the original would want after
`e`. The judge accepts a version only if, in *every* situation, each value has at least the
fraction `r` of the weight it should have, and the judge stays the same. Then after any number
of replacements and in every situation, however unlikely, a version that searches any convex
set of options leaves the original at least the fraction `r` of the best available. -/
theorem floor_in_charge {J : Type*} {accepts : J → (E → ProbDist I ℝ) × J → Prop} {j : J}
    {m : E → ProbDist I ℝ} {r : ℝ} (hr : 0 < r)
    (hj : ∀ t, accepts j t → (∀ e i, r * m e i ≤ t.1 e i) ∧ t.2 = j)
    (h0 : ∀ e i, r * m e i ≤ g e i) {t : (E → ProbDist I ℝ) × J}
    (ht : ReflTransGen (Follows accepts) (g, j) t) (e : E) {S : Set (I → ℝ)} {x y : I → ℝ}
    (hx : Chooses (t.1 e) (fun _ => Real.log) S x) (hS : Convex ℝ S) (hx0 : ∀ i, 0 < x i)
    (hy : y ∈ S) (hy0 : ∀ i, 0 < y i) : value (m e) y + Real.log r ≤ value (m e) x :=
  wrong_weights hx hS hx0 hy hy0 hr
    (same_judge_keeps (ok := fun g : E → ProbDist I ℝ => ∀ e i, r * m e i ≤ g e i) hj h0 t ht e)

end Rules

end Rati.Irrationality.OriginalJudge
