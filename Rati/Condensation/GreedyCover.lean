/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SupportBound

/-!
# Low entropy selections from a finite cover

Greedily assign a label to the largest possible mass of unassigned
inputs. A logarithmic potential bounds the expected price of the
selected label in terms of the chance of a random hit.
-/

noncomputable section
namespace Rati.Condensation.Cover
open Real Set Rati.Learning

variable {E B : Type} [Fintype E] [Fintype B]
    (μ : Law E) (ν : ProbDist B ℝ) (hit : E → B → Prop)

open Classical in
/-- Probability that a reference label is acceptable at a given input. -/
def chance (w : E) := ∑ b, if hit w b then ν b else 0

omit [Fintype E] in
theorem chance_le_one (w : E) : chance ν hit w ≤ 1 := by
  refine le_trans ?_ ν.sum_eq_one.le
  apply Finset.sum_le_sum
  intro b _
  split <;> simp [ν.nonneg]

/-- Remaining mean probability of a hit, without renormalizing. -/
private def remaining (u : Finset E) := ∑ w ∈ u, μ.p w * chance ν hit w

open Classical in
private theorem reaches (u : Finset E) :
    ∃ b, remaining μ ν hit u ≤ ∑ w ∈ u with hit w b, μ.p w := by
  have : Nonempty B := by by_contra! h; simpa using ν.sum_eq_one
  let g (b : B) := ∑ w ∈ u with hit w b, μ.p w
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  refine ⟨b,?_⟩
  have h : ν.expect g ≤ g b :=
    (ν.expect_mono (g := fun _ => g b) (fun a => hb a (Finset.mem_univ _))).trans_eq
      (ν.expect_const _)
  suffices remaining μ ν hit u = ν.expect g from this.trans_le h
  simp only [remaining,chance,ProbDist.expect,g,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_congr rfl fun w _ => by split <;> simp [mul_comm]

/-- A single step pays for itself with the fall in log remaining mass. -/
private theorem step {a b m ε : ℝ} (p : 0 ≤ b) (h : b ≤ a) (size : a ≤ m) (floor : 0 < ε) :
    (a-b)/(m+ε) ≤ log (a+ε) - log (b+ε) := by
  have y := add_pos_of_nonneg_of_pos p floor
  have x := add_pos_of_nonneg_of_pos (p.trans h) floor
  apply (div_le_div_of_nonneg_left (sub_nonneg.mpr h) x (add_le_add_left size ε)).trans
  rw [← log_div x.ne' y.ne',show (a-b)/(a+ε) = 1 - ((a+ε)/(b+ε))⁻¹ by
    rw [inv_div];field_simp;ring]
  exact one_sub_inv_le_log_of_pos (div_pos x y)

open Classical in
private def massOn (u : Finset E) (s : E → B) (w : E) :=
  ∑ v ∈ u, if s v = s w then μ.p v else 0

omit [Fintype B] in
private theorem massOn_mono {u v : Finset E} (sub : u ⊆ v) {s t : E → B}
    (eq : ∀ w ∈ u, s w = t w) {w : E} (hw : w ∈ u) :
    massOn μ u s w ≤ massOn μ v t w := by
  unfold massOn
  rw [eq w hw]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun a _ _ => by split <;> simp [μ.p.nonneg]))
  exact Finset.sum_le_sum fun a ha => by rw [eq a ha]

private theorem select (positive : ∀ w, 0 < chance ν hit w)
    {ε : ℝ} (floor : 0 < ε) (u : Finset E) :
    ∃ s : E → B, (∀ w ∈ u, hit w (s w)) ∧
      (∑ w ∈ u, μ.p w * chance ν hit w / (massOn μ u s w + ε)) ≤
        log (remaining μ ν hit u + ε) - log ε := by
  classical
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    obtain ⟨b,hb⟩ := reaches μ ν hit u
    rcases u.eq_empty_or_nonempty with empty|ne
    · exact ⟨fun _ => b,by simp [empty,remaining]⟩
    let a := u.filter fun w => hit w b
    let v := u.filter fun w => ¬hit w b
    have lt : 0 < remaining μ ν hit u :=
      Finset.sum_pos (fun w _ => mul_pos (μ.pos w) (positive w)) ne
    have proper : v ⊂ u := by
      apply Finset.filter_ssubset.mpr
      by_contra! h
      have e : a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
        (h w (Finset.mem_filter.mp hw).1) (Finset.mem_filter.mp hw).2
      change remaining μ ν hit u ≤ ∑ w ∈ a, μ.p w at hb
      rw [e,Finset.sum_empty] at hb
      exact lt.not_ge hb
    obtain ⟨g,hg,low⟩ := ih v proper
    let s := fun w => if hit w b then b else g w
    have pos (w : E) : 0 < μ.p w * chance ν hit w := mul_pos (μ.pos w) (positive w)
    refine ⟨s,fun w hw => ?_,?_⟩
    · by_cases h : hit w b
      · simp [s,h]
      simpa only [s,ite_eq_right h] using hg w (Finset.mem_filter.mpr ⟨hw,h⟩)
    have split : remaining μ ν hit a + remaining μ ν hit v = remaining μ ν hit u :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have pv : 0 ≤ remaining μ ν hit v := Finset.sum_nonneg fun w _ => (pos w).le
    have pa : 0 ≤ remaining μ ν hit a := Finset.sum_nonneg fun w _ => (pos w).le
    rw [← Finset.sum_filter_add_sum_filter_not u (fun w => hit w b)]
    refine le_trans (add_le_add ?_ ?_) (le_of_eq (sub_add_sub_cancel
      (log (remaining μ ν hit u + ε)) (log (remaining μ ν hit v + ε)) (log ε)))
    · have cost := step pv (show remaining μ ν hit v ≤ remaining μ ν hit u by
        linarith only [split,pa]) hb floor
      refine le_trans ?_ cost
      rw [← split,add_sub_cancel_right,remaining,Finset.sum_div]
      refine Finset.sum_le_sum fun w hw => div_le_div_of_nonneg_left (pos w).le
        (add_pos_of_nonneg_of_pos (lt.le.trans hb) floor) (add_le_add_left ?_ _)
      have eq (x) (hx : x ∈ a) : (fun _ => b) x = s x :=
        (ite_eq_left (Finset.mem_filter.mp hx).2).symm
      simpa only [massOn,ite_true] using massOn_mono μ (Finset.filter_subset _ _) eq hw
    apply le_trans _ low
    refine Finset.sum_le_sum fun w hw => div_le_div_of_nonneg_left (pos w).le
      (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun x _ => by split <;> simp [μ.p.nonneg]) floor)
      (add_le_add_left (massOn_mono μ proper.1 ?_ hw) _)
    exact fun x hx => (ite_eq_right (Finset.mem_filter.mp hx).2).symm

omit [Fintype B] in
/-- A form of Jensen suited to upper bounds on the mean. -/
theorem log_mean_le {f : E → ℝ} {c : ℝ} (pos : ∀ w, 0 < f w)
    (hc : 0 < c) (le : μ.p.expect f ≤ c) :
    μ.p.expect (fun w => log (f w)) ≤ log c := by
  have h (w : E) : log (f w) ≤ f w * c⁻¹ - 1 + log c := by
    have t := log_le_sub_one_of_pos (div_pos (pos w) hc)
    rw [log_div (pos w).ne' hc.ne',div_eq_mul_inv] at t
    linarith
  refine (μ.p.expect_mono h).trans ?_
  rw [ProbDist.expect_add,ProbDist.expect_sub,ProbDist.expect_mul_const,
    ProbDist.expect_const,ProbDist.expect_const]
  linarith only [mul_le_mul_of_nonneg_right le (inv_pos.mpr hc).le,mul_inv_cancel₀ hc.ne']

private theorem smoothing (s : E → B) {ε : ℝ} (h : 0 < ε) :
    μ.p.expect (fun w => log (μ.mass s (s w) + ε) - log (μ.mass s (s w))) ≤
      Fintype.card B * ε := by
  let k := fun b => log (μ.mass s b + ε) - log (μ.mass s b)
  have le (b : B) : μ.mass s b * k b ≤ ε := by
    rcases (μ.mass_nonneg s b).eq_or_lt with z|p
    · rw [← z,zero_mul]
      exact h.le
    have a := add_pos p h
    have l := log_le_sub_one_of_pos (div_pos a p)
    rw [log_div a.ne' p.ne'] at l
    apply (mul_le_mul_of_nonneg_left l p.le).trans
    rw [mul_sub,mul_one,mul_div_cancel₀ _ p.ne']
    exact le_of_eq (by ring)
  change (∑ w, μ.p w * k (s w)) ≤ _
  rw [← μ.group_on s Finset.univ (fun _ => Finset.mem_univ _) k]
  exact (Finset.sum_le_sum fun b _ => le b).trans_eq (by simp)

def overhead (m : ℕ) : ℝ := 1 + log (log (1 + m))

/-- Choose a valid label at every input. The entropy penalty above
the expected surprisal of a random hit grows doubly logarithmically
in the number of labels. The reference law may have zero entries. -/
theorem choose (positive : ∀ w, 0 < chance ν hit w) :
    ∃ s : E → B, (∀ w, hit w (s w)) ∧
      μ.H s ≤ μ.p.expect (fun w => -log (chance ν hit w)) + overhead (Fintype.card B) := by
  have : Nonempty B := by by_contra! h; simpa using ν.sum_eq_one
  have n : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  let ε := (Fintype.card B : ℝ)⁻¹
  have he : 0 < ε := inv_pos.mpr n
  obtain ⟨s,hs,est⟩ := select μ ν hit positive he Finset.univ
  refine ⟨s,fun w => hs w (Finset.mem_univ _),?_⟩
  have low : 0 ≤ remaining μ ν hit Finset.univ :=
    Finset.sum_nonneg fun w _ => mul_nonneg (μ.pos w).le (positive w).le
  have high : remaining μ ν hit Finset.univ ≤ 1 := by
    refine le_trans ?_ μ.p.sum_eq_one.le
    exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (μ.pos w).le (chance_le_one ν hit w)
  have upper : log (remaining μ ν hit Finset.univ + ε) - log ε ≤
      log (1 + Fintype.card B) := by
    rw [← log_div (add_pos_of_nonneg_of_pos low he).ne' he.ne']
    apply log_le_log (div_pos (add_pos_of_nonneg_of_pos low he) he)
    rw [div_le_iff₀ he,add_mul,one_mul,show (Fintype.card B : ℝ) * ε = 1 from mul_inv_cancel₀ n.ne']
    linarith
  let f := fun w => chance ν hit w / (μ.mass s (s w) + ε)
  have price : μ.p.expect f ≤ log (1 + Fintype.card B) := by
    refine le_trans ?_ (est.trans upper)
    exact Finset.sum_le_sum fun w _ => le_of_eq (mul_div_assoc (μ.p w) _ _).symm
  have m (w : E) := add_pos (μ.mass_pos s w) he
  have a := log_mean_le μ (f := f) (fun w => div_pos (positive w) (m w))
    (log_pos (lt_add_of_pos_right 1 n)) price
  have diff := smoothing μ s he
  rw [show (Fintype.card B : ℝ) * ε = 1 from mul_inv_cancel₀ n.ne'] at diff
  have point (w : E) :
      -log (μ.mass s (s w)) = -log (chance ν hit w) +
        (log (μ.mass s (s w)+ε) - log (μ.mass s (s w))) + log (f w) := by
    rw [show log (f w) = _ from log_div (positive w).ne' (m w).ne']
    ring
  change μ.p.expect (fun w => -log (μ.mass s (s w))) ≤ _
  simp only [point,ProbDist.expect_add,overhead]
  linarith only [diff,a]

end Rati.Condensation.Cover
