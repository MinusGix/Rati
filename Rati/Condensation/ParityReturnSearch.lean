/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityReturnInterval
import Rati.Condensation.ParityReturn
import Rati.Condensation.ParitySavingsLimit

/-!
# Three bits per query for the unrestricted minimum

The first evaluation finds the scale of the possible saving. Each
additional query shrinks the enclosing interval eightfold, while
retaining a binary construction at its upper endpoint.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Budget
open Real Set Filter Topology TwoReader

variable (n : Noise)

/-- One evaluation at the old cost gives the initial bracket. Every
later round makes one query at the previous midpoint. -/
def search : ℕ → Segment
  | 0 => ⟨feedback n n.target,offer n⟩
  | k+1 =>
    let s := search k
    s.shrink (rate n) s.center (feedback n s.center)

theorem start_width : (search n 0).width = rate n * (n.target-offer n) := by
  have p := add_pos zero_lt_one (rate_range n).1
  rw [search,Segment.width]
  dsimp only
  unfold offer gap
  field_simp
  ring

theorem tracks {s : Segment} (r : s.points ⊆ range n) :
    s.Tracks (rate n) (feedback n) := fun _ ht _ hu l => drop (r ht) (r hu) l

/-- Both endpoints lie in the budget range, even at a change of regime. -/
theorem encloses (k : ℕ) :
    optimum n ∈ (search n k).points ∧ (search n k).points ⊆ range n := by
  induction k with
  | zero =>
    have l := feedback_mem (top n)
    have h := (saving n).1
    unfold gap at h
    rw [search]
    refine ⟨⟨show feedback n n.target ≤ optimum n by linarith only [h],(offer_bounds n).1⟩,
      fun x hx => ⟨l.1.trans hx.1,hx.2.trans (offer_bounds n).2⟩⟩
  | succ k ih =>
    have m := Segment.center_mem (ih.1.1.trans ih.1.2)
    have b := (rate_range n).1.le
    have a := Segment.nested b m (feedback n (search n k).center)
    rw [search]
    exact ⟨Segment.keeps b (tracks n ih.2) m ih.1 ((optimum_iff n).mp rfl).2,
      fun _ hx => ih.2 ⟨a.1.trans hx.1,hx.2.trans a.2⟩⟩

theorem nested (k : ℕ) :
    (search n k).lo ≤ (search n (k+1)).lo ∧ (search n (k+1)).hi ≤ (search n k).hi := by
  have h := (encloses n k).1
  rw [search]
  exact Segment.nested (rate_range n).1.le (Segment.center_mem (h.1.trans h.2)) _

theorem upper_bounds (k : ℕ) :
    (search n k).hi ∈ Icc (optimum n) (offer n) := by
  refine ⟨(encloses n k).1.2,?_⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (nested n k).2.trans ih

/-- At every round the upper end is a realizable cost. When it beats
the old cost, `filled_binary` supplies the two probabilities explicitly. -/
theorem upper_binary (k : ℕ) :
    ∃ (μ ν : Law Bool) (s : World Bool Bool → Bool × Bool),
      Decodes obs (raw obs s) ∧ worst (law n μ ν) obs (raw obs s) = (search n k).hi :=
  realizes n ⟨(upper_bounds n k).1,(upper_bounds n k).2.trans (offer_bounds n).2⟩

theorem upper_lt_iff (k : ℕ) : (search n k).hi < n.target ↔ star.p < n.p := by
  have h := upper_bounds n k
  exact ⟨fun a => (helps_iff n).mp ((helps_iff_optimum_lt n).mpr (h.1.trans_lt a)),
    fun a => h.2.trans_lt ((offer_lt_iff n).mpr a)⟩

/-- The feedback slope bound yields three more bits per extra query. -/
theorem eight (k : ℕ) : (search n (k+1)).width ≤ (search n k).width / 8 := by
  have h := (encloses n k).1
  have l := h.1.trans h.2
  have r := (rate_range n).1
  have a : rate n/(1+rate n) ≤ 1/4 := by
    rw [div_le_iff₀ (add_pos zero_lt_one r)]
    linarith only [(rate_range n).2]
  rw [search]
  refine (Segment.half l r.le _).trans ?_
  unfold Segment.width
  linarith only [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr l)]

theorem width_bound (k : ℕ) :
    (search n k).width ≤ (1/8 : ℝ)^k * (rate n * (n.target-offer n)) := by
  induction k with
  | zero => rw [pow_zero,one_mul,start_width]
  | succ k ih =>
    rw [pow_succ]
    linarith only [eight n k,ih]

/-- The share of the maximum possible saving is at least
3/4, 24/25, 192/193, ... after zero, one, two, ... midpoint queries. -/
theorem retained (k : ℕ) :
    (n.target - optimum n)/(1+(1/8 : ℝ)^k * rate n) ≤ n.target - (search n k).hi := by
  have r := (rate_range n).1
  have w := width_bound n k
  unfold Segment.width at w
  have a := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (upper_bounds n k).2 n.target) (show 0 ≤ (1/8 : ℝ)^k * rate n by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 1+(1/8 : ℝ)^k * rate n)]
  linarith only [w,a,(encloses n k).1.1]

theorem retained_uniform (k : ℕ) :
    (n.target - optimum n)/(1+(1/8 : ℝ)^k / 3) ≤ n.target - (search n k).hi := by
  apply le_trans _ (retained n k)
  have r := (rate_range n).1
  refine div_le_div_of_nonneg_left (sub_nonneg.mpr (optimum_bounds n).2) (by positivity) ?_
  linarith only [mul_le_mul_of_nonneg_left (rate_range n).2 (show 0 ≤ (1/8 : ℝ)^k by positivity)]

/-- Both endpoints converge to the unrestricted value. -/
theorem search_limit :
    Tendsto (fun k => (search n k).lo) atTop (𝓝 (optimum n)) ∧
    Tendsto (fun k => (search n k).hi) atTop (𝓝 (optimum n)) := by
  have w : Tendsto (fun k => (search n k).width) atTop (𝓝 0) := by
    apply squeeze_zero _ (width_bound n)
    · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)).mul_const (rate n * (n.target - offer n))
    intro k
    have h := (encloses n k).1
    exact sub_nonneg.mpr (h.1.trans h.2)
  have l := (tendsto_const_nhds (x := optimum n)).sub w
  have u := (tendsto_const_nhds (x := optimum n)).add w
  rw [sub_zero] at l
  rw [add_zero] at u
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds ?_
      (fun k => (encloses n k).1.1)
    intro k
    unfold Segment.width
    linarith only [(encloses n k).1.2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun k => (encloses n k).1.2) ?_
  intro k
  unfold Segment.width
  linarith only [(encloses n k).1.1]

/-- Even zero midpoint queries suffice to capture asymptotically
all the saving as the reports become independent. The number of
queries may vary with the noise. -/
theorem retained_limit {ι : Type*} {l : Filter ι} {q : ι → Noise}
    (hp : Tendsto (fun i => (q i).p) l (𝓝 (1 / 2 : ℝ))) (k : ι → ℕ) :
    Tendsto (fun i => ((q i).target-(search (q i) (k i)).hi)/((q i).target-optimum (q i)))
      l (𝓝 1) := by
  have z : Tendsto (fun i => rate (q i)) l (𝓝 0) := by
    refine squeeze_zero (fun i => (rate_range (q i)).1.le)
      (fun i => min_le_right (1/3) (1.3 * Weak.information (q i))) ?_
    simpa only [mul_zero] using (Weak.information_zero hp).const_mul 1.3
  have o := tendsto_const_nhds (α := ι) (f := l) (x := (1 : ℝ))
  have a := o.div (o.add z) (by norm_num)
  rw [add_zero,div_one] at a
  have high := hp.eventually_const_le (by norm_num : (1 : ℝ) / 4 < 1 / 2)
  have pos : ∀ᶠ i in l, 0 < (q i).target - optimum (q i) := by
    filter_upwards [high] with i h
    rw [sub_pos,← helps_iff_optimum_lt,helps_iff]
    linarith only [h,star.hp.2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a o ?_ ?_
  · filter_upwards [pos] with i p
    rw [le_div_iff₀ p,Pi.div_apply,div_mul_eq_mul_div,one_mul]
    exact (offer_saving (q i)).1.trans (sub_le_sub_left (upper_bounds (q i) (k i)).2 _)
  filter_upwards [pos] with i p
  rw [div_le_iff₀ p,one_mul]
  exact sub_le_sub_left (upper_bounds (q i) (k i)).1 _

end Rati.Condensation.NoisyParity.Masks.Priority.Budget
