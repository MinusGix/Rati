/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEntropy

/-!
# Large binary events exhaust the entropy budget

For a large event the leading two rows and columns have to carry its entire
mass. We retain the equality cases to identify all optimal shared labels.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Converse
open Real

variable {n : Noise} {t g : ℝ}

private theorem between {x y : ℝ} (hx : 0 ≤ x) (lo : x ≤ y) (hi : y ≤ 1 - x) :
    binEntropy x ≤ binEntropy y := by
  rcases le_total y (1 / 2) with h | h
  · exact binEntropy_strictMonoOn.monotoneOn ⟨hx, by linarith⟩ ⟨by linarith, by linarith⟩ lo
  · rw [← binEntropy_one_sub y]
    exact binEntropy_strictMonoOn.monotoneOn ⟨hx, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)

private theorem inside {x y : ℝ} (hx : 0 ≤ x) (lo : x < y) (hi : y < 1 - x) :
    binEntropy x < binEntropy y := by
  have h := concentrate_lt hx (b := 1 - x) (by linarith) lo hi (y := 1 - y) (by ring)
  rw [binEntropy_one_sub, binEntropy_one_sub] at h
  linarith only [h]

/-- Capacities of one and two rows against the two leading columns.
A full row meets even the last column because the base law has full support. -/
structure Capacity (n : Noise) (r s : Side t) : Prop where
  one : r.a ≤ 1 - n.p + s.tail
  two : r.a + r.b ≤ 2 * (1 - n.p) + s.tail
  full : r.a = 1 → 0 < s.d

namespace Side

theorem tail_nonneg (r : Side t) : 0 ≤ r.tail := by
  unfold tail
  linarith [r.lo, r.cd]

private theorem tail_small (r : Side t) (ht : t ≤ 2)
    (cost : r.sum binEntropy ≤ 4 * n.target) : r.tail < 1 / 4 := by
  have ab := r.ab
  have bc := r.bc
  have cd := r.cd
  have lo := r.lo
  have hi := r.hi
  have total := r.total
  have high := binEntropy_nonneg (show 0 ≤ r.a by linarith) hi
  have low := binEntropy_nonneg lo (by linarith)
  unfold sum at cost
  unfold tail
  by_contra! ge
  have mid := between (x := 1 / 8) (y := r.b) (by norm_num) (by linarith) (by linarith)
  have last : binEntropy (1 / 4) ≤ binEntropy r.c + binEntropy r.d := by
    rcases le_total (1 / 4) r.c with h | h
    · exact (between (by norm_num) h (by linarith)).trans (le_add_of_nonneg_right low)
    · have c := concentrate strictConcave_binEntropy.concaveOn (a := 0) (b := r.c + r.d)
        le_rfl (by linarith) (x := r.c) (y := r.d) (by linarith) (by linarith) (by ring)
      rw [binEntropy_zero, zero_add] at c
      exact (between (by norm_num) ge (by linarith)).trans c
  linarith only [mid, last, high, cost, budget n, entropy_tail]

/-- If the tail reaches g, equality in both two-entry concentrations
requires a full first row and an empty last row. -/
private theorem extremes (r : Side t) (ht : 1.4 < t) (high : t ≤ 2)
    (cost : r.sum binEntropy ≤ 4 * n.target) (hg : 0 < g)
    (bound : 4 * n.target ≤ 2 * binEntropy g) (big : g ≤ r.tail) : r.a = 1 ∧ r.d = 0 := by
  let u := r.tail
  let q := t - u - 1
  have uhi : u < 1 / 4 := r.tail_small high cost
  have ulo : g ≤ u := big
  have qlo : 0.4 - u < q := by unfold q; linarith
  have qhi : q ≤ 1 - u := by unfold q; linarith
  have pair : r.a + r.b = q + 1 := by unfold q u tail; linarith [r.total]
  have last : r.d + r.c = 0 + u := by unfold u tail; ring
  have head := concentrate strictConcave_binEntropy.concaveOn (a := q) (b := 1)
    (by linarith) le_rfl (by linarith [r.ab]) r.hi pair
  have foot := concentrate strictConcave_binEntropy.concaveOn (a := 0) (b := u)
    le_rfl (by linarith) r.lo (by linarith [r.cd]) last
  rw [binEntropy_one] at head
  rw [binEntropy_zero] at foot
  unfold sum at cost
  have qu : u ≤ q := by
    by_contra! lt
    have step := concentrate strictConcave_binEntropy.concaveOn
      (a := 0.15) (b := 1 / 4) (x := u) (y := 0.4 - u)
      (by norm_num) (by norm_num) (by linarith) uhi.le (by norm_num)
    have a := between (x := 1 / 8) (y := 0.15) (by norm_num) (by norm_num) (by norm_num)
    have b := between (by linarith) qlo.le (by linarith)
    linarith only [step, a, b, head, foot, entropy_tail, budget n, cost]
  have qh := between (by linarith) qu qhi
  have uh := between hg.le ulo (by linarith)
  constructor
  · by_contra ne
    have strict := concentrate_lt (a := q) (b := 1) (by linarith) le_rfl
      (by linarith [r.ab]) (lt_of_le_of_ne r.hi ne) pair
    rw [binEntropy_one] at strict
    linarith only [strict, foot, cost, qh, uh, bound]
  · by_contra ne
    have strict := concentrate_lt (a := 0) (b := u) le_rfl (by linarith)
      (lt_of_le_of_ne r.lo (Ne.symm ne)) (by linarith [r.cd]) last
    rw [binEntropy_zero] at strict
    linarith only [head, strict, cost, qh, uh, bound]

/-- A full row spends at least p in the column tail. The same equality
argument on columns would then leave the last column empty. -/
private theorem tail_lt (r s : Side t) (ht : 1.4 < t) (high : t ≤ 2)
    (hr : r.sum binEntropy ≤ 4 * n.target) (hs : s.sum binEntropy ≤ 4 * n.target)
    (cap : Capacity n r s) (hg : 0 < g) (gp : g ≤ n.p)
    (bound : 4 * n.target ≤ 2 * binEntropy g) : r.tail < g := by
  by_contra! big
  have full := (r.extremes ht high hr hg bound big).1
  have empty := (s.extremes ht high hs hg bound (by linarith [cap.one])).2
  exact (cap.full full).ne' empty

/-- On the side with the larger tail u, the two leading deficits sum
to at least 2g-u, with neither below g-u. -/
private theorem head_bound (r s : Side t) (ht : 1.4 < t) (cap : Capacity n r s)
    (hg : 0 < g) (small : g ≤ 0.18) (gp : g ≤ n.p)
    (lt : r.tail < g) (le : s.tail ≤ r.tail) :
    binEntropy (g - r.tail) + binEntropy g ≤ binEntropy r.a + binEntropy r.b := by
  have top : r.a + r.b + r.tail = t := by unfold tail; linarith [r.total]
  have bh : g < r.b := by linarith [r.hi]
  have ah : g - r.tail ≤ 1 - r.a := by linarith [cap.one]
  rcases le_total r.b (1 - g) with h | h
  · exact add_le_add (between (by linarith) (by linarith [r.ab, r.tail_nonneg]) (by linarith))
      (between hg.le bh.le h)
  have lower := concentrate strictConcave_binEntropy.concaveOn (a := g - r.tail) (b := g)
    (sub_nonneg.mpr lt.le) (by linarith) ah (by linarith [r.ab])
    (y := 2 * g - r.tail - (1 - r.a)) (by ring)
  rw [binEntropy_one_sub] at lower
  apply lower.trans
  apply add_le_add le_rfl
  rw [← binEntropy_one_sub r.b]
  exact between (by linarith [r.ab]) (by linarith [cap.two]) (by linarith)

/-- Any positive tail strictly increases the cost through h(u)+h(g-u)>h(g). -/
private theorem tail_zero (r s : Side t) (ht : 1.4 < t) (high : t ≤ 2)
    (hr : r.sum binEntropy ≤ 4 * n.target) (hs : s.sum binEntropy ≤ 4 * n.target)
    (cap : Capacity n r s) (hg : 0 < g) (small : g ≤ 0.18) (gp : g ≤ n.p)
    (bound : 4 * n.target ≤ 2 * binEntropy g) (le : s.tail ≤ r.tail) :
    r.tail = 0 ∧ s.tail = 0 := by
  have lt := r.tail_lt s ht high hr hs cap hg gp bound
  suffices r.tail = 0 from ⟨this, le_antisymm (le.trans_eq this) s.tail_nonneg⟩
  by_contra ne
  have head := r.head_bound s ht cap hg small gp lt le
  have foot := concentrate strictConcave_binEntropy.concaveOn (a := 0) (b := r.tail)
    le_rfl (by linarith) r.lo (by unfold tail; linarith [r.lo, r.cd]) (y := r.c)
    (by unfold tail; ring)
  have strict := concentrate_lt le_rfl (b := g) (by linarith)
    (lt_of_le_of_ne r.tail_nonneg (Ne.symm ne)) lt (y := g - r.tail) (by ring)
  rw [binEntropy_zero] at strict foot
  unfold sum at hr
  linarith only [head, foot, strict, bound, hr]

/-- The only possible ordered side for a large event at the optimum. -/
structure Saturated (n : Noise) (r : Side t) : Prop where
  first : r.a = 1 - n.p
  second : r.b = 1 - n.p
  third : r.c = 0
  fourth : r.d = 0
  tight : r.sum binEntropy = 4 * n.target

private theorem saturate (r s : Side t) (ht : 1.4 < t)
    (hr : r.sum binEntropy ≤ 4 * n.target) (cap : Capacity n r s) (hg : 0 < g)
    (small : g ≤ 0.18) (gp : g ≤ n.p) (bound : 4 * n.target ≤ 2 * binEntropy g)
    (ru : r.tail = 0) (su : s.tail = 0) : Saturated n r := by
  unfold tail at ru
  have hc : r.c = 0 := by linarith [r.cd, r.lo]
  have hd : r.d = 0 := by linarith
  have bh : g < r.b := by linarith [r.total, r.hi]
  have ah : r.a ≤ 1 - n.p := by linarith [cap.one]
  have ha := between hg.le (show g ≤ r.a by linarith [r.ab]) (by linarith)
  have hb := between hg.le bh.le (by linarith [r.ab])
  have cost : r.sum binEntropy = binEntropy r.a + binEntropy r.b := by simp [sum, hc, hd]
  have be : 1 - g ≤ r.b := by
    by_contra! h
    linarith only [inside hg.le bh h, ha, bound, cost, hr]
  exact ⟨by linarith [r.ab], by linarith [r.ab], hc, hd,
    le_antisymm hr (by linarith only [cost, bound, ha, hb])⟩

theorem large (r s : Side t) (ht : 1.4 < t) (high : t ≤ 2)
    (hr : r.sum binEntropy ≤ 4 * n.target) (hs : s.sum binEntropy ≤ 4 * n.target)
    (rs : Capacity n r s) (sr : Capacity n s r) :
    Saturated n r ∧ Saturated n s := by
  let g := min n.p 0.18
  have hg : 0 < g := lt_min n.pos (by norm_num)
  have small : g ≤ 0.18 := min_le_right _ _
  have gp : g ≤ n.p := min_le_left _ _
  have bound : 4 * n.target ≤ 2 * binEntropy g := by
    unfold g
    rcases min_choice n.p 0.18 with h | h <;> rw [h]
    · exact budget_noise n
    · linarith only [entropy_cut, budget n]
  have tails : r.tail = 0 ∧ s.tail = 0 := by
    rcases le_total s.tail r.tail with le | le
    · exact r.tail_zero s ht high hr hs rs hg small gp bound le
    · exact (s.tail_zero r ht high hs hr sr hg small gp bound le).symm
  exact ⟨r.saturate s ht hr rs hg small gp bound tails.1 tails.2,
    s.saturate r ht hs sr hg small gp bound tails.2 tails.1⟩

end Side
end Rati.Condensation.NoisyParity.Converse
