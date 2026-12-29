/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinarySequential
import Rati.Learning.BinaryCode
import Rati.Learning.BinaryReadout

/-!
# A uniform contraction for noisy yes-or-no reports

The midpoint reference removes the need for a fixed likelihood
ratio floor. Under any choice of local test the output Hellinger
deficit is at most four times the input deficit times link strength.
The same estimate controls negative log affinity on small panels.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open ProbDist Real

variable {U Y : Type*} [Fintype U] [Fintype Y] {n : ℕ}
    {p q : ProbDist U ℝ} {K : Fin n → Channel Bool Y ℝ}
    {H : (Fin n → U) → ProbDist (Fin n → Y) ℝ}

theorem affinity_bind (G : U → ProbDist Y ℝ) (p q : ProbDist U ℝ) :
    bhattacharyya p q ≤ bhattacharyya (p.bind G) (q.bind G) := by
  have h (y : Y) : (∑ u, √(p u * q u) * G u y) ≤ √(p.bind G y * q.bind G y) := by
    simp only [bind_apply, Real.sqrt_mul (Finset.sum_nonneg fun u _ =>
      mul_nonneg (p.nonneg u) ((G u).nonneg y))]
    refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le _
      (fun u => mul_nonneg (p.nonneg u) ((G u).nonneg y))
      (fun u => mul_nonneg (q.nonneg u) ((G u).nonneg y)))
    refine Finset.sum_le_sum fun u _ => le_of_eq ?_
    rw [Real.sqrt_mul (p.nonneg _), Real.sqrt_mul (p.nonneg _), Real.sqrt_mul (q.nonneg _),
      mul_mul_mul_comm _ (√(G u y)), ← sq, Real.sq_sqrt ((G u).nonneg y)]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun y _ => h y)
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one, bhattacharyya]
  exact le_rfl

/-- A single test, with no likelihood ratio assumption. -/
private theorem strength_deficit_on_support (G : Channel U Bool ℝ) (L : Channel Bool Y ℝ)
    (hp : ∀ a, 0 < p a + q a) :
    1 - bhattacharyya (transmit G L p) (transmit G L q) ≤
      4 * (1 - bhattacharyya p q) * strength L := by
  let B : Channel Bool U ℝ := ⟨fun b => if b then p else q⟩
  have hr (u : U) : 0 < reference B u := by
    change 0 < (1 - 1 / 2 : ℝ) * q u + 1 / 2 * p u
    linarith only [hp u]
  have he : referenceDistance (reference B) p q = 4 * strength B := by
    rw [strength_formula, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (p u - q u)^2 / ((1 - 1 / 2) * q u + 1 / 2 * p u) =
      4 * ((p u - q u)^2 / (2 * (p u + q u)))
    have hu := hp u
    rw [show (1 - 1 / 2) * q u + 1 / 2 * p u = (p u + q u) / 2 by ring]
    field_simp
    norm_num
  have h : 2 * (1 - bhattacharyya (transmit G L p) (transmit G L q)) ≤
      referenceDistance (reference B) p q * strength L := by
    apply deficit_of_le G L hr two_pos
    intro y
    simp only [transmit, ProbDist.bind_assoc]
    simp only [bind_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply le_of_eq
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [reference, B]
    ring
  rw [he] at h
  have e : strength B ≤ 2 - 2 * bhattacharyya p q := strength_affinity B
  linarith only [h, mul_le_mul_of_nonneg_right e (strength_mem L).1]

/-- Allow any support. If the two possible pre-channel bit laws
miss the same bit they coincide. In all other cases their midpoint
has full support, regardless of zeros on the original alphabet. -/
theorem strength_deficit_all (G : Channel U Bool ℝ) (L : Channel Bool Y ℝ)
    (p q : ProbDist U ℝ) :
    1 - bhattacharyya (transmit G L p) (transmit G L q) ≤
      4 * (1 - bhattacharyya p q) * strength L := by
  let P := p.bind G.kernel
  let Q := q.bind G.kernel
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    (sub_nonneg.mpr (bhattacharyya_le_one p q))) (strength_mem L).1
  by_cases hp : ∀ b, 0 < P b + Q b
  · have h := strength_deficit_on_support (Channel.ofDet id) L (p := P) (q := Q) hp
    simp only [transmit, Channel.ofDet, id_eq, ProbDist.bind_dirac] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (affinity_bind G.kernel p q) _) (by norm_num)) (strength_mem L).1)
  push Not at hp
  obtain ⟨b, hb⟩ := hp
  have he : P = Q := by
    have ht := P.sum_eq_one
    have hu := Q.sum_eq_one
    rw [Fintype.sum_bool] at ht hu
    have hz := P.nonneg b
    have hw := Q.nonneg b
    ext a
    cases b <;> cases a <;> linarith
  change 1 - bhattacharyya (P.bind _) (Q.bind _) ≤ _
  rw [he, Coding.affinity_self, sub_self]
  exact hn

/-- The full-support specialization. -/
theorem strength_deficit (G : Channel U Bool ℝ) (L : Channel Bool Y ℝ)
    (hp : ∀ a, 0 < p a) :
    1 - bhattacharyya (transmit G L p) (transmit G L q) ≤
      4 * (1 - bhattacharyya p q) * strength L :=
  strength_deficit_on_support G L (fun a => add_pos_of_pos_of_nonneg (hp a) (q.nonneg _))

def information (K : Fin n → Channel Bool Y ℝ) (p q : ProbDist U ℝ) :=
  4 * (1 - bhattacharyya p q) * total K

def logBound (K : Fin n → Channel Bool Y ℝ) (p q : ProbDist U ℝ) :=
  information K p q / max (1 - information K p q) (bhattacharyya p q)

theorem information_nonneg (K : Fin n → Channel Bool Y ℝ) (p q : ProbDist U ℝ) :
    0 ≤ information K p q :=
  mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (bhattacharyya_le_one _ _)))
    (total_nonneg _)

private theorem Sequential.hellinger_of_deficit (h : Sequential K H)
    (bound : ∀ j (G : Channel U Bool ℝ),
      1 - bhattacharyya (transmit G (K j) p) (transmit G (K j) q) ≤
        4 * (1 - bhattacharyya p q) * strength (K j))
    (hr : 0 < bhattacharyya p q) :
    exp (-logBound K p q) ≤ bhattacharyya ((p.iid n).bind H) ((q.iid n).bind H) := by
  let η := max (1 - information K p q) (bhattacharyya p q)
  have he : 0 < η := lt_max_of_lt_right hr
  change exp (-(4 * (1 - bhattacharyya p q) * total K / η)) ≤ _
  rw [total, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, exp_sum]
  apply h.product_bound (fun _ => (exp_pos _).le)
  intro j G
  have hd := bound j G
  have ht : η ≤ bhattacharyya (transmit G (K j) p) (transmit G (K j) q) := by
    apply max_le
    · have hj : strength (K j) ≤ total K :=
        Finset.single_le_sum (fun i _ => (strength_mem (K i)).1) (Finset.mem_univ j)
      have hb := hd.trans (mul_le_mul_of_nonneg_left hj
        (mul_nonneg (by norm_num) (sub_nonneg.mpr (bhattacharyya_le_one _ _))))
      unfold information
      linarith only [hb]
    exact (affinity_bind G.kernel p q).trans (affinity_bind (K j).kernel _ _)
  rw [← Real.le_log_iff_exp_le (he.trans_le ht), ← neg_div, div_le_iff₀ he]
  linarith only [hd, affinity_log_gap he ht]

theorem Sequential.hellinger_all (h : Sequential K H)
    (hr : 0 < bhattacharyya p q) :
    exp (-logBound K p q) ≤ bhattacharyya ((p.iid n).bind H) ((q.iid n).bind H) :=
  h.hellinger_of_deficit (fun j G => strength_deficit_all G (K j) p q) hr

theorem Sequential.hellinger (h : Sequential K H) (hp : ∀ a, 0 < p a)
    (hr : 0 < bhattacharyya p q) :
    exp (-logBound K p q) ≤ bhattacharyya ((p.iid n).bind H) ((q.iid n).bind H) :=
  h.hellinger_of_deficit (fun j G => strength_deficit G (K j) hp) hr

end Rati.Learning.BinaryLink
