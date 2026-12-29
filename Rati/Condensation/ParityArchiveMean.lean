/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityArchiveCover
import Rati.Learning.SampleMap

/-!
# The expected cost of choosing without knowing the noise

The observed number of disagreements has mean np and variance
np(1-p). The linear part of the allowance cancels and the
quadratic part costs at most four nats for the whole word.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Universal
open Real Set TwoReader Masks Rati.Learning Law
open CountSimulation Masks.Frozen ProbDist

variable {n : ℕ} (x : Noise)

theorem pattern_expect (f : Word n → ℝ) :
    ((square x).iid n).p.expect (fun w => f (pattern w)) =
      ((disagreements x).iid n).expect f := by
  let g (v : Bool × Bool) := xor v.1 v.2
  have he : (square x).p.map g = disagreements x := by
    ext b
    simp only [map_apply,disagreements,record_apply,Law.mass,g]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp_all
  rw [← he,← iid_map,expect_map]
  rfl

theorem expected (n : ℕ) :
    ((square x).iid n).p.expect (fun w => count (pattern w)) = n*x.p := by
  rw [pattern_expect x count,count_mean,yes]

theorem average_bound (hn : 0 < n) :
    ((square x).iid n).p.expect (fun w => allowance n (count (pattern w)) x.p) ≤
      n*(1-x.p) * Shell.level (agreementFlip x.p) + 4 := by
  have hv := count_variance (disagreements x) n
  have hm := count_mean (disagreements x) n
  rw [yes] at hv hm
  rw [pattern_expect x (fun v => allowance n (count v) x.p)]
  simp only [allowance,div_eq_mul_inv,expect_add,expect_mul_const,expect_const_mul,
    expect_sub,expect_const,hm,hv]
  have h0 := x.pos
  have he : 4 * ((n:ℝ) * coinVar x.p) * ((n:ℝ) * x.p)⁻¹ = 4*(1-x.p) := by
    rw [coinVar]
    field_simp
  rw [he,sub_self,zero_mul,zero_mul,add_zero]
  linarith only [x.pos]

theorem mistakes_le {s : Input n → Word n} (hs : ∀ w, s w ∈ candidates w) (i : Bool) :
    ((square x).iid n).mistakes (words n read i) (publicWord s) Prod.fst ≤ n*x.p := by
  rw [← expected x]
  apply expect_mono
  intro w
  have he : (∑ j, miss (words n read i w j) (s w j)) = ((changes w i (s w)).card:ℝ) := by
    rw [changes,← Finset.sum_boole]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases h : read i (w j) = s w j <;> simp [miss,words,word,h]
  change (∑ j, miss (words n read i w j) (s w j)) ≤ _
  rw [he,count_eq]
  exact Nat.cast_le.mpr (distance w (hs w) i)

def remainder (n : ℕ) := 4 + surcharge n + Cover.overhead (2^n) + log (n+1:ℝ)

theorem common_table {n : ℕ} (hn : 0 < n) :
    ∃ s : Input n → Word n, (∀ w, s w ∈ candidates w) ∧
      ∀ z : Noise, ((square z).iid n).H (publicWord s) ≤
        n*(1-z.p) * Shell.level (agreementFlip z.p) + remainder n := by
  obtain ⟨s,hs,h⟩ := table n
  refine ⟨s,hs,fun z => ?_⟩
  have b := ((square z).iid n).p.expect_mono (fun w => trial_price w hn z)
  rw [expect_add,expect_const] at b
  unfold remainder
  linarith only [h z,b,average_bound z hn]

end Rati.Condensation.NoisyParity.Words.Universal
