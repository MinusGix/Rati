/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountProfile

/-! # Approximating a finite list of deployment shares

Build a continuous score profile from finitely many thresholds and
their desired shares. Away from the transition near each share the
comparison with the corresponding threshold has a strict margin.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}
variable {R : ℕ → ℝ} {C K L t u d s : ℝ} {f : ℝ → ℝ}
open Occupation
variable {δ : ℝ} {n i j m : ℕ}
variable {F : ℝ → ℝ} {s : Finset ℝ}

private theorem count_until (hz : 0 ≤ x)
    (hp : ∀ j < n, p j → (j + 1 : ℝ) ≤ x) : amount Occupation.count p n ≤ x := by
  induction n with
  | zero => rwa [amount_zero]
  | succ n ih =>
    by_cases h : p n
    · exact (count_le p (n + 1)).trans (by rw [Nat.cast_succ]; exact hp n n.lt_succ_self h)
    rw [(sub_eq_zero.mp (amount_idle Occupation.count h))]
    exact ih fun j hj => hp j (Nat.lt_succ_of_lt hj)

private theorem count_initial (hx : 0 ≤ x) (hm : m ≤ n)
    (hp : ∀ j < m, x ≤ (j + 1 : ℝ) → p j) :
    (m : ℝ) ≤ x + amount Occupation.count p n := by
  induction n, hm using Nat.le_induction with
  | base =>
    induction m with
    | zero => simpa only [Nat.cast_zero, amount_zero, add_zero] using hx
    | succ m ih =>
      have he := ih fun j hj => hp j (Nat.lt_succ_of_lt hj)
      rw [Nat.cast_succ]
      by_cases h : p m
      · have ht := amount_step Occupation.count h
        rw [Occupation.count] at ht
        linarith only [he, ht]
      have hh := lt_of_not_ge (mt (hp m (Nat.lt_succ_self _)) h)
      refine hh.le.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ?_))
      rw [Occupation.count, one_mul]
      split <;> simp
  | succ n hn ih =>
    by_cases h : p n
    · have ht := amount_step Occupation.count h
      rw [Occupation.count] at ht
      linarith only [ih, ht]
    linarith only [ih, amount_idle Occupation.count h]

theorem count_approximation (hx : x ∈ Icc (0 : ℝ) 1) (hd : 0 < δ)
    (hn : 1 < δ * n)
    (hl : ∀ j < n, δ ≤ relativeIndex j n → relativeIndex j n ≤ x - δ → p j)
    (hu : ∀ j < n, x + δ ≤ relativeIndex j n → ¬p j) :
    |fraction Occupation.count p n - x| < 3 * δ := by
  have hn' := pos_of_mul_pos_right (zero_lt_one.trans hn) hd.le
  rw [fraction_eq, mass_count, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn']
    let k := ⌊(x - δ) * n⌋₊
    have hk : k ≤ n :=
      Nat.floor_le_of_le (mul_le_of_le_one_left hn'.le ((sub_le_self _ hd.le).trans hx.2))
    have he : (k : ℝ) ≤ δ * n + amount Occupation.count p n := by
      apply count_initial (mul_nonneg hd.le hn'.le) hk
      intro j hj hh
      apply hl j (hj.trans_le hk) ((le_div_iff₀ hn').mpr hh)
      have hpos : 0 ≤ (x - δ) * n := by
        by_contra! h
        exact (Nat.not_lt_zero j) (hj.trans_le (Nat.floor_le_of_le (by simpa using h.le)))
      exact (div_le_iff₀ hn').mpr ((show (j + 1 : ℝ) ≤ k by exact_mod_cast hj).trans
        (Nat.floor_le hpos))
    have ht : (x - δ) * n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [ht, he, hn]
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hn']
  refine lt_of_le_of_lt (count_until (mul_nonneg (add_nonneg hx.1 hd.le) hn'.le)
    (fun j hj hp => ((div_lt_iff₀ hn').mp (lt_of_not_ge fun h => hu j hj h hp)).le)) ?_
  linarith only [hn]

/-- A ramp for each threshold, combined by a finite maximum. -/
theorem profile_ramps (hs : s.Nonempty) (hF : Monotone F) (hd : 0 < δ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∃ ε > (0 : ℝ), ∀ b ∈ s, ∀ t,
      (t ≤ F b - δ → f t ≤ b - ε) ∧ (F b + δ ≤ t → b + ε ≤ f t) := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a ∈ s, ∀ b ∈ s, a < b → a + ε ≤ b - ε := by
    refine (eventually_all_finite s.finite_toSet).mpr fun a _ =>
      (eventually_all_finite s.finite_toSet).mpr fun b _ => ?_
    by_cases h : a < b
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
        (show 0 < (b - a) / 2 by linarith only [h]))] with ε hε _
      linarith only [hε]
    exact Eventually.of_forall fun _ hh => False.elim (h hh)
  obtain ⟨ε, he', hp⟩ := (he.and self_mem_nhdsWithin).exists
  have hk : ∀ᶠ k : ℝ in atTop, ∀ a ∈ s, ∀ b ∈ s, a + ε - k * δ ≤ b - ε := by
    refine (eventually_all_finite s.finite_toSet).mpr fun a _ =>
      (eventually_all_finite s.finite_toSet).mpr fun b _ => ?_
    filter_upwards [(tendsto_id.atTop_mul_const hd).eventually
      (eventually_ge_atTop (a - b + 2 * ε))] with k h
    change a - b + 2 * ε ≤ k * δ at h
    linarith only [h]
  obtain ⟨k, hk', h₀⟩ := (hk.and (eventually_ge_atTop 0)).exists
  let g := fun a t => a + ε - k * max 0 (F a - t)
  refine ⟨fun t => s.sup' hs (fun a => g a t), Continuous.finset_sup'_apply
    (f := g) hs (fun _ _ => by unfold g; fun_prop), ε, hp, fun b hb t => ⟨?_, ?_⟩⟩
  · intro ht
    apply (Finset.sup'_le_iff hs _).mpr
    intro a ha
    rcases lt_or_ge a b with h | h
    · exact (sub_le_self _ (mul_nonneg h₀ (le_max_left _ _))).trans (he' a ha b hb h)
    have hu : δ ≤ max 0 (F a - t) :=
      le_max_of_le_right (by linarith only [ht, hF h])
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hu h₀) _).trans (hk' a ha b hb)
  intro ht
  refine le_trans ?_ (Finset.le_sup' (fun a => g a t) hb)
  simp only [g, max_eq_left (show F b - t ≤ 0 by linarith only [ht, hd]), mul_zero, sub_zero,
    le_refl]

end Rati.Learning.Tube
