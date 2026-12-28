/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ClassificationExhaustion
import Rati.Learning.UniformClassification

/-!
# Pointwise accuracy by selecting a uniform subproblem
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {m : ℕ}

/-- Eventual pointwise success up to a specified error on the
reciprocal scale. -/
def Attains (K : Channel Θ E ℝ) (f : Θ → A) (m : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∃ C : Procedure E A, ∀ θ, ∀ᶠ N in atTop,
    (1 - ε N) / m ≤ (C N).response (K θ).prob (f θ)

variable {K : Channel Θ E ℝ} {f : Θ → A} {ε : ℕ → ℝ}

/-- Select one sequence of decisions which works eventually at each
parameter. At time `N` take the largest feasible stage up to `N`. -/
theorem Exhaustible.diagonal (h : Exhaustible K f m)
    {X : ℕ → Type*} (fallback : ∀ n, X n) (P : ∀ n, X n → Θ → Prop)
    (hu : ∀ s : Set Θ, FiniteOverlap (submodel K s) (f ∘ Subtype.val) m →
      ∀ᶠ n in atTop, ∃ x : X n, ∀ θ ∈ s, P n x θ) :
    ∃ x : ∀ n, X n, ∀ θ, ∀ᶠ n in atTop, P n (x n) θ := by
  classical
  obtain ⟨S,hs,hcover,hf⟩ := h
  let good (n i : ℕ) := ∃ x : X n, ∀ θ ∈ S i, P n x θ
  have sel (n : ℕ) : ∃ x : X n, ∀ i ≤ n, good n i → ∀ θ ∈ S i, P n x θ := by
    by_cases a : ∃ i ≤ n, good n i
    · obtain ⟨j,hj,hpj⟩ := a
      obtain ⟨x,hx⟩ := Nat.findGreatest_spec hj hpj
      exact ⟨x,fun i hi hp θ ht => hx θ (hs (Nat.le_findGreatest hi hp) ht)⟩
    exact ⟨fallback n,fun i hi hp => (a ⟨i,hi,hp⟩).elim⟩
  choose x hx using sel
  refine ⟨x,fun θ => ?_⟩
  obtain ⟨i,hi⟩ := hcover θ
  filter_upwards [eventually_ge_atTop i,hu _ (hf i)] with n hn hp
  exact hx n i hn hp θ hi

theorem Exhaustible.attains (h : Exhaustible K f m) (hm : 0 < m)
    (he : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ N in atTop, errorBound E N r ≤ ε N) :
    Attains K f m ε := by
  apply h.diagonal (X := fun N => Rule (Fin N → E) A)
    (fun _ => Rule.guess (fun _ => ∅))
    (fun N C θ => (1 - ε N) / m ≤ C.response (K θ).prob (f θ))
  intro s hf
  obtain ⟨r,hr,hc⟩ := hf.exponential hm
  filter_upwards [he r hr,eventually_gt_atTop 0] with N hN hpos
  obtain ⟨C,hC⟩ := hc N hpos
  exact ⟨C,fun θ hθ => (div_le_div_of_nonneg_right
    (sub_le_sub_left hN 1) (Nat.cast_nonneg _)).trans (hC ⟨θ,hθ⟩)⟩

theorem Attains.beats (h : Attains K f m ε) (hm : 0 < m)
    (he : Tendsto ε atTop (𝓝 0)) : Beats K f m := by
  obtain ⟨C,hC⟩ := h
  have ht : Tendsto (fun N => (1 - ε N) / m) atTop (𝓝 (1 / (m : ℝ))) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub he).div_const (m : ℝ)
  have l := one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hm)
    (show (m : ℝ) < (m : ℝ) + 1 from lt_add_one _)
  refine ⟨C,fun θ => ?_⟩
  filter_upwards [ht.eventually (Ioi_mem_nhds l),hC θ] with N hN hle
  exact lt_of_lt_of_le hN hle

end Rati.Learning.Classification
