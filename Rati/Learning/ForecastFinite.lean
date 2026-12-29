/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ForecastGrowing

/-!
# Varying alphabet sizes and a finite limit experiment

If the limiting experiment has r distinct posteriors then the
number of labels must eventually be at least r. The same condition
suffices. Both results allow arbitrary changes of alphabets.
-/

noncomputable section
namespace Rati.Learning.Channel.Forecast
open Set Rati.Math DecisionTest Filter
open scoped Topology

variable {Θ Y : Type} [Fintype Θ] [Nonempty Θ] [Fintype Y] [Nonempty Y]
  {B : Channel Θ Y ℝ} {π : ProbDist Θ ℝ}
  {Z D : ℕ → Type} [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
  [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)] {F : ∀ n, Channel Θ (Z n) ℝ}

theorem retains_iff_limit (l : LimitExperiment F B) (G : ∀ n, Channel (Z n) (D n) ℝ) :
    RetainsValues F G ↔ LimitExperiment (fun n => (G n).comp (F n)) B := by
  have w (n) : (F n).BlackwellDominates ((G n).comp (F n)) := ⟨_, rfl⟩
  constructor
  · intro a
    refine ⟨?_, squeeze_zero (fun _ => deficiency_nonneg)
      (fun n => deficiency_mono (BlackwellDominates.refl _) (w n)) l.2⟩
    exact squeeze_zero (fun _ => deficiency_nonneg) (fun n => deficiency_triangle _ (F n) B)
      (by simpa using (show Tendsto _ _ _ from Tendsto.add a l.1))
  intro a
  exact squeeze_zero (fun _ => deficiency_nonneg) (fun n => deficiency_triangle _ B _)
    (by simpa using a.1.add l.2)

theorem count_iff (l : LimitExperiment F B) (p : ∀ i, 0 < π i) :
    (∃ G : ∀ n, Channel (Z n) (D n) ℝ, RetainsValues F G) ↔
      ∀ᶠ n in atTop, Fintype.card (Answers B π) ≤ Fintype.card (D n) := by
  have a {M : Type} [Fintype M] [Nonempty M] :
      Tendsto (fun n => budget π (F n) M) atTop (𝓝 0) ↔
        Fintype.card (Answers B π) ≤ Fintype.card M := by
    rw [← storage_iff p, ← DecisionTest.storage_iff l p]
    exact exists_congr (retains_iff_limit l)
  rw [storage_iff p]
  constructor
  · intro h
    by_contra e
    have b : ∃ᶠ n in atTop, Fintype.card (D n) < Fintype.card (Answers B π) :=
      fun a => e (a.mono fun _ h => not_lt.mp h)
    obtain ⟨φ, t, c⟩ := exists_seq_forall_of_frequently b
    let m := Fintype.card (Answers B π) - 1
    have f (n) : Fintype.card (D (φ n)) ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      exact Nat.le_sub_one_of_lt (c n)
    have _ : Nonempty (Fin m) :=
      Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le (f 0))
    have u : LimitExperiment (fun n => F (φ n)) B := ⟨l.1.comp t, l.2.comp t⟩
    have v : Tendsto (fun n => budget π (F (φ n)) (Fin m)) atTop (𝓝 0) :=
      squeeze_zero (fun n => budget_nonneg _ _ _)
        (fun n => antitone π (F (φ n)) (f n)) (h.comp t)
    obtain ⟨G, g⟩ := (storage_iff p).mpr v
    have z := limit_card _ ((retains_iff_limit u G).mp g) p
    rw [Fintype.card_fin] at z
    have := c 0
    unfold m at z
    omega
  intro e
  apply squeeze_zero' (Eventually.of_forall fun n => budget_nonneg π (F n) (D n))
    _ ((a (M := Answers B π)).mpr le_rfl)
  exact e.mono fun _ k => antitone _ _ k

end Rati.Learning.Channel.Forecast
