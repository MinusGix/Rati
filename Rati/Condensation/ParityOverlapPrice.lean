/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOverlapChannel
import Rati.Condensation.ParityRoot
import Rati.Condensation.ParityLatentPrice

/-!
# Sharp order for every fixed strict garbling

Positive overlap gives the upper bound at small inspection
fractions. For larger fractions even the full bit construction
fits within a constant times the same allowance.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Overlap
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Marginal Counts

open Experiment

variable (p : Noise) {D : Type} [Fintype D] (G : Channel Bool D ℝ)

theorem small (e : (G.comp (bitChannel p)).decisions ≠ (bitChannel p).decisions) :
    ∃ L δ : ℝ, 0 < δ ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η → η ≤ δ →
      ExactCode (square p) read (G.comp (bitChannel p)) n r
        (binaryRate p.p + L * modulus η) := by
  obtain ⟨F,i,w,t,U,j,κ,v,P,m,b,h,_,l⟩ := representation p G e
  obtain ⟨A,δ,a,o,g⟩ := plan p κ v w b l
  obtain ⟨C,c,u⟩ := inverse_ceiling P
  refine ⟨planCost (Fintype.card F) (Fintype.card State) C A,δ,o,fun s z => ?_⟩
  have eq : (square p).H id - (triple p).given source label = common p :=
    (raised_mixture p).constant_information (fun i =>
      (Local.mean_law _ _).symm.trans (raised_mean p i))
  have y := Plan.code s a.le (common_pos p).le m c
    (fun i x => (div_le_iff₀ ((P i).pos x)).mpr (((square p).p.le_one x).trans (u i x)))
    t.injective (triple_push p) label eq (triple_extremal p).private_entropy (g s z)
  rw [h,Experiment.price_eq read (triple_push p) label (fun _ _ e => e),triple_cost] at y
  exact y

variable (K : Channel State D ℝ)

theorem upper (g : (bitChannel p).BlackwellDominates K)
    (e : K.decisions ≠ (bitChannel p).decisions) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ExactCode (square p) read K n r (binaryRate p.p + C * modulus (r / (n : ℝ))) := by
  obtain ⟨B,b,h⟩ := root_of_bit p K g
  obtain ⟨G,rfl⟩ := g
  obtain ⟨L,δ,o,z⟩ := small p G e
  let v := min δ (1 / 2)
  have m : 0 < v := lt_min o (by norm_num)
  let C := max L (B / v)
  have p' : 0 < C := lt_of_lt_of_le (div_pos b m) (le_max_right _ _)
  refine ⟨C,p',fun n r j k => ?_⟩
  let t := r / (n : ℝ)
  have a : (0 : ℝ) < n := Nat.cast_pos.mpr (j.trans k)
  have u : t ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr j) a,(div_le_one a).mpr (Nat.cast_le.mpr k)⟩
  by_cases f : t ≤ v
  · have s : Scale n r t :=
      ⟨j,⟨u.1,f.trans (min_le_right _ _)⟩,mul_div_cancel₀ _ a.ne'⟩
    exact (z s (f.trans (min_le_left _ _))).mono (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (modulus_mem u).1.le)) le_rfl
  have r' : √t ≤ 1 := by simpa using sqrt_le_sqrt u.2
  have l : v ≤ modulus t := by
    unfold modulus
    linarith only [le_of_not_ge f,mul_nonpos_of_nonneg_of_nonpos u.1.le (log_nonpos u.1.le u.2)]
  have q : B ≤ C * v := (div_le_iff₀ m).mp (le_max_right _ _)
  exact (h n r j k).mono (add_le_add le_rfl ((mul_le_of_le_one_right b.le r').trans
    (q.trans (mul_le_mul_of_nonneg_left l p'.le)))) le_rfl

end Rati.Condensation.NoisyParity.Words.Overlap
