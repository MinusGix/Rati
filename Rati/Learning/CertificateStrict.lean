/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateAttain
import Rati.Learning.CertificateOracle

/-!
# With three labels the value of knowing the false row is always positive

On two labels, a finite number of negative examples can
attain the optimum for a known false row. With three labels
there are two different reasons for seeing the same samples,
forcing incompatible answers at that price.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

open CountSimulation
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : ℝ} {m n : ℕ}

/-- Uniqueness of the coin estimate survives adding independent
observations. Here only its two endpoint answers are needed. -/
theorem forced_coin (hn : 0 < n) (P : ProbDist X ℝ) (f : X → Word n → ℝ)
    (h : ∀ Q, P.expect (fun x => CoinRisk.loss Q (f x)) ≤ CoinRisk.price n)
    (x : X) (hx : 0 < P x) (b : Bool) :
    f x (Binary.fixed b n) = CoinRisk.rule (Binary.fixed b n) := by
  have he (Q : ProbDist Bool ℝ) :
      CoinRisk.loss Q (mean P f) + P x * (Q.iid n).expect
        (fun y => (f x y - mean P f y)^2) ≤ CoinRisk.price n :=
    (exposure P (Q.iid n) f x (Q true)).trans (h Q)
  have hm : mean P f = CoinRisk.rule := by
    apply (CoinRisk.unique hn _).mp
    intro Q
    refine le_trans (le_add_of_nonneg_right (mul_nonneg hx.le ?_)) (he Q)
    exact ((Q.iid n).expect_const 0).symm.le.trans ((Q.iid n).expect_mono fun _ => sq_nonneg _)
  have hl := he (dirac b)
  rw [hm,CoinRisk.equalizer _ hn,Binary.point,expect_dirac,add_le_iff_nonpos_right] at hl
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hl hx) (sq_nonneg _)))

theorem forced_label (hn : 0 < n) {f : (Fin m → Y) → (Fin n → Y) → ℝ}
    (h : ∀ K, Floor (K false) d → sampleLoss K f ≤ CoinRisk.price n)
    (P : ProbDist Y ℝ) (hp : Floor P d) (y z : Y) (hy : 0 < P y) (hz : P z = 0)
    (w : Fin m → Y) (hw : 0 < P.iid m w) (b : Bool) :
    f w (fun _ => bit y z b) = CoinRisk.rule (Binary.fixed b n) := by
  let g (u : Fin m → Y) (v : Word n) := f u (bit y z ∘ v)
  refine forced_coin hn (P.iid m) g (fun Q => ?_) w hw b
  have hh := h (testDevice P y z Q) hp
  have he : Q.expect (fun i => isNull P (bit y z i)) = Q true := by
    simp [expect,bit,isNull,hy.ne',hz]
  rw [test_loss,he] at hh
  exact hh

theorem no_oracle (hY : 3 ≤ Fintype.card Y) (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (hn : 0 < n) (m : ℕ) :
    ¬ Achievable Y d m n (CoinRisk.price n) := by
  classical
  obtain ⟨x,y,z,P,hxy,_,hp₀,hp,hpx,hpy,hpz⟩ := three hY hd
  rintro ⟨f,h⟩
  have h₀ : f (fun _ => x) (fun _ => y) = 1-CoinRisk.low n :=
    (forced_label hn h _ hp₀ x y (by simp) (by simp [hxy.symm]) _
      (by simp) true).trans (CoinRisk.right_value hn)
  have h₁ : f (fun _ => x) (fun _ => y) = CoinRisk.low n :=
    (forced_label hn h P hp y z hpy hpz (fun _ => x) (by
        simp only [iid_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        exact pow_pos (by linarith only [hpx,hd.2]) m) false).trans
        (CoinRisk.left_value hn)
  have hl : CoinRisk.low n < 1/2 := one_div_lt_one_div_of_lt (by norm_num)
    (by linarith only [sqrt_pos.mpr (show 0 < (n:ℝ) by positivity)])
  linarith only [h₀,h₁,hl]

theorem gap (hY : 3 ≤ Fintype.card Y) (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (hn : 0 < n) (m : ℕ) :
    CoinRisk.price n < minimax Y d m n := by
  let _ : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨f,h⟩ := (attained Y hd hn m).1
  exact lt_of_not_ge fun he => no_oracle hY hd hn m ⟨f,fun K hK => (h K hK).trans he⟩

end Rati.Learning.SampleConversion.BinarySource.Calibration
