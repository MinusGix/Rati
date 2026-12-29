/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateCoin
import Rati.Learning.CoinEndpoints

/-!
# Calibration with two possible readings

With both false-input labels observed the certificate mass
is zero. With one label observed, count how often the other
appears on true inputs. The two constant negative samples
are the only ones on which a decision is needed.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration.Binary
open Set Real Filter Topology ProbDist CountSimulation

variable {m n : ℕ} {d : ℝ} {K : Channel Bool Bool ℝ}

def fixed (b : Bool) (m : ℕ) : Word m := fun _ => b

def flipWord (v : Word n) : Word n := fun i => !v i

def use (g : Word n → ℝ) (w : Word m) (v : Word n) :=
  if w = fixed false m then g v else
  if w = fixed true m then g (flipWord v) else 0

theorem separate (hm : 0 < m) : fixed true m ≠ fixed false m := by
  intro he
  exact (by decide : true ≠ false) (congrFun he ⟨0,hm⟩)

theorem constant_mass (P : ProbDist Bool ℝ) (b : Bool) (m : ℕ) :
    P.iid m (fixed b m) = (P b)^m := by simp [iid_apply,fixed]

theorem point (b : Bool) (m : ℕ) :
    (dirac b (R:=ℝ)).iid m = dirac (fixed b m) := by
  ext w
  by_cases he : w = fixed b m
  · simp [he,fixed]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [dirac_apply,ite_eq_right he,iid_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem single (hm : 0 < m) (b : Bool) (hb : K false = dirac b) (g : Word n → ℝ) :
    sampleLoss K (use g (m:=m)) = CoinRisk.loss ((K true).map (certain (dirac b))) g := by
  rw [sampleLoss,hb,point,expect_dirac,CoinRisk.loss,← iid_map,expect_map,← certain_prob,hb]
  apply expect_congr
  intro v
  have he (x : Bool) : certain (dirac b) x = if b then !x else x := by
    cases b <;> cases x <;> simp [certain]
  have hh : certain (dirac b) ∘ v = if b then flipWord v else v := by
    funext i
    cases b <;> simp [he,flipWord]
  rw [hh]
  cases b <;> simp [use,separate hm]

theorem mixed (h₀ : 0 < K false false) (h₁ : 0 < K false true) :
    certified K true = 0 := by
  simp [certified,h₀.ne',h₁.ne']

theorem contributions (hm : 0 < m) (P : ProbDist Bool ℝ) (g : Word n → ℝ) (v : Word n) :
    (P.iid m).expect (fun w => use g w v ^ 2) =
      (P false)^m * g v ^ 2 + (P true)^m * g (flipWord v) ^ 2 := by
  have he (w : Word m) : use g w v ^ 2 =
      (if w = fixed false m then g v ^ 2 else 0) +
      (if w = fixed true m then g (flipWord v) ^ 2 else 0) := by
    by_cases h : w = fixed false m
    · simp [use,h,(separate hm).symm]
    by_cases h' : w = fixed true m <;> simp [use,h,h',separate hm]
  simp_rw [he]
  rw [expect_add]
  simp [expect,fixed]

theorem bound (hm : 0 < m) (h : Floor (K false) d)
    {g : Word n → ℝ} {r : ℝ} (h₁ : ∀ Q, CoinRisk.loss Q g ≤ r)
    (h₂ : ∀ p ∈ Icc d (1 - d), ∀ v,
      p ^ m * g v ^ 2 + (1 - p) ^ m * g (flipWord v) ^ 2 ≤ r) :
    sampleLoss K (use g (m:=m)) ≤ r := by
  have he : K false true = 1 - K false false := by linarith only [complement (K false)]
  rcases ((K false).nonneg false).eq_or_lt with h₀|h₀
  · have hb : K false = dirac true := by
      ext i
      cases i <;> simp [he,← h₀]
    rw [single hm true hb]
    exact h₁ _
  rcases ((K false).nonneg true).eq_or_lt with h₃|h₃
  · have hb : K false = dirac false := by
      ext i
      cases i <;> simp [complement,← h₃]
    rw [single hm false hb]
    exact h₁ _
  have hp : K false false ∈ Icc d (1-d) :=
    ⟨h false h₀,by linarith only [he,h true h₃]⟩
  rw [sampleLoss,mixed h₀ h₃]
  simp only [sub_zero]
  rw [swap _ _ (fun w v => use g w v ^ 2)]
  refine ((K true).iid n).expect_mono (g:=fun _ => r) (fun v => ?_) |>.trans_eq
    (((K true).iid n).expect_const r)
  rw [contributions hm,he]
  exact h₂ _ hp v

end Rati.Learning.SampleConversion.BinarySource.Calibration.Binary
