/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateCoin
import Rati.Learning.CertificateUnseen
import Rati.Learning.CertificateAtom

/-!
# Why a third label changes calibration

On false, the instrument outputs x or occasionally y. On true,
it outputs y or z. Only z is conclusive. Compare an instrument
where false always gives x, so either y or z would be conclusive.
With no y seen on false, one set of data has to serve both cases.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

open CountSimulation
variable {Y : Type*} [Fintype Y] {m n : ℕ} {r d : ℝ}

def Achievable (Y : Type*) [Fintype Y] (d : ℝ) (m n : ℕ) (r : ℝ) : Prop :=
  ∃ f : (Fin m → Y) → (Fin n → Y) → ℝ, ∀ K, Floor (K false) d → sampleLoss K f ≤ r

open Classical in
def testDevice (P : ProbDist Y ℝ) (y z : Y) (Q : ProbDist Bool ℝ) : Channel Bool Y ℝ where
  kernel a := if a then Q.map (bit y z) else P

theorem test_loss (P : ProbDist Y ℝ) (y z : Y) (Q : ProbDist Bool ℝ)
    (f : (Fin m → Y) → (Fin n → Y) → ℝ) :
    sampleLoss (testDevice P y z Q) f = (P.iid m).expect fun w =>
      (Q.iid n).expect fun v =>
        (f w (bit y z ∘ v) - (Q.expect fun i => isNull P (bit y z i)))^2 := by
  classical
  rw [sampleLoss,← exact_mean]
  change (P.iid m).expect (fun w => ((Q.map (bit y z)).iid n).expect
    (fun v => (f w v - (Q.map (bit y z)).expect (isNull P))^2)) = _
  simp only [← iid_map,expect_map]

open Classical in
theorem deterministic (x : Y) (m : ℕ) :
    (dirac (R:=ℝ) x).iid m = dirac (fun _ => x) := by
  classical
  ext w
  by_cases h : w = fun _ => x
  · simp [h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [iid_apply,dirac_apply,ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

open Classical in
/-- Two possible false-input laws for the three-label comparison.
Switching from a point mass to P makes y possible and still
leaves z available as a certificate. -/
theorem three (hY : 3 ≤ Fintype.card Y) (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ (x y z : Y) (P : ProbDist Y ℝ),
      x ≠ y ∧ x ≠ z ∧ Floor (dirac (R:=ℝ) x) d ∧ Floor P d ∧
        P x = 1-d ∧ 0 < P y ∧ P z = 0 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card Y by simpa)
  let x := e 0
  let y := e 1
  let z := e 2
  have hxy : x ≠ y := e.injective.ne (by decide)
  have hxz : x ≠ z := e.injective.ne (by decide)
  have hyz : y ≠ z := e.injective.ne (by decide)
  have hu : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,by linarith only [hd.2]⟩
  let P := mix d hu.1 hu.2 (dirac x) (dirac y)
  have hp : Floor P d := pair_floor hxy hu (by linarith only [hd.2]) (Or.inr le_rfl)
  have hp₀ : Floor (dirac x (R:=ℝ)) d := by
    intro i
    by_cases he : i = x
    · simpa [he] using hu.2
    simp [he]
  refine ⟨x,y,z,P,hxy,hxz,hp₀,hp,?_,?_,?_⟩
  · simp [P,hxy]
  · simpa [P,hxy.symm] using hd.1
  simp [P,hxz.symm,hyz.symm]

theorem reduction (hY : 3 ≤ Fintype.card Y) (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (hr : Achievable Y d m n r) :
    ∃ g : Word n → ℝ, ∀ Q, CoinRisk.loss Q g + (1-d)^m * (1-Q true)^2 ≤
        r + 4*(1-d)^m*√r := by
  classical
  obtain ⟨x,y,z,P,hxy,hxz,hp₀,hp,hpx,hpy,hpz⟩ := three hY hd
  obtain ⟨f,h⟩ := hr
  let w₀ : Fin m → Y := fun _ => x
  have hm : P.iid m w₀ = (1-d)^m := by simp [w₀,hpx]
  let G (w : Fin m → Y) (v : Word n) := f w (bit y z ∘ v)
  refine ⟨mean (P.iid m) G,fun Q => ?_⟩
  have h₀ := h (testDevice (dirac x) y z Q) hp₀
  have h₁ := h (testDevice P y z Q) hp
  have he : Q.expect (fun i => isNull (dirac x) (bit y z i)) = 1 := by
    rw [show (fun i => isNull (dirac x) (bit y z i)) = (fun _ => 1) from
      funext fun i => by cases i <;> simp [isNull,bit,hxz.symm,hxy.symm],expect_const]
  have ht : Q.expect (fun i => isNull P (bit y z i)) = Q true := by
    simp [expect,bit,isNull,hpy.ne',hpz]
  rw [test_loss,he,deterministic,expect_dirac] at h₀
  rw [test_loss,ht] at h₁
  rw [← hm]
  exact shared (P.iid m) (Q.iid n) G w₀ ⟨Q.nonneg true,Q.le_one true⟩ h₀ h₁

end Rati.Learning.SampleConversion.BinarySource.Calibration
