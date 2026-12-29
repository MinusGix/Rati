/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateUniform
import Rati.Learning.QuadraticSupply

/-!
# An optimal finite calibration rule always exists

Project a closed set of guarantees and rules onto the first
coordinate. Clipping makes the space of rules compact,
even though a certificate depends discontinuously on a row.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {Y : Type*} [Fintype Y] {d r : ℝ} {m n : ℕ}

theorem clipped (K : Channel Bool Y ℝ) (f : (Fin m → Y) → (Fin n → Y) → ℝ) :
    sampleLoss K (fun w v => clipUnit (f w v)) ≤ sampleLoss K f := by
  apply expect_mono
  intro w
  apply expect_mono
  intro v
  apply sq_le_sq.mpr
  rw [abs_sub_comm,abs_sub_comm (f w v)]
  exact clip_error (cert_mem K) _

theorem closed (Y : Type*) [Fintype Y] (d : ℝ) (m n : ℕ) :
    IsClosed {r | Achievable Y d m n r} := by
  let F := (Fin m → Y) → (Fin n → Y) → Icc (0:ℝ) 1
  let G (f : F) := fun w v => (f w v).val
  let S := {z : ℝ × F | ∀ K, Floor (K false) d → sampleLoss K (G z.2) ≤ z.1}
  have hs : IsClosed S := by
    unfold S
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun K => isClosed_iInter fun h => isClosed_le ?_ continuous_fst
    unfold sampleLoss G expect
    fun_prop
  have he : {r | Achievable Y d m n r} = Prod.fst '' S := by
    ext r
    constructor
    · rintro ⟨f,h⟩
      exact ⟨(r,fun w v => ⟨_,clipUnit_mem (f w v)⟩),fun K hK =>
        (clipped K f).trans (h K hK),rfl⟩
    rintro ⟨⟨s,f⟩,hf,rfl⟩
    exact ⟨G f,hf⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

theorem attained (Y : Type*) [Fintype Y] [Nontrivial Y]
    (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) (hn : 0 < n) (m : ℕ) :
    IsLeast {r | Achievable Y d m n r} (minimax Y d m n) := by
  have hu := formula_upper Y hd hn m
  have hb : BddBelow {r | Achievable Y d m n r} :=
    ⟨0,fun _ h => (price_bound hd hn (show Achievable Y d m n _ from h)).1.le⟩
  exact ⟨(closed Y d m n).csInf_mem ⟨_,hu⟩ hb,fun _ h => csInf_le hb h⟩

end Rati.Learning.SampleConversion.BinarySource.Calibration
