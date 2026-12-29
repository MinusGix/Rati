/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedTable
import Rati.Condensation.ParityArchiveRate
import Rati.Condensation.ParityDistortionWords

/-!
# Testing the two forecasts against the unrestricted optimum

The public record contains both guesses and the count. For the
lower bound even the unrestricted prediction theorem applies.
The upper bound uses entropy and the two forecasts separately.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Universal Masks.Frozen

variable {n : ℕ} {t v : ℝ} {U V : Type} (s : Input n → Input n)
    [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) (x : Noise)

def publish (w : Block.Sample U V n) := record s (word n bits w)

def bill (x : Noise) :=
  let y := words n (Masks.obs (U:=U) (V:=V))
  worst ((law x μ ν).iid n) y (raw y (publish s))

theorem supplies : Same (Block.archive μ ν (publish s)) (Block.reports μ ν n) :=
  (Block.full_iff μ ν _).mpr (fun _ _ h => congrArg Prod.snd h)

theorem forecast_identity (i : Bool) :
    ((law x μ ν).iid n).mistakes (words n read i ∘ word n bits) (publish s)
      (fun a => read i ∘ a.1) = forecasts s x i :=
  ((bits_push x μ ν).iid n).expect (fun w => errors i w (s w))

theorem meets_floor (floor : Distortion.Floor x n t v)
    (h : ∀ i, forecasts s x i ≤ n * t) : v ≤ bill s μ ν x := by
  let y := words n (Masks.obs (U:=U) (V:=V))
  let d := Sum.elim (fun a : Input n × Fin (n+1) => a.1)
    (fun _ : Fin n → (Bool × U) ⊕ (Bool × V) => (fun _ => (false,false) : Input n))
  refine floor ((bits_push x μ ν).iid n) masked_reads
    (masked_info x μ ν n) (raw_decodes y (publish s)) d ?_
  rw [Distortion.mean_loss]
  have eq : raw y (publish s) Finset.univ = Sum.inl ∘ publish s := by
    funext w
    simp [raw]
  rw [eq]
  have e (i) := forecast_identity s μ ν x i
  refine le_trans (b:=(forecasts s x false + forecasts s x true)/2) ?_ ?_
  · exact le_of_eq (congrArg (fun y : ℝ => y/2) (congrArg₂ (· + ·) (e false) (e true)))
  linarith only [h false,h true]

theorem above (hn : 0 < n) (ht : 0 < t) (h : ∀ i, forecasts s x i ≤ n * t) :
    n * Distortion.cost x.p t < bill s μ ν x := by
  obtain ⟨ε,pos,floor⟩ := Distortion.uniform_gap x ht hn
  exact (lt_add_of_pos_right _ pos).trans_le (meets_floor s μ ν x floor h)

theorem under (ht : t ∈ Ioc (0 : ℝ) x.p)
    (h : ∀ i, forecasts s x i ≤ n * t) (c : ((square x).iid n).H (record s) ≤ v) :
    bill s μ ν x ≤ n * (binEntropy t - log 2) + v := by
  have small : t < (1/2:ℝ) := ht.2.trans_lt x.small
  have privateRate (i) : ((square x).iid n).given (words n read i) (record s) ≤
      n * binEntropy t := by
    have unit : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1,by linarith⟩
    have z : ((square x).iid n).mistakes (words n read i) (record s)
        (fun b => read i ∘ b.1) ≤ n * t := h i
    refine (((square x).iid n).word_prediction (words n read i) (record s)
      (fun b => read i ∘ b.1) unit).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ?_ (sub_nonpos.mpr z)))
    exact sub_nonneg.mpr (log_le_log ht.1 (by linarith))
  have mono : binEntropy t ≤ binEntropy x.p :=
    binEntropy_strictMonoOn.monotoneOn
      ⟨ht.1.le,by linarith⟩ ⟨x.pos.le,by linarith only [x.small]⟩ ht.2
  refine (masks_le_label μ ν (record s) x).trans
    ((objective_le_of_rates _ _ _ (privateRate false) (privateRate true) c).trans ?_)
  rw [reports_words,read_pair,pair_entropy,words,words,iid_H,iid_H,fair,fair,
    max_self,max_le_iff]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left mono (Nat.cast_nonneg n)]

end Rati.Condensation.NoisyParity.Words.Fitted
