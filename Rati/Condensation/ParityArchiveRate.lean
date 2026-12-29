/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityArchiveMean

/-!
# Lossless storage and exact simulation by a single deterministic table

All noises use the same public table. Neither the alphabets nor
the laws of the masks enter it. The storage gap to the many-pair
lower bound is at most logarithmic for the whole block.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Universal
open Real Set TwoReader Masks Rati.Learning Law
open CountSimulation Masks.Frozen

variable {n : ℕ} {s : Input n → Word n} {U V : Type} [Fintype U] [Fintype V]

theorem private_price (x : Noise) (hs : ∀ w, s w ∈ candidates w) (i : Bool) :
    ((square x).iid n).given (words n read i) (publicWord s) ≤ n * binEntropy x.p := by
  have ht : x.p ∈ Ioo (0 : ℝ) 1 := ⟨x.pos,by linarith only [x.small]⟩
  exact (((square x).iid n).word_prediction (words n read i) (publicWord s) Prod.fst ht).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (log_gap x).le
      (sub_nonpos.mpr (mistakes_le x hs i))))

theorem square_price (x : Noise) (hs : ∀ w, s w ∈ candidates w)
    (he : ((square x).iid n).H (publicWord s) ≤
      n * (1 - x.p) * Shell.level (agreementFlip x.p) + remainder n) :
    objective ((square x).iid n) (words n read) (publicWord s) ≤
      n * binaryRate x.p + remainder n := by
  refine (objective_le_of_rates _ _ _ (private_price x hs false)
    (private_price x hs true) he).trans ?_
  rw [reports_words,read_pair,pair_entropy,words,words,iid_H,iid_H,fair,fair,
    level_flip ⟨x.pos,x.small⟩,binaryRate,max_self,max_le_iff]
  constructor <;> exact le_of_eq (by ring)

/-- The same public table, ignoring the masks. The raw private
observations include those masks in full. -/
def send (s : Input n → Word n) (w : Block.Sample U V n) :=
  publicWord s (word n bits w)

theorem exact_experiment (μ : Law U) (ν : Law V) (s : Input n → Word n) :
    Same (Block.archive μ ν (send s)) (Block.reports μ ν n) :=
  (Block.full_iff μ ν _).mpr (fun _ _ h => congrArg Prod.snd h)

def expense (μ : Law U) (ν : Law V) (s : Input n → Word n) (x : Noise) :=
  let v := words n (Masks.obs (U:=U) (V:=V))
  worst ((law x μ ν).iid n) v (raw v (send s))

theorem lower (μ : Law U) (ν : Law V) (s : Input n → Word n) (x : Noise) :
    n * binaryRate x.p ≤ expense μ ν s x := by
  have h := block_lower (law x μ ν) Masks.obs n
  rw [private_mask_rate] at h
  exact h.trans (best_le (x:=words n Masks.obs) ((law x μ ν).iid n).push_id
    (raw_decodes _ (send s)))

omit [Fintype U] [Fintype V] in
theorem masked_reads (i : Bool) :
    Function.FactorsThrough (words n read i ∘ word n (bits (U:=U) (V:=V)))
      (words n Masks.obs i) := fun _ _ e => funext fun j => reads i (congrFun e j)

theorem masked_info (x : Noise) (μ : Law U) (ν : Law V) (n : ℕ) :
    info ((law x μ ν).iid n) (words n Masks.obs) ≤ info ((square x).iid n) (words n read) := by
  rw [info_words,info_words,Masks.info_eq,square_info]

/-- Any message determined by the bits alone can be used on all
the masked inputs without increasing the cost. -/
theorem masks_le_label {B : Type} (μ : Law U) (ν : Law V) (f : Input n → B) (x : Noise) :
    let y := words n (Masks.obs (U:=U) (V:=V))
    worst ((law x μ ν).iid n) y (raw y (f ∘ word n bits)) ≤
      objective ((square x).iid n) (words n read) f := by
  have push := (bits_push x μ ν).iid n
  dsimp only
  rw [raw_worst]
  exact (objective_refinement push masked_reads (masked_info x μ ν n) _).trans_eq
    (objective_pull push (words n read) f)

theorem masks_le (μ : Law U) (ν : Law V) (s : Input n → Word n) (x : Noise) :
    expense μ ν s x ≤ objective ((square x).iid n) (words n read) (publicWord s) :=
  masks_le_label μ ν (publicWord s) x

/-- Every quantifier on the masks and the noise is inside the
existence of the deterministic table. -/
theorem universal (hn : 0 < n) :
    ∃ s : Input n → Word n,
      (∀ w i, (changes w i (s w)).card ≤ (different w).card) ∧
      ∀ {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (ν : Law B),
        Same (Block.archive μ ν (send s)) (Block.reports μ ν n) ∧
        Decodes (words n Masks.obs) (raw (words n Masks.obs) (send (U:=A) (V:=B) s)) ∧
        ∀ x : Noise, expense μ ν s x ∈
          Icc (n * binaryRate x.p) (n * binaryRate x.p + remainder n) := by
  obtain ⟨s,hs,he⟩ := common_table hn
  exact ⟨s,fun w => distance w (hs w),fun {_ _} _ _ μ ν =>
    ⟨exact_experiment μ ν s,raw_decodes _ _,fun x =>
      ⟨lower μ ν s x,(masks_le μ ν s x).trans (square_price x hs (he x))⟩⟩⟩

end Rati.Condensation.NoisyParity.Words.Universal
