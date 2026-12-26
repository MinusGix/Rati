/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDouble

/-!
# The two-position gate has exactly computable row entropies
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Double
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise)

theorem toss_H : (channel n).H id = binEntropy n.p := by
  rw [Law.H_binary,(channel n).push_id true]
  rfl

private theorem bottom : (flips n).H (fun e => encode (sample ((false,false),e))) = 0 := by
  change (flips n).H (fun _ => (false,false)) = 0
  exact (flips n).H_const _

private theorem middle :
    (flips n).H (fun e => encode (sample ((false,true),e))) =
      (2-n.p) * binEntropy n.p := by
  let f := fun e => encode (sample ((false,true),e))
  have together : (flips n).H (fun w => (f w,w.1)) = (flips n).H f := by
    apply Law.H_congr
    rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> decide
  have swap : (flips n).H Prod.fst = binEntropy n.p :=
    ((channel n).prod_fst (channel n) |>.H id).trans (toss_H n)
  have before : (channel n).H (fun v => f (false,v)) = binEntropy n.p := by
    refine Eq.trans ?_ (toss_H n)
    apply Law.H_congr
    rintro (_|_) (_|_) <;> decide
  have after : (channel n).H (fun v => f (true,v)) = 0 := by
    change (channel n).H (fun _ => (true,true)) = 0
    exact (channel n).H_const _
  have a := (channel n).prod_given_fst (channel n) f
  rw [Fintype.sum_bool,before,after] at a
  change (flips n).given f Prod.fst = n.p * 0 + (1-n.p) * binEntropy n.p at a
  rw [Law.given,together,swap] at a
  change (flips n).H f = _
  linarith only [a]

private theorem middle' :
    (flips n).H (fun e => encode (sample ((true,false),e))) =
      (2-n.p) * binEntropy n.p := by
  rw [← middle,flips,← (Law.prod_swap (channel n) (channel n)).H]
  apply Law.H_congr
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> decide

private theorem top :
    (flips n).H (fun e => encode (sample ((true,true),e))) = binEntropy (n.p^2) := by
  let f := fun e : Pair => e.1 && e.2
  have m : (flips n).mass f true = n.p^2 := by
    norm_num [Law.mass,Fintype.sum_prod_type,f,flips,Law.prod_apply,channel,toss]
    ring
  rw [← m,← Law.H_binary]
  apply Law.H_congr
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> decide

def fee (p : ℝ) := (2*(2-p)*binEntropy p + binEntropy (p^2))/4

private theorem first :
    (model n).given (encode ∘ sample) Prod.fst = fee n.p := by
  rw [model,Law.prod_given_fst,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_bool,Fintype.sum_bool]
  simp only [Function.comp_apply,top,middle,middle',bottom]
  norm_num [uniform,Pair,ProbDist.uniform_apply,fee]
  ring

theorem given (i : Bool) :
    ((square n).iid 2).given encode (words 2 read i) = fee n.p := by
  rw [← (model_push n).given]
  have left : (model n).given (encode ∘ sample) (words 2 read false ∘ sample) = fee n.p := by
    refine Eq.trans ?_ (first n)
    apply Law.given_congr
    intro a b
    simp [funext_iff,Fin.forall_fin_two,words,Law.word,read,sample,Prod.ext_iff]
  cases i
  · exact left
  rw [← left,← (exchange_push n).given (encode ∘ sample) (words 2 read false ∘ sample),
    exchange_encode]
  congr 1
  funext w j
  revert j
  rw [Fin.forall_fin_two]
  exact ⟨rfl,rfl⟩

end Rati.Condensation.NoisyParity.Words.Double
