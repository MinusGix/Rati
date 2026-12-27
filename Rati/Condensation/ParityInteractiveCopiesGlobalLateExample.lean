/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateOverlap

/-!
# How much can a rare flag help at fifteen percent noise?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData

variable (l : LawData) (h : l.n.p = 0.15)
include h

theorem tail_fifteen : l.t ∈ Ioo (0.861565331195497 : ℝ) 0.861565331195498 := by
  obtain ⟨x,y⟩ := Uncertain.bias_fifteen l.n h
  rw [t,q,Uncertain.late l.high,mem_Ioo]
  constructor <;> linarith only [x,y]

theorem fifteen :
    l.onset ∈ Ioo (0.12857735562110 : ℝ) 0.12857735562111 ∧
    l.crest ∈ Ioo (0.19002082666955 : ℝ) 0.19002082666956 := by
  obtain ⟨x,y⟩ := l.tail_fifteen h
  have a := mul_lt_mul_of_pos_left x l.tpos
  have b := mul_lt_mul_of_pos_left y l.tpos
  rw [onset,crest,mem_Ioo,mem_Ioo,lt_div_iff₀ l.up,div_lt_iff₀ l.up,lt_div_iff₀ l.down,
    div_lt_iff₀ l.down,rise,fall,s,h]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [x,y,a,b]

theorem peak_fifteen :
    l.peak ∈ Ioo (0.00066819497024 : ℝ) 0.00066819497025 := by
  obtain ⟨a,b⟩ := (l.fifteen h).2
  obtain ⟨x,y⟩ := l.tail_fifteen h
  have v : 0 < 1+l.t*l.t := by have := l.tpos; positivity
  have d : l.peak = (l.q*l.q)*((1-l.crest)*l.n.p/2)/(1+l.t*l.t) := by
    rw [peak,l.width_eq,fall]
    have := l.tpos
    field_simp
  have g := congrArg (fun w => w*l.q) l.sum
  have k := congrArg (fun w => w*l.t) l.sum
  rw [d,h,mem_Ioo,lt_div_iff₀ v,div_lt_iff₀ v]
  have c := mul_lt_mul_of_pos_left x l.tpos
  have e := mul_lt_mul_of_pos_left y l.tpos
  have z := mul_pos l.qpos l.qpos
  constructor <;> linarith only [l.sum,g,k,c,e,x,y,mul_lt_mul_of_pos_right a z,
    mul_lt_mul_of_pos_right b z]

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
