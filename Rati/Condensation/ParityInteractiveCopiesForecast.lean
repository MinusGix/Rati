/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesNumbers
import Rati.Condensation.ParityInteractiveCopiesMinimum
import Rati.Condensation.ParityInteractiveOneForecast
import Rati.Condensation.ParityDialogueForecast
import Rati.Condensation.ParityBinaryMargins

/-!
# The prediction choice at the binary-copy crossing
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {n : Noise} {r : ℝ}

theorem rate_lt_corr (n : Noise) : rate n < 1 - 2*n.p :=
  lt_trans ((OneWay.mark_compare n (unit n)).1.mpr
    (lt_sub_iff_add_lt.mp (below_mark n))) (OneWay.mark_lt_corr n)

theorem readable (n : Noise) : (1-n.p)*rate n ≤ 1 - 2*n.p := by
  linarith only [rate_lt_corr n,mul_pos n.pos (rate_mem n).1]

/-- Either the full reply or a second equal mark works. When both
are optimal the first public message and the two laws stay fixed. -/
theorem predict {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    {u : U → Bool} {v : V → Bool} (a : μ.mass u true = rate n) (b : ν.mass v true = r)
    (p : (n.p ≤ switchNoise.p ∧ r = 1) ∨ (switchNoise.p ≤ n.p ∧ r = rate n)) :
    Transcript 2 (priority u v) ∧ worst (law n μ ν) obs (raw obs (priority u v)) = value n ∧
    (law n μ ν).Predicts parity (priority u v) (Risk.rate n.p (rate n) r) := by
  have k := Dialogue.priority_ordered a b
  refine ⟨marked k,?_,Risk.predict_marked k (rate_mem n).1.le
    (event_bounds (μ := ν) ⟨v,b⟩).1 (readable n)⟩
  rw [Priority.worst_eq,a,b]
  rcases p with ⟨l,rfl⟩|⟨h,rfl⟩
  · rw [early l,before l,Dialogue.full_cost]
  exact matched h

theorem same_source :
    let n := switchNoise
    let q := rate n
    ∃ (μ : Law Bool) (u : Bool → Bool), μ.mass u true = q ∧
      ∀ v : Bool → Bool, μ.mass v true = 1 ∨ μ.mass v true = q →
        Transcript 2 (priority u v) ∧
        worst (law n μ μ) obs (raw obs (priority u v)) = value n ∧
        (law n μ μ).Predicts parity (priority u v) (Risk.rate n.p q (μ.mass v true)) := by
  obtain ⟨μ,u,k⟩ := Weak.HasEvent.binary (unit switchNoise)
  exact ⟨μ,u,k,fun v h => predict k rfl (h.imp (fun w => ⟨le_rfl,w⟩) (fun w => ⟨le_rfl,w⟩))⟩

theorem switch_errors :
    let n := switchNoise
    let q := rate n
    Risk.rate n.p q 1 false ∈ Ioo (0.08887787 : ℝ) 0.08887788 ∧
    Risk.rate n.p q 1 true ∈ Ioo (0.01021096 : ℝ) 0.01021097 ∧
    (∀ i, Risk.rate n.p q q i ∈ Ioo (0.33345834 : ℝ) 0.33345835) := by
  have p := bracket
  have q := switch_bounds.1
  norm_num [lowP,highP,xLo,xHi] at p q
  have a := mul_le_mul p.1.le q.1.le (by norm_num) switchNoise.pos.le
  have b := mul_le_mul p.2.le q.2.le (rate_mem switchNoise).1.le (by norm_num)
  have c : (1-switchNoise.p)*rate switchNoise ∈ Icc (0.185675218 : ℝ) 0.185675221 := by
    constructor <;> linarith only [a,b,q.1,q.2]
  have d := mul_le_mul c.1 q.1.le (by norm_num) (le_trans (by norm_num) c.1)
  have e := mul_le_mul c.2 q.2.le (rate_mem switchNoise).1.le (by norm_num)
  dsimp only
  rw [(Dialogue.full_error _ _).1,(Dialogue.full_error _ _).2]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun i => ?_⟩
  · linarith only [a,b,p.1,p.2]
  · linarith only [a,b,p.1,p.2]
  · linarith only [a]
  · linarith only [b]
  rw [Binary.base_eq,Binary.baseError,sq,← mul_assoc]
  simp only [mem_Ioo]
  constructor <;> linarith only [c.1,c.2,d,e]

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
