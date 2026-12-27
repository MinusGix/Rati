/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueForecast
import Rati.Condensation.ParityDialogueNumbers
import Rati.Condensation.ParityDialogueLaws

/-!
# Two optimal predictions on the same binary masks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

variable {U V : Type} [Fintype U] [Fintype V]
  {μ : Law U} {ν : Law V} {n : Noise} {q r : ℝ}

/-- A price and prediction guarantee on a prescribed source. -/
def Profile (n : Noise) (μ : Law U) (ν : Law V) (e : Bool → ℝ) : Prop :=
  ∃ s : World U V → Bool × Bool, Exchange id s ∧
    worst (law n μ ν) obs (raw obs s) = value n ∧ (law n μ ν).Predicts parity s e

theorem Wins.profile (w : Wins n q r) (u : Weak.HasEvent μ q) (v : Weak.HasEvent ν r) :
    Profile n μ ν (Risk.rate n.p q r) := by
  have x := event_bounds u
  have y := event_bounds v
  obtain ⟨l,hl⟩ := u
  obtain ⟨k,hk⟩ := v
  let f := fun i : Bool × U => i.1 && l i.2
  let g := fun j : Bool × V => j.1 && k j.2
  refine ⟨priority l k,⟨Bool,Bool,inferInstance,inferInstance,f,
    fun a j => !a && j.1 && k j.2,fun _ _ => Iff.rfl⟩,?_,?_⟩
  · rw [Priority.worst_eq,hl,hk]
    exact (phase n x y).mpr w
  apply Risk.predict_marked _ x.1 y.1 w.readable
  refine ⟨f,g,Or.inl ?_,?_⟩
  · simp [rate_ofMask,onBit,f,g,hl,hk]
    simp [Law.mass]
  simp [flags,priority,Local.reply,Masks.reply,flag,f,g,Bool.and_assoc]

/-- Both predictions are attained without changing the source,
either mask law or even the first mark rate. -/
theorem same_source :
    ∃ μ ν : Law Bool,
      Profile switchNoise μ ν (Risk.rate switchNoise.p (fullRate switchNoise) 1) ∧
      Profile switchNoise μ ν
        (Risk.rate switchNoise.p (fullRate switchNoise) (short switchNoise)) := by
  obtain ⟨μ,x⟩ := Weak.HasEvent.binary (Ioo_subset_Icc_self switch_pin.first)
  obtain ⟨ν,y⟩ := Weak.HasEvent.binary (Ioo_subset_Icc_self switch_pin.second)
  exact ⟨μ,ν,Wins.profile (Or.inl ⟨le_rfl,rfl,rfl⟩) x (Weak.HasEvent.full _),
    Wins.profile (Or.inr ⟨le_rfl,switch_pin⟩) x y⟩

theorem switch_errors :
    let e := Risk.rate switchNoise.p (fullRate switchNoise)
    e 1 false ∈ Ioo (0.085851958282589 : ℝ) 0.085851958282590 ∧
    e 1 true ∈ Ioo (0.009524576220238 : ℝ) 0.009524576220239 ∧
    e (short switchNoise) false ∈ Ioo (0.314687215845440 : ℝ) 0.314687215845441 ∧
    e (short switchNoise) true ∈ Ioo (0.307804774492026 : ℝ) 0.307804774492028 := by
  let n := switchNoise
  let x := fullRate n
  let y := short n
  have p : n.p ∈ Icc (0.095376534502827770 : ℝ) 0.095376534502827774 := by
    have k := switch_bracket
    norm_num [lowP,highP] at k ⊢
    exact Ioo_subset_Icc_self k
  have q : x ∈ Icc (0.19972577678329980 : ℝ) 0.19972577678329982 := by
    have k := switch_first
    norm_num [xLo,xHi] at k ⊢
    exact Ioo_subset_Icc_self k
  have r : y ∈ Icc (0.27188651725568251 : ℝ) 0.27188651725568257 := by
    have k := switch_second
    norm_num [yLo,yHi] at k ⊢
    exact Ioo_subset_Icc_self k
  have a : 1-n.p ∈ Icc (0.904623465497172226 : ℝ) 0.904623465497172230 := by
    constructor <;> linarith only [p.1,p.2]
  have c : 1-2*n.p ∈ Icc (0.809246930994344452 : ℝ) 0.809246930994344460 := by
    constructor <;> linarith only [p.1,p.2]
  have prod {x y l h u v : ℝ} (i : x ∈ Icc l h) (j : y ∈ Icc u v) (m : 0 ≤ l) (t : 0 ≤ u) :
      x*y ∈ Icc (l*u) (h*v) :=
    ⟨mul_le_mul i.1 j.1 t (m.trans i.1),mul_le_mul i.2 j.2 (t.trans j.1) ((m.trans i.1).trans i.2)⟩
  have qr := prod (prod a q (by norm_num) (by norm_num)) r (by norm_num) (by norm_num)
  have pq := prod p q (by norm_num) (by norm_num)
  have cq := prod c q (by norm_num) (by norm_num)
  have cr := prod c r (by norm_num) (by norm_num)
  dsimp only
  rw [(full_error _ _).1,(full_error _ _).2,(Risk.formula _ _ _).1,(Risk.formula _ _ _).2]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [q.1,q.2,r.1,r.2,p.1,p.2,pq.1,pq.2,qr.1,qr.2,cq.1,cq.2,cr.1,cr.2]

end Rati.Condensation.NoisyParity.Masks.Dialogue
