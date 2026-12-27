/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateExtra

/-!
# The uniform bound over both speakers and both marked bits
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData) {μ : Law Bool} {r : Bool} (e : μ.p r = l.q) {m k : Mode}

include e

theorem improved_row (v : Repeats l.n k) (u o j : Bool) (i : Quad) :
    let K := Dialogue.signal μ μ (short r (!u,o,.rare))
    let G := l.improved (l.low_fit v).draw (exposed o j)
    let L := Dialogue.signal μ μ (short r (u,j,k))
    tvDist (L (state u j i)) (G.comp K (state u j i)) ≤ l.betterError o j i := by
  obtain ⟨x,y⟩ := column e u o j i
  dsimp only [betterError]
  split
  · rename_i b
    subst i
    rw [ite_eq_left rfl] at y
    rw [show quiet l.q (exposed o j) = l.t by unfold exposed; split <;> rfl] at x
    rw [← l.matched_mass (exposed o j)]
    refine overlap_le _ (fun a => ?_) (l.improved_le v o j x y)
    rw [rows μ _ _ r v.1,e]
    exact l.matched_target v o j a
  rename_i b
  rw [ite_eq_right b] at y
  rw [← Scheme.remaining]
  have a : l.q ∈ Icc (0 : ℝ) 1 := ⟨l.qpos.le,l.small.2.trans (by norm_num)⟩
  refine overlap_le _ (fun j => ?_) (fun z => ?_)
  · rw [rows μ _ _ r v.1,e]
    exact (l.low_fit v).target a (flags l.small k).1.1 i _
  rw [l.unchanged x y]
  apply le_trans ((l.low_fit v).source a i z)
  obtain ⟨c,d⟩ := z
  cases c <;> cases d <;>
    simp [four,base,Scheme.Fits.draw]
  linarith

theorem left_strong (u o j : Bool) (v : Repeats l.n k) :
    l.Bounds (view μ r (!u,o,.rare)) (view μ r (u,j,k)) (l.leftCost true) :=
  l.bounds_of_simulation (shorten μ r _) (l.plain v u j r μ)
    (l.simulate u j (l.better_cap o j) (l.improved_row e v u o j) (l.better_sum o j).le)

theorem upper_opposite (u o j : Bool) (w : Repeats l.n m) (v : Repeats l.n k) :
    l.Bounds (view μ r (!u,o,m)) (view μ r (u,j,k)) (l.loss (decide (m = .rare))) := by
  refine l.bounds_min ?_ (l.outer e u o j w v)
  by_cases b : m = .rare
  · subst m
    exact l.left_strong e u o j v
  rw [decide_eq_false b]
  exact l.left_weak e u o j w v

theorem upper (a d : Plan) (w : Repeats l.n a.2.2) (v : Repeats l.n d.2.2) :
    l.Bounds (view μ r a) (view μ r d) (l.loss (decide (a.2.2 = .rare))) := by
  rcases a with ⟨b,o,m⟩
  rcases d with ⟨c,j,k⟩
  by_cases z : b = c
  · subst c
    have h := (same_mark e l.small b o j m v.1).trans (l.floor_loss (decide (m = .rare)))
    intro A f g u p
    obtain ⟨_,⟨prior,_,rfl⟩,x⟩ := p
    have r := (Channel.gains_iff (view μ r (b,o,m)) (view μ r (b,j,k)) prior).mp
      (Channel.mem_gains _ _ x)
    obtain ⟨D,i,n,y,t,d⟩ := r
    rw [← sub_le_iff_le_add',d,sub_le_iff_le_add']
    exact (Channel.simulates_iff_deficiency.mpr h).bayes
      (Channel.deficiency_nonneg.trans h) prior t
  obtain rfl : b = !c := by cases b <;> cases c <;> simp_all
  exact l.upper_opposite e c o j w v

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
