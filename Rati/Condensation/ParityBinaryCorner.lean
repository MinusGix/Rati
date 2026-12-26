/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryDefect

/-!
# The cost of a single marked intersection
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

variable {S : Type} [Fintype S] (a : ProbDist S ℝ)

theorem capped {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 2)) (low : ∀ s, a s ≤ 1 - c) :
    binEntropy c ≤ entropy a := by
  have k := pack Finset.univ (fun s => a s) (fun s _ => a.nonneg s) (c := 1 - c)
    (fun s _ => low s) a.sum_eq_one (by linarith only [hc.1]) (by linarith only [hc.2]) le_rfl
  rw [show 1-(1 - c) = c by ring] at k
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,add_comm]
  exact k

theorem binary_le (s : S) : binEntropy (a s) ≤ entropy a := by
  classical
  have e := a.sum_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at e
  have n := unit a s
  have r := pack (Finset.univ.erase s) (fun j => a j) (fun j _ => a.nonneg j)
    (c := 1-a s) (t := 1-a s)
    (fun j h => by linarith only [pair_le a (Finset.ne_of_mem_erase h)])
    (by linarith only [e]) le_rfl (by linarith only [n.2]) (sub_le_self _ n.1)
  rw [entropy,← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact add_le_add le_rfl (by simpa using r)

theorem freq_le (s : S) : binEntropy (1 - a s) ≤ entropy a := by
  rw [binEntropy_one_sub]
  exact binary_le a s

/-- If little entropy remains after the silence indicator, one rare
label must carry all but four hundredths of the nonsilent probability. -/
theorem concentrated {z : S} (small : a z ≤ 0.18)
    (cheap : entropy a < binEntropy (a z) + 0.08) :
    ∃ s, s ≠ z ∧ 1 - a z - 0.04 < a s := by
  classical
  by_contra! cap
  let c := 1 - a z - 0.04
  have e := a.sum_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at e
  have u := a.nonneg z
  have r := pack (Finset.univ.erase z) (fun j => a j) (fun j _ => a.nonneg j)
    (c := c) (t := 1-a z) (fun j h => cap j (Finset.ne_of_mem_erase h))
    (by linarith only [e]) (by unfold c; linarith) (by unfold c; linarith) (sub_le_self _ u)
  have d := atom_anti (u := c) (v := 1-a z) (by unfold c; linarith) (by unfold c; linarith)
  have f : (0.08 : ℝ) ≤ negMulLog 0.04 := by
    have l := log_le_log (by norm_num) (show (0.04 : ℝ) ≤ (2^3)⁻¹ by norm_num)
    rw [log_inv,log_pow] at l
    rw [negMulLog]
    norm_num at l
    linarith only [ln_two.1,l]
  rw [entropy,← Finset.add_sum_erase _ _ (Finset.mem_univ z),
    binEntropy_eq_negMulLog_add_negMulLog_one_sub] at cheap
  rw [show 1-a z-c = 0.04 by unfold c; ring] at r
  linarith only [d,f,r,cheap]

namespace Channel

variable {n : Noise} {I J : Type} [Fintype I] [Fintype J]
    (T : Channel n I J S)

/-- One marked line of each reader with the same marginal probability. -/
structure Corner (x r : ℝ) (i : I) (j : J) : Prop where
  left : T.x.marginal.p i = x
  right : T.y.marginal.p j = x
  density : T.grid.ratio (i, j) = r

namespace Corner
variable {T} {x r c k δ : ℝ} {i : I} {j : J} (e : T.Corner x r i j)
include e

theorem flip : T.swap.Corner x r j i :=
  ⟨e.right,e.left,(T.grid.ratio_swap (i, j)).trans e.density⟩

theorem pos : 0 < x := (T.x.marginal.pos i).trans_eq e.left

theorem density_pos : 0 < r := (T.grid.ratio_pos (i, j)).trans_eq e.density

theorem prob : T.P (i, j) = x * x * r := by
  change T.x.marginal.p i * T.y.marginal.p j * T.grid.ratio (i, j) = _
  rw [e.density,e.left,e.right]

theorem cond : T.grid.cond i j = x * r := by
  change T.y.marginal.p j * T.grid.ratio (i, j) = _
  rw [e.density,e.right]

theorem shared {u : ℝ} {s : S} (ne : s ≠ T.z)
    (a : u ≤ T.line i s) (b : u ≤ T.swap.line j s) (p : 0 < u)
    (pos : 0 ≤ k) (bound : k * T.mass ≤ u * u) :
    x * x * (k / 2 - 0.6932 * r) ≤ T.room := by
  have h := T.common_label ne a b p pos bound
  rw [e.left,e.right,e.prob] at h
  linarith only [h]

/-- On one of the marked lines we can afford a full binary entropy
charge at rate δ. A random split pays the shortfall in the joint cost. -/
private theorem loser (hc : c ∈ Icc (0 : ℝ) (1 / 2)) (cap : c ≤ x * r) (a : 0 ≤ δ)
    (budget : δ * binEntropy c ≤ 1.386 * (x * r))
    {s t : S} (hs : s ≠ T.z) (ht : t ≠ T.z) (ne : s ≠ t)
    (big : 1 - c < T.line i s) (le : T.law (i, j) s ≤ T.law (i, j) t) :
    x * δ * binEntropy c ≤ x * δ * entropy (T.line i) + T.room := by
  let y := T.law (i, j) s
  have u : y ∈ Icc (0 : ℝ) 1 := unit _ _
  have m := sub_nonneg.mpr u.2
  have small := mul_le_of_le_one_left hc.1 (sub_le_self (1 : ℝ) u.1)
  have b : binEntropy ((1-y)*c) ≤ entropy (T.line i) := by
    apply capped _ ⟨mul_nonneg m hc.1,small.trans hc.2⟩
    intro l
    by_cases eq : l = s
    · rw [eq]
      have p := T.one_cell i j s
      rw [e.cond] at p
      dsimp [y] at *
      linarith only [p,mul_le_mul_of_nonneg_left cap m]
    linarith only [pair_le (T.line i) eq,big,small,hc.2]
  have d := strictConcave_binEntropy.concaveOn.2 (show c ∈ Icc (0 : ℝ) 1 from
    ⟨hc.1,by linarith only [hc.2]⟩) (left_mem_Icc.mpr zero_le_one)
    m u.1 (by ring)
  simp only [smul_eq_mul,mul_zero,binEntropy_zero,add_zero] at d
  have g := T.split_label hs ht ne (i, j) le
  rw [e.prob] at g
  change x * x * r * (1.386 * y) ≤ T.room at g
  linarith only [g,mul_le_mul_of_nonneg_left (d.trans b) (mul_nonneg e.pos.le a),
    mul_le_mul_of_nonneg_left budget (mul_nonneg e.pos.le u.1)]

theorem bill_of_shared (hc : c ∈ Icc (0 : ℝ) (1 / 2)) (cap : c ≤ x * r) (a : 0 ≤ δ)
    (budget : δ * binEntropy c ≤ 1.386 * (x * r))
    (same : ∀ s, s ≠ T.z → 1 - c < T.line i s → 1 - c < T.swap.line j s →
      x * δ * binEntropy c ≤ x * δ * entropy (T.line i) + T.room ∨
      x * δ * binEntropy c ≤ x * δ * entropy (T.swap.line j) + T.room)
    (left : T.line i T.z ≤ 1 / 2) (right : T.swap.line j T.z ≤ 1 / 2) :
    x * δ * binEntropy c ≤ x * δ * entropy (T.line i) + T.room ∨
    x * δ * binEntropy c ≤ x * δ * entropy (T.swap.line j) + T.room := by
  have xd := mul_nonneg e.pos.le a
  by_cases sm : ∀ s, T.line i s ≤ 1 - c
  · exact Or.inl (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (capped _ hc sm) xd) T.room_nn)
  by_cases low : ∀ s, T.swap.line j s ≤ 1 - c
  · exact Or.inr (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (capped _ hc low) xd) T.room_nn)
  push Not at sm low
  obtain ⟨s,hs⟩ := sm
  obtain ⟨t,ht⟩ := low
  have ps : s ≠ T.z := by rintro rfl; linarith only [left,hs,hc.2]
  have pt : t ≠ T.z := by rintro rfl; linarith only [right,ht,hc.2]
  by_cases eq : s = t
  · subst t
    exact same s ps hs ht
  rcases le_total (T.law (i,j) s) (T.law (i,j) t) with l|l
  · exact Or.inl (e.loser hc cap a budget ps pt eq hs l)
  right
  rw [← T.swap_room]
  exact e.flip.loser hc cap a budget pt ps (Ne.symm eq) ht l

theorem bill (hc : c ∈ Icc (0 : ℝ) (1 / 2)) (cap : c ≤ x * r) (a : 0 ≤ δ)
    (budget : δ * binEntropy c ≤ 1.386 * (x * r))
    (pos : 0 ≤ k) (bound : k * T.mass ≤ (1 - c) * (1 - c))
    (price : δ * binEntropy c ≤ x * (k / 2 - 0.6932 * r))
    (left : T.line i T.z ≤ 1 / 2) (right : T.swap.line j T.z ≤ 1 / 2) :
    x * δ * binEntropy c ≤ x * δ * entropy (T.line i) + T.room ∨
    x * δ * binEntropy c ≤ x * δ * entropy (T.swap.line j) + T.room := by
  refine e.bill_of_shared hc cap a budget ?_ left right
  intro s ps hs ht
  have h := e.shared ps hs.le ht.le (by linarith only [hc.2]) pos bound
  have nn : 0 ≤ entropy (T.line i) :=
    (binEntropy_nonneg (unit _ T.z).1 (unit _ T.z).2).trans (binary_le (T.line i) T.z)
  left
  linarith only [h,mul_le_mul_of_nonneg_left price e.pos.le,
    mul_nonneg (mul_nonneg e.pos.le a) nn]

/-- If the lines have appreciable silent mass, retaining the full
rare-label partition buys extra entropy on at least one of them.
The alternatives are an almost empty collision or a joint surcharge. -/
theorem split (hx : 0.075 ≤ x) (hr : r ∈ Icc (1.6 : ℝ) 1.68) (m : T.mass ≤ 0.155)
    (a : T.line i T.z ≤ 0.18) (b : T.swap.line j T.z ≤ 0.18) :
    binEntropy (T.line i T.z) + 0.08 ≤ entropy (T.line i) ∨
    binEntropy (T.swap.line j T.z) + 0.08 ≤ entropy (T.swap.line j) ∨
    T.d (i, j) ≤ 0.7 ∨ x * 0.04 ≤ T.room := by
  rcases le_or_gt (binEntropy (T.line i T.z) + 0.08) (entropy (T.line i)) with l|l
  · exact Or.inl l
  rcases le_or_gt (binEntropy (T.swap.line j T.z) + 0.08)
    (entropy (T.swap.line j)) with f|f
  · exact Or.inr (Or.inl f)
  obtain ⟨s,hs,u⟩ := concentrated _ a l
  obtain ⟨t,ht,v⟩ := concentrated _ b f
  right
  right
  by_cases eq : s = t
  · subst t
    have k := e.shared (u := 0.78) (k := 3.9) hs (by linarith only [u,a])
      (by linarith only [v,b]) (by norm_num) (by norm_num) (by linarith only [m])
    right
    have h : 0.04 ≤ x * (3.9/2 - 0.6932*r) := by
      linarith only [hx,mul_le_mul_of_nonneg_left hr.2 e.pos.le]
    linarith only [k,mul_le_mul_of_nonneg_left h e.pos.le]
  left
  have p := T.pair_cell i j hs.symm
  have q := T.swap.pair_cell j i ht.symm
  rw [e.cond] at p
  rw [e.flip.cond] at q
  change T.swap.line j T.z + T.swap.line j t +
    x*r*(1 - T.law (i,j) T.z - T.law (i,j) t) ≤ 1 at q
  have w := mul_le_mul hx hr.1 (by norm_num) e.pos.le
  have k : x * r * T.d (i,j) ≤ 0.08 := by
    have h : T.law (i,j) s + T.law (i,j) t + T.law (i,j) T.z ≤ 1 := by
      classical
      have r' := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ {s,t,T.z}) (f := fun k => T.law (i,j) k)
        (fun k _ _ => (T.law (i,j)).nonneg k)
      simpa [eq,hs,ht,ProbDist.sum_eq_one,add_assoc] using r'
    unfold d
    linarith only [p,q,u,v,mul_le_mul_of_nonneg_left h (mul_nonneg e.pos.le e.density_pos.le)]
  linarith only [k,mul_le_mul_of_nonneg_right w (T.d_mem (i,j)).1]

end Corner

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
