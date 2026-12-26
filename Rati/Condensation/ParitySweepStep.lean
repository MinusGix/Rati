/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySweepCosts

/-!
# One trial, one decimal place of improvement

Freeze a rounded approximate inverse of the three cost discrepancies.
The two rational checks below prove the rate of contraction directly,
without assumptions about how the coefficients were selected.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Sweep
open Real Set Rati.Condensation.Bracket

open SecantBounds

def root : Point := (star.p,star.q,star.r)
def start : Point := (0.16,1/8,1/7)

/-- Apply one fixed matrix to the three differences from the gate.
The order in the columns is B, A, J. All four costs use the old trial. -/
def correction {K : Type*} [Field K] (a b c j : K) : K × K × K :=
  let B := b-a
  let A := c-a
  let J := j-a
  ((B + A + 8*J)/20,(-16*B + A + 5*J)/20,(-2*B - 18*A + 6*J)/20)

def step (z : Point) : Point :=
  let p := z.1
  let x := z.2.1
  let y := z.2.2
  z + correction (binEntropy p / 2) (side p x) (left p x y) (joint p x y)

theorem step_root : step root = root := by
  simp [step,root,correction,star.costs.1,star.costs.2.1,star.costs.2.2]

variable {z w : Point} {ε : ℝ}

theorem dist_le :
    dist z w ≤ ε ↔ |z.1 - w.1| ≤ ε ∧ |z.2.1 - w.2.1| ≤ ε ∧ |z.2.2 - w.2.2| ≤ ε := by
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff]

namespace Box

/-- Combine repeated terms before enclosing the coefficients.
In particular the joint cost contains both singletons. -/
def noiseRow (a : Box) : Box :=
  let e : Box := ⟨single 20,single 0,single 0⟩
  ((((e.plus (a.gateRow.scaled (-26))).plus (a.sideRow.scaled 9)).plus
    (a.leftRow.scaled 9)).plus (a.entropyRow.scaled (-8)))

def firstRow (a : Box) : Box :=
  let e : Box := ⟨single 0,single 20,single 0⟩
  (((e.plus (a.sideRow.scaled (-11))).plus (a.leftRow.scaled 6)).plus
    (a.entropyRow.scaled (-5)))

def lastRow (a : Box) : Box :=
  let e : Box := ⟨single 0,single 0,single 20⟩
  ((((e.plus (a.gateRow.scaled 2)).plus (a.sideRow.scaled 4)).plus
    (a.leftRow.scaled (-12))).plus (a.entropyRow.scaled (-6)))

theorem rows {a : Box} (o : a.Valid) (h : a.Mem z) (k : a.Mem w) :
    Row a.noiseRow z w (20*((step z).1-(step w).1)) ∧
    Row a.firstRow z w (20*((step z).2.1-(step w).2.1)) ∧
    Row a.lastRow z w (20*((step z).2.2-(step w).2.2)) := by
  have g := gate o h k
  have b := right o h k
  have c := left_cost o h k
  have j := message o h k
  have zero : Holds (single 0) 0 := by simp [single,Holds]
  have u : Holds (single 20) 20 := by norm_num [single,Holds]
  have p : Row ⟨single 20,single 0,single 0⟩ z w (20*(z.1-w.1)) :=
    ⟨_,_,_,u,zero,zero,by ring⟩
  have x : Row ⟨single 0,single 20,single 0⟩ z w (20*(z.2.1-w.2.1)) :=
    ⟨_,_,_,zero,u,zero,by ring⟩
  have y : Row ⟨single 0,single 0,single 20⟩ z w (20*(z.2.2-w.2.2)) :=
    ⟨_,_,_,zero,zero,u,by ring⟩
  refine ⟨?_,?_,?_⟩
  · convert ((((p.plus (g.scaled (-26))).plus (b.scaled 9)).plus
      (c.scaled 9)).plus (j.scaled (-8))) using 1
    · rfl
    norm_num [step,correction,joint]
    ring
  · convert (((x.plus (b.scaled (-11))).plus (c.scaled 6)).plus (j.scaled (-5))) using 1
    · rfl
    norm_num [step,correction,joint]
    ring
  convert ((((y.plus (g.scaled 2)).plus (b.scaled 4)).plus
    (c.scaled (-12))).plus (j.scaled (-6))) using 1
  · rfl
  norm_num [step,correction,joint]
  ring

/-- The weights bound the three row sums of absolute coefficients
before division by the common denominator 20. -/
def Check (a : Box) (k : ℚ) : Prop :=
  a.Valid ∧ a.noiseRow.weight ≤ 20*k ∧ a.firstRow.weight ≤ 20*k ∧ a.lastRow.weight ≤ 20*k

instance (a : Box) (k : ℚ) : Decidable (a.Check k) := by unfold Check; infer_instance

theorem contract {a : Box} {k : ℚ} (ok : a.Check k) (h : a.Mem z) (t : a.Mem w) :
    dist (step z) (step w) ≤ (k : ℝ)*dist z w := by
  have one {b : Box} {x : ℝ} (v : b.weight ≤ 20*k) (r : Row b z w (20*x)) :
      |x| ≤ (k : ℝ)*dist z w := by
    have i := (Rat.cast_le (K := ℝ)).mpr v
    push_cast at i
    have l := r.bound.trans (mul_le_mul_of_nonneg_right i dist_nonneg)
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 20)] at l
    linarith only [l]
  obtain ⟨p,x,y⟩ := rows ok.1 h t
  exact dist_le.mpr ⟨one ok.2.1 p,one ok.2.2.1 x,one ok.2.2.2 y⟩

end Box

def box : Box := ⟨⟨0.157,0.161⟩,⟨0.125,0.129⟩,⟨0.142,0.149⟩⟩
def wide : Box := ⟨⟨0.153,0.164⟩,⟨0.121,0.132⟩,⟨0.142,0.153⟩⟩

theorem box_check : box.Check (1/10) := by decide +kernel

theorem wide_check : wide.Check (1/5) := by decide +kernel

def InBox (z : Point) := box.Mem z
def InWide (z : Point) := wide.Mem z

theorem box_iff : InBox z ↔ z.1 ∈ Icc (0.157 : ℝ) 0.161 ∧
    z.2.1 ∈ Icc (0.125 : ℝ) 0.129 ∧ z.2.2 ∈ Icc (0.142 : ℝ) 0.149 := by
  norm_num [InBox,Box.Mem,Holds,box]

theorem wide_iff : InWide z ↔ z.1 ∈ Icc (0.153 : ℝ) 0.164 ∧
    z.2.1 ∈ Icc (0.121 : ℝ) 0.132 ∧ z.2.2 ∈ Icc (0.142 : ℝ) 0.153 := by
  norm_num [InWide,Box.Mem,Holds,wide]

theorem InBox.wider (h : InBox z) : InWide z := by
  obtain ⟨a,b,c⟩ := box_iff.mp h
  exact wide_iff.mpr ⟨Icc_subset_Icc (by norm_num) (by norm_num) a,
    Icc_subset_Icc (by norm_num) (by norm_num) b,Icc_subset_Icc le_rfl (by norm_num) c⟩

theorem contraction (h : InBox z) (t : InBox w) :
    dist (step z) (step w) ≤ dist z w / 10 := by
  have le := Box.contract box_check h t
  push_cast at le
  linarith only [le]

theorem wide_contraction (h : InWide z) (t : InWide w) :
    dist (step z) (step w) ≤ dist z w / 5 := by
  have le := Box.contract wide_check h t
  push_cast at le
  linarith only [le]

theorem start_mem : InBox start := by norm_num [box_iff,start]

private theorem bounds : star.p ∈ Icc (0.1589 : ℝ) 0.159 ∧
    star.q ∈ Icc (0.1267 : ℝ) 0.1268 ∧ star.r ∈ Icc (0.1471 : ℝ) 0.1472 :=
  ⟨Icc_subset_Icc (by norm_num [pLo]) (by norm_num [pHi]) (Ioo_subset_Icc_self star.noise),
   Icc_subset_Icc (by norm_num [qLo]) (by norm_num [qHi]) (Ioo_subset_Icc_self star.first),
   Icc_subset_Icc (by norm_num [rLo]) (by norm_num [rHi]) (Ioo_subset_Icc_self star.other)⟩

theorem initial : dist start root ≤ 1 / 200 := by
  rw [dist_le]
  dsimp only [start,root]
  obtain ⟨p,x,y⟩ := bounds
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [p.1,p.2,x.1,x.2,y.1,y.2]

theorem InWide.close (h : InWide z) : dist z root ≤ 0.006 := by
  rw [dist_le]
  dsimp only [root]
  obtain ⟨p,x,y⟩ := bounds
  obtain ⟨a,b,c⟩ := wide_iff.mp h
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [p.1,p.2,x.1,x.2,y.1,y.2,a.1,a.2,b.1,b.2,c.1,c.2]

theorem mem_of_close (h : dist z root ≤ 0.0016) : InBox z := by
  obtain ⟨l,m,k⟩ := dist_le.mp h
  dsimp only [root] at l m k
  obtain ⟨p,x,y⟩ := bounds
  exact box_iff.mpr ⟨⟨by linarith only [(abs_le.mp l).1,p.1],
      by linarith only [(abs_le.mp l).2,p.2]⟩,
    ⟨by linarith only [(abs_le.mp m).1,x.1],by linarith only [(abs_le.mp m).2,x.2]⟩,
    ⟨by linarith only [(abs_le.mp k).1,y.1],by linarith only [(abs_le.mp k).2,y.2]⟩⟩

theorem root_mem : InBox root := mem_of_close (by norm_num)

theorem decrease (h : InBox z) : dist (step z) root ≤ dist z root / 10 := by
  simpa only [step_root] using contraction h root_mem

theorem InWide.step_mem (h : InWide z) : InBox (step z) := by
  have t := wide_contraction h root_mem.wider
  rw [step_root] at t
  exact mem_of_close (by linarith only [h.close,t])

theorem InBox.step_mem (h : InBox z) : InBox (step z) := h.wider.step_mem

end Rati.Condensation.NoisyParity.Masks.Priority.Sweep
