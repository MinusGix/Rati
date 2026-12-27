/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueRecords
import Rati.Condensation.ParityEventSize

/-!
# Which fixed laws attain the boundary?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

variable {U V S : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
  {n : Noise} {q r : ℝ} {t : ℝ × ℝ × ℝ}

theorem Ordered.events {s : World U V → S}
    (h : Ordered (Axis.ofMask μ) (Axis.ofMask ν) s q r) :
    Weak.HasEvent μ q ∧ Weak.HasEvent ν r := by
  obtain ⟨u,v,k,_⟩ := h
  exact Parallel.Tests.events (f := u) (g := v) ⟨u,v,k,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

/-- At a tight budget we need actual events in the two laws.
Sums of rates from different bit values no longer suffice. -/
theorem fixed_iff (h : Binding n t) :
    (∃ z ∈ available n μ ν, z ≤ t) ↔
      ∃ q r, Weak.HasEvent μ q ∧ Weak.HasEvent ν r ∧ prices n q r ≤ t := by
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,push,dec,ok,rfl⟩,le⟩
    obtain ⟨A,B,_,_,f,g,e⟩ := ok
    obtain ⟨q,_,r,_,c,k⟩ := ((records_iff h push dec e).mp le).1
    exact ⟨q,r,k.events.1,k.events.2,c⟩
  rintro ⟨q,r,a,b,k⟩
  exact ⟨_,marks n a b,k⟩

theorem fixed_frontier (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1)
    (h : side n.p q < binEntropy n.p)
    (k : Priority.left n.p q r < Priority.left n.p q 1 ∨ r = 1) :
    (∃ z ∈ available n μ ν, z ≤ prices n q r) ↔ Weak.HasEvent μ q ∧ Weak.HasEvent ν r := by
  rw [fixed_iff (frontier_binding n a b h k)]
  refine ⟨?_,fun e => ⟨_,_,e.1,e.2,le_rfl⟩⟩
  rintro ⟨u,v,i,j,c⟩
  obtain ⟨rfl,rfl⟩ := frontier_forces n a b h k (event_bounds i) (event_bounds j) c
  exact ⟨i,j⟩

/-- Which fixed laws attain the free-law optimum? -/
def Attains (n : Noise) (μ : Law U) (ν : Law V) :=
  ∃ z ∈ available n μ ν, maxExcess z = value n

theorem optimal_iff : Attains n μ ν ↔
    ∃ q r, Wins n q r ∧ Weak.HasEvent μ q ∧ Weak.HasEvent ν r := by
  constructor
  · rintro ⟨z,k,e⟩
    obtain ⟨q,r,a,b,c⟩ := (fixed_iff (minimum_binding n)).mp ⟨z,k,maxExcess_le.mp e.le⟩
    exact ⟨q,r,Wins.iff.mpr ⟨event_bounds a,event_bounds b,c⟩,a,b⟩
  rintro ⟨q,r,h,a,b⟩
  exact ⟨_,marks n a b,(phase n (event_bounds a) (event_bounds b)).mpr h⟩

/-- Below the crossing all randomness can be supplied on the first
side. At equality the partial strategy needs the same first rate. -/
theorem full_law (lo : n.p ≤ switchNoise.p) :
    Attains n μ ν ↔ Weak.HasEvent μ (fullRate n) := by
  rw [optimal_iff]
  refine ⟨?_,fun a => ⟨_,_,Or.inl ⟨lo,rfl,rfl⟩,a,Weak.HasEvent.full _⟩⟩
  rintro ⟨q,r,h,a,_⟩
  obtain ⟨x,y,_⟩ := Wins.iff.mp h
  have e := first_forced n x y ((phase n x y).mpr h)
  rw [(full_iff n).mpr lo,full_first] at e
  exact e.symm ▸ a

theorem partial_laws (hi : switchNoise.p < n.p) (h : Pin n q r) :
    Attains n μ ν ↔ Weak.HasEvent μ q ∧ Weak.HasEvent ν r := by
  rw [optimal_iff]
  refine ⟨?_,fun a => ⟨_,_,Or.inr ⟨hi.le,h⟩,a⟩⟩
  rintro ⟨u,v,w,a,b⟩
  rcases w with ⟨lo,_⟩|⟨_,k⟩
  · exact (hi.not_ge lo).elim
  obtain ⟨rfl,rfl⟩ := k.unique h
  exact ⟨a,b⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
