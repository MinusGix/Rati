/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelMove
import Rati.Condensation.ParityParallelPivot
import Rati.Condensation.ParityParallelCurve

/-!
# A single interval of strict gains for each pair of private laws
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader Words.Silence

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V}

theorem Wins.up (win : Wins n μ ν) (le : n.p ≤ m.p) (lo : m.p ≤ pivot.p) :
    Wins m μ ν := by
  rcases le.eq_or_lt with e|lt
  · have k : n = m := by cases n; cases m; cases e; rfl
    exact k ▸ win
  rw [Wins,plain_bit (lt.le.trans lo)] at win
  rw [Wins,plain_bit lo]
  exact win.bit_mono lt

theorem Wins.down (win : Wins m μ ν) (hi : pivot.p ≤ n.p) (le : n.p ≤ m.p) :
    Wins n μ ν := by
  have a := (high_iff (hi.trans le)).mp win
  have h := side_mono le (Ioc_subset_Icc_self (least_range μ ν))
  exact (high_iff hi).mpr ((h.trans_lt a).trans_le (sub_le_sub_left (flip_le le) _))

theorem Wins.center (h : Wins n μ ν) : Wins pivot μ ν := by
  rcases le_total n.p pivot.p with lo|hi
  · exact h.up lo le_rfl
  exact h.down le_rfl hi

theorem Wins.between {k : Noise} (a : Wins n μ ν) (b : Wins m μ ν)
    (lo : n.p ≤ k.p) (hi : k.p ≤ m.p) : Wins k μ ν := by
  rcases le_total k.p pivot.p with l|r
  · exact a.up lo l
  exact b.down r hi

theorem ever_iff : (∃ n, Wins n μ ν) ↔ side pivot.p (leastAtom μ ν) < log 2 / 2 := by
  rw [show log 2 / 2 = log 2 - binEntropy pivot.p by linarith only [pivot_eq],
    ← high_iff le_rfl]
  exact ⟨fun ⟨_,h⟩ => h.center,fun h => ⟨_,h⟩⟩

/-- A single open interval of noises, possibly empty. The interval
is allowed to depend on both finite laws. -/
def winning (μ : Law U) (ν : Law V) := {p | ∃ n : Noise, n.p = p ∧ Wins n μ ν}

theorem mem_winning : n.p ∈ winning μ ν ↔ Wins n μ ν := by
  refine ⟨?_,fun h => ⟨n,rfl,h⟩⟩
  rintro ⟨k,e,h⟩
  have eq : k = n := by cases k; cases n; cases e; rfl
  exact eq ▸ h

theorem winning_interval (μ : Law U) (ν : Law V) : OrdConnected (winning μ ν) := by
  constructor
  rintro _ ⟨a,rfl,wa⟩ _ ⟨b,rfl,wb⟩ p hp
  let k : Noise := ⟨p,a.pos.trans_le hp.1,hp.2.trans_lt b.small⟩
  exact ⟨k,rfl,wa.between wb hp.1 hp.2⟩

theorem winning_open (μ : Law U) (ν : Law V) : IsOpen (winning μ ν) := by
  let t (p : ℝ) := min (binEntropy p) (log 2 - binEntropy p)
  have eq : winning μ ν = Ioo (0 : ℝ) (1/2) ∩ {p | ∃ c, curve μ ν c p < t p} := by
    ext p
    constructor
    · rintro ⟨n,rfl,h⟩
      exact ⟨⟨n.pos,n.small⟩,(beats_curve μ ν).mp h⟩
    rintro ⟨⟨a,b⟩,h⟩
    exact ⟨⟨p,a,b⟩,rfl,(beats_curve μ ν).mpr h⟩
  rw [eq]
  exact isOpen_Ioo.inter (open_wins μ ν (t := t) (by unfold t; fun_prop))

end Rati.Condensation.NoisyParity.Masks.Parallel
