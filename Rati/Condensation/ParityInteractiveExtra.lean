/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveRows
import Rati.Condensation.TwoReaderBinaryCosts

/-!
# The exact price of answering on a singleton row
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S : Type} [Fintype I] [Fintype J] {i : I} {u : I → Bool}
  {v : J → Bool} {g : Bool → J → S}

omit [Fintype I] [Fintype J] in
theorem branches (h : ∀ a b, g false a = g false b ↔ v a = v b)
    (u : I → Bool) (w z : I × J) :
    talk u g w = talk u g z ↔ flags u v w = flags u v z ∧
      (u w.1 = true → g true w.2 = g true z.2) := by
  cases a : u w.1 <;> cases b : u z.1 <;> simp [talk,flags,Local.reply,a,b,h]

variable (n : Noise) (x : Axis I) (y : Axis J)

/-- When the first mark identifies the report, the extra answer
after a hit changes only the first cost. Its exact increment is
the entropy of the answer in that row, weighted by the row mass. -/
theorem extra [Finite S] (a : ∀ k, u k = true ↔ k = i)
    (h : ∀ b c, g false b = g false c ↔ v b = v c) :
    let p := tableCosts n x y (flags u v)
    let r := (conditional n y (x.bit i)).H (g true)
    tableCosts n x y (talk u g) = (p.1 + x.marginal.p i * r,p.2) := by
  let s := talk u g
  let t := flags u v
  let α := Axis.table n x y
  have m : Function.FactorsThrough t s := fun {w z} e => ((branches h u w z).mp e).1
  have c : α.given Prod.fst s = α.given Prod.fst t := by
    apply Rectangular.given_of_cells _ _ m
    intro w
    cases e : u w.1
    · left
      intro z k
      have b : u z.1 = u w.1 := congrArg Prod.fst k
      exact (branches h _ z w).mpr ⟨k,by simp [b,e]⟩
    right
    intro z k
    exact ((a _).mp ((show u z.1 = u w.1 from congrArg Prod.fst k).trans e)).trans
      ((a _).mp e).symm
  have b : α.given t Prod.snd = α.given s Prod.snd := by
    apply (α.given_refine Prod.snd m).2.mpr
    intro w z k
    exact (branches h _ w z).mpr ⟨congrArg Prod.fst k,fun _ =>
      congrArg (g true) (congrArg (@Prod.snd (Bool × Bool) J) k)⟩
  have d : (tableCosts n x y s).1 =
      (tableCosts n x y t).1 + x.marginal.p i * (conditional n y (x.bit i)).H (g true) := by
    classical
    rw [rows,rows,← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · have y1 : u i = true := (a i).mpr rfl
      have k : (conditional n y (x.bit i)).H (fun j => s (i,j)) =
          (conditional n y (x.bit i)).H (g true) :=
        Law.H_congr _ (by simp [s,talk,y1])
      rw [k,show (fun j => t (i,j)) = fun _ => (true,false) by
        funext; simp [t,flags,Local.reply,y1],Law.H_const,mul_zero,sub_zero]
    · intro k _ ne
      have z : u k = false := Bool.eq_false_iff.mpr (mt (a _).mp ne)
      exact sub_eq_zero.mpr (congrArg (_ * ·)
        (Law.H_congr _ (by simp [s,t,talk,flags,Local.reply,z,h])))
    simp
  refine Prod.ext d (Prod.ext b.symm ?_)
  change log 2 - binEntropy n.p + α.given s Prod.fst + α.given s Prod.snd - α.H s =
    log 2 - binEntropy n.p + α.given t Prod.fst + α.given t Prod.snd - α.H t
  linarith only [b,c,α.given_swap s Prod.fst,α.given_swap t Prod.fst]

end Rati.Condensation.NoisyParity.Masks.Interactive
