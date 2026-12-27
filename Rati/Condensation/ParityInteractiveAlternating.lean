/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveSplit
import Rati.Condensation.TwoReaderTranscript

/-!
# A three-message conversation with a split mark
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Alternating
open Real Set Priority Local Parallel TwoReader

variable {I J : Type} (u : I → Bool) (v : J → Bool) (w : I → Bool)

/-- Announce the first successful test. The first and third tests
belong to the same sender. A failure on all three gives a fourth label. -/
def play (z : I × J) : Option (Option Bool) :=
  if u z.1 then none else if v z.2 then some none else some (some (w z.1))

private theorem same (a b c d e f : Bool) :
    (if a then none else if b then some none else some (some c)) =
      (if d then none else if e then some none else some (some f)) ↔
    (a,!a && b) = (d,!d && e) ∧ (!a && !(!a && b) && c) = (!d && !(!d && e) && f) := by
  revert a b c d e f
  decide +kernel

theorem three : Transcript 3 (play u v w) :=
  .left (.exchange (s := flags u v) u (fun a j => !a && v j) (fun _ _ => Iff.rfl))
    (fun t i => !t.1 && !t.2 && w i)
    fun _ _ => same _ _ _ _ _ _

variable [Fintype I] [Fintype J] (n : Noise) (x : Axis I) (y : Axis J)

/-- With the first report given, the third message is predictable. -/
theorem first :
    (tableCosts n x y (play u v w)).1 =
      follow n.p (rate x u false) (rate x u true) (rate y v false) (rate y v true) := by
  rw [← Local.given_left n x y u v]
  change (Axis.table n x y).given (play u v w) Prod.fst = _
  unfold Law.given
  apply congrArg (· - (Axis.table n x y).H Prod.fst)
  apply Law.H_congr
  rintro ⟨i,j⟩ ⟨i',j'⟩
  simp only [Prod.mk.injEq]
  refine and_congr_left fun e => ?_
  subst i'
  cases h : u i <;> cases l : v j <;> cases k : v j' <;>
    simp [play,flags,Local.reply,h,k,l]

variable {u w} {a c b : ℝ}

structure Tests (x : Axis I) (y : Axis J) (u : I → Bool) (v : J → Bool)
    (w : I → Bool) (a c b : ℝ) : Prop where
  disjoint : ∀ i, u i = true → w i = false
  early : rate x u false = 0 ∧ rate x u true = a
  middle : rate y v false = 0 ∧ rate y v true = c
  late : rate x w false = 0 ∧ rate x w true = b

variable {x y v}

/-- The first and third probabilities are both local flags. Each
loses just the mass pre-empted by a successful earlier test. -/
theorem Tests.entropy (h : Tests x y u v w a c b) :
    (Axis.table n x y).H (play u v w) = totalH n.p a c b := by
  let ρ := Axis.table n x y
  let s := play u v w
  have e : ρ.mass s none = a / 2 := by
    refine Eq.trans ?_ ((Local.flag_mass n x y u).trans ?_)
    · apply Finset.sum_congr rfl
      intro z _
      cases k : u z.1 <;> simp [s,play,k,ρ]
      split <;> simp
    rw [h.early.1,h.early.2,zero_add]
  have m : ρ.mass s (some none) = second n.p a c := by
    refine Eq.trans ?_ ((reply_mass n x y u v).trans ?_)
    · apply Finset.sum_congr rfl
      intro z _
      cases k : u z.1 <;> cases l : v z.2 <;> simp [s,play,k,l,ρ,Local.reply]
    rw [h.early.1,h.early.2,h.middle.1,h.middle.2]
    unfold Local.mass mix second
    ring
  have l : ρ.mass s (some (some true)) = second n.p c b := by
    refine Eq.trans ?_ ((Axis.swap n x y).mass (Local.reply v w) true |>.trans
      ((reply_mass n y x v w).trans ?_))
    · apply Finset.sum_congr rfl
      intro z _
      cases k : u z.1
      · cases r : v z.2 <;> simp [s,play,k,r,ρ,Local.reply]
      simp [s,play,k,Local.reply,h.disjoint _ k]
    rw [h.middle.1,h.middle.2,h.late.1,h.late.2]
    unfold Local.mass mix second
    ring
  have total : (∑ z, ρ.mass s z) = 1 := by
    simpa [ρ.p.sum_eq_one] using ρ.group_on s Finset.univ (fun _ => Finset.mem_univ _) (fun _ => 1)
  simp only [Fintype.sum_option,Fintype.sum_bool,e,m,l] at total
  have rest : ρ.mass s (some (some false)) =
      1 - a/2 - second n.p a c - second n.p c b := by linarith only [total]
  change ρ.H s = _
  rw [Law.H_sum]
  simp only [Fintype.sum_option,Fintype.sum_bool,e,m,l,rest,totalH]
  ring

end Rati.Condensation.NoisyParity.Masks.Interactive.Alternating
