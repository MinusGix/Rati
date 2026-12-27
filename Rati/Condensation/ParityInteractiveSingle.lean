/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveTwo
import Rati.Condensation.ParityParallelEnvelope
import Rati.Condensation.ParityWeakSignal
import Rati.Condensation.SupportBound

/-!
# Silence and a single public message
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

variable (n : Noise) {q : ℝ}

/-- With no message, the entire price is the original dependence. -/
theorem silence : Interactive.price n 0 = Weak.information n := by
  obtain ⟨I,J,_,_,x,y,s,_,_,k,e⟩ := (bounded 0).small_table n
  change Transcript 0 s at k
  obtain ⟨i⟩ := x.marginal.nonempty
  obtain ⟨j⟩ := y.marginal.nonempty
  let μ := Axis.table n x y
  have l : μ.given s Prod.fst = 0 := (μ.given_zero_iff _ _).mpr fun w z _ => k.constant w z
  have r : μ.given s Prod.snd = 0 := (μ.given_zero_iff _ _).mpr fun w z _ => k.constant w z
  have h : μ.H s = 0 := (μ.H_congr (g := fun _ => s (i,j))
    (fun a b => iff_of_true (k.constant a b) rfl)).trans (μ.H_const _)
  rw [Interactive.price,← e]
  change max (max (μ.given s Prod.fst) (μ.given s Prod.snd))
    (Weak.information n + μ.given s Prod.fst + μ.given s Prod.snd - μ.H s) = _
  rw [l,r,h,add_zero,add_zero,sub_zero,max_self,max_eq_right (Weak.info_pos n).le]

/-- Only the receiving reader and the pair pay. -/
def cost (q : ℝ) := max (side n.p q) (joint n.p q 0)

theorem cost_eq (a : q ∈ Icc (0 : ℝ) 1) :
    maxExcess (markCosts n q 0) = cost n q := by
  have z : side n.p 0 = 0 := by simp [side]
  simp only [maxExcess,markCosts,z,max_eq_right (side_nn n a),cost]

/-- Send a single mark. A binary private law on the sending side
suffices for every proposed width, including the two endpoints. -/
theorem send_mark {U V : Type} [Fintype U] [Fintype V] {μ : Law U} (ν : Law V)
    (h : Weak.HasEvent μ q) :
    markCosts n q 0 ∈ (Interactive.protocol 1).available n μ ν := by
  obtain ⟨a,k⟩ := h
  let f := fun i : Bool × U => i.1 && a i.2
  let g := fun _ : Bool × V => false
  have t : Transcript 1 (Parallel.send f g) :=
    .left (.stop (s := fun _ => ()) (fun _ _ => rfl)) (fun _ => f) (by simp [Parallel.send,g])
  have eq : tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (Parallel.send f g) =
      markCosts n q 0 := by
    refine aligned n (Axis.ofMask μ) (Axis.ofMask ν) f g (Or.inl ?_)
    simp only [rate_ofMask,onBit,f,g,Bool.false_and,Bool.true_and,k]
    simp [Law.mass]
  rw [← eq]
  exact (Interactive.protocol 1).sent n μ ν _ ⟨_,_,t,fun _ _ => Iff.rfl⟩

theorem upper (a : q ∈ Icc (0 : ℝ) 1) : Interactive.price n 1 ≤ cost n q := by
  obtain ⟨μ,h⟩ := Weak.HasEvent.binary a
  rw [← cost_eq n a]
  exact (Interactive.minimum n 1).2 ⟨_,(Interactive.protocol 1).of_available (send_mark n μ h),rfl⟩

variable {I J S : Type} [Fintype I] [Fintype J] [Finite S]
  {x : Axis I} {y : Axis J} {s : I × J → S}

/-- The two-mark converse collapses to one mark. Conditional entropy
zero on the speaker's side forces zero width on the other side. -/
theorem lower (h : Function.FactorsThrough s Prod.fst) :
    ∃ q, Width x q ∧ markCosts n q 0 ≤ tableCosts n x y s := by
  have zero := ((Axis.table n x y).given_zero_iff _ _).mpr h
  obtain ⟨i⟩ := x.marginal.nonempty
  obtain ⟨j⟩ := y.marginal.nonempty
  have : Nonempty S := ⟨s (i,j)⟩
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff s).mp h
  have eq := tableCosts_congr n x y (s := Parallel.send f (fun _ => ())) (t := f ∘ Prod.fst)
    (by simp [Parallel.send])
  obtain ⟨q,k,r,j,b⟩ := Parallel.reduce_widths n x y f (fun _ => ())
  rw [eq] at b
  have z : r = 0 := by
    rcases (j.bounds y).1.eq_or_lt with l|l
    · exact l.symm
    exact False.elim ((side_positive n ⟨l,j.1⟩).not_ge (b.1.trans_eq zero))
  exact ⟨q,k,z ▸ b⟩

theorem compete (h : Function.FactorsThrough s Prod.fst) :
    ∃ q ∈ Icc (0 : ℝ) 1, cost n q ≤ Axis.cost n x y s := by
  obtain ⟨q,i,b⟩ := lower n h
  exact ⟨q,i.bounds x,(cost_eq n (i.bounds x)).symm.trans_le (maxExcess_mono b)⟩

/-- No choice of direction, alphabet or private records can beat
the best single mark. -/
theorem minimum :
    IsLeast (cost n '' Icc (0 : ℝ) 1) (Interactive.price n 1) := by
  refine ⟨?_,?_⟩
  · obtain ⟨I,J,_,_,x,y,s,_,_,k,e⟩ := (bounded 1).small_table n
    rcases Transcript.one k with l|l
    · obtain ⟨q,a,b⟩ := compete n (x := x) (y := y) l
      exact ⟨q,a,(b.trans_eq e).antisymm (upper n a)⟩
    have m : Function.FactorsThrough (s ∘ Prod.swap) Prod.fst :=
      fun _ _ h => l h
    obtain ⟨q,a,b⟩ := compete n (x := y) (y := x) m
    rw [Axis.cost_swap] at b
    exact ⟨q,a,(b.trans_eq e).antisymm (upper n a)⟩
  rintro _ ⟨q,a,rfl⟩
  exact upper n a

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
