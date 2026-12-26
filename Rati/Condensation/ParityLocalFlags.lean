/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLocalCosts
import Rati.Condensation.ParityCompression

/-!
# From local predicates to four rates

The cost identities hold on arbitrary finite axes. A flag may be any
predicate of the reader's complete report, even when different mask
events are used at the two bit values.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Local
open Real Set Priority

variable {I J : Type}

/-- Announce the right flag only when the left flag misses. -/
def reply (u : I → Bool) (v : J → Bool) (w : I × J) : Bool := !u w.1 && v w.2

/-- Left, right or neither. -/
def flags (u : I → Bool) (v : J → Bool) (w : I × J) := (u w.1, reply u v w)

variable [Fintype I] [Fintype J] (n : Noise) (x : Axis I) (y : Axis J)
    (u : I → Bool) (v : J → Bool)

/-- Conditional probability of a flag given one bit value. -/
def rate (b : Bool) := 2 * x.marginal.mass (fun i => (x.bit i,u i)) (b,true)

theorem rate_compl (b : Bool) : rate x (fun i => !u i) b = 1 - rate x u b := by
  rw [eq_sub_iff_add_eq,rate,rate,← mul_add,← show 2*x.marginal.mass x.bit b = 1 by
    rw [x.fair]; norm_num]
  congr 1
  unfold Law.mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : u i <;> simp [h]

theorem rate_mem (b : Bool) : rate x u b ∈ Icc (0 : ℝ) 1 := by
  have h (v : I → Bool) : 0 ≤ rate x v b :=
    mul_nonneg (by norm_num) (x.marginal.mass_nonneg _ _)
  exact ⟨h u,sub_nonneg.mp ((rate_compl x u b) ▸ h (fun i => !u i))⟩

theorem average (f : Bool → ℝ) :
    (∑ i, if u i then x.marginal.p i * f (x.bit i) else 0) =
      (rate x u false * f false + rate x u true * f true) / 2 := by
  have h := x.marginal.group_on (fun i => (x.bit i,u i)) Finset.univ
    (fun _ => Finset.mem_univ _) (fun b => if b.2 then f b.1 else 0)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,mul_ite,mul_zero,add_zero] at h
  rw [← h,rate,rate]
  ring

/-- Chance of the flag on this axis given a bit on the other one. -/
def chance (b : Bool) := mix n.p (rate x u b) (rate x u !b)

theorem chance_sum (b : Bool) :
    (∑ j, if v j then y.marginal.p j * (4 * cell n b (y.bit j)) else 0) =
      chance n y v b := by
  rw [average y v (fun k => 4 * cell n b k)]
  cases b <;> simp [chance,cell,mix] <;> ring

theorem row (i : I) :
    (∑ j, if v j then (Axis.table n x y).p (i,j) else 0) =
      x.marginal.p i * chance n y v (x.bit i) := by
  rw [← chance_sum,Finset.mul_sum]
  simp only [Axis.table_apply,mul_ite,mul_zero,mul_assoc]

theorem reply_joint (i : I) :
    (Axis.table n x y).mass (fun w => (reply u v w,w.1)) (true,i) =
      (Axis.table n x y).mass Prod.fst i *
        (if u i then 0 else chance n y v (x.bit i)) := by
  rw [Axis.fst n x y i,Law.mass,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · cases h : u i <;> simp [reply,h,row]
  · exact fun j _ ne => by simp [ne]
  · simp

theorem reply_average (f : ℝ → ℝ) (zero : f 0 = 0) :
    (∑ i, (Axis.table n x y).mass Prod.fst i *
        f (if u i then 0 else chance n y v (x.bit i))) =
      ((1-rate x u false) * f (chance n y v false) +
        (1-rate x u true) * f (chance n y v true)) / 2 := by
  rw [← rate_compl,← rate_compl x u true,← average x (fun i => !u i) (fun b => f (chance n y v b))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Axis.fst n x y i]
  cases u i <;> simp [zero]

theorem given_left :
    (Axis.table n x y).given (flags u v) Prod.fst =
      follow n.p (rate x u false) (rate x u true) (rate y v false) (rate y v true) := by
  have h : (Axis.table n x y).given (flags u v) Prod.fst =
      (Axis.table n x y).given (reply u v) Prod.fst := by
    unfold Law.given
    apply congrArg (· - (Axis.table n x y).H Prod.fst)
    apply Law.H_congr
    intro w z
    simp only [flags,Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1.2,e.2⟩,fun e => ⟨⟨by rw [e.2],e.1⟩,e.2⟩⟩
  rw [h,Law.given_binary _ _ _ _ (reply_joint n x y u v),
    reply_average n x y u v binEntropy binEntropy_zero]
  rfl

theorem given_right :
    (Axis.table n x y).given (flags u v) Prod.snd =
      single n.p (rate x u false) (rate x u true) := by
  let off : J → Bool := fun _ => false
  have e (b : Bool) : rate y off b = 0 := by simp [rate,off,Law.mass]
  have h := given_left n y x off u
  rw [← (Axis.swap n x y).given,e,e] at h
  have eq : (Axis.table n x y).given (flags u v) Prod.snd =
      (Axis.table n x y).given (flags off u ∘ Prod.swap) (Prod.fst ∘ Prod.swap) := by
    unfold Law.given
    apply congrArg (· - (Axis.table n x y).H Prod.snd)
    apply Law.H_congr
    intro w z
    simp only [flags,reply,Function.comp_apply,off,Bool.not_false,Bool.true_and,
      Prod.mk.injEq,true_and]
    refine ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,?_⟩,a.2⟩⟩
    rw [show u w.1 = u z.1 from a.1,show w.2 = z.2 from a.2]
  rw [eq,h]
  simp [follow,single]

theorem flag_mass :
    (Axis.table n x y).mass (fun w => u w.1) true = (rate x u false + rate x u true)/2 := by
  have e := (Axis.fst n x y).mass u true
  rw [Function.comp_def] at e
  rw [e]
  have h := average x u (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  cases u i <;> simp

theorem reply_mass :
    (Axis.table n x y).mass (reply u v) true =
      mass n.p (1-rate x u false) (1-rate x u true) (rate y v false) (rate y v true) := by
  let ρ := Axis.table n x y
  have total : ρ.mass (reply u v) true =
      ∑ i, ρ.mass (fun w => (reply u v w,w.1)) (true,i) := by
    unfold Law.mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single w.1]
    · simp
    · exact fun i _ ne => by simp [Ne.symm ne]
    · simp
  rw [total]
  dsimp only [ρ]
  simp_rw [reply_joint]
  exact reply_average n x y u v id rfl

theorem H_eq :
    (Axis.table n x y).H (flags u v) =
      messageH n.p (rate x u false) (rate x u true) (rate y v false) (rate y v true) := by
  let ρ := Axis.table n x y
  let s := flags u v
  have both : ρ.mass s (true,true) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    simp only [s,flags,reply]
    by_cases e : u w.1 = true <;> simp [e]
  have first : ρ.mass s (true,false) = ρ.mass (fun w => u w.1) true := by
    apply Finset.sum_congr rfl
    intro w _
    simp only [s,flags,reply]
    by_cases e : u w.1 = true <;> simp [e]
  have last : ρ.mass s (false,true) = ρ.mass (reply u v) true := by
    apply Finset.sum_congr rfl
    intro w _
    simp only [s,flags,reply]
    by_cases e : u w.1 = true <;> simp [e]
  have total : (∑ a, ρ.mass s a) = 1 := by
    simpa [ρ.p.sum_eq_one] using ρ.group_on s Finset.univ (fun _ => Finset.mem_univ _) (fun _ => 1)
  rw [Fintype.sum_prod_type] at total
  simp only [Fintype.sum_bool,both,first,last] at total
  have rest : ρ.mass s (false,false) = 1 - ρ.mass (fun w => u w.1) true - ρ.mass (reply u v) true :=
    by linarith
  change ρ.H s = _
  rw [Law.H_sum,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,both,first,last,rest,negMulLog_zero,zero_add]
  simp only [ρ,flag_mass,reply_mass,messageH,add_assoc]

theorem axis_eq : Axis.cost n x y (flags u v) =
    score n.p (rate x u false) (rate x u true) (rate y v false) (rate y v true) := by
  simp only [Axis.cost,given_left,given_right,H_eq,score,residual_eq]

end Rati.Condensation.NoisyParity.Masks.Local
