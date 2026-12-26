/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLocalFlags

/-!
# Information about the other reader's flag

A reply hides the second flag exactly on a win of the first flag.
When the first flag fixes a bit, all such wins have the same conditional
reply probability. The first reader's conditional entropy then equals
the information supplied about the second flag.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Local
open Real Set Priority

variable {I J : Type} [Fintype I] [Fintype J] (n : Noise) (x : Axis I) (y : Axis J)
    (u : I → Bool) (v : J → Bool)

theorem flag_given :
    (Axis.table n x y).given (v ∘ Prod.snd) Prod.fst =
      single n.p (rate y v false) (rate y v true) := by
  let off : I → Bool := fun _ => false
  have e (b : Bool) : rate x off b = 0 := by simp [rate,off,Law.mass]
  have h := given_left n x y off v
  rw [e,e] at h
  refine Eq.trans ?_ (h.trans (by simp [follow,single]))
  rw [Law.given,Law.given]
  exact congrArg (· - _) ((Axis.table n x y).H_congr (by simp [flags,reply,off]))

private theorem winning_mass :
    (Axis.table n x y).mass (flags u v) (true,false) =
      (rate x u false + rate x u true)/2 := by
  rw [← flag_mass n x y u]
  apply Finset.sum_congr rfl
  intro w _
  cases e : u w.1 <;> simp [flags,reply,e]

private theorem both_mass :
    (Axis.table n x y).mass (fun w => (v w.2, flags u v w)) (true,true,false) =
      mass n.p (rate x u false) (rate x u true) (rate y v false) (rate y v true) := by
  have e := reply_mass n x y (fun i => !u i) v
  rw [rate_compl,rate_compl,sub_sub_cancel,sub_sub_cancel] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro w _
  cases a : u w.1 <;> cases b : v w.2 <;> simp [flags,reply,a,b]

private theorem hidden_flag {p : ℝ}
    (eq : mass n.p (rate x u false) (rate x u true) (rate y v false) (rate y v true) =
      (rate x u false + rate x u true) / 2 * p) :
    (Axis.table n x y).given (v ∘ Prod.snd) (flags u v) =
      (rate x u false + rate x u true)/2 * binEntropy p := by
  let r := fun z : Bool × Bool => if z.1 then p else if z.2 then (1:ℝ) else 0
  have h (z : Bool × Bool) :
      (Axis.table n x y).mass (fun w => (v w.2,flags u v w)) (true,z) =
        (Axis.table n x y).mass (flags u v) z * r z := by
    rcases z with ⟨_|_,_|_⟩
    · rw [show r (false,false) = 0 by rfl,mul_zero]
      apply Finset.sum_eq_zero
      intro w _
      cases a : u w.1 <;> cases b : v w.2 <;> simp [flags,reply,a,b]
    · simp [Law.mass,flags,reply,r,and_left_comm]
    · exact (both_mass n x y u v).trans (eq.trans (by rw [winning_mass]; rfl))
    · rw [Law.mass,Law.mass,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      cases a : u w.1 <;> simp [flags,reply,a]
  rw [Law.given_binary _ (v ∘ Prod.snd) _ r h,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_bool,Fintype.sum_bool,winning_mass]
  have z : (Axis.table n x y).mass (flags u v) (true,true) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    cases a : u w.1 <;> simp [flags,reply,a]
  simp [z,r]

/-- Exact entropy identity when a win of the first flag fixes its bit. -/
theorem flag_reply (only : rate x u false = 0 ∨ rate x u true = 0) :
    (Axis.table n x y).given (v ∘ Prod.snd) Prod.fst =
      (Axis.table n x y).given (flags u v) Prod.fst +
      (Axis.table n x y).given (v ∘ Prod.snd) (flags u v) := by
  rw [flag_given,given_left]
  rcases only with h|h
  · rw [hidden_flag n x y u v (p := mix n.p (rate y v true) (rate y v false))
      (by rw [mass,h]; ring)]
    rw [single,follow,h]
    ring
  rw [hidden_flag n x y u v (p := mix n.p (rate y v false) (rate y v true))
    (by rw [mass,h]; ring)]
  rw [single,follow,h]
  ring

end Rati.Condensation.NoisyParity.Masks.Local
