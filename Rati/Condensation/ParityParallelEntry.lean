/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLocalRectangle

/-!
# The price of splitting one label by bit
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {a b x y u v c d t : ℝ} (n : Noise)

/-- The contribution of one local label to the conditional price.
Its two arguments are the conditional masses given bit zero and one. -/
def entry (p a b : ℝ) := (negMulLog (mix p a b) + negMulLog (mix p b a)) / 2

theorem entry_comm (p a b : ℝ) : entry p a b = entry p b a := by
  unfold entry
  rw [add_comm]

theorem entry_zero (p : ℝ) : entry p 0 0 = 0 := by simp [entry,mix]

theorem pure_entry (p a : ℝ) : entry p a 0 = (negMulLog a + a * binEntropy p) / 2 := by
  simp only [entry,mix,mul_zero,zero_add,add_zero,negMulLog_mul,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

theorem negMulLog_merge (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog (x+y) ≤ negMulLog x + negMulLog y := by
  have t := pair_add_le hx (le_refl 0) (le_refl 0) hy
  simpa [pairEntropy,sub_nonneg] using t

private theorem increment (hc : 0 ≤ c) (cx : c ≤ x) (ht : 0 ≤ t) :
    negMulLog (x+t) - negMulLog x ≤ negMulLog (c+t) - negMulLog c := by
  have e := pair_add_le hc ht (sub_nonneg.mpr cx) (le_refl 0)
  rw [add_sub_cancel,add_zero] at e
  simp only [pairEntropy,negMulLog_zero,add_zero] at e
  linarith only [e]

theorem pure_merge (p : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    entry p (x+y) 0 ≤ entry p x 0 + entry p y 0 := by
  simp only [pure_entry]
  linarith only [negMulLog_merge hx hy]

theorem entry_floor (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entry n.p (a+b) 0 ≤ entry n.p a b := by
  have hp := n.pos
  have hk : 0 < 1-n.p := by linarith [n.small]
  have h := pair_add_le (by positivity : 0 ≤ (1-n.p)*a) (by positivity : 0 ≤ n.p*a)
    (by positivity : 0 ≤ n.p*b) (by positivity : 0 ≤ (1-n.p)*b)
  rw [pairEntropy,pairEntropy,pairEntropy,show n.p*a + (1-n.p)*b = mix n.p b a by unfold mix; ring,
    show (1-n.p)*a + n.p*a = a by ring,
    show n.p*b + (1-n.p)*b = b by ring] at h
  rw [show (1-n.p)*a + n.p*b = mix n.p a b from rfl,
    show mix n.p a b + mix n.p b a = a+b by unfold mix; ring] at h
  simp only [negMulLog_mul] at h
  rw [pure_entry,binEntropy_eq_negMulLog_add_negMulLog_one_sub,entry]
  linarith only [h]

/-- Move the mass on the zero slice into a label of marginal
probability at least one half. Keeping the one slice pure is cheap because
its mass b cannot exceed x, the zero mass of the large label. -/
theorem entry_move (hx : b ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entry n.p (x+a) y + entry n.p 0 b ≤ entry n.p x y + entry n.p a b := by
  have hp := n.pos
  have hk : 0 < 1-n.p := by linarith [n.small]
  have u := increment (by positivity : 0 ≤ (1-n.p)*b)
    (show (1-n.p)*b ≤ mix n.p x y by unfold mix; nlinarith only [hk,hp,hx,hy])
    (by positivity : 0 ≤ (1-n.p)*a)
  have v := increment (by positivity : 0 ≤ n.p*b)
    (show n.p*b ≤ mix n.p y x by unfold mix; nlinarith only [hk,hp,hx,hy])
    (by positivity : 0 ≤ n.p*a)
  rw [entry_comm _ 0 b]
  refine le_trans ?_ (add_le_add le_rfl (entry_floor n ha hb))
  simp only [entry,mix,mul_zero,zero_add,add_zero,mul_add] at u v ⊢
  rw [show (1-n.p)*x + (1-n.p)*a + n.p*y = (1-n.p)*x + n.p*y + (1-n.p)*a by ring,
    show (1-n.p)*y + (n.p*x + n.p*a) = (1-n.p)*y + n.p*x + n.p*a by ring,
    add_comm ((1-n.p)*a) ((1-n.p)*b),add_comm (n.p*a) (n.p*b)]
  linarith only [u,v]

end Rati.Condensation.NoisyParity.Masks.Parallel
