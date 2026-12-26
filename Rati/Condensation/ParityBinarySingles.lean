/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryCases

/-!
# Only one line per reader can be marked
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

theorem plain : T.Pays ⟨0,0.5,1,0,0,5⟩ 0 := by
  intro i hi
  unfold freq at hi
  refine ⟨⟨by simpa using (T.line i).nonneg T.z,?_⟩,?_⟩
  · norm_num
    linarith
  intro r hr
  simpa using mul_le_mul_of_nonneg_left (binary_le (T.line i) T.z) hr.1

variable {T} {x t : ℝ} {i : I} {j : J}

theorem Single.charge (l : T.Single x i) {u v : ℚ}
    (mem : T.line i T.z ∈ Icc (u : ℝ) v) :
    T.Pays ⟨u,v,1,0,0,5⟩ 0 := by
  intro k big
  rw [(l.only k).mp big]
  refine ⟨mem,?_⟩
  intro r hr
  simpa using mul_le_mul_of_nonneg_left (binary_le (T.line i) T.z) hr.1

theorem Single.reject (l : T.Single x i) (r : T.swap.Single x j)
    {u v : ℚ} {L R : Line} {mode : Meeting} {m : Bool} {a b : ℝ}
    (bad : RulesOut n t ⟨L, R, false, false, mode, m⟩ u v)
    (w : T.Under t) (hx : x ∈ Icc (u : ℝ) v)
    (area : T.Fits mode) (left : T.Pays L a) (right : T.swap.Pays R b)
    (grant : x * a + x * b ≤ T.room := by simp only [mul_zero, add_zero]; exact room_nn _)
    (crowded : m = true → 0.155 ≤ T.mass := by simp) : False := by
  refine bad T (a := a) (b := b) w hx
    ⟨?_,?_,by simp [Flat],by simp [Flat],area,left,right,?_,crowded⟩
  · rw [l.width]; simp [factor]
  · rw [r.width]; simp [factor]
  rw [l.width,r.width]
  exact grant

theorem Under.doubles (w : T.Under t) {u v : ℚ}
    (bad : RulesOut n t Cases.balancedCase u v)
    (hx : x ∈ Icc (u : ℝ) v) (l : T.Double x) (r : T.swap.Double x) : False := by
  refine bad T (a := 0) (b := 0) w hx
    ⟨?_,?_,Double.flat r,Double.flat l,balanced r,T.plain,T.swap.plain,?_,?_⟩
  · rw [l.width]; simp [Cases.balancedCase,factor,mul_comm]
  · rw [r.width]; simp [Cases.balancedCase,factor,mul_comm]
  · simpa using T.room_nn
  simp [Cases.balancedCase]

theorem Under.mixed (w : T.Under t) (bad : RulesOut n t Cases.asymmetricCase 0 0.11)
    (hx : x ∈ Ioc (0 : ℝ) 0.11) (l : T.Single x i) (r : T.swap.Double x) : False := by
  have mem : x ∈ Icc ((0:ℚ):ℝ) (0.11:ℚ) := by norm_num; exact ⟨hx.1.le,by linarith [hx.2]⟩
  refine bad T (a := 0) (b := 0) w mem
    ⟨?_,?_,Double.flat r,?_,balanced r,T.plain,T.swap.plain,?_,?_⟩
  · rw [l.width]; simp [Cases.asymmetricCase,factor]
  · rw [r.width]; simp [Cases.asymmetricCase,factor,mul_comm]
  · simp [Cases.asymmetricCase,Flat]
  · simpa using T.room_nn
  simp [Cases.asymmetricCase]

theorem Under.singles (w : T.Under n.target) (h : Span n)
    (hx : x ∈ Ioc (0 : ℝ) 0.11)
    (l : (∃ i, T.Single x i) ∨ T.Double x)
    (r : (∃ j, T.swap.Single x j) ∨ T.swap.Double x) :
    ∃ i j, T.Single x i ∧ T.swap.Single x j := by
  rcases l with ⟨i,a⟩|a <;> rcases r with ⟨j,b⟩|b
  · exact ⟨i,j,a,b⟩
  · exact (w.mixed (Cases.asymmetric h) hx a b).elim
  · exact (w.flip.mixed (Cases.asymmetric h) hx b a).elim
  exact (w.doubles (Cases.balanced h)
    (by norm_num; exact ⟨hx.1.le,by linarith [hx.2]⟩) a b).elim

theorem Under.not_tiny (w : T.Under n.target) (h : Span n)
    (hx : 0 < x) (l : T.Single x i) (r : T.swap.Single x j) : 0.05 < x := by
  by_contra! e
  exact l.reject r (Cases.tiny h) w (by norm_num; constructor <;> linarith)
    T.free T.plain T.swap.plain

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
