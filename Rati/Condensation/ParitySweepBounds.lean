/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPeak

/-!
# Secants for a simultaneous update of the crossing

Every slope used below lies between two rational bounds. The two
arguments may coincide or occur in either order. The interval
arithmetic uses the same logarithm enclosures as the trial itself.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Sweep
open Real Set Rati.Condensation.Bracket

/-- A simultaneous enclosure of three real numbers. It will serve as
the domain of a trial or as the coefficients of a linear form. -/
structure Box where
  p : Bounds
  x : Bounds
  y : Bounds

abbrev Point := ℝ × ℝ × ℝ

def Box.Mem (b : Box) (z : Point) := Holds b.p z.1 ∧ Holds b.x z.2.1 ∧ Holds b.y z.2.2

namespace SecantBounds

def single (x : ℚ) : Bounds := ⟨x,x⟩
def minus (a b : Bounds) := add a (neg b)
def compl (a : Bounds) := minus (single 1) a

/-- Four corners also handle signed coefficients in the iteration matrix. -/
def times (a b : Bounds) : Bounds :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

variable {a b : Bounds} {x y : ℝ}

theorem sub (h : Holds a x) (k : Holds b y) : Holds (minus a b) (x-y) := by
  simpa only [sub_eq_add_neg,minus] using h.add k.neg

theorem complement (h : Holds a x) : Holds (compl a) (1-x) :=
  sub (by simp [Holds,single]) h

theorem mul (h : Holds a x) (k : Holds b y) : Holds (times a b) (x*y) := by
  have fixed {z : ℝ} :
      min (z*b.lo) (z*b.hi) ≤ z*y ∧ z*y ≤ max (z*b.lo) (z*b.hi) := by
    rcases le_total 0 z with e|e
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left k.1 e),
        le_max_of_le_right (mul_le_mul_of_nonneg_left k.2 e)⟩
    exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left k.2 e),
      le_max_of_le_left (mul_le_mul_of_nonpos_left k.1 e)⟩
  unfold Holds times
  push_cast
  rcases le_total 0 y with e|e
  · exact ⟨min_le_of_left_le (fixed.1.trans (mul_le_mul_of_nonneg_right h.1 e)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right h.2 e).trans fixed.2)⟩
  exact ⟨min_le_of_right_le (fixed.1.trans (mul_le_mul_of_nonpos_right h.2 e)),
    le_max_of_le_left ((mul_le_mul_of_nonpos_right h.1 e).trans fixed.2)⟩

def logs (a : Bounds) : Bounds := ⟨(ln a.lo).lo,(ln a.hi).hi⟩

theorem log_mem (h : Holds a x) (pos : 0 < a.lo) : Holds (logs a) (log x) := by
  have l := (Rat.cast_pos (K := ℝ)).mpr pos
  have p := l.trans_le h.1
  exact ⟨(ln_spec pos).1.trans (log_le_log l h.1),
    (log_le_log p h.2).trans (ln_spec (Rat.cast_pos.mp (p.trans_le h.2))).2⟩

/-- The mean value theorem, in a form that also covers coincident
endpoints and either orientation. -/
theorem secant {f g : ℝ → ℝ} (h : Holds a x) (k : Holds a y) (hc : Continuous f)
    (hd : ∀ t, Holds a t → HasDerivAt f (g t) t ∧ Holds b (g t)) :
    ∃ c, Holds b c ∧ f x - f y = c * (x-y) := by
  have up {u v : ℝ} (hu : Holds a u) (hv : Holds a v) (uv : u ≤ v) :
      ∃ c, Holds b c ∧ f v - f u = c * (v-u) := by
    rcases uv.eq_or_lt with rfl|lt
    · exact ⟨g u,(hd u hu).2,by simp⟩
    have mem {t : ℝ} (ht : t ∈ Ioo u v) : Holds a t :=
      ⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g lt hc.continuousOn
      (fun t h => (hd t (mem h)).1)
    exact ⟨g t,(hd t (mem ht)).2,((eq_div_iff (sub_pos.mpr lt).ne').mp e).symm⟩
  rcases le_total y x with le|le
  · exact up k h le
  obtain ⟨c,m,e⟩ := up h k le
  exact ⟨c,m,by linarith only [e]⟩

def binarySlope (a : Bounds) := minus (logs (compl a)) (logs a)

theorem binary_secant (h : Holds a x) (k : Holds a y) (l : 0 < a.lo) (u : a.hi < 1) :
    ∃ c, Holds (binarySlope a) c ∧ binEntropy x - binEntropy y = c * (x-y) := by
  apply secant (g := fun t => log (1-t) - log t) h k binEntropy_continuous
  intro t ht
  have lo := (Rat.cast_pos.mpr l).trans_le ht.1
  have hi : t < 1 := ht.2.trans_lt (by exact_mod_cast u)
  exact ⟨hasDerivAt_binEntropy lo.ne' hi.ne,
    sub (log_mem (complement ht) (by simpa [compl,minus,add,neg,single] using sub_pos.mpr u))
      (log_mem ht l)⟩

def atomSlope (a : Bounds) := minus (neg (logs a)) (single 1)

theorem atom_secant (h : Holds a x) (k : Holds a y) (l : 0 < a.lo) :
    ∃ c, Holds (atomSlope a) c ∧ negMulLog x - negMulLog y = c * (x-y) := by
  apply secant (g := fun t => -log t - 1) h k continuous_negMulLog
  intro t ht
  exact ⟨hasDerivAt_negMulLog ((Rat.cast_pos.mpr l).trans_le ht.1).ne',
    sub (log_mem ht l).neg (by simp [Holds,single])⟩

/-- Only used on the increasing half of binary entropy. -/
def binaryRange (a : Bounds) : Bounds :=
  ⟨(Bracket.binary a.lo).lo,(Bracket.binary a.hi).hi⟩

theorem binary_mem (h : Holds a x) (l : 0 < a.lo) (u : a.hi ≤ 1 / 2) :
    Holds (binaryRange a) (binEntropy x) := by
  have le : a.lo ≤ a.hi := Rat.cast_le.mp (h.1.trans h.2)
  have p := l.trans_le le
  have q := u.trans_lt (by norm_num : (1 / 2 : ℚ) < 1)
  have lo := (Rat.cast_pos (K := ℝ)).mpr l
  have hi : (a.hi : ℝ) ≤ 2⁻¹ := by simpa using (Rat.cast_le (K := ℝ)).mpr u
  have hx : x ∈ Icc (0 : ℝ) 2⁻¹ := ⟨lo.le.trans h.1,h.2.trans hi⟩
  exact ⟨(binary_spec ⟨l,le.trans_lt q⟩).1.trans
      (binEntropy_strictMonoOn.monotoneOn ⟨lo.le,h.1.trans hx.2⟩ hx h.1),
    (binEntropy_strictMonoOn.monotoneOn hx ⟨hx.1.trans h.2,hi⟩ h.2).trans
      (binary_spec ⟨p,q⟩).2⟩

end SecantBounds

open SecantBounds

/-- The increment is exactly linear in the coordinate differences.
The coefficients can depend on both points. -/
def Row (a : Box) (z w : Point) (d : ℝ) :=
  ∃ p x y : ℝ, Holds a.p p ∧ Holds a.x x ∧ Holds a.y y ∧
    d = p*(z.1-w.1) + x*(z.2.1-w.2.1) + y*(z.2.2-w.2.2)

def Box.plus (a b : Box) : Box := ⟨add a.p b.p,add a.x b.x,add a.y b.y⟩

def Box.scaled (k : ℚ) (a : Box) : Box :=
  ⟨times (single k) a.p,times (single k) a.x,times (single k) a.y⟩

def magnitude (a : Bounds) := max (-a.lo) a.hi
def Box.weight (a : Box) := magnitude a.p + magnitude a.x + magnitude a.y

namespace Row

variable {a b : Box} {z w : Point} {d e : ℝ}

theorem plus (u : Row a z w d) (v : Row b z w e) : Row (a.plus b) z w (d+e) := by
  obtain ⟨p,x,y,hp,hx,hy,h⟩ := u
  obtain ⟨s,t,r,hs,ht,hr,g⟩ := v
  exact ⟨p+s,x+t,y+r,hp.add hs,hx.add ht,hy.add hr,by rw [h,g]; ring⟩

theorem scaled (k : ℚ) (u : Row a z w d) : Row (a.scaled k) z w (k*d) := by
  obtain ⟨p,x,y,hp,hx,hy,h⟩ := u
  have p' : Holds (single k) k := ⟨le_rfl,le_rfl⟩
  exact ⟨k*p,k*x,k*y,mul p' hp,mul p' hx,mul p' hy,by rw [h]; ring⟩

private theorem term {i : Bounds} {x y δ : ℝ} (hx : Holds i x) (le : |y| ≤ δ) :
    |x*y| ≤ (magnitude i : ℝ)*δ := by
  rw [abs_mul]
  have a : |x| ≤ magnitude i := by
    unfold magnitude
    push_cast
    exact abs_le.mpr ⟨by linarith only [hx.1,le_max_left (-(i.lo : ℝ)) (i.hi : ℝ)],
      hx.2.trans (le_max_right _ _)⟩
  exact mul_le_mul a le (abs_nonneg _) ((abs_nonneg _).trans a)

theorem bound (u : Row a z w d) : |d| ≤ (a.weight : ℝ) * dist z w := by
  obtain ⟨p,x,y,hp,hx,hy,rfl⟩ := u
  have h := le_refl (dist z w)
  conv at h => lhs; rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  obtain ⟨s,t,r⟩ := (show _ ∧ _ ∧ _ by simpa only [max_le_iff] using h)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (term hp s) (term hx t))) (term hy r)).trans ?_)
  simp only [Box.weight,Rat.cast_add,add_mul,le_refl]

end Row

end Rati.Condensation.NoisyParity.Masks.Priority.Sweep
