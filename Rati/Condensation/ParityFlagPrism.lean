/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagSegment

/-!
# Certificates on a noise interval

The term g log g is convex, and the marked-row cost at 1-p
is concave. Hence a common set of prices at two noise endpoints
works at intermediate noise with a linearly interpolated margin.
Together with the two flag axes this gives an eight-corner test.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

variable {s t p q θ K z w r L g h x y a b c d u v : ℝ} {A B : Tariff} {X Y : Bid}

theorem Quiet.lower (j : Quiet r L θ x u) (le : v ≤ u) : Quiet r L θ x v := by
  obtain ⟨a,k,hk,l,c⟩ := j
  exact ⟨le.trans a,k,hk,l,le.trans c⟩

theorem Allows.density (m : Mix s t) (hg : 0 ≤ g) (hh : 0 ≤ h) (hx : 0 ≤ x)
    (ha : 0 ≤ A.rate) (ht : θ ≤ 1) (l : Allows θ K A g x a) (k : Allows θ K A h x a) :
    Allows θ K A (s * g + t * h) x a := by
  have e := convexOn_mul_log.2 (mem_Ici.mpr hg) (mem_Ici.mpr hh) m.fst m.snd m.sum
  simp only [smul_eq_mul] at e
  unfold Allows at l k ⊢
  rw [show x * (s * g + t * h) = s * (x * g) + t * (x * h) by ring]
  apply (Quiet.mix m ha ht l k).lower
  linarith only [mul_le_mul_of_nonneg_left e hx]

theorem Fits.density (m : Mix s t) (hg : 0 ≤ g) (hh : 0 ≤ h) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (l : Fits K g x y a b z) (k : Fits K h x y a b w) :
    Fits K (s * g + t * h) x y a b (s * z + t * w) := by
  have e := convexOn_mul_log.2 (mem_Ici.mpr hg) (mem_Ici.mpr hh) m.fst m.snd m.sum
  simp only [smul_eq_mul] at e
  unfold Fits at l k ⊢
  linarith only [m.strict l k,mul_le_mul_of_nonneg_left e (mul_nonneg hx hy)]

theorem Corners.noise (m : Mix s t) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (l : Corners p θ r x a b u) (k : Corners q θ r x a b v) :
    Corners (s * p + t * q) θ r x a b (s * u + t * v) := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [m.mono l.1 k.1,m.same b]
  · have e := (payment_concave hr).2 ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
      ⟨sub_nonneg.mpr hq.2,sub_le_self _ hq.1⟩ m.fst m.snd m.sum
    simp only [smul_eq_mul] at e
    rw [show s * (1 - p) + t * (1 - q) = 1 - (s * p + t * q) by linarith only [m.sum]] at e
    linarith only [m.mono l.2.1 k.2.1,m.same b,mul_le_mul_of_nonneg_left e hx]
  · exact (m.mono l.2.2.1 k.2.2.1).trans_eq (m.same _)
  linarith only [m.mono l.2.2.2 k.2.2.2,m.same (x * payment r θ),m.same (θ * b)]

variable {rowOn colOn : ℝ}

theorem Point.noise (m : Mix s t) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ A.rate) (hb : 0 ≤ B.rate) (ht : θ ≤ 1)
    (l : Point p θ K A B X Y z rowOn colOn) (k : Point q θ K A B X Y w rowOn colOn) :
    Point (s * p + t * q) θ K A B X Y (s * z + t * w) rowOn colOn := by
  have hg : 0 ≤ 2 * p := by linarith [hp.1]
  have hh : 0 ≤ 2 * q := by linarith [hq.1]
  have hg' : 0 ≤ 2 * (1 - p) := by linarith [hp.2]
  have hh' : 0 ≤ 2 * (1 - q) := by linarith [hq.2]
  have off : 2 * (s * p + t * q) = s * (2 * p) + t * (2 * q) := by ring
  have on : 2 * (1 - (s * p + t * q)) = s * (2 * (1 - p)) + t * (2 * (1 - q)) := by
    linarith only [m.sum]
  obtain ⟨i,j,ci,cj,lp,lo,lu⟩ := l.gap
  obtain ⟨f,o,cf,co,kp,ko,ku⟩ := k.gap
  refine ⟨l.left,l.right,?_,?_,s * i + t * f,s * j + t * o,
    Corners.noise m hp hq l.left.1 ha ci cf,Corners.noise m hp hq l.right.1 hb cj co,
    ?_,?_,?_⟩
  · unfold Screens
    rw [off,on]
    exact ⟨Allows.density m hg hh l.right.1 ha ht l.rows.1 k.rows.1,
      Allows.density m hg' hh' l.right.1 ha ht l.rows.2 k.rows.2⟩
  · unfold Screens
    rw [off,on]
    exact ⟨Allows.density m hg hh l.left.1 hb ht l.cols.1 k.cols.1,
      Allows.density m hg' hh' l.left.1 hb ht l.cols.2 k.cols.2⟩
  · linarith only [m.strict lp kp]
  · rw [off]
    convert Fits.density m hg hh l.left.1 l.right.1 lo ko using 1
    ring
  rw [on]
  convert Fits.density m hg' hh' l.left.1 l.right.1 lu ku using 1
  ring

/-- The four corners in the two flag probabilities. -/
structure Plane (p θ K : ℝ) (A B : Tariff) (X X' Y Y' : Bid) (z : ℝ)
    (rowOn : ℝ := K) (colOn : ℝ := K) : Prop where
  ll : Point p θ K A B X Y z rowOn colOn
  lr : Point p θ K A B X Y' z rowOn colOn
  rl : Point p θ K A B X' Y z rowOn colOn
  rr : Point p θ K A B X' Y' z rowOn colOn

variable {X' Y' : Bid}

theorem Plane.noise (m : Mix s t) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ A.rate) (hb : 0 ≤ B.rate) (ht : θ ≤ 1)
    (l : Plane p θ K A B X X' Y Y' z rowOn colOn) (k : Plane q θ K A B X X' Y Y' w rowOn colOn) :
    Plane (s * p + t * q) θ K A B X X' Y Y' (s * z + t * w) rowOn colOn :=
  ⟨Point.noise m hp hq ha hb ht l.ll k.ll,Point.noise m hp hq ha hb ht l.lr k.lr,
    Point.noise m hp hq ha hb ht l.rl k.rl,Point.noise m hp hq ha hb ht l.rr k.rr⟩

theorem Plane.fill (h : Plane p θ K A B X X' Y Y' z rowOn colOn)
    (ha : 0 ≤ A.rate) (hb : 0 ≤ B.rate) (ht : θ ≤ 1)
    (hx : x ∈ Icc X.mass X'.mass) (hy : y ∈ Icc Y.mass Y'.mass) :
    ∃ U V : Bid, U.mass = x ∧ V.mass = y ∧ Point p θ K A B U V z rowOn colOn := by
  obtain ⟨l,r,m,e⟩ := mix_exists hx
  obtain ⟨i,j,v,f⟩ := mix_exists hy
  exact ⟨mix l r X X',mix i j Y Y',e.symm,f.symm,
    Point.mix_right v ha ht (Point.mix_left m hb ht h.ll h.rl) (Point.mix_left m hb ht h.lr h.rr)⟩

/-- At a particular value of each coordinate, the certificate rules out
joint cost at most t with singleton costs at most t and information I. -/
def Separated (p θ t I x y : ℝ) : Prop :=
  ∃ (A B : Tariff) (X Y : Bid) (K D z : ℝ), A.Valid θ ∧ B.Valid θ ∧
    K + log (2 * (1 - p)) ≤ A.base + B.base ∧ X.mass = x ∧ Y.mass = y ∧
    (∀ m ≤ 0.31, D ≤ K * m - negMulLog (1 - m)) ∧
    z ≤ I + D - (1 + A.rate + B.rate) * t ∧ Point p θ K A B X Y z

theorem Separated.flip {i : ℝ} (h : Separated p θ t i x y) : Separated p θ t i y x := by
  obtain ⟨A,B,X,Y,K,D,z,a,b,e,u,v,f,g,c⟩ := h
  exact ⟨B,A,Y,X,K,D,z,b,a,by rw [add_comm B.base]; exact e,v,u,f,
    by linarith only [g],c.flip⟩

theorem Separated.exclude {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)
    (ht : θ ∈ Icc n.p (1 - n.p)) (small : E.mass ≤ 0.31)
    (h : Separated n.p θ t (information n) (width E θ) (width E.swap θ))
    (l : E.singleton ≤ t) (r : E.swap.singleton ≤ t)
    (c : Cells.contribution E.retained ≤ t) : False := by
  obtain ⟨A,B,X,Y,K,D,z,a,b,e,u,v,f,g,pt⟩ := h
  exact pt.exclude E ht a b e u v (f E.mass small) g l r c

/-- Affine bounds between noise endpoints, in terms of a score
and the required joint saving. -/
def Band (p q t u a b : ℝ) (score : Noise → ℝ := Priority.pinScore) : Prop :=
  ∀ (n : Noise) (l r : ℝ), Mix l r → n.p = l * p + r * q →
    score n ≤ l * t + r * u ∧ l * a + r * b ≤ information n - score n

def Region (p q θ x y u v : ℝ) (score : Noise → ℝ := Priority.pinScore) : Prop :=
  ∀ (n : Noise), n.p ∈ Icc p q → ∀ x' ∈ Icc x y, ∀ y' ∈ Icc u v,
    Separated n.p θ (score n) (information n) x' y'

theorem region_of_planes {p q t u a b M K μ : ℝ} {score : Noise → ℝ}
    (hp : 0 ≤ p) (hq : q < 1) (ht : θ ≤ 1) (band : Band p q t u a b score)
    (hA : A.Valid θ) (hB : B.Valid θ) (base : K - μ + log (2 * (1 - p)) ≤ A.base + B.base)
    (pos : 0 < M) (tan : K ≤ 1 + log M) (price : 0 ≤ μ)
    (l : Plane p θ (K - μ) A B X X' Y Y' (a + (K - M - μ * 0.31) - (A.rate + B.rate) * t))
    (k : Plane q θ (K - μ) A B X X' Y Y' (b + (K - M - μ * 0.31) - (A.rate + B.rate) * u)) :
    Region p q θ X.mass X'.mass Y.mass Y'.mass score := by
  intro n hn x hx y hy
  obtain ⟨s,r,m,e⟩ := mix_exists hn
  have plane := Plane.noise m ⟨hp,by linarith [hn.1,hn.2]⟩ ⟨by linarith [hn.1,hn.2],hq.le⟩
    hA.1 hB.1 ht l k
  rw [← e] at plane
  obtain ⟨U,V,i,j,c⟩ := plane.fill hA.1 hB.1 ht hx hy
  obtain ⟨tgt,save⟩ := band n s r m e
  refine ⟨A,B,U,V,K - μ,K - M - μ * 0.31,_,hA,hB,?_,i,j,
    fun _ mass => silent_bound mass (by norm_num) pos tan price,?_,c⟩
  · exact (add_le_add le_rfl (log_le_log (by linarith [n.small])
      (by linarith [hn.1]))).trans base
  linarith only [save,mul_le_mul_of_nonneg_left tgt (add_nonneg hA.1 hB.1),
    m.same (K - M - μ * 0.31)]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
