/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PriorFamily

/-!
# A rectangle of feasible rewards behind a common binary signal

Each action on the original states projects to a pair of rewards.
The feasible set is convex, with a least and a greatest element.
Between two incomparable reward pairs it contains the entire
axis-aligned rectangle.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

namespace Intermediate

variable {X A : Type*} [Fintype X] (C : Channel X Bool ℝ)

def project (v : X → ℝ) (i : Bool) := ∑ x, C x i * v x

theorem project_mono {v w : X → ℝ} (h : v ≤ w) : project C v ≤ project C w :=
  fun i => Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) ((C x).nonneg i)

theorem project_mix (v w : X → ℝ) (a b : ℝ) :
    project C (a • v + b • w) = a • project C v + b • project C w := by
  funext i
  simp only [project,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem convex_project (w : X → ℝ) :
    Convex ℝ (project C '' Icc 0 w) := by
  rintro _ ⟨u,h,rfl⟩ _ ⟨v,g,rfl⟩ a b x y e
  exact ⟨_,convex_Icc _ _ h g x y e,project_mix C u v a b⟩

section
variable {S : Set (Bool → ℝ)} {l h p q z : Bool → ℝ}

private theorem in_between (c : Convex ℝ S) (a : p ∈ S) (b : q ∈ S) (i : Bool)
    (r : ℝ) (f : p i ≤ r) (g : r ≤ q i) :
    ∃ u ∈ S, u i = r ∧ ∀ j, u j ∈ Icc (min (p j) (q j)) (max (p j) (q j)) := by
  have s : r ∈ segment ℝ (p i) (q i) := by
    rw [segment_eq_Icc (f.trans g)]
    exact ⟨f,g⟩
  obtain ⟨x,y,hx,hy,e,t⟩ := s
  exact ⟨_,c a b hx hy e,t,fun j => convex_Icc _ _
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ hx hy e⟩

/-- Intersect the segments from the lower and upper corners with
a vertical line, then interpolate along that line. -/
theorem rectangle (c : Convex ℝ S) (lo : l ∈ S) (hi : h ∈ S) (a : p ∈ S) (b : q ∈ S)
    (m : l ≤ p) (n : q ≤ h)
    (x : z false ∈ Icc (q false) (p false)) (y : z true ∈ Icc (p true) (q true))
    (r : l false ≤ q false) (s : p false ≤ h false) :
    z ∈ S := by
  obtain ⟨u,j,hu,au⟩ := in_between c lo a false _ (r.trans x.1) x.2
  obtain ⟨v,k,hv,av⟩ := in_between c b hi false _ x.1 (x.2.trans s)
  obtain ⟨d,g,t,ad⟩ := in_between c j k true (z true)
    (((au true).2.trans (max_le (m true) le_rfl)).trans y.1)
    ((y.2.trans (le_min le_rfl (n true))).trans (av true).1)
  have e : d = z := by
    funext i
    cases i
    · simpa [hu,hv] using ad false
    exact t
  exact e ▸ g
end

/-- Each column of the action table can be projected independently. -/
def reduce (u : X → A → ℝ) (i : Bool) (a : A) := project C (fun x => u x a) i

theorem optimum_comp {Y : Type*} [Fintype Y] [Fintype A] [Nonempty A]
    (K : Channel Bool Y ℝ) (u : X → A → ℝ) :
    (K.comp C).optimum u = K.optimum (reduce C u) := by
  rw [optimum_sum,optimum_sum]
  refine Finset.sum_congr rfl fun y _ => congrArg finMax ?_
  funext a
  simp only [comp_apply,reduce,project,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  ring

end Intermediate

end Rati.Learning.Channel
