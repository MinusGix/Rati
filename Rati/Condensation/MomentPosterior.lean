/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PosteriorSelection
import Rati.Condensation.ProductView
import Rati.Condensation.MomentRoot

/-!
# Local independence matches every low-degree moment

For a realized message whose single-position posteriors are
positive laws, match against their product distribution.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

open Marginal

variable {E F S : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {μ : Law E} {ν : Law F} {z : F → Fin n → E} {s : F → S}
    {A : Finset (Fin n)} {i : Fin n}
    {k : ℕ} {v : F} {p : Fin n → Law E}

omit [Fintype E] in
theorem Independent.log_tuple (a : Independent ν z s r)
    {j : Fin k → Fin n} (l : Injective j) (b : k ≤ r) (w : F) :
    log (ν.posterior (view j ∘ z) s (s w) (view j (z w))) =
      ∑ i, log (post ν z s w (j i) (z w (j i))) := by
  let A := Finset.univ.image j
  have t : ν.mass (fun u => (view j (z u),s u)) (view j (z w),s w) =
      ν.mass (reveal z s A) (reveal z s A w) := by
    refine mass_congr fun u => ?_
    simp [Local.eq,view,funext_iff,A]
  have e := a.reveal_mass (A := A) ((view_card j).trans b) w
  have m := ν.mass_pos (reveal z s A) w
  have d : 0 < ν.mass (fun u => (view j (z u),s u)) (view j (z w),s w) := t.symm ▸ m
  unfold A at e
  rw [Finset.sum_image l.injOn] at e
  rw [Law.posterior]
  simp only [Function.comp_apply]
  unfold A at t
  rw [log_div d.ne' (ν.mass_pos s w).ne',t,e]
  ring

theorem Independent.tuple (a : Independent ν z s r) (f : ∀ i, post ν z s v i = (p i).p.prob)
    {j : Fin k → Fin n} (l : Injective j) (b : k ≤ r) :
    ν.posterior (view j ∘ z) s (s v) = (tensor (p ∘ j)).p.prob := by
  obtain ⟨G,jG,ρ,u,e,t⟩ := ν.slice_at s v
  let q := view j ∘ z ∘ u
  let P := tensor (p ∘ j)
  have y (w : G) : ρ.mass q (q w) = P.p (q w) := by
    refine log_injOn_pos (ρ.mass_pos _ _) (P.pos _) ?_
    have m := a.log_tuple l b (u w)
    have r' : post ν z s (u w) = post ν z s v := by unfold post; rw [e]
    rw [e,r',t] at m
    simp only [f] at m
    change _ = log ((tensor (p ∘ j)).p (q w))
    rw [tensor_apply,log_prod (fun i _ => (((p ∘ j) i).pos (q w i)).ne')]
    exact m
  have g (x) (_ : x ∈ Finset.univ) : ρ.mass q x ≤ P.p x := by
    rcases (ρ.mass_nonneg q x).eq_or_lt with r'|r'
    · rw [← r']
      exact P.p.nonneg _
    obtain ⟨w,rfl⟩ := (ρ.mass_pos_iff _ _).mp r'
    exact (y w).le
  rw [t]
  exact funext fun x => (Finset.sum_eq_sum_iff_of_le g).mp
    ((ρ.mass_sum q).trans P.p.sum_eq_one.symm) x (Finset.mem_univ _)

theorem Independent.moments (a : Independent ν z s r) (f : ∀ i, post ν z s v i = (p i).p.prob) :
    Agree r (ν.posterior z s (s v)) (tensor p).p.prob := by
  obtain ⟨G,jG,ρ,u,e,t⟩ := ν.slice_at s v
  intro A l y m
  obtain ⟨j,b,_,g,rfl⟩ := m.enumerate
  have w := a.tuple f b l
  rw [t] at w
  have d : ρ.Push (tensor (p ∘ j)) ((view j ∘ z) ∘ u) := congrFun w
  rw [t,ρ.group_on (z ∘ u) Finset.univ (fun _ => Finset.mem_univ _) (g ∘ view j)]
  exact (d.expect g).trans ((tensor_view p b).expect g).symm

/-- The state law given one realized message. -/
def atMessage (ν : Law F) (z : F → E) (s : F → S) (v : F) : ProbDist E ℝ where
  prob := ν.posterior z s (s v)
  nonneg := fun x => ν.posterior_nonneg z x s (s v)
  sum_eq_one := by
    obtain ⟨G,j,σ,t,_,l⟩ := ν.slice_at s v
    rw [l,σ.mass_sum]

theorem posterior_cap (h : ν.Push (μ.iid n) z) (s : F → S) (v : F) (x : Fin n → E) :
    ν.mass s (s v) * ν.posterior z s (s v) x ≤ (μ.iid n).p x := by
  rw [ν.posterior_weight,← h x]
  apply Finset.sum_le_sum
  intro i _
  split
  · next d => rw [ite_eq_left (congrArg Prod.fst d)]
  split <;> simp [ν.p.nonneg]

theorem Independent.root (a : Independent ν z s r) (f : ∀ i, post ν z s v i = (p i).p.prob)
    (h : ν.Push (μ.iid n) z) (l : 3 ≤ r) (t : r ≤ n)
    {g : Fin n → E → ℝ} (c : ∀ i, (p i).p.expect (g i) = 0) (e : ∀ i x, |g i x| ≤ 1) :
    (∑ i, (klDiv (p i).p μ.p +
      stepSize n r * (p i).p.expect (fun y => g i y * log ((p i).p y / μ.p y)))) ≤
        -log (ν.mass s (s v)) := by
  exact (a.moments f).root (fun x => ν.posterior_nonneg z x s (s v))
    (ν.mass_pos s v) (posterior_cap h s v) l t c e

/-- Center the indicator of an arbitrary named state at each position. -/
theorem Independent.point (a : Independent ν z s r) (f : ∀ i, post ν z s v i = (p i).p.prob)
    (h : ν.Push (μ.iid n) z) (l : 3 ≤ r) (t : r ≤ n) (y : Fin n → E) :
    (∑ i, (klDiv (p i).p μ.p + stepSize n r * ((p i).p (y i) *
      (log ((p i).p (y i) / μ.p (y i)) - klDiv (p i).p μ.p)))) ≤ -log (ν.mass s (s v)) := by
  classical
  let g := fun i x => (if x = y i then (1:ℝ) else 0) - (p i).p (y i)
  have k (i) (u : E → ℝ) :
      (p i).p.expect (fun x => g i x * u x) = (p i).p (y i) * (u (y i) - (p i).p.expect u) := by
    simp only [g,sub_mul,ProbDist.expect_sub,ProbDist.expect_const_mul]
    simp [ProbDist.expect,ite_mul,mul_ite,mul_sub]
  have c (i) : (p i).p.expect (g i) = 0 := by
    simpa [ProbDist.expect_const] using k i (fun _ => 1)
  have e (i x) : |g i x| ≤ 1 := by
    unfold g
    split <;> rw [abs_le] <;> constructor <;>
      linarith only [(p i).p.nonneg (y i),(p i).p.le_one (y i)]
  refine le_trans ?_ (a.root f h l t c e)
  apply le_of_eq
  simp only [k]
  rfl

end Rati.Condensation.Law.Local
