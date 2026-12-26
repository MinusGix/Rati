/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDouble
import Rati.Condensation.ParityDoubleCost
import Rati.Condensation.SeedValue

/-!
# Three announcements on just one position
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Double
open Real Set TwoReader Masks Rati.Learning

open Priority Weak
variable (n : Noise) (w : Law Bool)

/-- Keep the two parities at position zero and both private coins. -/
def pick (e : Masked) : Masks.World Bool Bool :=
  (((e.1 0).1,e.2.1),((e.1 0).2,e.2.2))

def announce : Masked → Pair := priority id id ∘ pick
def report (b : Pair) : Fin 2 → Bool := ![b.1 || b.2,false]

theorem pick_push : (experiment n w).Push (Masks.law n w w) pick := by
  have a : (experiment n w).Push ((square n).prod (w.prod w))
      (Prod.map (fun v => v 0) id) := by
    intro z
    rw [experiment,Law.prod_mass,(square n).iid_at 2 0,(w.prod w).push_id]
    rfl
  let f (z : Pair × Bool × Bool) : Masks.World Bool Bool :=
    ((z.1.1,z.2.1),z.1.2,z.2.2)
  have b : ((square n).prod (w.prod w)).Push (Masks.law n w w) f := by
    rintro ⟨⟨i,x⟩,j,y⟩
    rw [Law.mass,Finset.sum_eq_single ((i,j),x,y),ite_eq_left (rfl : f ((i,j),x,y) = _)]
    · rw [Law.prod_apply,Law.prod_apply,law_apply]
      change cell n i j * _ = _
      ring
    · rintro ⟨⟨u,v⟩,a,b⟩ _ ne
      apply ite_eq_right
      simp only [f,Prod.mk.injEq]
      rintro ⟨⟨rfl,rfl⟩,rfl,rfl⟩
      exact ne rfl
    · simp
  rw [show pick = f ∘ Prod.map (fun v : Sample => v 0) id from rfl]
  exact a.comp b

private theorem given_announce (i : Bool) :
    (experiment n w).given announce (view i) ≤
      (Masks.law n w w).given (priority id id) (Masks.obs i) := by
  apply (pick_push n w).refine_given
  intro u v h
  cases i <;>
    simp only [view,masked,Masks.obs,pick,Function.comp_apply,Bool.false_eq_true,
      ↓reduceIte,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at h ⊢ <;>
    exact ⟨congrFun h.1 0,h.2⟩

theorem announce_bound {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    objective (experiment n (toss s hs)) view announce ≤
      max (Masks.side n.p s) (information n + joint n.p s s) := by
  let μ := toss s hs
  have u : μ.mass id true = s := μ.push_id true
  have l := given_announce n μ false
  have r := given_announce n μ true
  rw [given_left,u] at l
  rw [given_right,u] at r
  have t := left_anti n hs.1.le (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1.le,hs.2.le⟩)
  rw [left_zero] at t
  change objective (experiment n μ) view _ ≤ _
  rw [objective,info_two]
  refine max_le_max (max_le (l.trans t) r) ?_
  rw [announce,(pick_push n μ).H,Priority.H_eq,u]
  unfold announce at l r
  unfold information joint
  linarith only [l,r]

/-- A positive announcement predicts both bits at position zero.
Position one always uses the constant forecast. -/
theorem announce_mistakes {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (i : Bool) :
    (experiment n (toss s hs)).mistakes (bits i) announce report =
      1 - (1-n.p)*s*(2-s)/2 := by
  let μ := toss s hs
  have a : (Masks.law n μ μ).error (Masks.parity i) (priority id id)
      (fun b => b.1 || b.2) = 1/2 - (1-n.p)*s*(2-s)/2 := by
    cases i <;> norm_num [Law.error,ProbDist.expect,Fintype.sum_prod_type,law_apply,
      Masks.parity,priority,flag,Masks.reply,cell,μ,toss] <;> ring
  have b := (pick_push n μ).error (Masks.parity i) (priority id id) (fun b => b.1 || b.2)
  rw [a] at b
  have h : (experiment n μ).Push (square n) (fun v => v.1 1) :=
    (Law.prod_fst _ _).comp ((square n).iid_at 2 1)
  have t := h.error (read i) id (fun _ => false)
  have z : (square n).error (read i) id (fun _ => false) = 1/2 := by
    cases i <;>
      norm_num [Law.error,ProbDist.expect,square,cell,Fintype.sum_prod_type,read] <;> ring
  rw [z] at t
  rw [Law.mistakes_sum,Fin.sum_univ_two]
  change (experiment n μ).error (Masks.parity i ∘ pick) announce (fun b => b.1 || b.2) +
    (experiment n μ).error (read i ∘ (fun v => v.1 1)) (id ∘ (fun v => v.1 1))
      (fun _ => false) = _
  rw [announce,b,t]
  ring

end Rati.Condensation.NoisyParity.Words.Double
