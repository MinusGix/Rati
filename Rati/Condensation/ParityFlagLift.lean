/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagCopy

/-!
# Restoring every deleted row of an optimal priority table

A tight table whose label and column law agrees with a priority table
must consist entirely of copies of its rows. Then the optimality theorem
for local flags identifies the rates on the original alphabet.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {I J K S : Type} [Fintype I] [Fintype J] [Fintype K]
    {x : Axis I} {y : Axis J} {z : Axis K} {s : I × J → S} {t : K × J → S}

private theorem align_rates {a b c d : ℝ} (root : Pinned n (pinScore n))
    (r : Local.Aligned (firstMark n (pinScore n)) (secondMark n (pinScore n)) a b c d) :
    Local.follow n.p a b c d = pinScore n ∧ Local.single n.p a b = pinScore n ∧
    Local.messageH n.p a b c d = information n + pinScore n := by
  obtain ⟨l,q,j⟩ := root.costs
  have e : Priority.entropy n.p (firstMark n (pinScore n)) (secondMark n (pinScore n)) =
      information n + pinScore n := by
    rw [joint,l,q] at j
    unfold information
    linarith only [j]
  rcases r with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    rw [← e] <;> refine ⟨Eq.trans ?_ l,Eq.trans ?_ q,?_⟩ <;>
    simp [Local.single,Local.follow,Local.messageH,Local.mass,Local.mix,
      Priority.entropy,second,Priority.left,side,add_comm] <;> ring_nf

theorem InOrder.tight (form : InOrder n x y s) (root : Pinned n (pinScore n)) :
    AtPin n x y s := by
  obtain ⟨u,v,rates,same⟩ := form
  have h : AtPin n x y (Local.flags u v) := by
    refine ⟨Or.inl ⟨u,v,rates,fun _ _ => Iff.rfl⟩,?_,?_,?_⟩
    · rw [Local.given_left]
      exact (align_rates root rates).1
    · rw [Local.given_right]
      exact (align_rates root rates).2.1
    rw [Local.H_eq]
    exact (align_rates root rates).2.2
  exact h.transfer fun a b => (same a b).symm

theorem PinnedTable.tight (form : PinnedTable n x y s) (root : Pinned n (pinScore n)) :
    AtPin n x y s := by
  rcases form with l|r
  · exact l.tight root
  exact AtPin.swap (r.tight root)

theorem in_order_of_flags (root : Pinned n (pinScore n)) (cheap : Axis.cost n x y s ≤ pinScore n)
    (u : I → Bool) (v : J → Bool)
    (same : ∀ a b, s a = s b ↔ Local.flags u v a = Local.flags u v b) : InOrder n x y s := by
  rw [cost_congr same,Local.axis_eq] at cheap
  rcases (Local.optimal_iff root (Local.rate_mem _ _ _) (Local.rate_mem _ _ _)
    (Local.rate_mem _ _ _) (Local.rate_mem _ _ _)).mp cheap with yes|flip
  · exact ⟨u,v,yes,same⟩
  refine ⟨u,fun j => !v j,by rw [Local.rate_compl,Local.rate_compl]; exact flip,?_⟩
  intro a b
  rw [same]
  cases p : u a.1 <;> cases q : u b.1 <;> simp [Local.flags,Local.reply,p,q]

namespace ColumnLaw
variable (h : ColumnLaw n x y s z t) (root : Pinned n (pinScore n))
    (cheap : Axis.cost n x y s ≤ pinScore n)
include h root cheap

private theorem first (ord : InOrder n z y t) : InOrder n x y s := by
  have le := (ord.tight root).first
  have a := cheap
  rw [Axis.cost,max_le_iff,max_le_iff] at a
  obtain ⟨u,v,rates,same⟩ := ord
  have only : Local.rate z u false = 0 ∨ Local.rate z u true = 0 := by
    rcases rates with ⟨e,_⟩|⟨e,_⟩
    · exact Or.inl e
    exact Or.inr e
  let μ := Axis.table n z y
  have b : μ.given t Prod.fst = μ.given (Local.flags u v) Prod.fst :=
    congrArg (· - μ.H Prod.fst) (μ.H_congr (by simp [same]))
  have c : μ.given (v ∘ Prod.snd) t = μ.given (v ∘ Prod.snd) (Local.flags u v) :=
    congrArg₂ (· - ·) (μ.H_congr (by simp [same])) (μ.H_congr same)
  have l : μ.given (v ∘ Prod.snd) Prod.fst = μ.given t Prod.fst + μ.given (v ∘ Prod.snd) t := by
    rw [b,c]
    exact Local.flag_reply n z y u v only
  have splice := (h.copy v (a.1.1.trans_eq le.symm) l).2
  have exists_j : Nonempty J := by by_contra! empty; simpa using y.marginal.p.sum_eq_one
  obtain ⟨j⟩ := exists_j
  choose f hf using fun i => h.match_label i j
  have const (k : K) (win : u k = true) (l : J) : t (k,j) = t (k,l) :=
    (same _ _).mpr (by simp [Local.flags,Local.reply,win])
  have copy (i : I) (l : J) : s (i,l) = t (f i,l) := by
    obtain ⟨k,e⟩ := h.match_label i l
    by_cases hit : u (f i) = true
    · obtain ⟨a,g⟩ := h.match_back (f i) l
      have eq := splice a i l j (g.symm.trans ((const _ hit l).symm.trans (hf i).symm))
      exact eq.symm.trans g.symm
    have miss : u k ≠ true := by
      intro win
      obtain ⟨a,g⟩ := h.match_back k j
      have eq := splice a i j l (g.symm.trans ((const _ win l).trans e.symm))
      have same_row := (same (k,j) (f i,j)).mp (g.trans (eq.trans (hf i)))
      exact hit ((congrArg Prod.fst same_row).symm.trans win)
    exact e.trans ((same _ _).mpr (by simp [Local.flags,Local.reply,hit,miss]))
  refine in_order_of_flags root cheap (u ∘ f) v ?_
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [copy,copy,same]
  rfl

private theorem second (ord : InOrder n y z (t ∘ Prod.swap)) :
    InOrder n y x (s ∘ Prod.swap) := by
  have le := (AtPin.swap (ord.tight root)).first
  have a := cheap
  rw [Axis.cost,max_le_iff,max_le_iff] at a
  obtain ⟨v,u,rates,same⟩ := ord
  let μ := Axis.table n z y
  have read : Function.FactorsThrough (v ∘ Prod.snd) t := by
    intro i k eq
    exact congrArg Prod.fst ((same i.swap k.swap).mp eq)
  have joined : μ.given (v ∘ Prod.snd) Prod.fst = μ.given t Prod.fst := by
    rw [Law.given,Law.given]
    refine congrArg (· - μ.H Prod.fst) (μ.H_congr ?_)
    intro w d
    simp only [Function.comp_apply,Prod.mk.injEq]
    refine ⟨fun e => ⟨(same w.swap d.swap).mpr ?_,e.2⟩,fun e => ⟨read e.1,e.2⟩⟩
    simp [Local.flags,Local.reply,e.1,e.2]
  have l : μ.given (v ∘ Prod.snd) Prod.fst = μ.given t Prod.fst + μ.given (v ∘ Prod.snd) t := by
    rw [joined,(μ.given_zero_iff _ _).mpr read,add_zero]
  have row := (h.copy v (a.1.1.trans_eq le.symm) l).1
  have off : ∃ j, v j = false := by
    by_contra! on
    have one (b : Bool) : Local.rate y v b = 1 := by
      have c : Local.rate y (fun j => !v j) b = 0 := by simp [Local.rate,Law.mass,on]
      rw [Local.rate_compl] at c
      linarith
    rcases rates with ⟨e,_⟩|⟨e,_⟩ <;> rw [one] at e <;> norm_num at e
  obtain ⟨j,hj⟩ := off
  choose f hf using fun i => h.match_label i j
  have copy (i : I) (l : J) : s (i,l) = t (f i,l) := by
    cases b : v l
    · rw [row i l j (b.trans hj.symm),hf]
      exact (same (j,f i) (l,f i)).mpr (by simp [Local.flags,Local.reply,hj,b])
    obtain ⟨k,e⟩ := h.match_label i l
    exact e.trans ((same (l,k) (l,f i)).mpr (by simp [Local.flags,Local.reply,b]))
  refine in_order_of_flags root ((Axis.cost_swap n y x s).trans_le cheap) v (u ∘ f) ?_
  rintro ⟨j,i⟩ ⟨l,k⟩
  simp only [Function.comp_apply,Prod.swap_prod_mk,copy]
  exact same (j,f i) (l,f k)

/-- Restoring rows cannot generate an additional optimizer. -/
theorem lift (form : PinnedTable n z y t) : AtPin n x y s := by
  apply PinnedTable.tight _ root
  rcases form with ord|ord
  · exact Or.inl (h.first root cheap ord)
  exact Or.inr (h.second root cheap ord)

end ColumnLaw

end Rati.Condensation.NoisyParity.Masks.Weak
