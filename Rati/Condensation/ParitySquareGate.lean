/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySquareReports
import Rati.Condensation.ParityFrequentTie

/-!
# The other equality case is AND

At the AND budget, equality without a frequent label first deletes
the masks and the seed. The remaining two-bit square can have just
one changing row and one changing column, and it must distinguish
the two agreements.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

variable {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
    {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V} {s : E → S}

/-- Announce one of the two agreement cells. The choice of which
agreement to announce amounts to flipping both bits. -/
def gate (b : Bool) (w : Bool × Bool) := decide (w = (b,b))

/-- AND up to simultaneous bit flip and relabeling. -/
def GateShared (proj : E → World U V) (s : E → S) : Prop :=
  ∃ b, ∀ w z, s w = s z ↔ gate b (bits (proj w)) = gate b (bits (proj z))

omit [Fintype E] [Fintype U] [Fintype V] in
theorem GateShared.deterministic (a : GateShared proj s) : Function.FactorsThrough s proj := by
  obtain ⟨b,h⟩ := a
  exact fun w z eq => (h w z).mpr (by rw [eq])

private theorem gate_of_square (f : Bool × Bool → S) (low : n.p ≤ 0.17)
    (l : (square n).given f Prod.fst = binEntropy n.p / 2)
    (r : (square n).given f Prod.snd = binEntropy n.p / 2)
    (j : log 2 - (square n).H f ≤ binEntropy n.p / 2) :
    ∃ b, ∀ w z, f w = f z ↔ gate b w = gate b z := by
  have pos := binEntropy_pos n.pos (by linarith only [n.small])
  have hi := binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le,by linarith [n.small]⟩
    (by norm_num) low
  have ne : f (false,false) ≠ f (true,true) := by
    intro same
    linarith only [square_merged n f _ same rfl,l,r,j,hi,and_branch]
  rw [edge_sum] at l
  rw [column_sum] at r
  have cols : f (false,true) = f (true,false) ∧
      (f (false,true) = f (false,false) ∨ f (false,true) = f (true,true)) := by
    split_ifs at l r <;> grind
  rcases cols with ⟨e,h|h⟩
  · refine ⟨true,?_⟩
    rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> simp [gate] <;> grind
  refine ⟨false,?_⟩
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> simp [gate] <;> grind

variable (push : ρ.Push (law n μ ν) proj)
include push

/-- For a label on the bits alone both conditional entropies can
be computed on the four-point square, even on a larger space. -/
theorem square_costs {f : Bool × Bool → S} (same : s = f ∘ (bits ∘ proj)) :
    ρ.given s (obs false ∘ proj) = (square n).given f Prod.fst ∧
    ρ.given s (obs true ∘ proj) = (square n).given f Prod.snd ∧ ρ.H s = (square n).H f := by
  have z : ρ.given s (bits ∘ proj) = 0 :=
    (ρ.given_zero_iff _ _).mpr (by rw [same]; exact fun _ _ e => congrArg f e)
  have y : ρ.given s proj = 0 :=
    (ρ.given_zero_iff _ _).mpr (by rw [same]; exact fun _ _ e => congrArg (f ∘ bits) e)
  have a := (mask_bounds push s).1
  have b : 0 ≤ maskInfo ρ proj s false := maskInfo_nonneg _
  have c : 0 ≤ maskInfo ρ proj s true := maskInfo_nonneg _
  have e (i : Bool) : ρ.given s (obs i ∘ proj) = ρ.given s (parity i ∘ proj) := by
    unfold maskInfo at a b c
    cases i <;> linarith only [a,b,c,y,z]
  have lift : ρ.Push (square n) (bits ∘ proj) := fun w => bits_mass push w.1 w.2
  rw [e,e,same,lift.H]
  exact ⟨lift.given f Prod.fst,lift.given f Prod.snd,rfl⟩

/-- At the gate budget the absence of a frequent label forces a
gate, independently of how the private mask laws are restricted. -/
theorem gate_at_budget (low : n.p ≤ 0.17)
    (a : ∀ w, binEntropy n.p < -log (ρ.mass s (s w)))
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ binEntropy n.p / 2) :
    GateShared proj s := by
  rw [objective,info_reports push,max_le_iff,max_le_iff] at cheap
  have t : binEntropy n.p ≤
      ρ.given s (obs false ∘ proj) + ρ.given s (obs true ∘ proj) := by
    by_contra! small
    obtain ⟨w,h⟩ := common_label push s small
    exact (a w).not_gt h
  have l := cheap.1.1.antisymm (by linarith only [t,cheap.1.2])
  have r := cheap.1.2.antisymm (by linarith only [t,cheap.1.1])
  obtain ⟨K,_,κ,read,h⟩ := Sections.sample push
  obtain ⟨f,same,_⟩ := h.bits_only a (by linarith only [l,r])
  obtain ⟨u,v,H⟩ := square_costs push same
  obtain ⟨b,g⟩ := gate_of_square f low (u.symm.trans l) (v.symm.trans r)
    (by linarith only [l,r,H,cheap.2])
  exact ⟨b,fun w z => by rw [same]; exact g _ _⟩

theorem gate_of_infrequent (none : ¬ Frequent n ρ s)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ pinScore n) :
    n.p ≤ star.p ∧ GateShared proj s := by
  have u := cheap
  rw [objective,max_le_iff,max_le_iff] at u
  obtain ⟨low,_,_⟩ := saturate_of_infrequent push none u.1.1 u.1.2
  rw [pinScore_before n low] at cheap
  refine ⟨low,gate_at_budget push (low.trans star.hp.2) ?_ cheap⟩
  intro w
  by_contra! le
  exact none (Frequent.realized.mpr ⟨w,by rw [pinScore_before n low]; linarith only [le]⟩)

/-- A gate saturates the two singleton budgets. Its entropy depends
only on the probability of agreement. -/
theorem GateShared.budgets (form : GateShared proj s) :
    ρ.H s = binEntropy ((1 - n.p) / 2) ∧
      ∀ i, ρ.given s (obs i ∘ proj) = binEntropy n.p / 2 := by
  obtain ⟨b,eq⟩ := form
  let f := gate b ∘ (bits ∘ proj)
  have same (w z : E) : s w = s z ↔ f w = f z := eq w z
  obtain ⟨l,r,h⟩ := square_costs push (s := f) (f := gate b) rfl
  constructor
  · rw [ρ.H_congr same,h,Law.H_binary]
    have mass : (square n).mass (gate b) true = (1 - n.p) / 2 := by
      cases b <;> norm_num [gate,square,Law.mass,cell,Fintype.sum_prod_type,Fintype.sum_bool]
    rw [mass]
  intro i
  have given : ρ.given s (obs i ∘ proj) = ρ.given f (obs i ∘ proj) :=
    congrArg (· - _) (ρ.H_congr (by simp [same]))
  rw [given]
  cases i
  · rw [l,edge_sum]
    cases b <;> simp [gate]
  rw [r,column_sum]
  cases b <;> simp [gate]

theorem GateShared.cost (form : GateShared proj s) :
    objective ρ (fun i => obs i ∘ proj) s = binEntropy n.p / 2 := by
  obtain ⟨e,a⟩ := form.budgets push
  have j := n.and_cost
  simp only [tieCost,sideCost,mul_zero,binEntropy_zero,sub_zero,mul_one,zero_add,add_zero] at j
  rw [objective,info_reports push,e,a,a,max_self]
  exact max_eq_left (by linarith only [(le_max_right _ _).trans_eq j])

/-- Both outputs of an agreement gate occur. -/
theorem GateShared.labels (form : GateShared proj s) : (range s).ncard = 2 := by
  obtain ⟨b,eq⟩ := form
  have lift : ρ.Push (square n) (bits ∘ proj) := fun w => bits_mass push w.1 w.2
  obtain ⟨i,hi⟩ := lift.surjective (b,b)
  obtain ⟨j,hj⟩ := lift.surjective (false,true)
  simp only [Function.comp_apply] at hi hj
  have yes : gate b (bits (proj i)) = true := by simp [hi,gate]
  have no : gate b (bits (proj j)) = false := by
    rw [hj]
    cases b <;> simp [gate]
  have e : range s = {s i,s j} := by
    ext z
    simp only [mem_range,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨w,rfl⟩
      simp [eq,yes,no]
    rintro (rfl|rfl) <;> exact ⟨_,rfl⟩
  rw [e,ncard_pair (by simp [eq,yes,no])]

/-- The two families of optimizers are disjoint even at the crossing.
In this range both agreement-gate labels have surprise above the cap. -/
theorem GateShared.infrequent (form : GateShared proj s) (low : n.p ≤ star.p) :
    ¬ Frequent n ρ s := by
  obtain ⟨b,eq⟩ := form
  intro freq
  obtain ⟨w,le⟩ := Frequent.realized.mp freq
  have lift : ρ.Push (square n) (bits ∘ proj) := fun w => bits_mass push w.1 w.2
  have mass : ρ.mass s (s w) = (square n).mass (gate b) (gate b (bits (proj w))) := by
    rw [← lift.mass]
    simp only [Law.mass,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : s i = s w
    · rw [ite_eq_left h,ite_eq_left ((eq i w).mp h)]
    rw [ite_eq_right h,ite_eq_right ((eq i w).not.mp h)]
  have small : ρ.mass s (s w) < 1 - 0.356 := by
    rw [mass]
    generalize gate b (bits (proj w)) = c
    cases b <;> cases c <;>
      norm_num [gate,square,Law.mass,cell,Fintype.sum_prod_type,Fintype.sum_bool] <;>
      linarith only [low,star.hp.2,n.pos]
  have h := log_lt_log (ρ.mass_pos s w) small
  have inc := binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le,by linarith [n.small]⟩
    (by norm_num [pHi]) (low.trans star.noise.2.le)
  linarith only [h,le,inc,surprise,(pinScore_budget n).2]

end Rati.Condensation.NoisyParity.Masks
