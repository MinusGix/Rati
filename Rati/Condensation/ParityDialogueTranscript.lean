/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueRecords

/-!
# The public information at the tie
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

variable {n : Noise} {q r : ℝ}

theorem Wins.unit (h : Wins n q r) : q ∈ Ioo (0 : ℝ) 1 ∧ r ∈ Ioc (0 : ℝ) 1 := by
  rcases h with ⟨_,rfl,rfl⟩|⟨_,p⟩
  · exact ⟨full_unit n,right_mem_Ioc.mpr zero_lt_one⟩
  exact ⟨p.first,Ioo_subset_Ioc_self p.second⟩

/-- Both individual allowances are spent. The joint constraint
distinguishes the two ways to tie. -/
theorem Wins.prices_eq (h : Wins n q r) :
    prices n q r = (value n,value n,if r = 1 then 0 else value n) := by
  obtain ⟨l,k,e⟩ := Wins.iff.mp h
  obtain ⟨a,b,c⟩ := (minimum_binding n).spent l k e
  rw [prices,a,b]
  split
  · next w => rw [w,joint_swap,joint_one]
  next w => rw [c (k.2.lt_of_ne w)]

variable {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}
  {A B : Type} {f : Bool × U → A} {g : A → Bool × V → B}

/-- A complete reply transmits one extra optimum price of information
about each report. A partial reply shares precisely the information
between the reports. Both partitions have three realized labels. -/
theorem transcript (push : ρ.Push (law n μ ν) proj) {s : E → S}
    (same : ∀ w z, s w = s z ↔ talk f g (proj w) = talk f g (proj z))
    (win : Wins n q r) (form : Ordered (Axis.ofMask μ) (Axis.ofMask ν) (talk f g) q r) :
    (range s).ncard = 3 ∧ ∀ i,
      ρ.given s (obs i ∘ proj) = value n ∧
      ρ.H s - ρ.given s (obs i ∘ proj) = info ρ (fun j => obs j ∘ proj) +
        if r = 1 then value n else 0 := by
  refine ⟨Marked.labelsOn form (Ioo_subset_Ioc_self win.unit.1) win.unit.2 push.surjective same,?_⟩
  have e := (sharedCosts_eq push same).trans ((form.costs n _ _).trans win.prices_eq)
  simp only [sharedCosts,Prod.mk.injEq] at e
  obtain ⟨l,k,b⟩ := e
  rw [l,k] at b
  have both (i : Bool) : ρ.given s (obs i ∘ proj) = value n := by
    cases i
    · exact l
    exact k
  intro i
  rw [both]
  refine ⟨rfl,?_⟩
  by_cases m : r = 1 <;> simp only [m,↓reduceIte] at b ⊢ <;> linarith only [b]

theorem optimal_labels (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) (ex : Exchange proj (a Finset.univ))
    (opt : worst ρ (fun i => obs i ∘ proj) a = value n) :
    (range (a Finset.univ)).ncard = 3 := by
  obtain ⟨A,B,_,_,f,g,same⟩ := ex
  obtain ⟨q,r,w,d⟩ := ((optimal_records_iff push dec same).mp opt).1
  exact (transcript push same w d).1

/-- The set of optimal cost vectors is a singleton except at the
switch, where it contains both a zero and a positive residual. -/
theorem optimal_costs {z : ℝ × ℝ × ℝ} :
    z ∈ attainable n ∧ maxExcess z = value n ↔
      (n.p ≤ switchNoise.p ∧ z = (value n,value n,0)) ∨
      (switchNoise.p ≤ n.p ∧ z = (value n,value n,value n)) := by
  constructor
  · rintro ⟨⟨U,V,_,_,μ,ν,E,_,ρ,proj,Y,a,push,dec,ex,rfl⟩,e⟩
    obtain ⟨A,B,_,_,f,g,same⟩ := ex
    obtain ⟨⟨q,r,w,d⟩,k⟩ := (optimal_records_iff push dec same).mp e
    rw [no_surplus ρ dec k,sharedCosts_eq push same,d.costs n _ _,w.prices_eq]
    rcases w with ⟨lo,_,rfl⟩|⟨hi,p⟩
    · exact .inl ⟨lo,by simp⟩
    exact .inr ⟨hi,by rw [ite_eq_right p.second.2.ne]⟩
  rintro (⟨lo,rfl⟩|⟨hi,rfl⟩)
  · have w : Wins n (fullRate n) 1 := .inl ⟨lo,rfl,rfl⟩
    have k := attainable_marks n (Ioo_subset_Icc_self (full_unit n)) (right_mem_Icc.mpr zero_le_one)
    rw [w.prices_eq,ite_eq_left rfl] at k
    exact ⟨k,by rw [maxExcess,max_self,max_eq_left (positive n).le]⟩
  obtain ⟨q,r,p⟩ := (partial_iff n).mpr hi
  have w : Wins n q r := .inr ⟨hi,p⟩
  have k := attainable_marks n (Ioo_subset_Icc_self p.first) (Ioo_subset_Icc_self p.second)
  rw [w.prices_eq,ite_eq_right p.second.2.ne] at k
  exact ⟨k,by simp [maxExcess]⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
