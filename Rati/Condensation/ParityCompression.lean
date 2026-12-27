/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalCharge
import Rati.Condensation.ParityAxis
import Rati.Condensation.Sparsify

/-!
# Four reports per reader suffice

On varying the row weights, the column marginal stays fixed. The
conditional surprises for S given X, S given Y and Y given S give three
linear estimates. Preserve the first two and decrease the third. Swapping
axes and repeating reduces both supports, even for an arbitrary label set.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Axis
open Real Rati.Learning

variable {I J K S : Type} [Fintype I] [Fintype J] [Fintype K]

private theorem select (x : Axis I) (a b c : I → ℝ) :
    ∃ (K : Type) (_ : Fintype K) (z : Axis K) (e : K → I), Fintype.card K ≤ 4 ∧
      z.bit = x.bit ∘ e ∧ z.marginal.p.expect (a ∘ e) = x.marginal.p.expect a ∧
      z.marginal.p.expect (b ∘ e) = x.marginal.p.expect b ∧
      z.marginal.p.expect (c ∘ e) ≤ x.marginal.p.expect c := by
  let f := fun i => ![(1 : ℝ), if x.bit i then 1 else 0, a i, b i]
  obtain ⟨K,inst,e,u,card,pos,h,le⟩ := sparsify f c 0 (fun _ => rfl)
    x.marginal.p x.marginal.pos
  let μ : Law K := {
    p := {
      prob := u
      nonneg := fun j => (pos j).le
      sum_eq_one := by simpa [f, x.marginal.p.sum_eq_one] using h 0 }
    pos := pos }
  have marked : μ.mass (x.bit ∘ e) true = 1/2 := by
    rw [← x.fair true]
    refine Eq.trans ?_ ((h 1).trans ?_)
    · apply Finset.sum_congr rfl
      intro j _
      by_cases p : x.bit (e j) = true <;> simp [f, μ, p]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases p : x.bit i = true <;> simp [f, p]
  have fair (b : Bool) : μ.mass (x.bit ∘ e) b = 1/2 := by
    cases b
    · have total : μ.mass (x.bit ∘ e) false + μ.mass (x.bit ∘ e) true = 1 := by
        rw [← μ.p.sum_eq_one, Law.mass, Law.mass, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases (x.bit ∘ e) j <;> simp
      linarith
    · exact marked
  exact ⟨K,inst,⟨μ,x.bit ∘ e,fair⟩,e,by simpa using card,rfl,h 2,h 3,le⟩

variable (n : Noise) (x : Axis I) (y : Axis J)

private def rowCost (f : I × J → ℝ) (i : I) :=
  ∑ j, y.marginal.p j * (4 * cell n (x.bit i) (y.bit j)) * f (i,j)

private theorem row_expect (f : I × J → ℝ) :
    (table n x y).p.expect f = x.marginal.p.expect (rowCost n x y f) := by
  rw [ProbDist.expect, Fintype.sum_prod_type, ProbDist.expect]
  simp only [table_apply, rowCost, Finset.mul_sum, mul_assoc]

private theorem change_rows (z : Axis K) (e : K → I) (bits : z.bit = x.bit ∘ e)
    (f : I × J → ℝ) :
    (table n z y).p.expect (f ∘ (fun w => (e w.1, w.2))) =
      z.marginal.p.expect (rowCost n x y f ∘ e) := by
  rw [row_expect]
  apply congrArg z.marginal.p.expect
  funext k
  simp only [Function.comp_apply, rowCost, bits]

/-- The raw-private objective on the smaller table. -/
def cost (s : I × J → S) :=
  let μ := table n x y
  let a := μ.given s Prod.fst
  let b := μ.given s Prod.snd
  max (max a b) (log 2 - binEntropy n.p + a + b - μ.H s)

/-- Retain the row map so local restrictions on the encoder survive compression. -/
theorem reduce_rows_map (s : I × J → S) :
    ∃ (K : Type) (_ : Fintype K) (z : Axis K) (t : K × J → S) (e : K → I),
      t = s ∘ Prod.map e id ∧
      Fintype.card K ≤ 4 ∧ cost n z y t ≤ cost n x y s ∧
      (table n z y).given t Prod.snd ≤ (table n x y).given s Prod.snd ∧
      ((table n z y).given t Prod.snd = (table n x y).given s Prod.snd →
        (table n x y).SameLaw (fun w => (s w,w.2)) (table n z y) (fun w => (t w,w.2))) := by
  let μ := table n x y
  let a := μ.charge s Prod.fst
  let b := μ.charge s Prod.snd
  let c := μ.charge Prod.snd s
  obtain ⟨K,inst,z,e,card,bits,ha,hb,hc⟩ :=
    select x (rowCost n x y a) (rowCost n x y b) (rowCost n x y c)
  let ρ := table n z y
  let proj := fun w : K × J => (e w.1, w.2)
  let t := s ∘ proj
  refine ⟨K,inst,z,t,e,rfl,card,?_⟩
  have row (f : I × J → ℝ) (le : z.marginal.p.expect (rowCost n x y f ∘ e) ≤
      x.marginal.p.expect (rowCost n x y f)) : ρ.p.expect (f ∘ proj) ≤ μ.p.expect f :=
    (change_rows n x y z e bits f).trans_le (le.trans_eq (row_expect n x y f).symm)
  have A : ρ.given t Prod.fst ≤ μ.given s Prod.fst := by
    refine le_trans (ρ.given_le t (f := Prod.fst ∘ proj) ?_) ?_
    · exact fun _ _ h => congrArg e h
    · exact (μ.given_le_charge ρ proj s Prod.fst).trans
        ((row a ha.le).trans_eq (μ.expect_charge _ _))
  have B : ρ.given t Prod.snd ≤ μ.given s Prod.snd :=
    (μ.given_le_charge ρ proj s Prod.snd).trans ((row b hb.le).trans_eq (μ.expect_charge _ _))
  have C : ρ.given Prod.snd t ≤ μ.given Prod.snd s :=
    (μ.given_le_charge ρ proj Prod.snd s).trans ((row c hc).trans_eq (μ.expect_charge _ _))
  have same : ρ.H Prod.snd = μ.H Prod.snd :=
    ((snd n z y).H id).trans ((snd n x y).H id).symm
  refine ⟨?_,B,?_⟩
  case refine_2 =>
    intro tight
    refine μ.sameLaw_of_charge ρ proj s Prod.snd (fun j =>
      (snd n x y j).trans (snd n z y j).symm) ?_
    exact (μ.given_le_charge ρ proj s Prod.snd).antisymm
      ((row b hb.le).trans_eq ((μ.expect_charge s Prod.snd).trans tight.symm))
  apply max_le_max (max_le_max A B)
  change log 2 - binEntropy n.p + ρ.given t Prod.fst + ρ.given t Prod.snd - ρ.H t ≤
    log 2 - binEntropy n.p + μ.given s Prod.fst + μ.given s Prod.snd - μ.H s
  linarith only [A, C, same, ρ.given_swap t Prod.snd, μ.given_swap s Prod.snd]

/-- Compress only the rows. If the cost of the column reader stays
tight then the whole joint law of that column and the label survives. -/
theorem reduce_rows (s : I × J → S) :
    ∃ (K : Type) (_ : Fintype K) (z : Axis K) (t : K × J → S),
      Fintype.card K ≤ 4 ∧ cost n z y t ≤ cost n x y s ∧
      (table n z y).given t Prod.snd ≤ (table n x y).given s Prod.snd ∧
      ((table n z y).given t Prod.snd = (table n x y).given s Prod.snd →
        (table n x y).SameLaw (fun w => (s w,w.2)) (table n z y) (fun w => (t w,w.2))) := by
  obtain ⟨K,_,z,t,_,_,h⟩ := reduce_rows_map n x y s
  exact ⟨K,inferInstance,z,t,h⟩

theorem cost_swap (s : J × I → S) :
    cost n x y (s ∘ Prod.swap) = cost n y x s := by
  have h := swap n x y
  have a : (table n x y).given (s ∘ Prod.swap) Prod.fst = (table n y x).given s Prod.snd :=
    h.given s Prod.snd
  have b : (table n x y).given (s ∘ Prod.swap) Prod.snd = (table n y x).given s Prod.fst :=
    h.given s Prod.fst
  unfold cost
  dsimp only
  rw [a, b, h.H s, max_comm ((table n y x).given s Prod.snd),
    add_right_comm _ ((table n y x).given s Prod.snd)]

theorem reduce (s : I × J → S) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (a : Axis A) (b : Axis B)
      (t : A × B → S), Fintype.card A ≤ 4 ∧ Fintype.card B ≤ 4 ∧
      cost n a b t ≤ cost n x y s := by
  obtain ⟨A,_,a,f,ha,l,_⟩ := reduce_rows n x y s
  obtain ⟨B,_,b,g,hb,r,_⟩ := reduce_rows n y a (f ∘ Prod.swap)
  exact ⟨A,B,inferInstance,inferInstance,a,b,g ∘ Prod.swap,ha,hb,
    (cost_swap n a b g).trans_le (r.trans ((cost_swap n y a f).trans_le l))⟩

end Rati.Condensation.NoisyParity.Masks.Axis
