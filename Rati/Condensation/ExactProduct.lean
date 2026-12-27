/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactEntropy
import Rati.Condensation.ExactCode

/-!
# The full observation word is an exact message

A tuple of positions in an independent word has the same conditional
entropy given its own labels as given the entire label word. This
holds for every finite channel, including channels with zeros.
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

open Function Local Marginal

variable {E F D : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {k n : ℕ} {j : Fin k → Fin n} {z : F → E}

omit [Fintype E] [Fintype D] in
private theorem given_set (ν : Law F) (z : F → E) (s : F → D) (A : Finset (Fin n)) :
    (ν.iid n).given (atSet (word n z) A) (word n s) = A.card * ν.given z s := by
  let f := fun T : Finset (Fin n) =>
    (ν.iid n).given (atSet (word n z) T) (word n s) - T.card * ν.given z s
  have b (T : Finset (Fin n)) (i : Fin n) : f (insert i T) ≤ f T := by
    by_cases e : i ∈ T
    · rw [Finset.insert_eq_of_mem e]
    have l : (ν.iid n).given (fresh (word n z) i) (reveal (word n z) (word n s) T) ≤
        ν.given z s :=
      ((ν.iid n).given_le _ (fun _ _ h => congrArg Prod.snd h)).trans_eq (ν.iid_given_at z s i)
    unfold f
    rw [step,Finset.card_insert_of_notMem e,Nat.cast_add,Nat.cast_one]
    linarith only [l]
  have h (U V : Finset (Fin n)) : f (U ∪ V) ≤ f U := by
    induction V using Finset.induction_on with
    | empty => simp
    | insert i t e ih =>
      rw [Finset.union_insert]
      exact (b _ _).trans ih
  have t : f A ≤ 0 := by simpa [f,Local.empty] using h ∅ A
  have l : 0 ≤ f A := by simpa [f,Local.all,iid_given] using h A Finset.univ
  exact sub_eq_zero.mp (t.antisymm l)

omit [Fintype E] [Fintype D] in
theorem given_view (ν : Law F) (z : F → E) (s : F → D) (p : Injective j) :
    (ν.iid n).given (view j ∘ word n z) (word n s) = k * ν.given z s := by
  let A := Finset.univ.image j
  have m : A.card = k := (Finset.card_image_of_injective _ p).trans (Fintype.card_fin k)
  refine Eq.trans ?_ ((given_set ν z s A).trans (by rw [m]))
  unfold Law.given
  refine congrArg (· - _) ((ν.iid n).H_congr fun a b => ?_)
  simp [view,word,atSet,funext_iff,Subtype.forall,A]

theorem iid_exact (h : ν.Push μ z) (s : F → D) (n r : ℕ) :
    (h.iid n).ExactViews (word n s) (word n s) (h.observe s) r := by
  have l {k : ℕ} {j : Fin k → Fin n} (p : Injective j) :
      ((h.iid n).select p).observe (view j ∘ word n s) = (h.observe s).power k := by
    rw [← h.observe_word]
    exact SameLaw.observe (fun x =>
      (tensor_view (fun _ => ν) p).mass (fun a => (word k z a, word k s a)) x) _ _
  apply (exact_iff_entropy (fun _ _ e => e) (fun _ _ p _ => l p)).mpr
  intro k j p _
  exact (given_view ν z s p).trans ((ν.iid_given k z s).symm.trans
    ((tensor_view (fun _ => ν) p).given (word k z) (word k s)).symm)

end Rati.Condensation.Law.Push
