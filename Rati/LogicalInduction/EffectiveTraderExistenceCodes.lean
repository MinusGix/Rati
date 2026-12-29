/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Set.Countable

/-!
# Countability of total programs across encodings

Each total computable function between primitively coded types has an
index. Evaluating at codes of actual inputs suffices to distinguish
different functions, regardless of what happens on invalid codes.
-/

@[expose] public section

namespace Rati.LogicalInduction.Universal.Effective

open Encodable Nat.Partrec

theorem computable_countable (α β : Type*) [Primcodable α] [Primcodable β] :
    {f : α → β | Computable f}.Countable := by
  have key (f : {f : α → β // Computable f}) :
      ∃ c : Code, ∀ a, c.eval (encode a) = Part.some (encode (f.val a)) := by
    obtain ⟨c, eq⟩ := Code.exists_code.mp f.property
    exact ⟨c, fun a => by simp [eq]⟩
  choose c hc using key
  have injective : Function.Injective c := by
    intro f g eq
    apply Subtype.ext
    funext a
    have same := hc f a
    rw [eq, hc] at same
    exact encode_injective (Part.some_inj.mp same.symm)
  exact injective.countable.to_set

end Rati.LogicalInduction.Universal.Effective
