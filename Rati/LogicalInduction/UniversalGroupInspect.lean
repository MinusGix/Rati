/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupInspectRun
import Rati.LogicalInduction.UniversalGroupRational

/-!
# Primitive recursive inspection of partial programs

A single bound is applied separately to each program call, while the
portfolio arithmetic is performed exactly. No search for a sufficient
bound is part of the inspector.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program

open Nat.Partrec (Code)

namespace Inspection

open Primrec

variable {α : Type*} [Primcodable α] {f : α → List ℕ} {t i j : α → ℕ}
  {ask publish : α → Code}

theorem attempt_prim {β γ : Type*} [Primcodable β] [Primcodable γ] {input : α → β}
    (ha : Primrec ask) (ht : Primrec t) (hx : Primrec input) :
    Primrec fun a => attempt (α := γ) (ask a) (t a) (Encodable.encode (input a)) :=
  (option_bind₁ Primrec.decode₂).comp <| Code.primrec_evaln.comp
    ((ht.pair ha).pair (Primrec.encode.comp hx))

theorem width_prim : Primrec width :=
  list_foldr (h := fun (_ : Order) (x : (ℕ × ℚ) × ℕ) => max (x.1.1 + 1) x.2)
    Primrec.id (const 0) <| Primrec₂.mk <|
      nat_max.comp (Primrec.succ.comp (fst.comp (fst.comp snd))) (snd.comp snd)

variable {p : List ℕ → ℕ → ℚ}

theorem price_prim (pr : Primrec₂ p) : Primrec₂ fun F o => price (p F) o :=
  list_foldr (h := fun (u : List ℕ × Order) (x : (ℕ × ℚ) × ℚ) =>
    x.1.2 * p u.1 x.1.1 + x.2) snd (const 0) <| Primrec₂.mk <|
    add_prim.comp (mul_prim.comp (snd.comp (fst.comp snd))
      (pr.comp (fst.comp fst) (fst.comp (fst.comp snd)))) (snd.comp snd)

theorem advance_prim (ha : Primrec ask) (pr : Primrec₂ p) (hf : Primrec f) (ht : Primrec t) :
    Primrec₂ fun a => advance (ask a) (p (f a)) (t a) := by
  have extend : Primrec₂ fun (u : α × State) o =>
      (max u.2.1 (width o), u.2.2 ++ [price (p (f u.1)) o]) :=
    (nat_max.comp (fst.comp (snd.comp fst)) (width_prim.comp snd)).pair
      (list_concat.comp (snd.comp (snd.comp fst))
        ((price_prim pr).comp (hf.comp (fst.comp fst)) snd))
  have step : Primrec₂ fun (a : α) (s : State) =>
      (attempt (ask a) (t a) (Encodable.encode s.2)).map fun o : Order =>
        (max s.1 (width o), s.2 ++ [price (p (f a)) o]) :=
    option_map (attempt_prim (ha.comp fst) (ht.comp fst) (snd.comp snd)) extend
  exact option_bind snd (step.comp₂ (fst.comp₂ .left) .right)

theorem run_prim (ha : Primrec ask) (pr : Primrec₂ p) (hf : Primrec f) (ht : Primrec t)
    (hi : Primrec i) : Primrec fun a => run (ask a) (p (f a)) (t a) (i a) :=
  nat_iterate hi (const (some (0, []))) (advance_prim ha pr hf ht)

/-- Primitive recursive uniformly in both program codes as well as in
the target parameter, requested date, coordinate and time bound. -/
theorem check_prim (ha : Primrec ask) (hb : Primrec publish) (pr : Primrec₂ p)
    (hf : Primrec f) (hi : Primrec i) (hj : Primrec j) (ht : Primrec t) :
    Primrec fun a => check (ask a) (publish a) (p (f a)) (i a) (j a) (t a) := by
  have quoted : Primrec₂ fun (a : α) (s : State) =>
      (attempt (publish a) (t a) (Encodable.encode (s.2, j a))).map fun x : ℚ => (s.1, x) :=
    option_map (attempt_prim (hb.comp fst) (ht.comp fst) ((snd.comp snd).pair (hj.comp fst)))
      (Primrec₂.mk ((fst.comp (snd.comp fst)).pair snd))
  exact option_bind (run_prim ha pr hf ht (Primrec.succ.comp hi)) quoted

end Inspection

/-- Successful checks certify the entire forecast prefix on a cylinder
of targets. Every requested check eventually succeeds on a promised run. -/
theorem inspector (ask publish : Code) {p : List ℕ → ℕ → ℚ} (pr : Primrec₂ p) :
    ∃ check : (List ℕ × ℕ × ℕ × ℕ) → Option (ℕ × ℚ), Primrec check ∧
      (∀ F i j t n x, check (F, i, j, t) = some (n, x) →
        simulate (ask, publish) (p F) i j = x ∧
        ∀ q, (∀ k < n, p F k = q k) → ∀ s ≤ i,
          simulate (ask, publish) (p F) s = simulate (ask, publish) q s) ∧
      ∀ F i j y Q, Replies ask (p F) y → Quotes publish y Q →
        ∃ T, ∀ t ≥ T, ∃ r, check (F, i, j, t) = some r := by
  open Primrec in
    refine ⟨_, Inspection.check_prim (const ask) (const publish) pr fst
      (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)),
      fun _ _ _ _ _ _ ok => Inspection.check_sound ok, ?_⟩
  intro F i j y Q replies quotes
  obtain ⟨n, T, done⟩ := Inspection.check_eventually replies quotes i j
  exact ⟨T, fun t ht => ⟨(n, Q i j), done t ht⟩⟩

end Rati.LogicalInduction.Universal.Groups.Program
