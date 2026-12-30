/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchSeparation
import Rati.LogicalInduction.BranchTrained

/-!
# One primitive recursive list of finite challenges

Assign a marker to each pair (bit program, proposed mistake budget).
Simulate one more prediction than the budget and on each occasion give
the opposite answer. Each trial uses a finite time limit per call.
An unfinished trial emits the all-false path. Larger time limits cannot
change a completed trial. Thus every nonzero path is identified by its
first true bit, although no algorithm can in general recognize which
markers will occur.
-/

namespace Rati.LogicalInduction.Branching.Effective.Listing

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_complete evaln_mono exists_code)

abbrev Job := Code × ℕ
abbrev Trial := Job × ℕ

def invert (u : ℕ) : Bool := !(u == encode true)

def step (a : Trial) (v : List Bool) : Option (List Bool) :=
  (evaln a.2 a.1.1 (encode v)).map fun u => v ++ [invert u]

def run (a : Trial) : ℕ → Option (List Bool) :=
  Nat.rec (some (marker (encode a.1))) fun _ old => old.bind (step a)

def output (a : Trial) : Path := unpack ((run a (a.1.2+1)).getD [])

def row (k : ℕ) : Path := output (ofNat Trial k)

def paths : Set Path := Set.range row

private theorem name_prim : Primrec marker := by
  have build : Primrec (List.replicate (α := Bool) · false) := by
    let s (_ : ℕ) (v : List Bool) := false :: v
    have c : Primrec₂ s := Primrec.list_cons.comp (.const false) .snd
    apply (Primrec.nat_rec₁ [] c).of_eq
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ]
      exact congrArg (false :: ·) ih
  exact Primrec.list_concat.comp build (.const true)

private theorem step_prim : Primrec₂ step := by
  have comp : Primrec fun p : Trial × List Bool =>
      evaln p.1.2 p.1.1.1 (encode p.2) :=
    Nat.Partrec.Code.primrec_evaln.comp <| Primrec.pair
      (Primrec.pair (Primrec.snd.comp .fst) (Primrec.fst.comp (Primrec.fst.comp .fst)))
      (Primrec.encode.comp .snd)
  have inv : Primrec invert := Primrec.not.comp (Primrec.beq.comp .id (.const (encode true)))
  exact Primrec.option_map (g := fun p u => p.2 ++ [invert u]) comp
    (Primrec.list_concat.comp (Primrec.snd.comp .fst) (inv.comp .snd))

theorem run_prim : Primrec₂ run := by
  let next (a : Trial) (s : ℕ × Option (List Bool)) := s.2.bind (step a)
  have c : Primrec₂ next :=
    Primrec.option_bind (g := fun p : Trial × ℕ × Option (List Bool) => step p.1)
      (Primrec.snd.comp .snd) (step_prim.comp (Primrec.fst.comp .fst) .snd)
  exact Primrec.nat_rec (Primrec.option_some.comp
    (name_prim.comp (Primrec.encode.comp .fst))) c

theorem row_prim : Primrec₂ row := by
  have clip : Primrec fun a : Trial => (run a (a.1.2+1)).getD [] :=
    Primrec.option_getD.comp
      (run_prim.comp .id (Primrec.succ.comp (Primrec.snd.comp .fst))) (.const [])
  exact (Primrec.list_getD false).comp
    (clip.comp ((Primrec.ofNat Trial).comp .fst)) .snd

variable {a : Job} {t t' n : ℕ} {v : List Bool}

theorem persist (le : t ≤ t') (done : run (a, t) n = some v) :
    run (a, t') n = some v := by
  induction n generalizing v with
  | zero => exact done
  | succ n ih =>
    change (run (a, t) n).bind (step (a, t)) = some v at done
    change (run (a, t') n).bind (step (a, t')) = some v
    obtain ⟨w, hw, hs⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact Option.bind_eq_some_iff.mpr ⟨w, ih hw, Option.map_eq_some_iff.mpr
      ⟨m, evaln_mono le hm, rfl⟩⟩

theorem named (done : run (a, t) n = some v) : ∃ u, v = marker (encode a) ++ u := by
  induction n generalizing v with
  | zero => exact ⟨[], (Option.some.inj done).symm.trans (List.append_nil _).symm⟩
  | succ n ih =>
    change (run (a, t) n).bind (step (a, t)) = some v at done
    obtain ⟨w, hw, hs⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨u, rfl⟩ := ih hw
    exact ⟨u ++ [invert m], List.append_assoc ..⟩


theorem listed (a : Trial) : output a ∈ paths :=
  ⟨encode a, by rw [row, ofNat_encode]⟩

theorem realize {g : List Bool → Bool} (comp : Computable g) (d : ℕ) :
    ∃ k, unpack (history (ray g k) (k+1+(d+1))) ∈ paths := by
  let u (i : ℕ) := encode (g (seed i))
  have hc : Computable u := Computable.encode.comp (comp.comp seed_computable)
  obtain ⟨c, he⟩ := exists_code.mp (Partrec.nat_iff.mp hc)
  have code (w : List Bool) : ∃ s, encode (g w) ∈ evaln s c (encode w) := by
    rw [← evaln_complete, he]
    simp [u]
  let a : Job := (c,d)
  let k := encode a
  let opposite := fun v => !(g v)
  have trial (n : ℕ) : ∃ t, run (a, t) n = some (simulate opposite (marker k) n) := by
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨t, done⟩ := ih
      let v := simulate opposite (marker k) n
      obtain ⟨s, hit⟩ := code v
      refine ⟨max t s, ?_⟩
      change (run (a, max t s) n).bind (step (a, max t s)) = some (v ++ [!(g v)])
      refine Option.bind_eq_some_iff.mpr ⟨v, persist (le_max_left ..) done,
        Option.map_eq_some_iff.mpr ⟨encode (g v), evaln_mono (le_max_right ..) hit, ?_⟩⟩
      cases hg : g v <;> rfl
  obtain ⟨t, done⟩ := trial (d+1)
  rw [simulated, marker_length] at done
  refine ⟨k, ?_⟩
  have mem := listed (a, t)
  unfold output at mem
  change unpack ((run (a, t) (d+1)).getD []) ∈ paths at mem
  rw [done] at mem
  exact mem

theorem against (g : List Bool → Bool) (comp : Computable g) (d : ℕ) :
    ∃ x ∈ paths, ∃ n, d < errors (drive g) x n := by
  obtain ⟨k, hx⟩ := realize comp d
  let x := unpack (history (ray g k) (k+1+(d+1)))
  have same : Same x (ray g k) (k+1+(d+1)) := unpack_same _ _
  have lower (j : ℕ) (le : j ≤ d+1) : j ≤ errors (drive g) x (k+1+j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have lt : k+1+j < k+1+(d+1) := by omega
      have wrong : drive g x (k+1+j) ≠ x (k+1+j) := by
        rw [drive_online g _ _ _ (same.mono lt.le), same _ lt]
        exact ray_miss g (by omega)
      rw [← Nat.add_assoc, errors_succ, ite_eq_right wrong]
      exact Nat.succ_le_succ (ih (by omega))
  exact ⟨x, hx, _, lower _ le_rfl⟩

end Rati.LogicalInduction.Branching.Effective.Listing
