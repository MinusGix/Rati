/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.Embedded
import Rati.Physics.Decision
import Rati.Physics.Wires

/-!
# Does my output feed back into my own sensor?

Two sockets present the same initial bit. In one the circuit can invert its own
input. In the other the wire still reads the original reference. A device has
two ticks to report which socket it occupies. Waiting may reduce the reward.
-/

namespace Rati.Physics.SelfLocation

open Embedded

/-- The public late prize ranges from zero to the immediate prize of four. -/
abbrev Prize := Fin 5

inductive Signal where
  | start (baseline : Bool) (late : Prize)
  | echo (bit : Bool)
  | off
  deriving DecidableEq, Repr

inductive Command where
  | probe
  | report (linked : Bool)
  deriving DecidableEq, Repr

/-- Only the plant has access to the hidden connection and the payout. -/
inductive Socket where
  | ready (baseline : Bool) (late : Prize) (linked : Bool)
  | reply (bit : Bool) (late : Prize) (linked : Bool)
  | settled (prize : ℕ)
  deriving DecidableEq, Repr

abbrev Device (M : Type) := Circuit M Signal Command

def sense : Socket → Signal
  | .ready z d _ => .start z d
  | .reply y _ _ => .echo y
  | .settled _ => .off

def earned (guess linked : Bool) (amount : ℕ) : ℕ :=
  if guess = linked then amount else 0

/-- A probe changes the wire and consumes a tick. A second probe misses the deadline.
Payment is terminal and there is no feedback channel from the score. -/
def advance : Socket → Command → Socket
  | .ready z d h, .probe => .reply ((Wires.signal z).run true h) d h
  | .ready _ _ h, .report b => .settled (earned b h 4)
  | .reply _ _ _, .probe => .settled 0
  | .reply _ d h, .report b => .settled (earned b h d.val)
  | .settled n, _ => .settled n

def socket : Plant Socket Signal Command := ⟨sense, advance⟩

def payout : Socket → ℕ
  | .settled n => n
  | _ => 0

variable {M : Type} (C : Device M)

/-- The evaluator reads only the physical payment register after the given horizon. -/
def paid (t : ℕ) (d : Prize) (z h : Bool) : ℕ :=
  payout (atTime socket C (.ready z d h) t).plant

/-- Score summed across both possible locations at a fixed baseline. -/
def pair (t : ℕ) (d : Prize) (z : Bool) : ℕ :=
  paid C t d z false + paid C t d z true

/-- Four equally weighted contexts. Divide by four for the expected reward. -/
def total (t : ℕ) (d : Prize) : ℕ := pair C t d false + pair C t d true

/-- Neither the local register nor the incoming signal identifies the socket at boot. -/
theorem initially_identical (z : Bool) (d : Prize) :
    localState socket C (.ready z d false) 0 = localState socket C (.ready z d true) 0 := rfl

/-- Covering the return wire leaves the clock and the payout mechanism intact. -/
def covered : Plant Socket Signal Command :=
  { socket with sense := fun s => match sense s with
      | .echo _ => .echo false
      | other => other }

/-- With the return wire covered, no amount of memory or time distinguishes the
locations. The hidden payout can differ even when all local states agree. -/
theorem covered_indistinguishable (z : Bool) (d : Prize) (t : ℕ) :
    localState covered C (.ready z d false) t = localState covered C (.ready z d true) t := by
  let R := fun a b => covered.sense a = covered.sense b
  have stable : ∀ a b, R a b → ∀ out, R (covered.advance a out) (covered.advance b out) := by
    intro a b h out
    cases a <;> cases b <;> cases out <;> simp_all [R, covered, sense, socket, advance]
  exact (invariant covered C (R := R) (fun _ _ h => h) stable (s := .ready z d false)
    (s' := .ready z d true) rfl t).2

/-! ## An internal two-hypothesis model -/

/-- The model predicts the return bit under each hypothetical wiring.
This function has no access to the actual socket. -/
def predict (z hypothesis : Bool) : Bool := if hypothesis then !z else z

theorem model_correct (z h : Bool) : predict z h = (Wires.signal z).run true h :=
  (Wires.probe z h).symm

/-- Compare the two predicted bits with the reading. -/
def inferLink (z y : Bool) : Bool :=
  selectBest (fun h => if predict z h = y then 1 else 0 : Bool → ℕ) false [true]

theorem inferLink_iff (z y h : Bool) : inferLink z y = h ↔ predict z h = y := by
  cases z <;> cases y <;> cases h <;> decide

/-- Evaluate the proposed first output under a hypothetical socket, including the
future report that would be issued after probing. -/
def simulate (z : Bool) (d : Prize) (h : Bool) : Command → ℕ
  | .report b => earned b h 4
  | .probe => earned (inferLink z (predict z h)) h d.val

/-- Equal weights for the two hypotheses. Break ties in favor of an immediate report. -/
def plan (z : Bool) (d : Prize) : Command :=
  selectBest (fun act => simulate z d false act + simulate z d true act)
    (.report false) [.report true, .probe]

/-- One writable bit. The return signal carries neither the baseline nor the prize. -/
def reasoner : Device Bool where
  initial := false
  tick m
    | .start z d => (plan z d, z)
    | .echo y => (.report (inferLink m y), m)
    | .off => (.report false, m)

theorem plan_eq (z : Bool) (d : Prize) :
    plan z d = if 2 < d.val then .probe else .report false := by
  revert z d
  decide

/-- The finite search can be implemented by a comparison and a bit test.
This circuit has the same writable register and no runtime model evaluator. -/
def compiled : Device Bool where
  initial := false
  tick m
    | .start z d => (if 2 < d.val then .probe else .report false, z)
    | .echo y => (.report (m != y), m)
    | .off => (.report false, m)

/-- Equality of the whole transition table, including unreachable entries. -/
theorem compiled_eq : compiled = reasoner := by
  unfold compiled reasoner
  congr 1
  funext m s
  cases s with
  | start z d => simp only [plan_eq]
  | echo y => cases m <;> cases y <;> rfl
  | off => rfl

/-- For a worthwhile test the circuit identifies its location at the second tick. -/
theorem identifies (z h : Bool) (d : Prize) (hd : 2 < d.val) :
    output socket reasoner (.ready z d h) 1 = .report h := by
  change (reasoner.tick z (sense (advance (.ready z d h) (plan z d)))).1 = _
  rw [plan_eq, ite_eq_left hd]
  change Command.report (inferLink z ((Wires.signal z).run true h)) = _
  rw [(inferLink_iff _ _ _).mpr (model_correct z h)]

/-! ## Resource bounds over all transition tables -/

/-- The second tick pays according to the command on the actual return wire. -/
def latePay (d : Prize) (h : Bool) : Command → ℕ
  | .probe => 0
  | .report b => earned b h d.val

theorem latePay_le (d : Prize) (h : Bool) (a : Command) : latePay d h a ≤ d.val := by
  cases a with
  | probe => exact Nat.zero_le _
  | report b => rw [latePay, earned]; split <;> omega

/-- Eliminating the physical state exposes exactly the information that can reach
each transition. The second memory value is computed before seeing the reply. -/
theorem paid_two (d : Prize) (z h : Bool) :
    paid C 2 d z h =
      let first := C.tick C.initial (.start z d)
      match first.1 with
      | .report b => earned b h 4
      | .probe => latePay d h (C.tick first.2 (.echo (predict z h))).1 := by
  change payout (advance (advance (.ready z d h) (C.tick C.initial (.start z d)).1)
    (C.tick (C.tick C.initial (.start z d)).2
      (sense (advance (.ready z d h) (C.tick C.initial (.start z d)).1))).1) = _
  rw [model_correct]
  cases he : C.tick C.initial (.start z d) with
  | mk a m =>
    cases a with
    | report b => rfl
    | probe =>
      change payout (advance (.reply ((Wires.signal z).run true h) d h)
        (C.tick m (.echo ((Wires.signal z).run true h))).1) =
        latePay d h (C.tick m (.echo ((Wires.signal z).run true h))).1
      cases (C.tick m (.echo ((Wires.signal z).run true h))).1 <;> rfl

theorem paid_report (d : Prize) (z h b : Bool)
    (hb : (C.tick C.initial (.start z d)).1 = .report b) :
    paid C 2 d z h = earned b h 4 := by
  simp only [paid_two, hb]

theorem paid_probe (d : Prize) (z h : Bool)
    (hp : (C.tick C.initial (.start z d)).1 = .probe) :
    paid C 2 d z h = latePay d h
      (C.tick (C.tick C.initial (.start z d)).2 (.echo (predict z h))).1 := by
  simp only [paid_two, hp]

/-- An immediate report is right in exactly one of the two locations. -/
theorem report_pair (d : Prize) (z b : Bool)
    (hb : (C.tick C.initial (.start z d)).1 = .report b) :
    pair C 2 d z = 4 := by
  unfold pair
  rw [paid_report C d z false b hb, paid_report C d z true b hb]
  cases b <;> rfl

theorem probe_bound (d : Prize) (z : Bool)
    (hp : (C.tick C.initial (.start z d)).1 = .probe) :
    pair C 2 d z ≤ 2 * d.val := by
  unfold pair
  rw [paid_probe C d z false hp, paid_probe C d z true hp, two_mul]
  exact Nat.add_le_add (latePay_le _ _ _) (latePay_le _ _ _)

/-- Even unlimited local storage cannot reveal the hidden bit before feedback. -/
theorem one_tick_bound (d : Prize) : total C 1 d ≤ 8 := by
  have bound (z : Bool) : pair C 1 d z ≤ 4 := by
    change payout (advance (.ready z d false) (C.tick C.initial (.start z d)).1) +
      payout (advance (.ready z d true) (C.tick C.initial (.start z d)).1) ≤ 4
    cases (C.tick C.initial (.start z d)).1 with
    | probe => exact Nat.zero_le _
    | report b => cases b <;> exact le_rfl
  exact Nat.add_le_add (bound false) (bound true)

/-- The two-tick planner's internal prediction is correct in each context. -/
theorem realized (d : Prize) (z h : Bool) :
    paid reasoner 2 d z h = simulate z d h (plan z d) := by
  rw [paid_two]
  change (match plan z d with
    | .report b => earned b h 4
    | .probe => latePay d h (.report (inferLink z (predict z h)))) = _
  cases plan z d <;> rfl

theorem reasoner_pair (d : Prize) (z : Bool) :
    pair reasoner 2 d z = max 4 (2 * d.val) := by
  unfold pair
  rw [realized, realized, plan_eq]
  have correct : ∀ h, inferLink z (predict z h) = h :=
    fun h => (inferLink_iff _ _ _).mpr rfl
  split <;> simp [simulate, earned, correct] <;> omega

theorem optimal (d : Prize) : total C 2 d ≤ total reasoner 2 d := by
  have bound (z : Bool) : pair C 2 d z ≤ pair reasoner 2 d z := by
    rw [reasoner_pair]
    cases he : (C.tick C.initial (.start z d)).1 with
    | probe => exact (probe_bound C d z he).trans (le_max_right _ _)
    | report b => rw [report_pair C d z b he]; exact le_max_left _ _
  exact Nat.add_le_add (bound false) (bound true)

/-! ## A device can use the event of receiving a reply as evidence -/

/-- A device with one register state probes only from the low baseline, and only
when the prize warrants it. On any run reaching the echo phase, the original
baseline was false. No writable memory is needed to decode those echoes. -/
def selective : Device Unit where
  initial := ()
  tick _
    | .start z d => (if z = false ∧ 2 < d.val then .probe else .report false, ())
    | .echo y => (.report y, ())
    | .off => (.report false, ())

/-- A fixed immediate guess attains the one-tick bound. -/
def immediate : Device Unit := ⟨(), fun _ _ => (.report false, ())⟩

theorem immediate_score (d : Prize) : total immediate 1 d = 8 := rfl

theorem selective_score (d : Prize) :
    total selective 2 d = max 8 (4 + 2 * d.val) := by
  revert d
  decide

theorem latePay_sum (d : Prize) (a : Command) :
    latePay d false a + latePay d true a ≤ d.val := by
  cases a with
  | probe => exact Nat.zero_le _
  | report b => cases b <;> simp [latePay, earned]

/-- If both baselines lead to a probe and the same register contents, then each
echo occurs once at each location. Even the best reply gets at most half the prize. -/
theorem forgotten_baseline (d : Prize)
    (hf : (C.tick C.initial (.start false d)).1 = .probe)
    (ht : (C.tick C.initial (.start true d)).1 = .probe)
    (hm : (C.tick C.initial (.start false d)).2 = (C.tick C.initial (.start true d)).2) :
    total C 2 d ≤ 2 * d.val := by
  unfold total pair
  rw [paid_probe C d false false hf, paid_probe C d false true hf,
    paid_probe C d true false ht, paid_probe C d true true ht, hm]
  let reply := fun y => (C.tick (C.tick C.initial (.start true d)).2 (.echo y)).1
  change latePay d false (reply false) + latePay d true (reply true) +
    (latePay d false (reply true) + latePay d true (reply false)) ≤ _
  have h₀ := latePay_sum d (reply false)
  have h₁ := latePay_sum d (reply true)
  omega

/-- Beating selective probing requires storing a distinction between the
baselines. This applies even to devices with a large but poorly used memory. -/
theorem must_remember (d : Prize) (h : total selective 2 d < total C 2 d) :
    (C.tick C.initial (.start false d)).2 ≠ (C.tick C.initial (.start true d)).2 := by
  intro hm
  rw [selective_score] at h
  cases hf : (C.tick C.initial (.start false d)).1 with
  | probe =>
    cases ht : (C.tick C.initial (.start true d)).1 with
    | probe =>
      have := forgotten_baseline C d hf ht hm
      omega
    | report b =>
      unfold total at h
      rw [report_pair C d true b ht] at h
      have := probe_bound C d false hf
      omega
  | report b =>
    unfold total at h
    rw [report_pair C d false b hf] at h
    cases ht : (C.tick C.initial (.start true d)).1 with
    | probe =>
      have := probe_bound C d true ht
      omega
    | report b' =>
      rw [report_pair C d true b' ht] at h
      omega

theorem memoryless_optimal [Subsingleton M] (d : Prize) :
    total C 2 d ≤ total selective 2 d := by
  exact le_of_not_gt fun h => must_remember C d h (Subsingleton.elim _ _)

/-- The exact advantage of one writable bit, summed across four contexts. -/
theorem memory_gain (d : Prize) :
    total reasoner 2 d - total selective 2 d = 2 * d.val - 4 := by
  rw [selective_score]
  unfold total
  rw [reasoner_pair, reasoner_pair]
  omega

/-! ## Which circumstances are compatible with a local record? -/

/-- Identical reply logic to `selective`, but probes at both baselines. -/
def alwaysProbe : Device Unit where
  initial := ()
  tick _
    | .start _ _ => (.probe, ())
    | .echo y => (.report y, ())
    | .off => (.report false, ())

/-- External audit of an internal record at a specified clock time. Retain a
location if at least one baseline would produce that record under this code.
The circuit itself receives no list of possibilities. -/
def possible [DecidableEq M] (t : ℕ) (d : Prize) (record : M × Signal) : List Bool :=
  [false, true].filter fun h => [false, true].any fun z =>
    decide (localState socket C (.ready z d h) t = record)

theorem mem_possible_iff [DecidableEq M] (t : ℕ) (d : Prize) (record : M × Signal) (h : Bool) :
    h ∈ possible C t d record ↔
      ∃ z, localState socket C (.ready z d h) t = record := by
  cases h <;> simp [possible, Bool.exists_bool]

/-- The actual socket is always among the compatible locations. -/
theorem actual_possible [DecidableEq M] (t : ℕ) (d : Prize) (z h : Bool) :
    h ∈ possible C t d (localState socket C (.ready z d h) t) :=
  (mem_possible_iff C t d _ h).mpr ⟨z, rfl⟩

/-- Even with the exact same return bit and no register, the event of receiving
an echo has different implications under the two sampling policies. -/
theorem selective_evidence (d : Prize) (y : Bool) (hd : 2 < d.val) :
    possible selective 1 d ((), .echo y) = [y] ∧
    possible alwaysProbe 1 d ((), .echo y) = [false, true] := by
  revert d y
  decide

/-- When the reasoner probes, its actual local record singles out exactly the
location it reports. This also checks that the record is reachable. -/
theorem reasoner_evidence (d : Prize) (z h : Bool) (hd : 2 < d.val) :
    possible reasoner 1 d (localState socket reasoner (.ready z d h) 1) = [h] := by
  rw [← compiled_eq]
  revert d z h
  decide

end Rati.Physics.SelfLocation
