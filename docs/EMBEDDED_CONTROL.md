# Which interventions can a computation implement?

Suppose a circuit can write either bit of a register. Can it write the
*correct* bit while keeping the other untouched? For which hidden starts?
Could it do so on request after installation? Could it switch to another
answer while preserving every command it has already sent?

These questions have different quantifiers. This note gives tests for each.
If the starting point is a single autonomous transition on a register and its
surroundings, [Closed control](CLOSED_CONTROL.md) derives a least interface
and asks how much of its power can already be realized by initialization.
[Control products](CONTROL_PRODUCTS.md) then asks when the transformations
the circuit can actually produce determine their own independent components,
even if we have no names for the bits.

If even the register boundary is uncertain, [Local edits](LOCAL_EDITS.md)
starts from edits of whole states and derives the finest invariant context.
[Control programs](CONTROL_PROGRAMS.md) asks when a single autonomous
controller can issue those edits on request, stop, and leave the requested
dynamics running indefinitely.
[Writable control](WRITABLE_CONTROL.md) recovers a finest resettable
coordinate. It tests whether that coordinate captures every attainable
goal and gives the minimum extra memory needed to record overlapping
guarantees.

[Feedback control](FEEDBACK_CONTROL.md) gives the exact test by observation
classes and clocks. [Sensor gains](FEEDBACK_GAINS.md) constructs the finest
extra signal preserving every timed intervention. [Guarantee factors](GUARANTEE_FACTORS.md)
asks which independent choices of guarantees lift to physical splits.

| What varies | What stays fixed | Lean result |
|---|---|---|
| Initial contents of an actual register | The closed law and all later ticks | [`complete_iff`](../Rati/Physics/ControlSeeds.lean) |
| A law after preparation | A terminating edit controller shared by all requests | [`installed_iff_tree`](../Rati/Physics/ControlDriverTree.lean) |
| A design for one proposed intervention | One installed circuit across all hidden cases | [`can_iff_circuit`](../Rati/Physics/Control.lean) |
| A request arriving in the plant | One installed circuit across **all requests and contexts** | [`serves_iff`](../Rati/Physics/ControlRequests.lean) |
| The source in a counterfactual installation | All recorded commands, register and plant states in the past | [`samePast_iff`](../Rati/Physics/ControlPast.lean) |
| One part of an attainable response | All other parts of another attainable response | [`cut_iff`](../Rati/Physics/ControlFactors.lean) |
| A physical component across all inputs and deadlines | The complementary component and the same deadline | [`hasProduct_iff`](../Rati/Physics/ControlFull.lean) |

The results assume a deterministic [plant and circuit](../Rati/Physics/Embedded.lean).
At each tick the circuit gets `sense s`, looks up its command and next memory
using its current memory and that reading, and the plant executes
`advance s command`. The code and initial register are part of a deployment.
No rule gives the circuit a case number, access to a hidden state, a fresh
installation between ticks, or a way to rewrite its own table.

The menu here is **relative to an interface**. Even when it is inferred
from a closed law, the boundary of the computation, who supplies requests
and which alternatives matter remain separate questions. The Lean model
allows arbitrary total lookup functions. On infinite alphabets an existence
proof can use classical choice. Even for finite tables we charge ticks and
specified register space, leaving the cost of implementing the lookup open.

## 1. Can one circuit make this change?

A case $i$ specifies an initial plant state $s_i$ and a predicate $G_i$ on
the final state. It can require both a change and preservation, for example
a desired output together with an unchanged neighboring register. Write
$C_n(s,D)$ for success after exactly $n$ ticks on all cases in $D$. Then

$$
\begin{aligned}
C_0(s,D) &\iff \forall i\in D,\ G_i(s_i),\\
C_{n+1}(s,D) &\iff
  \forall o\ \exists a,\ C_n\big((\operatorname{advance}(s_i,a))_i,
                  \{i\in D\mid\operatorname{sense}(s_i)=o\}\big).
\end{aligned}
$$

One command must work for **all** cases sharing the next reading. Later
choices can remember that reading. An action that gathers information also
changes the plant. The recursion follows that change. A probe that destroys
what it measures may be useless.

[`Can`](../Rati/Physics/Control.lean) is equivalent to one feedback tree
(`Plan`), and, with a nonempty command type, to one circuit in the original
`atTime` dynamics. Unroll a stationary table to obtain the tree. Compile a
tree by recording the residual plan, or keep a
[bounded reading history](../Rati/Physics/ControlBounds.lean) and specialize
the code. With $r$ readings, the latter construction uses at most
$1+r+\cdots+r^n$ register states. It makes no minimality claim.

**A sharp certificate of failure.** With $m$ commands, any failure at time
$n$ is already a failure on at most $m^n$ cases. Pick a failing reading and
take the union of one smaller certificate per possible command. At time zero
one bad case suffices. In `ForbiddenWord.sharp` the plant is blind and each
hidden case forbids a single length-$n$ command word. Any omitted case
permits its word. All $m^n$ cases are necessary.

### A fixed register for the entire run

[`withMemory_iff`](../Rati/Physics/ControlMemory.lean) uses a prescribed
register type and prescribed initial contents. Deadlines can vary across
cases. First choose physically valid command paths reaching the goals.
Label every visit by a register value, starting at the specified contents.
Whenever two visits have equal register and sensor, they must have equal
**command and next register**, even across cases and times. This is necessary
and sufficient. Fill the table at visited entries and extend it elsewhere.
`under_iff` also permits a rule on each entry, provided each rule allows
at least one value.

With finite command and register alphabets every failure still has a finite
witness. The proof takes an ultrafilter limit of tables solving finite
subfamilies. Each finite execution queries only finitely many entries.
There is **no uniform bound** in the horizon and these two alphabet sizes
alone. In [`Endpoint.large_conflict`](../Rati/Physics/ControlColoring.lean)
the device sees an endpoint, then the ordered pair of endpoints and an echo
of its first command. It must say which endpoint it saw. The first command
and register form a color. Opposite answers require different colors.
For any fixed nonempty finite register, two ticks and binary commands suffice
for arbitrarily large minimal failures as the reading alphabet grows.

## 2. Can an installed program serve a menu of requests?

Consider a fixed loading phase of $t$ ticks followed by $n$ working ticks.
The request $q$ and context $e$ enter together as a plant state
$\operatorname{load}(q,e)$. The same circuit runs both phases. We fix its
loading plan $p$ and charge the number of **distinct register values reached
at the boundary**, with unrestricted workspace before and after it. A bound
of $m$ values means $\lceil\log_2 m\rceil$ bits suffice to label these values.
The plant itself may carry information across the boundary.

[`through_iff`](../Rati/Physics/ControlBoundary.lean) gives the general test.
Choose a message determined by the actual loading transcript. For each
message the remaining cases must pass `Can` from the states that loading
really leaves behind. Conversely, compile those continuations into the same
table as the loading plan. With finite commands this is equivalently a
coloring of the loading transcripts. No minimal set of mutually impossible
future demands may all get one color (`through_iff_coloring`).

A useful special case isolates the information carried by the register.

* After loading, the plant state is $s_e$, independent of $q$.
* During loading, the readings form a list $\sigma(q)$, independent of $e$.
* For each request the desired response is a whole function $T_q$ of $e$.
  Let $R$ contain the functions achievable in $n$ more ticks by a single
  suffix program from the starts $s_e$, with the chosen final readouts.

For nonempty context, command and message types,
[`serves_iff`](../Rati/Physics/ControlRequests.lean) proves that **one**
installed circuit serves the table exactly when

1. every $T_q$ belongs to $R$,
2. equal loading transcripts imply equal $T_q$,
3. the set of distinct $T_q$ embeds into the message type.

The proof counts behaviors. Equivalent requests can share a slot. A message
shared by two requests forces the same answer in *every* context, since the
plant has lost the request. The physical load states must also have room
for the product of the distinct behaviors and the distinct surviving plant
states (`Serves.state_bound`).

If the load transcript can depend on the context, condition 3 can be too
strong. The exact test becomes a cover by available suffix responses,
with the covering response chosen using only the transcript
(`serves_iff_cover`). If loading identifies the whole trial, each cell can
choose any covering response (`serves_iff_injective`).

### A shared register can merge independent choices

In the [two-tick example](../examples/ControlRequests.lean), a request is a
Boolean function $q$ on contexts. Tick one reads the request and erases it
from the plant. Tick two sees $e$ and must output $q(e)$. With $k>0$ finite
contexts, exactly $2^k$ register values are needed if $e$ is hidden until
tick two. If $e$ is visible during loading, exactly two suffice. The program
can compute and keep just the answer.

Now vary the entire table of answers the installed circuit is required to
give. Each candidate table has to be served by one installation. A cut of
its cells is independent when two feasible tables can always be spliced
across that cut to obtain another feasible table. For two contexts there
are four requests and eight cells. [`two_contexts`](../examples/ControlRequests.lean)
proves the following for **all** cuts when the context arrives late.

| Boundary register values | What can be independently replaced | Number of blocks |
|---|---|---|
| 1 | Each context column, common across all requests | 2 |
| 2 or 3 | Only the whole table | 1 |
| 4 | Every individual cell | 8 |

For instance, with two slots the allowed rows in one table might be
$00,01,00,01$ and in another $00,00,10,10$. Taking the first column from
the second table and the second column from the first requires four distinct
rows. The larger menu includes new pairs whose combination is infeasible.

[`service_cut_iff`](../Rati/Physics/ControlSharing.lean) proves the general
rule under the two loading assumptions. Let $m$ be finite, $m\ge2$. If
there are more than $m$ distinguishable loading transcripts and more than
$m$ available suffix responses, **all cells whose values can vary belong to
one block**. Forced cells can be split off freely. With one slot the rows
coincide. When all signals or all responses fit, each distinguishable signal
gets its own copy of the suffix cuts (`cut_freeTables_iff`).

The algebra behind this result is [`Width.Preserves.projection`](../Rati/Physics/ControlWidth.lean).
A splice at each of $m+1$ rows that gives different answers to the same two
inputs at two rows would overflow the register. Fill the other $m-1$ rows
with fresh common answers. Once all rows agree on how to splice, producing
a third answer from two old ones would also overflow. Keep both originals in
two other rows and fill any remaining rows with fresh answers. A rectangular
operation always returning one of its two inputs has to be a fixed projection.

## 3. When do responses have canonical components?

Choose what to record. A coordinate may be the output of one execution,
one wire in a collection of copies, or one site's entire response function
across all environments. Let $R$ be the set of profiles a single allowed
implementation can produce. There is no presumption that distinct coordinates
can be set separately.

A partial assignment **fits** if some member of $R$ matches all its entries.
A **conflict** is an impossible assignment on a finite set of coordinates
whose every proper restriction fits. Join coordinates appearing together
in a conflict and take connected components, including isolated vertices.
We need conflicts of arbitrary arity. Checking every pair of coordinates in
isolation can miss a constraint on three of them.

Suppose $R$ is nonempty and has **finite character**, meaning that every
impossible partial assignment has a finite impossible restriction.
[`ControlFactors`](../Rati/Physics/ControlFactors.lean) proves three results.

* **`cut_iff`**. Splicing any two profiles across a set preserves feasibility
  exactly when the set is a union of components.
* **`mem_iff_blocks`**. A profile is feasible exactly when its restriction to
  each component fits. This includes simultaneous choices in infinitely many
  components.
* **`selects_iff`**. Give each coordinate a request label. For every assignment
  of feasible profiles to labels, can one implementation supply the indicated
  answers on all coordinates? Exactly when labels are constant within each
  component. The installation may depend on the assignment to labels.

For the first result, if a splice divides a conflict, solve the two proper
parts separately and splice the solutions. That contradicts impossibility.
Conversely a failed splice has a minimal finite conflict. If it lies entirely
on one side, that side already solves it. The same argument works for a
choice made separately on each component.

**Where finite character comes from.** It holds for finitely many
coordinates. It also holds with arbitrarily many coordinates for the
[fixed-horizon menu](../Rati/Physics/ControlMenu.lean) with finite commands,
even for entire site response functions. The bound $m^n$ applies to conflicts
there. [Fixed finite memory and commands](../Rati/Physics/ControlMemory.lean)
give a different proof via compactness. For a finite plant,
[`anytime_finiteCharacter`](../Rati/Physics/ControlLimits.lean) allows the
common deadline to depend on the intervention.

**What the circuit can observe.** A cut determined by the very first reading
always works in the unrestricted fixed-horizon menu. The circuit can select
a plan on that tick. With at least two and finitely many commands and a
positive horizon, if each result lets the experimenter decode the first
command, the blocks are *exactly* the first-reading classes
(`block_iff_reading`). If the record loses that command, later evidence and
converging outcomes can make finer cuts possible.

In the [Cartesian frame](../Rati/Bridge/Control.lean) with programs as rows
and trials as columns, tag each result by its trial. An event on trials is a
Cartesian observable exactly when it is a union of conflict components
(`observable_cases`). This interprets observability through the ability to
implement a conditional response. The trial tag belongs to the external
description. It gives the running program no extra signal.

**Where the conclusion can fail.** For a general relation, the cuts are
the unions of one partition exactly when they are closed under arbitrary
unions (`partition_iff`). Simultaneous assembly is a separate property
(`assembly_iff`). The [infinite tape](../examples/ControlLimits.lean)
uses a blind binary writer with an arbitrary finite deadline. Padding the
unwritten tail with zero permits every binary splice, though the all-ones
tape remains impossible. Repeating the last written bit instead permits
every singleton replacement while a splice on the even positions can fail.

### Reading blocks directly from rows

A pair of attainable rows is **rigid** if exchanging their entries in
any subset of columns can keep both resulting rows attainable only by
returning the original pair in either order. Join every two columns where
a rigid pair disagrees. Under finite character, the connected components
are exactly the conflict blocks ([`block_iff_rigid`](../Rati/Physics/ControlRigid.lean)).
The converse uses two solutions missing different demands of a minimal
conflict and maximizes agreement outside that conflict. This test uses
pairs of complete rows and can detect constraints of arbitrarily high
arity. [The checker](../Rati/Physics/ControlRigidCheck.lean) needs only
comparisons within each column.

## 4. Which source alternatives preserve a particular past?

Fix a deployed program and several recorded executions, possibly at
different current times. Require an alternative installation with the same
initial memory to reproduce every past command and every plant and register
state through the present. Code stays fixed within each execution.

[`samePast_iff`](../Rati/Physics/ControlPast.lean) says precisely the table
entries consulted in those histories must be preserved. We can protect
additional entries explicitly. The next command can change, assuming two
possible commands, exactly when its current (register, reading) pair is
neither protected nor previously used in **any** recorded execution.
[`current_block_iff`](../Rati/Physics/ControlNow.lean) identifies the blocks.
Distinct current occurrences are coupled exactly when they use the same
unlocked pair. A locked occurrence has one forced value and forms a
singleton. Later, `fits_continuation` starts at the actual states and registers
and reapplies the fixed-table test with those entries locked.

These are source counterfactuals under a stipulated preservation rule.
Protect all entries and the original program is the only possibility.
A request arriving on a physical input, a patch to one command after it is
computed, and a change to the generator of several installed programs are
distinct experiments. None follows from the mere existence of another
program that would have succeeded.

## Reproduce the checks

```sh
lake build Rati.Physics Rati.Bridge.Control
lake build examples.Control examples.ControlRequests examples.ControlLimits
lake env lean examples/Control.lean
lake build examples.ControlAudit
```

[The audit](../examples/ControlAudit.lean) imports the control and edit
modules, the Cartesian frame bridge and their examples. It checks the
axioms used transitively by every declaration in these modules. It allows
propositional extensionality, classical choice and quotient soundness.
Run `lake test` for the full example suite.

The [wiring example](../examples/Control.lean) checks all four hidden starts.
The first successful deadline is two ticks. It synthesizes a plan, compiles
it and replays the circuit. Covering the sensor yields an inclusion-minimal
failing pair. The checked search uses a complete command list and only
encountered readings. [`shrink_conflict`](../Rati/Physics/ControlSearch.lean)
guarantees inclusion minimality. A different deletion order can find another
conflict.

For $N$ physical states, [`deadline?`](../Rati/Physics/ControlHorizon.lean)
uses an exclusive search bound. If any exact horizon works, one below
$2^{N^N}$ works. There are at most $N^N$ state transformations and the set
available at one horizon determines the next set. A one-tick realization
of the identity makes these sets increasing, so $N^N$ suffices as the
exclusive bound. These are completeness bounds. Exhaustive search is useful
on small tests.

The next question is how the answer changes if separate circuits have private
observations, distinct memories and a constrained communication channel.
[The product theorem](CONTROL_PRODUCTS.md) explains why a shared sensor can
couple sites even when their actuators are physically separate.
