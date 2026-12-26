# What can a computation change from inside a closed system?

A machine has two writable bits. At any positive deadline it can set
either bit and leave the other alone. Does that make the writers independent?

It depends on how long the same choice must stand. In a
[checked family of machines](../Rati/Physics/ControlHistoryGroups.lean),
the bits can be set separately at each positive deadline. Require **one initial
setting to produce the whole history**, and the independent components can
be **any prescribed partition of the bits**. Even the register update, all
permitted initializations and the full menus at every deadline can be kept
the same across this family.

There is a further distinction. Independent visible histories can conceal a
transfer of information from one writer to the memory of the other. To infer
a product of the actual update law, one must account for how the memory
would respond to inputs that the undisturbed system never supplies.

## Start with a closed law

Fix a candidate register $M$, surroundings $S$ and one deterministic step

$$
F(m,s)=(u_s(m),a_m(s)).
$$

We know this law for every pair, including ones never visited in a particular
execution. This is the [`ClosedSystem`](../Rati/Physics/ControlInterface.lean)
assumption. It supplies no designated sensor, command alphabet, program
edits or preferences. The proposed boundary and the clock are still inputs.
Even knowledge of the entire transition table does not authorize resetting a
register. Specify the set $B\subseteq M$ of physically available initial
settings when asking about initialization. Given candidate whole-state
edits instead of register coordinates, [Local edits](LOCAL_EDITS.md) tests
whether they determine such a register and which values can be prepared.
If only the external readout is fixed, [the alignment test](LOCAL_EDITS.md#what-if-only-the-external-readout-is-known)
characterizes which uniform initializations survive every possible
identification of the register across contexts.

| Experiment | One choice must work across | Lean entry point |
|---|---|---|
| Set the register to $m\in B$ | Every possible external start at one deadline | [`available`](../Rati/Physics/ControlSeeds.lean) |
| Let the alignment of hidden labels vary | Each alignment gets one choice across all starts and times | [`assuredProfiles_iff`](../Rati/Physics/ControlLabellingClosed.lean) |
| Keep that choice through a history | All starts and times | [`trajectories`](../Rati/Physics/ControlHistories.lean) |
| Wait for memoryless behavior in the actual run | All starts and all times from first release | [`law_iff`](../Rati/Physics/ControlReleaseLaws.lean) |
| Test the memory against changing inputs | Every sequence of supplied surroundings | [`probes`](../Rati/Physics/ControlProbes.lean) |
| Replace a circuit at an inferred interface | All hidden cases in a task | [`forced_memory_iff`](../Rati/Physics/ControlInterface.lean) |
| Ask a running program to implement an alternative | All requests and all contexts with the same installed code | [`serves_iff`](../Rati/Physics/ControlRequests.lean) |

The probe experiment is a test of the law by an external analyst. It gives
the embedded computation no power to replace its inputs. The last two
experiments are developed in [Embedded control](EMBEDDED_CONTROL.md).

## 1. Infer the least interface consistent with the law

Consider every sensor $o(s)$, plant transition $p(s,b)$ and installed table
$c(m,o)=(b,m')$ that reproduces $F$ on all input pairs. The table gets only
the current register and reading. Both updates use the same pre-tick state.

There is always a least presentation for the purpose of **replacing the
table**. Use the whole column $u_s:M\to M$ as the sensor label and use $M$
as the command alphabet. Command $m$ causes $a_m(s)$. The original table
sends its register as the command and uses $u_s(m)$ for its next register.
This recovers the entire actual trajectory.

Why is it least? Every other presentation has to give equal $u_s$ on
equal readings, since its local rule computes the update at each $m$.
It can also reproduce every command row $a_m$ by consulting its original
table at $m$. These two requirements are sufficient
([`presents_iff`](../Rati/Physics/ControlInterface.lean)). Any replacement
table at the least interface can therefore be translated to **each** other
presentation, preserving every external state and every register value at
every tick. The timed transformations, achievable goals and even tasks with
a prescribed register type, initial contents and varying deadlines are
exactly the respective intersections over presentations. The least
presentation itself attains each intersection.

The function $u_s$ names an equivalence class of states. The proof allows
arbitrary lookup tables, including on infinite types. It does not bound
code size, decoding work, wiring or the cost of evaluating a table entry.

### A bound on the command alphabet can destroy the least sensor

With a fixed nonempty command type $A$, a proposed sensor works exactly when
each reading class $D$ passes both tests below.

1. All $u_s$ on $D$ agree.
2. The distinct functions $a_m|_D:D\to S$ can be injected into $A$.

The plant knows $s$, so the command names can be reused on different
reading classes. [`admits_iff`](../Rati/Physics/ControlSensor.lean) proves
sufficiency by constructing the plant and original table. A coarsest
feasible sensor exists exactly when each state can be grouped with **all**
its individually compatible neighbors at once (`coarsest_iff`).

For $k$ commands a failed class has a failed subset with at most
$\max(2,k)$ states. To witness too many different responses, take $k+1$
distinct functions. At most $k$ arguments distinguish them. Adding one new
function to an already distinguished collection can require only one
extra test. Thus a sensor is a coloring with no monochromatic forbidden
subset of this bounded size
([`admits_iff_small`](../Rati/Physics/ControlCellBound.lean)).

The bound is sharp for every $k\ge 2$. On $k$ states let one register
mark each state and let an additional register value mark none. The
external outcome says whether the current state was marked. The register
is always cleared. On any proper subset, an omitted mark can double for
the empty mark. On the whole set the $k+1$ responses are distinct.
Already for three states each pair may share a reading, but no coarsest
sensor exists ([`no_coarsest`](../examples/ControlInterface.lean)).

### Does initializing the actual register suffice?

Write $R_n(m,s)=\pi_S F^n(m,s)$. Initializing the register gives the
transformations $R_n(m,-)$ for $m\in B$. Each is achievable at the least
interface. For the converse, assume $B$ nonempty and consider a one-tick
experiment that can choose a command row $b$ and a continuation seed $r$
as functions of the initial signal. Ask whether some **single** $m\in B$
already gives

$$
R_{n+1}(m,s)=R_n\big(r(u_s),a_{b(u_s)}(s)\big)
\qquad\text{for every }s.
$$

[`complete_iff`](../Rati/Physics/ControlSeeds.lean) says that this closure
for all $b,r,n$ is necessary and sufficient for equality of the two menus
at all deadlines. Equivalently the two experiments agree on every indexed
goal. Induct on the remaining time to replace a feedback tree by a seed.
For $N=|M\times S|$ finite, testing $n<N^N$ suffices by repetition of the
whole transition map. This is a completeness bound.

[Two devices](../examples/ControlInterface.lean) retain their first
register bit and clear the second. One writes from the first bit and one
from the second. They have identical forced sensors, equivalent replacement
menus and the same one-tick seed effects. Only the first can write true
at the second tick by initialization alone.

## 2. When the same setting must last

A [`ControlFamily`](../Rati/Physics/ControlFamilies.lean) is a collection
of transformations $R(k,t):S\to S$. The single choice $k$ must work for
every tag $t$. Tags can be times, tests, or trials. There is no assumption
that two choices can be performed in sequence. For ordinary histories,
$k$ is an allowed initial register and $t$ a time.

A proposed split is a replacement operation $d:S\times S\to S$. On an
actual product it takes the left side from its first input and the right
side from its second. The rectangular laws

$$
d(x,x)=x,\qquad d(d(x,y),d(z,w))=d(x,w)
$$

are exactly what permits this reading. Two states agree on the left if
$d(x,-)=d(y,-)$, and similarly on the right. Any two sides reconstruct one
state. A valid split requires two more things.

* **Autonomy.** Each transformation preserves $d$. Its output on each side
  depends only on the corresponding input side.
* **Independent control.** For any choices $i,j$, there is a $k$ such that
  $R(k,t)s=d(R(i,t)s,R(j,t)s)$ for every $t,s$.

Equivalently, given the rectangular laws, the following single mixed-input
test suffices ([`split_iff_mix`](../Rati/Physics/ControlClosedCheck.lean)).

$$
\forall i,j\ \exists k\ \forall t,x,y,\qquad
R(k,t)(d(x,y))=d(R(i,t)x,R(j,t)y).
$$

Setting $i=j$ and then considering equal inputs shows why individual
transformation autonomy also follows.

### Which systems have canonical factors?

For a nonempty finite $S$ and nonempty choice set, there is a product
accounting for **all** valid splits exactly when any two valid splits $d,e$
satisfy **interchange**

$$
d(e(x,y),e(z,w))=e(d(x,z),d(y,w)).
$$

The state coordinates are nonconstant, jointly faithful and independently
settable. Each choice acts locally in each coordinate. Arbitrary choices
of **whole responses** per coordinate can be realized by one setting.
The coordinate distinctions are unique up to a unique matching of sites.
See [`finite_product_iff` and `uniqueFactors`](../Rati/Physics/ControlFamilyProduct.lean).
No finiteness restriction is needed on the set of times or choices.

A selector is central if it is valid and interchanges with every valid
selector. Here is a way to get its Boolean algebra without requiring the
choices to form a monoid. Fix a reference state $b$. Form an auxiliary
blind machine whose commands are just $x\mapsto d(x,b)$ for central $d$.
These include the identity and the constant $b$. They are closed under
composition and merging by central selectors. Every central selector
therefore splits this machine. Conversely, mixing the identity and constant
at one tick recovers any split of this machine at $b$. Compatibility with
the known selectors then recovers the split everywhere. This is
[`central_iff`](../Rati/Physics/ControlFamilies.lean). The retractions
are mathematical tools. They need not be physically available.

The [control product theorem](CONTROL_PRODUCTS.md) now supplies intrinsic
coordinates from the atoms of this Boolean algebra. For infinite $S$,
interchange still characterizes common faithful coordinates. A full
product additionally needs the atoms to distinguish states, and the state
and whole-response profiles on the atoms to have finite character.
An impossible partial profile must already have a finite impossible
restriction. These conditions are necessary and sufficient (`hasProduct_iff`).
For finitely many choices the response condition is automatic.

### How much dependence is lost by testing deadlines separately?

[`separate`](../Rati/Physics/ControlHistories.lean) allows the choice to
depend on the tag. A split of histories always works in this weaker
experiment. When initialization is complete, the weaker splits are
precisely the timed splits of the inferred interface (`deadline_split_iff`).

The reverse implication can fail to an arbitrary extent. Let sites $i\in I$
store bits. Choose **any** grouping $g:I\to Q$. The register stores a
write-or-hold command at each site and two masks $p,q:Q\to\{0,1\}$. The
local update just exchanges the masks. At each site, hold leaves the bit
untouched and a write of $v_i$ sets it to $v_i\oplus p(g(i))$.

* At any positive deadline, with an arbitrary initial register, the menu is
  exactly all independent writes and holds. Any replacement program also
  induces such a transformation, since the reading is constant and writes
  and holds compose. Initialization is complete.
* For a whole trajectory, different groups can be combined by combining
  their commands and mask pairs. Within a group consider two settings that
  write all zeroes on tick one. On tick two one writes all ones and the
  other all zeroes. A splice still has to write zero on tick one for every
  possible start, so no position can hold. Tick two is now the difference
  of the masks, constant across the whole group. The splice cannot divide it.
* To rule out other unnamed factors, hold bit $i$ and clear all the others.
  Every split preserves this operation, so its output bit $i$ depends only
  on the two input bits there. The rectangular laws on two values force one
  fixed projection.

[`deadline_product` and `partition`](../Rati/Physics/ControlHistoryGroups.lean)
prove both classifications, including simultaneous assembly for infinite
arrays. A fixed supply of mask pairs indexed by $I$ suffices for all
partitions. Connect each group to one representative pair. Unused masks
keep alternating. The grouping changes only the wiring to the writers.

## 3. Can we infer a product of the machines themselves?

Ordinary histories leave a gap. In the
[latch example](../examples/ControlProbes.lean) the right writer can write
only when its destination is blank. It fills the blank on tick one. One
version then copies the old left bit into the right register. The other
keeps the register unchanged. Every visible history agrees, for every
initial register and external state. The copy version fails the proposed
machine split. Supply another blank on tick two and the old left bit
appears on the right.

### Probe the transition law

Supply a finite nonempty sequence of surroundings, one per tick, threading
the actual register through the steps. Record the external output on the
last tick. Fix all inputs except one. In notation $R(m,(p,q))x$, the
lists $p,q$ give the inputs before and after the variable input $x$.
The same initial register $m$ must account for all of these probes.

Identify two memories if all their probe responses agree. Equality of
responses is preserved by every common next input, by prepending that
input to subsequent tests. Thus the register update and external output
descend to the quotient. Every other surjective reduction of the memory
respecting the step maps uniquely onto this one
([`Reduction.minimal`](../Rati/Physics/ControlProbes.lean)).
The quotient preserves all external behavior and has no remaining
indistinguishable memories.

**Binary reconstruction.** A split $d$ of the surroundings is valid for
the probes if and only if there is a **unique** rectangular split $c$ of
this reduced memory such that both outputs of the reduced step satisfy

$$
\begin{aligned}
u_{d(x,y)}(c(i,j))&=c(u_x(i),u_y(j)),\\
a_{c(i,j)}(d(x,y))&=d(a_i(x),a_j(y)).
\end{aligned}
$$

For [`probe_iff_joint`](../Rati/Physics/ControlJoint.lean), use a joint
response witness for $i,j$ as $c(i,j)$. It is unique in reduced memory.
The immediate probe proves the second equation. To prove the first,
distinguish the two putative next memories by a continuation. Prepend
the mixed input, varying the **first** position, and use the mixed-input
test. Both memories must give the same answer. The converse follows
by induction over the supplied inputs.

**Full reconstruction.** With finite nonempty surroundings and a nonempty
register, a product of the reduced closed computation displaying every
valid probe split exists exactly when these splits pairwise interchange.
Memory can be infinite. [`finite_machines_iff`](../Rati/Physics/ControlMachines.lean)
combines the preceding results. The memory coordinate of site $i$ is its
entire projected response to the probes. The state and memory together
are in bijection with tuples of local pairs (`bijective`), and the
bijection intertwines the actual update with the component updates
(`conjugate`). In any such product the same site distinguishes exactly
the same register values (`memory_iff`).

**Why reduce the register?** Duplicate just the value $00$ in a register
that writes two bits. Any physical split taking one bit apiece would make
the two encodings of $00$ identical when mixed with $11$ in either order.
The rectangular law would then force the encodings to coincide.
[`no_physical_product`](../examples/ControlProbes.lean) proves the
obstruction. For a register already distinguishable by the probes,
the reconstruction applies directly to that register.

**When are ordinary histories enough?** Every probe split is a history
split with all initializations allowed. For the converse it suffices that
from each attainable next external state, any two behaviorally distinct
memories have different unforced futures
([`probe_iff_trajectory`](../Rati/Physics/ControlReveal.lean)).
This test includes counterfactual pairings of a register with that state.

## 4. What can the existing machine deliver?

Take only $F$, the proposed boundary, allowed seeds $B$ and a readout
$r:S\to Y$. Suppose the computation can prepare the system for an
indefinitely running external law. How could we tell when to start
reading the law, without an external timer or a designated stop signal?

Here is one convention that can be tested from the closed transition
table. Memory is **at rest** when every possible future sequence of
external inputs leaves its response behavior unchanged. Equivalently,
the current memory is fixed by every input in the reduced machine. The
next external output is then given by a single map $a_m$ of the input,
regardless of all intervening inputs.

Define **release** as the first time the actual run enters this set.
This is a semantic test. The local computation need not be able to
recognize it. A bit that keeps ticking but never affects a response
does not delay release. [`Reduction.release` and `Reduction.delivered`](../Rati/Physics/ControlRelease.lean)
show that removing redundant memory preserves both the first release
time and the delivered laws, with the corresponding image of the
permitted seeds.

One seed $m$ delivers $g:Y\to Y$ if every start $x$ has a release time
$t_x$ and

$$
r(R_{t_x+n}(m,x))=g^n(r(x)) \qquad\text{for all }n.
$$

The preparation may use feedback. The release time and even the mode
reached can depend on $x$. Time zero requires the original reading to be
present at release.

[`law_iff`](../Rati/Physics/ControlReleaseLaws.lean) recovers the answer
from the closed table. Require release with the original reading on all
starts. Collect every pair of successive readings on every released run.
A law exists if and only if each reading in these pairs has a unique
successor. If $r$ is onto, the law is unique. For a finite nonempty
reading space and nonempty menu, a canonical product of the released
histories exists exactly when the valid splits of the one-step laws
pairwise interchange (`released_product_iff`).

In the [copying latch](../examples/ControlRelease.lean), one starting
mode copies the external bit into the latch and then repeats that bit.
It delivers identity, although neither fixed latch value could do so
on both starts. Loading the opposite bit gives negation on the first
tick after release. The next tick repeats that bit, so no single law
fits all starts and times.

**How this relates to explicit programs.** For a terminating
[edit controller](CONTROL_PROGRAMS.md), release precedes the explicit
stop only by a trailing sequence of commands that each act like the
ordinary step. If every edit preserves the readout, the two ways of
starting the observation give exactly the same laws with the same
controller and register. See [`installed_iff_delivers`](../Rati/Physics/ControlDriverRelease.lean).

### A product can lose independent choices at release

Run two disconnected machines together, with every pair of permitted
seeds allowed. The first joint release is the **later** of their release
times. The faster side continues to run. Suppose the seeds separately
deliver laws $f,g$ from local releases at $t,u$. They deliver the product
from joint release exactly when each reading has returned to its initial
value after the wait. With original readings $a,b$, this requires

$$
f^{\max(u-t,0)}(a)=a,\qquad g^{\max(t-u,0)}(b)=b
$$

on every input pair. This is [`Delivers.pair_iff`](../Rati/Physics/ControlReleaseProduct.lean).

With the full external state visible on both sides, **every** law
delivered by the product acts separately on its two inputs. The pairs
of laws it can deliver can still be restricted. The exact test even
allows a local preparation that restores the input only during the wait.
Check that both inputs are restored at the joint release and that each
local mode, applied to its original input, produces the requested future.
Call a pair attainable when some pair of seeds passes these tests.

[`released_pair_iff`](../Rati/Physics/ControlReleaseSplit.lean) proves
that the physical split survives in the menu exactly when the relation
of attainable law pairs is rectangular. From $(f,g)$ and $(h,i)$
attainable it must also be possible to obtain $(f,i)$.

In the [disconnected example](../examples/ControlRelease.lean) the
left device can write either constant immediately or take one tick
to copy its input. The right device can hold or toggle immediately.
Five of the six seed pairs deliver laws. Copy and hold work together.
Write zero and toggle work together. **Copy and toggle cannot be
combined** because the right bit has already changed by the time the
left is ready. The closed law is a product. This particular experiment
uses a shared clock for observing the alternatives.

### Extract the menu from a finite machine

[`resting`](../Rati/Physics/ControlReleaseCheck.lean) computes the steady
modes by refining the set of memories for $|M|-1$ rounds. `release?`
checks times below $|M||S|$ because a repeated joint state cannot lead
to a later first release. Once at rest, `checkLaw` needs only the first
$|S|+|Y|-1$ positions to compare a proposed law with the actual response.

For $r=\mathrm{id}$, `proposal` reads the first successor at release.
`programs` checks that candidate for each permitted seed. `delivered_eq`
proves that this procedure finds the complete menu without enumerating
all functions $S\to S$. Use `releasedTest` for the same split, center
and factor computations as for the ordinary and probe experiments.

## Run the finite checks

```sh
lake build Rati.Physics examples.ControlInterface examples.ControlClosed
lake build examples.ControlRelease
lake build examples.ControlLabelling
lake env lean examples/ControlClosed.lean
```

For $N=|M\times S|$, [`checkHistory`](../Rati/Physics/ControlClosedCheck.lean)
tests a proposed split on just the first $N-1$ positions, counting from zero.
A rectangular equation reduces to equality on each side separately.
The partition by observed prefixes starts indiscrete and can refine
strictly at most $N-1$ times. Once stable it predicts all further observations.

`checkProbe` starts with all triples $(k,i,j)$ of memories. For each pair
$x,y$, require the correct mixed external output and require the next
triple to pass the previous round. After $|M|$ rounds every pair $i,j$
must have some surviving $k$. This bound suffices because words shorter
than $|M|-1$ distinguish all inequivalent memory states, and one extra
tick tests the update (`probe_iff_bounded`). Neither checker must guess
a decomposition of the memory.

With no supplied sites, [`historyTest` and `probeTest`](../Rati/Physics/ControlClosedCompute.lean)
enumerate state selectors via pairs of retractions. Use `.compatible` to
test whether one product accounts for every split and `.factors` to
recover the central selectors that are atoms. The [executable checks](../examples/ControlClosed.lean)
find two components for independent switches. For toggles there are eight
ordered splits, including both trivial ones. They are incompatible and the
center has one atom. The exhaustive selector search is for small spaces.

## What remains a modeling choice

These results separate a set of locally selectable initial conditions,
a code replacement, a request to one installed program and a diagnostic
intervention on the surroundings. They do not select a privileged boundary
in an unlabelled universe, derive the admissible initializations from a
single observed run, or say which factors have goals. A product theorem
classifies independence for the stated experiment. Calling any resulting
component an agent takes more structure.
