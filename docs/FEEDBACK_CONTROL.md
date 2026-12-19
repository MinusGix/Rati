# What can a computation do with feedback?

A device exposes just one of two bits. It rotates them each tick and can
flip the outgoing bit. With two ticks of feedback it can clear both bits.
One initial reading followed by any fixed script cannot do this. Yet there
is a *single fixed experiment*, independent of the task, after which the
device can choose a script for **any** attainable intervention. In this case
rotate twice without flipping. The log contains both bits and the physical
state is restored.

This note gives the general result, including the timing obstruction that
can survive even perfect diagnosis. Three statements are useful to keep
separate.

* **A prescribed response at every possible start.** On a restorable
  domain, exact feasibility reduces to checks on pairs of observation
  classes. These are classes of *initial states*, defined by all possible
  experiments.
* **An acceptable final set, the same for every unknown start.** One
  minimum blind preparation always gives a restorable domain. Each class
  there can be checked independently, with a local time restriction.
* **Canonical components of the responses.** First compute the independent
  blocks within each class using blind scripts alone. Then join blocks
  across classes when omitting them would lose a common clock factor.
  The connected components classify all possible independent replacements.

The first and third statements allow arbitrary exact state transformations
on the specified domain as *requests*. The tests decide whether any one
request is feasible. The computation receives only its sensor readings.
It does not receive the identity of the starting state or the target as an
extra input. [Serving a menu of requests after installation](EMBEDDED_CONTROL.md#2-can-an-installed-program-serve-a-menu-of-requests)
is a separate test.

## Setting and scope

Take a finite state space $X$, a nonempty set of deterministic commands
$a:X\to X$, and a sensor $s:X\to O$. The circuit starts with a fixed
register value. On every tick it reads $s(x)$, chooses a command and
updates its memory. The plant then executes the command. There is no
free observation between ticks. A **word** $w$ is a fixed finite list of
commands, executed without using the observations. Write $wx$ for its
result, $|w|$ for its length and $\epsilon$ for the empty word.

We allow the circuit design and common finishing time to depend on the
task. Both are fixed across the unknown starts in $D\subseteq X$. There
is no prescribed register budget. Finite plans can be compiled to circuits
in the [original dynamics](../Rati/Physics/Control.lean). With infinitely
many command or sensor names existence can use arbitrary lookup functions.
The algorithms use a complete finite command list and decidable comparisons.

For a relation $G(x,y)$ we ask if some circuit ends at $y$ satisfying
$G(x,y)$ for **every** $x\in D$. This includes preservation requirements.
Requiring $y=f(x)$ gives the exact response menu $R_D\subseteq X^D$.
Each coordinate of this menu is a possible starting situation. Recovering
a decomposition of the physical state itself requires a
[different test](GUARANTEE_FACTORS.md).

## Where a fixed diagnosis is possible

Call $D$ **restorable** when for every word $u$ there exists a word $r$
with $r(ux)=x$ for all $x\in D$. One recovery must work across the whole
domain. Write $\mathcal M$ for the sets $w(X)$ of least cardinality,
the strongest [blind guarantees](WRITABLE_CONTROL.md).

> [`restorable_iff`](../Rati/Physics/ControlDiagnostic.lean) proves that
> $D$ is restorable exactly when $D\subseteq B$ for some $B\in\mathcal M$.
> For $D=X$ this says exactly that all primitive commands are injective.

For necessity apply the recovery property to a word with minimum image.
The recovered image is still minimal and contains $D$. In the reverse
direction apply $u$ to $B$, then a writer of $B$. This composite permutes
$B$ by minimality. Repeating it to a finite order supplies the required
[undo word](../Rati/Physics/ControlMarkDelay.lean). A command can destroy
information elsewhere in $X$.

Define the equivalence relation
$$
x\sim_s y \quad\Longleftrightarrow\quad
   \forall w,\ s(wx)=s(wy).
$$
Use $C_x=\{y\in D\mid x\sim_s y\}$. Two states in the same class receive
the same command sequence under **every** feedback plan, by induction on
the plan (`trace_cell`). The equivalence classes can be computed backwards
from pairs with different immediate sensor readings.

For restorable $D$, [`Restorable.diagnostic`](../Rati/Physics/ControlDiagnostic.lean)
builds a single blind script $u$ which restores $D$ pointwise and whose
logs distinguish exactly those classes. For each distinguishable pair take
one separating word. Append a command so the distinguishing reading is
actually collected, then undo the entire experiment. Concatenate these
experiments. Earlier tests leave the starting state available for every
later one.

[`Diagnostic.normal_form`](../Rati/Physics/ControlNormalForm.lean) gives
a useful compilation rule. Take the log of $u$, then select one blind word
from it. If a task was possible in $n$ ticks, the selected word can have
length $n$. The resulting controller may use $|u|+n$ ticks. This statement
alone gives no shortest-time guarantee.

## Which choices fit one finishing time?

Let $p(S)$ be the gcd of the lengths of all words fixing $S$ pointwise.
On a restorable domain a positive return exists. In particular
$p(\varnothing)=1$. A word of length $p(S)$ need not itself be a return.

[`Restorable.samePhase_iff`](../Rati/Physics/ControlPeriod.lean) proves that
two lengths can be made equal by prepending, on each side, a possibly
different return word on $S$ exactly when the lengths agree modulo $p(S)$.
Also, any two words with the same action on $S$ have congruent lengths.
Append a common undo word to see this.

The following is the general decision rule
([`Restorable.timed_iff`](../Rati/Physics/ControlCellPeriod.lean)).
For restorable $D$, $G$ is feasible exactly when
$$
\exists k\in\mathbb N,\quad
  \forall C\in D/{\sim_s},\quad
  \exists w_C,\qquad
  |w_C|\equiv k\pmod{p(C)}
  \quad\text{and}\quad
  \forall x\in C,\ G(x,w_Cx).
$$

To see why separate local delays suffice, suppose on $C$ we can align
$|w_C|+a=k+b$ using two local returns of lengths $a,b$. Pick a positive
return length $d$ on $D$. Prepend the first return and $d-1$ copies of the
second. The result has length $k+db$, with the same action on $C$. Now
$db$ is itself a return length on **all** of $D$. Add the delays of the
other classes to each word. They now have a single duration, so a
diagnosis followed by dispatch implements the task.

**The phase $k$ is a compatibility test.** It need not be a feasible
deadline. For a fixed deadline, irreversible probes or a prescribed amount
of memory, use [the circuit tests](EMBEDDED_CONTROL.md#1-can-one-circuit-make-this-change).

### Exact final states

When $G(x,y)$ says $y=f(x)$, the result on a whole class fixes the length
residue there. This yields [`Restorable.results_iff_pairs`](../Rati/Physics/ControlCellPairs.lean).

> $f\in R_D$ exactly when, for every pair of classes $C,C'$ including
> equal classes, there exist two **equal-length** blind words reproducing
> $f$ on $C$ and $C'$ respectively. The words and their common length can
> differ between pairs.

Pairwise success gives residues agreeing modulo each pairwise gcd. The
[generalized Chinese remainder theorem](../Rati/Physics/ControlClock.lean)
then gives a common $k$. Each partial success on a pair also extends to
some global response, by using one of the two words at all other classes.
This explains why the same small tables suffice to
[test all independent cuts](../Rati/Physics/ControlCellRows.lean).

For a coarser goal there may be several good residues on one class.
Use the entire set of residues. For arbitrary final readouts, even with
several readings of the same run, [`offsetMenu_eq`](../Rati/Physics/ControlFeedbackMenu.lean)
gives a finite union of products of blind choices. Within a single term
the [minimal conflicts](../Rati/Physics/ControlLocalize.lean) are precisely
the blind conflicts wholly contained in one observation class. The union
can have different dependencies.

### Uniform goals from a completely unknown start

Here $D=X$ and $G(x,y)$ says just $y\in H$. There is **no assumption of
restorability on $X$**. Fix any $B\in\mathcal M$, once for all goals.
Compute classes $C$ inside $B$. Then
[`adaptive_iff_period`](../Rati/Physics/ControlCellPeriod.lean) gives
$$
H\text{ is guaranteed by some circuit}
\quad\Longleftrightarrow\quad
\forall C,\ \exists w_C,\quad p(C)\mid |w_C|,\quad w_C[C]\subseteq H.
$$

The classes can now be tested independently. Restricting a successful
plan to $B$ is always possible. To go the other way, first prepare $B$.
The subtle point is that only phase zero need be tested. Given a plan
working from all of $X$ in $n$ ticks, take a length-$n$ word and an undo
word for it on $B$. Run just the undo word before the plan. The plan still
works from whatever state it receives, and the total duration is a return
length on $B$. This is [`adaptive_iff_neutral`](../Rati/Physics/ControlNeutral.lean).
The argument would fail for a demand to preserve the original input.

[Does seeing more help?](FEEDBACK_GAINS.md) gives a different test that
decides whether the sensor ever adds *any* such goal or reduces the
minimum number of possible final states.

## A graph for the exact independent components

Return to exact final states on restorable $D$. A cut $B\subseteq D$
is independent if we can always take the response from one attainable
intervention on $B$ and from a second on its complement. This demands a
single implementable response to all starts, with freedom to redesign
the circuit and choose a new common duration.

Compute the following for each observation class $C$.

1. Tabulate the different rows $(wx)_{x\in C}$ produced by blind words
   of arbitrary length. Find the [independent blocks](EMBEDDED_CONTROL.md#reading-blocks-directly-from-rows)
   of this table. Call them the local blocks of $C$.
2. Measure $p_C=p(C)$. For each local block $U$ measure the **remaining
   period** $r_U=p(C\setminus U)$.
3. Keep every local block together. Join local blocks $U\subseteq C$ and
   $V\subseteq C'$ of *distinct* classes precisely when
   $$
     \gcd(p_C,p_{C'})\ \nmid\ \operatorname{lcm}(r_U,r_V).
   $$

[`Restorable.block_iff_links`](../Rati/Physics/ControlClockGraph.lean)
proves that the resulting connected components are the **unique finest
independent partition** of the exact response menu. Every union of
components works. Simultaneous choices from any number of components are
possible. The test permits a division *inside* an observation class even
when the computation has no way to distinguish its two sides. A single
script can already treat them differently.

The edge criterion says that some prime power divides both class periods
but ceases to divide either remaining period. There is no need to factor
integers to run it. If all starts can be individually diagnosed, only the
edges for noncoprime periods remain. For cuts keeping every class intact,
[`Restorable.cut_iff_coprime`](../Rati/Physics/ControlClockCut.lean) gives the
same test between whole classes. The [clock family](../examples/ControlClocks.lean)
exhibits independence for periods 2 and 3, and coupling for 2 and 4,
despite full state observation.

### Why single block deletions suffice

First consider a proposed division $B$ of the starts. In class $C$ let
$a=p(C\cap B)$ and $b=p(C\setminus B)$. Write $c,d$ for the corresponding
periods of another class $C'$. Put $q=\gcd(p_C,p_{C'})$.
[`Restorable.cut_iff_pieces`](../Rati/Physics/ControlPieceCut.lean) requires
the division to work in every local table and, for every two distinct
classes, to satisfy
$$
q=\operatorname{lcm}\big(\gcd(a,c),\gcd(b,d)\big).
$$

**Sufficiency.** Suppose we splice two responses with times $m,n$.
A local script for the splice has length congruent to $m$ modulo $a$ and
to $n$ modulo $b$. Its counterpart in $C'$ has the same properties modulo
$c,d$. The equation gives agreement modulo $q$. Hence the local scripts
can all be synchronized.

**Necessity.** Splice a single tick with the empty word. The new time
is 1 modulo every left period and 0 modulo every right period. Thus
opposite periods are coprime, even between different classes. Next run
two equal-length words on $C$, one fixing the left part and the other
fixing the right. Use the same word of that length on $C'$ in both
experiments. The splice fixes $C$ and on $C'$ has the original effect.
So $q$ divides that common length. Repeating left and right loops to a
product of their lengths and taking gcds gives $q\mid ab$ and $q\mid cd$.
Coprimality allocates every shared prime power to the same side. See
[`Restorable.clockCut`](../Rati/Physics/ControlPieceClock.lean).

**Reduction to a graph.** For a division working in the local table,
intersecting a chosen side with a further set of starts takes the gcd
of their two periods. To prove this, splice a word neutral on their
intersection with the identity on the other side. This forces its length
to vanish modulo the gcd. The reverse divisibility is immediate by
restriction. Thus the period after removing a union of blocks is the gcd
of the periods left after individual deletions, starting with $p_C$.
[`Restorable.remove_blocks`](../Rati/Physics/ControlClockLoss.lean) applies
this fact to the shared factors in the equation. A violation can always
be witnessed by deleting one block on each side in different classes.

### A clock that no individual counter reveals

There is an arbitrary finite nonempty set $I$ of addressed counters and
one reference clock, all modulo $p>1$. Only one of these devices is
present on a run. It starts at zero. The sensor distinguishes the clock
from the counters but hides which counter is present. Command $i$ advances
counter $i$ if it is present. The clock always advances.

Every vector of counter outputs can be obtained by some word. The clock
alone can also reach any value. For a joint response $f$, however,
$$
  f(\text{clock})=\sum_{i\in I} f(i)\pmod p
$$
is necessary and sufficient. With any one counter omitted, a tick
addressing that counter leaves all the others fixed. So every deletion
leaves period 1, although the counter class has period $p$. All local
blocks are singletons and **all starts belong to one global block**.
The proof in [`ControlCollective`](../examples/ControlCollective.lean)
works for every such $I,p$. With at least two counters, all two-start
projections are full. Testing pairs of individual starts would miss the
obstruction.

## Running the checks

The code is under `Rati.Physics.EditAction`. The equality theorems for
the executable tests take a proof that the command list is complete.
`D` in the table below is a finite set of physical starts.

| Computation | What the result decides |
|---|---|
| [`E.canRestore alphabet D`](../Rati/Physics/ControlCellSearch.lean) | Whether the domain is contained in a minimum image. |
| [`E.distinguish alphabet sense`](../Rati/Physics/ControlCellSearch.lean) | All pairs some blind experiment can distinguish. |
| [`E.checkGuarantee alphabet sense goal`](../Rati/Physics/ControlPostcondition.lean) | A uniform postcondition from every possible start, including irreversible systems. |
| [`E.checkTask alphabet goal sense D`](../Rati/Physics/ControlSchedules.lean) | An arbitrary relation between input and output on a restorable domain. |
| [`E.checkResult alphabet sense D f`](../Rati/Physics/ControlCellCheck.lean) | An exact response on a restorable domain, by synchronized pairs. |
| [`E.clockBlocks alphabet sense D`](../Rati/Physics/ControlClockCheck.lean) | All pairs in the same component, including self-pairs, using single-class tables. |
| [`E.resultBlocks alphabet sense D`](../Rati/Physics/ControlCellCheck.lean) | The same relation using pairs of classes, proved equal in `clockBlocks_eq` on restorable domains. |

For a class of size $m$ there are at most $|X|^m$ blind rows.
[`measure_eq`](../Rati/Physics/ControlPeriodCheck.lean) computes the period
from one representative per row. Extend a representative by one command.
Compare its length with the length of a representative of the resulting
row. Take the gcd of these discrepancies and the initial comparison with
the empty word. The same pool suffices after deleting a block. Arbitrary
goals can require a search through a full least common multiple of periods.
These bounds do not imply efficiency on large systems.

`checkTask_circuit_iff`, `checkGuarantee_circuit_iff` and
`checkResult_circuit_iff` refer directly to `Embedded.atTime`. The Boolean
tests return decisions. To extract a concrete plan at a chosen deadline
use the [plan search](../Rati/Physics/ControlSearch.lean).

```sh
lake build examples.ControlFeedback examples.ControlClocks examples.ControlCollective
lake build examples.ControlAudit
```

The [feedback examples](../examples/ControlFeedback.lean) compare the two
algorithms and the direct deadline search. In the two-bit rotation example
the block relation has 16 ordered pairs with the sensor covered and four
with the first bit visible. In the two-counter example the clock cannot
advance alone with the coarse sensor. Revealing which counter is present
makes this possible.
