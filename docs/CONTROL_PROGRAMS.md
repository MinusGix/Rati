# Which interventions fit in one local controller?

A controller has two requests, to keep a display at zero or to keep it at
one after the next tick. The fastest programs are `000` and `111`. Running
both on one controller takes **seven states**. Slower programs `0010` and
`1010` share a long ending and fit in **six**. In this
[checked machine](../examples/ControlDriver.lean), no controller with five
states suffices, and every six-state solution delays at least one request.

What should count as independent choices when the programs have to share
a register? Lean gives two answers at different levels of generality.

* For any controller family in which the initial register can be chosen
  as a function of the request, a group of output columns can have one
  independent copy per request or one common component across requests.
  The precise hypothesis is closure under reassigning request rows.
* For a shift register storing a transition table, there is an explicit
  formula for the independent pieces. **Increasing memory can first join
  components and later separate them**, with the physical register,
  effects of the edits, and ordinary dynamics all fixed.

## One autonomous law, one request input

Start with [local edits](LOCAL_EDITS.md) $E_a:X\to X$ and the ordinary
step $F:X\to X$. A controller has register type $K$ and one fixed table

$$
D:K\to 1+(A\times K).
$$

If $D(k)=(a,j)$, the next whole state is $(j,E_a(x))$. If $D(k)$
indicates stop, the next state is $(k,F(x))$. From that point on, the
ordinary dynamics runs forever. Each request $q$ chooses only the
starting value $b(q)$ of the register. The table receives no information
about $x$, no additional request input and no clock. We require it to
stop issuing edits. This is a specific protocol for **blind preparation**.

The resulting machine is one [`ClosedSystem`](../Rati/Physics/ControlDriver.lean).
If the program emits $w$ from $k$, then at time $|w|+n$ its external state
is exactly $F^n(w(x))$. Thus, for exposed state $r:X\to Y$, to install
laws $g_q:Y\to Y$ we need

$$
\forall q,x,n,\qquad r(F^n(w_q(x)))=g_q^n(r(x)).
$$

All starts of $X$ must work. One may design $D$ once for the entire list
of requests. The distinction between designing this table and testing an
already given autonomous machine is important. See
[the test for release in a fixed machine](CLOSED_CONTROL.md#4-what-can-the-existing-machine-deliver).

## Exact memory cost

A register value of a deterministic, terminating controller determines
the entire remaining word. In particular it cannot represent two different
remaining words, even on different requests. Conversely, make a state for
each different suffix, including the empty one, and issue its first symbol
while moving to its tail.

Let $P(w)$ be the set of all suffixes of all the $w_q$. Then
[`installed_iff`](../Rati/Physics/ControlDriver.lean) proves

$$
\text{one controller on }K\text{ can install }(g_q)_q
\iff
\exists (w_q)_q,\quad
\text{each word works and } P(w)\hookrightarrow K.
$$

For a single law a shortest word of length $L$ therefore has exact
cost $L+1$ states, including the state recording release. For finite
$X,Y,K$ and an edit-invariant reading, `installed_iff_program` turns
the verified shortest-word search into an exact register test. State
count is distinct from program code size or the number of bits needed
to encode a state.

Suppose every reading occurs, each requested law is distinct and the
sets of requests and register states are finite. No complete word for
one request can be the suffix of another. It has to work even on states
produced by the preceding edits. The original reading is recovered at
time zero in both specifications, so the laws would agree at time one.
[`Installed.budget`](../Rati/Physics/ControlDriverBounds.lean) proves

$$
|Q|+\max_q |w_q| \le |K| \qquad (Q\ne\varnothing).
$$

This explains the example at the start. Four bits remember the most
recent edits. Three identical final bits write that bit to the display.
A final `010` writes the oldest bit. Other patterns leave the display
untouched. A five-state solution would have both lengths at most three,
forcing `000` and `111`. Their suffixes require seven states. Instead
`0010` and `1010` share `010`, `10`, `0` and the stopping state.

## A graph test without guessing programs

Let $D_q\subseteq X$ be the acceptable post-preparation states. Use
vectors $p=(p_q)_q$ of subsets of $X$ as vertices. The root is
$(D_q)_q$. An edge labelled $a$ from $p$ leads to
$(E_a^{-1}(p_q))_q$. Reading this edge backward gives one controller
instruction. At the vertex reached by prepending a word $v$, the entry
for request $q$ is the set of starts from which $v$ achieves $D_q$.

A controller fits exactly when we can select vertices with three properties.

1. The selected vertices fit injectively into the register.
2. Every selected vertex other than the root has a selected parent of
   smaller natural-number depth, with an edge from parent to child.
3. For each $q$, some selected vertex has $p_q=X$.

One may keep just one parent per vertex, giving a rooted tree when
there is any request. The proof identifies suffixes with equal vectors
of preconditions. Such identification could introduce cycles. Choosing
a shortest representative among the original suffixes at each vertex
gives a strictly decreasing depth on the route back to the root.
Conversely, install those parent instructions and load the register
at a suitable vertex for each request.

[`supplies_iff_tree`](../Rati/Physics/ControlDriverTree.lean) proves this
for arbitrary postconditions. For finite $X,Y$ and a reading fixed by
edits, use the postconditions from the finite test of infinite trajectory
agreement. This gives `installed_iff_tree` for whole external laws.
With finite $Q$ as well, this is a finite graph optimization problem.
The theorem is an existence criterion. The single-request search and
the fixed-word suffix count are executable.

## What can a component look like?

Index a response table by request $q$ and column $i$. For external laws,
$i$ is the current reading and the entry is the next reading. A *cut*
is a set of cells on which we can substitute one attainable table into
any other and still have an attainable table. Cells that no cut separates
belong to the same component.

If the only input identifying the request is the initial register, any
function $h:Q\to Q$ can reroute the rows by changing $b$ to $b\circ h$.
For **any** relation of attainable tables closed under such reassignments,
[`Reindexable.inseparable_iff`](../Rati/Physics/ControlRequestBlocks.lean)
gives one equivalence relation on columns and a flag for each column class.
A class $C$ has one of the following forms.

| Flag | Cells in a component |
|---|---|
| Local | $\{q\}\times C$ separately for each $q$ |
| Shared | $Q\times C$ all together |

Why can there be no diagonal component linking just two different cells
in different requests? Swap two rows of a cut and take the difference
of the original and swapped cuts. By repeating suitable single rows one
can isolate their difference in just the first row. Hence any column
that is separated anywhere across rows cannot be tied to a different
row at all. The proof includes the two-row case.

For finite registers and edit alphabets there is a further result,
even on infinite external spaces. With $k$ states and $a$ edit symbols
there are $(1+ak)^k$ possible local tables. A failed partial request
has a failed subrequest of at most $k(1+ak)^k$ cells. For each table
some row fails, and at most one cell per possible starting slot is needed
to witness this. A slot permitting a law fixes its values at every
visited reading. Values on unvisited readings can be filled freely.

Thus minimal impossible partial requests suffice to reconstruct the
components. Assuming the menu is nonempty, a specification fits if and
only if each component separately fits. The witnesses for the pieces can
differ. A **single** table at the original budget works for the whole.
See [`menu_obstruction` and `installed_iff_blocks`](../Rati/Physics/ControlDriverMenu.lean).

## Exact classification for a writable transition table

Suppose the external state has $n\ge 2$ possible symbols. The register
is a row of $n$ symbols. One edit shifts in one new symbol. After release,
the symbol at position $i$ tells the environment what follows $i$.

Every successful word must end with the complete requested row in order.
A shorter word leaves the oldest unfilled position dependent on an unknown
initial symbol. Conversely writing the row suffices. Unlike the display
example, the shortest choices are jointly optimal here.
See [`Shift.realizes_iff`](../Rati/Physics/ControlShift.lean).

For any finite, nonempty set of requests, write $w_i$ for the number of
distinct rows after deleting the first $i$ columns. Then the exact number
of controller states is

$$
\sum_{i=0}^{n} w_i .
$$

The final term is one for the empty suffix. Suffixes from different
positions differ in length. [`installed_iff_cost`](../Rati/Physics/ControlShiftCost.lean)
turns this formula into an executable feasibility test.

### When do two cells have to stay together?

Take $m$ requests with $2\le m\le n$. The register of the issuer has
$n+1+d$ states. Below $n+1$ no whole law is possible. Columns are numbered
from zero and an independent cell is a component by itself.

| Requests | Extra states $d$ | Canonical components |
|---|---|---|
| $m=2$ | Any | Each cell in the first $d$ columns is independent. Each remaining column is a separate common component. |
| $m\ge 3$ | $0\le d\le n$ | All cells in the first $d$ columns form one component if present. Each remaining column is a separate common component. |
| $m\ge 3$ | $n\le d\le(m-2)n$ | All cells form one component. |
| $m\ge 3$ | $(m-2)n\le d$ | Each cell in the first $d-(m-2)n$ columns is independent. All remaining cells form one component if present. |

Counts of first columns are capped at $n$. The formulas agree at the
endpoints. At $mn+1$ states every table can be installed. The exact cost
test still works with more requests than symbols. The table of components
above uses the stated dimension bound.

For four requests and four symbols, two particular entries in different
rows and columns belong together **exactly at budgets 7 through 13**.

| Controller states | 5 | 6 | 7 | 8 | 9–13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Independent components | 4 | 4 | 3 | 2 | 1 | 5 | 9 | 13 | 16 |

The [executable labels](../Rati/Physics/ControlShiftBlocks.lean) satisfy
`block_iff_label`. Equal labels mean exactly that no cut separates the
cells. [`when_together`](../examples/ControlShift.lean) checks the interval
for cells $(0,0)$ and $(1,1)$ at every budget $5+d$.

### Why the pattern changes

A difference at column $j$ needs a second state at each position from
zero through $j$. With two requests that is the entire extra cost.
With three, a difference in the last affordable column consumes all
slack, leaving no room for a third distinct row. Two individually
affordable changes to different rows can therefore be incompatible.
[`many_cut_iff`](../Rati/Physics/ControlShiftSplit.lean) proves the first
range even for arbitrarily many requests and at least three symbols.

For the higher range, leave one row blank and give each other row a
private marker symbol. A single mark in column $j$ costs exactly $j+1$
extra states. Costs of marks in different rows add. Fill some of the
remaining rows to obtain a table that is just too large, but fits if
either of two chosen marks is erased. A cut separating those two cells
would reconstruct the impossible table. See
[`marks_together`](../Rati/Physics/ControlShiftMarks.lean).

For the other direction, consider column $e$. If all suffixes there
are already distinct, the longer ones also need all $m$ states per
position. Changing earlier entries cannot increase that count. Otherwise
the remaining nonempty suffix layers need at most $m-1$ states each.
At $(m-1)n+e+1$ states the first $e$ columns are therefore unrestricted.
[`prefix_free`](../Rati/Physics/ControlShiftBudget.lean) and
[`high_cut_iff`](../Rati/Physics/ControlShiftFull.lean) give the matching
upper bound and classification.

This illustrates a distinction between **enlarging a menu** and
**refining its independent components**. More capacity preserves every
old implementation but also creates new pairs of possibilities that
would have to be recombined. The latter requirement can fail.

```sh
lake build examples.ControlDriver examples.ControlShift
```
