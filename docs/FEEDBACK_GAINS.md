# When does a sensor add control?

Three questions ask about different kinds of improvement. All compare
the same finite deterministic dynamics, with one controller across
the unknown starting states. Memory is unrestricted.

## Exact effects at each deadline

Start with a plant $P$ that already has a sensor. Let $L_n$ contain
the complete state transformations attainable in exactly $n$ ticks.
Each starting state indexes a column. Form the
[independent response blocks](EMBEDDED_CONTROL.md#reading-blocks-directly-from-rows)
of each table.

> An additional reading $t$, available at every tick, preserves every
> table through time $N$ exactly when it is constant on each block at
> each $n\le N$.

[`unchangedThrough_iff_blocks`](../Rati/Physics/ControlExtraSensor.lean)
also works on infinite plants when the commands are finite. More generally
it needs a nonempty command type and finite character of each table.
Necessity follows by selecting programs on the first tick. For sufficiency
compile the continuations first. With each extra reading temporarily fixed,
the original circuit can perform the first tick and the corresponding
continuation. The block condition lets it assemble these responses into
one feasible response. Thus if there is a gain through time $N$, a binary
test on the initial extra reading between two old plans already witnesses
some gain by then (`gainThrough_iff`).

Join starts sharing a block at **any** deadline and take components.
The quotient `timedSignal` is the finest extra reading that can be given
without enlarging any timed menu. It determines the existing sensor.
Offer this signal together with every member of $L_1$ as a command.
[`maximal_equivalent`](../Rati/Physics/ControlMaximal.lean) proves that this
maximal presentation preserves every timed table.

For a [closed law](CLOSED_CONTROL.md), fix the register boundary and let
$P$ be its induced least presentation. Every other presentation $Q$ already
simulates $P$ by [`Presents.simulates`](../Rati/Physics/ControlInterface.lean).
Hence `equivalent_of_extension_iff` tests whether $Q$ adds anything. Each raw
command of $Q$ must be available on $P$ in one tick and its readings must
factor through $P$'s `timedSignal`. With no prior simulation, use the
[two-direction test](../Rati/Physics/ControlSelect.lean). These statements
preserve external interventions. They do not preserve controller size.

## Uniform guarantees and minimum rank

Now compare a sensor with blind scripts at arbitrary finite times. A
uniform goal is a set of acceptable final states from every unknown start.
A **mark** is a minimum-cardinality image $w(X)$ of a blind script.
A goal is blindly attainable iff it contains a mark. Make a table with
one row per mark, one column per physical state and entries recording
membership. Find its independent blocks.

Start with pairs $x,y$ that occur together in some mark. Allow each
start a different blind script of the **same length**.

* [`sameRank_iff`](../Rati/Physics/ControlFeedbackRank.lean) says the least
  attainable number of possible final states is unchanged iff the sensor
  agrees on all such pairs that can reach the same state.
* [`sameGoals_iff_blocks`](../Rati/Physics/ControlFeedbackGoals.lean) says
  every uniform goal is unchanged iff the sensor agrees on all such pairs
  that can reach the same membership block.

The second condition can be stronger. A broadcast writer keeps a context
bit and overwrites a data bit. Reading the context lets the writer make
the bits equal. Two final states are still necessary. Conversely, if a
command can already specify a different value for each context, seeing
both bits adds no uniform goal, though it enables flipping the old data
bit. See the [proofs and executable tests](../examples/ControlFeedback.lean).

Each test defines its own [finest harmless sensor](../Rati/Physics/ControlFeedbackSensor.lean)
by taking connected components of the indicated pairs. Both quotients
update autonomously under commands. Two sensors that each leave the menu
of uniform goals unchanged also leave it unchanged together. Under the
[coverage and pair conditions](GUARANTEE_FACTORS.md), every improvement
in uniform goals lowers minimum rank and the finest harmless sensor is
the [resettable code](WRITABLE_CONTROL.md).

## Why one binary choice detects a gain

[`gain_iff_branch`](../Rati/Physics/ControlFeedbackGoals.lean) proves that if
feedback ever adds a uniform goal then *some* new goal can be obtained by
a blind preparation to a mark and a single equality test on one reading
choosing between two equal-length scripts. A particular goal may require
more observations.

If no such choice helps, the image of a mark under each branch decision
must itself be a mark. Otherwise the resulting image would have too few
points to contain a mark, or would have minimum size without being one.
At a given common duration, starts in the mark with different readings
cannot reach the same point. A [neutral delay](../Rati/Physics/ControlMarkDelay.lean)
makes all marks available as possible outputs at one longer deadline.
The set of endpoints obtainable from a given reading then gives an
[independent cut](../Rati/Physics/ControlFeedbackCut.lean) of the membership
table. Conversely, under the pair condition for goals, all possible
contributors to any one output block agree on the first reading. Freeze
that branch, apply induction to the continuation and reassemble the
result from the membership blocks.

[`checkRank` and `checkGoals`](../Rati/Physics/ControlFeedbackCheck.lean)
decide the two invariance questions from blind edits. For an individual
intervention use [Feedback control](FEEDBACK_CONTROL.md).
