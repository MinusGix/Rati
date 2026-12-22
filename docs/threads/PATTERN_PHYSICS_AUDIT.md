# Pattern physics: what is in there

Pattern physics is 210 Lean files and 33,460 lines. I read every definition and statement in it, and its eighteen pages of docs. This page says what it amounts to, where it went wrong, what is good, and what I would do with each file. Nothing has been deleted or moved.

Three words are used strictly here. **Proved** means checked in Lean. **Argued** means I have a paper argument. **Guess** means a guess.

## The short version

1. **The area rests on four ideas**, listed below. Around 45 good theorems follow from them. Those theorems use 867 of the 2,910 declarations people wrote, before any simplification.
2. **It answered a different question from the one it was started for.** The [vision page](../VISION.md) asks about patterns in a small physical world, copied approximately across space, and what makes one cutout natural and another gerrymandered. No file has space or distance in it, and none has approximate copies. The boundary of the computation is always handed over at the start.
3. **The individual theorems are honest.** The area builds, there is no `sorry`, and all 415 Lean names cited in the docs exist. Comparing the pages with the statements, I found none that claims more than its theorem. What went wrong is direction, repetition and not knowing when to stop.
4. **The best single result is that being able to erase makes the parts of a thing canonical.** It was buried under sensors, clocks and plants and needs none of them. I would build the new version around it.

## The four ideas

### 1. One answer for all the cases you cannot tell apart

You see part of a situation and must act well. You can do so exactly when, for each thing you might see, *one* action is good in every situation that looks like that.

That is one short lemma (`pool` in the [checks](PatternPhysicsClaims.lean)). The area proves it again under many names: `works_iff_cells`, `Trace.supports_iff`, `calibrates_iff`, `through_iff`, `serves_iff_cover`, and each step of `Plant.Can`. I derived the first two from the lemma in Lean. The others I have only compared by eye.

The hub guessed that most of the area is "a map is constant wherever another map is constant". **That is only the special case where a single answer is right**, as in `sufficient_iff_decoder`. Two things change when several answers are acceptable, or when more evidence comes later:

* **"Can share a record" stops being transitive.** A may be merged with B, and B with C, but not A with C. The smallest memory is then a graph coloring (`fits_iff_colorable`), and every graph occurs (`realize_graph`). There is a coarsest record only if the relation happens to be transitive (`coarsest_predict_iff`).
* **Checking pairs is not enough.** Every pair may share an answer while the whole group does not (`works_iff_no_obstruction`).

So joins and meets of partitions carry less than hoped. The interesting part begins where partitions fail.

### 2. Which things can be chosen separately?

Take two outcomes you could bring about. Can you always have the first one here and the second one there? If so, "here" and "there" are independent. The area asks this about three different things:

| What is being cut | Lean | Is there always one finest way to cut? |
|---|---|---|
| **Situations.** What I do in these cases, and what I do in those. | `ControlFactors.Cut` | Yes, if every impossible demand has a finite impossible part (`cut_iff`) |
| **Instructions.** These commands, and those. | `EditFactors.Cut` | Yes (`cut_iff`) |
| **The state itself.** This part of the machine, and that part. | `Decomposition`, `ControlFamily.Split` | **No.** Only if the cuts are compatible with each other (`hasProduct_iff_interchange`) |

The files never explain the difference in the last column. **In the first two rows we are given a list of names, and cuts are subsets of the list. Subsets always fit together.** In the third row nobody has named the parts. They have to be found, and two ways of finding them may clash.

The first two rows are now one theorem (`classified`). Suppose cuts are closed under complement and intersection, and under limits that only look at finitely many names. Then they are the unions of the blocks of one partition. I proved both existing classifications from it (`menu_cuts`, `word_cuts`).

### 3. Being able to erase makes parts canonical

Here is how unnamed parts can clash. Take two bits that can only be flipped. "First bit, second bit" is a good way to cut the machine. So is "first bit, whether the two agree". Neither is better than the other, and no finer description contains both (`flips_fail`; originally `ControlTranslations`).

Now suppose that any two states can be *merged*: something you can do sends both to the same place. Then the clash is impossible. All ways of cutting the machine fit together.

> `interchange_of_merging`: take any set of available changes that includes doing nothing and is closed under doing one after another. If any two states can be merged, any two splits are compatible.

It needs no sensors, clocks, plants or finiteness, and Lean reports that it uses no axioms at all. The original is `central_of_synchronizing`.

This still assumes a lot: by definition, a split lets *any* two changes be combined across it. The hub asked how much of that the proof uses. **Very little** (`interchange_of_erasing`). Take one way of cutting the state. Suppose any two states can be merged by something you can do to either part alone, leaving the other part as it was. Then this cut is compatible with *every* operation that the available changes respect, and so with every other split. Only one of the two cuts needs this property.

So the parts are canonical when each can be **erased separately**.

**Why it holds.** Use one split to forget only the right half of the state. The other split must respect this operation too. So its account of the left half cannot depend on anything that was on the right.

The best result about guarantees is a special case. The strongest things a controller can guarantee can always be written over one another, so they always have a unique finest product (`marks_product`). The compatibility half now takes under twenty lines (`marks_compatible`).

### 4. What you can guarantee without knowing where you start

Reaching a goal from a *known* start is easy to confuse with forcing it from *any* start. For the second, what matters is how small a set of possibilities you can squeeze the world into. The smallest such sets are the strongest guarantees (`ControlRank`). This part is coherent and good. Much of its base is the known theory of synchronizing automata, as the docs say.

Two consequences stand out:

* **Reversible knowledge.** You can undo every experiment exactly when you already know you are inside one of these smallest sets. One fixed experiment then learns everything learnable and puts the state back (`restorable_iff`, `Restorable.diagnostic`).
* **When a sensor is useless.** There is an exact test for whether a sensor adds any new guarantee (`sameGoals_iff_blocks`). It uses ideas 2 and 4 together. Two sensors that are useless alone are useless together (`sameGoals_pair_iff`), which is not obvious.

Feedback also collapses here. With no deadline, a feedback plan is just one more available change, so guarantees with feedback are guarantees without it over a larger set of changes (`ControlAdaptive`).

## Two themes that keep coming back

The files prove these in several places without noticing that they are the same.

**A good choice at each moment need not add up to one good choice.**

| At each moment | Consistently |
|---|---|
| One bit is enough to summarize the reports so far (`one_bit_at_each_cut`) | A reader that updates as it goes needs three states (`three_needed`) |
| One bit records which guarantee you hold, if you may look at the state | Without looking, you need as many values as there are letters (`ControlMarkGap`) |
| At every deadline, all the bits are independent | Over whole histories, any grouping of them can be tied together (`HistoryGroups.partition`) |
| Every single reading of a faulty trace is ambiguous | Together the readings can settle it if the faults stay put, but not if they move (`persistent_iff`, `changing_iff`) |

**What you see of the parts depends on the experiment.** One set of guarantees is consistent with every possible grouping of the hidden machinery (`group_product`). Two worlds can agree on every prediction and call for opposite actions (`Restore.opposite`). For cutouts this is a warning: no single kind of test reveals "the" parts.

## Where it was confused

**It changed the question.** The first files have copies, wires and a circuit working out where it is. Then the hard part was skipped: finding the circuit in the world. A register and its surroundings became the starting point, and 156 of the 210 files begin with `Control`. "Local" and "physical" remain in the prose, but in Lean a "physical component" is an operation on a bare set of states.

**One brain everywhere.** A split is tested by asking what *one* controller with *one* sensor could do. A signal it sees can then reach both sides. So if both sides can still act, the sensor must be constant wherever they can (`Parallel.constant_on_live`), and similar results follow for durations (`maxSplit_blind`). **Independent parts that each look at something are ruled out by the setup.** The docs name the repair, separate circuits with private sensors, as the next question in two places. It was never tried. The deepest files are about finishing times instead.

**It solved examples to the bottom.** When the general question was hard, one example was worked out completely.

| Example | Files | Lines | What I would keep |
|---|---:|---:|---|
| Three reports, one bit of memory | 9 | 1,757 | A shared convention is a resource. Its value decays as $(1-2p)^n$. |
| A two-tick circuit in four contexts | 10 | 2,345 | A plan can be best at every step and bad overall. |
| A table loaded into a shift register | 7 | 1,082 | More memory can first join parts and later separate them. |
| Everyone must finish on the same tick | 16 | 1,732 | Two clocks are independent exactly when their periods share no factor (`cut_iff_coprime`). |

The last one studies a rule that the model itself imposes: all runs must stop together, and waiting may not be possible.

**The general notion was built from the special one.** `ControlFamilies` is about any set of transformations. To reuse earlier work it invents a fake machine whose commands are splits, and proves things about that. The general case should come first. As it stands, `HasProduct`, `ProductView` and `Compatible` each exist twice.

**Words.** `Cut` means two different things in two files. One idea, independence, is called `Cut`, `Split`, `Decomposition`, `Parallel`, `Direct` and `MaxSplit`. `BlindCut` and `ClockCut` are further variants.

**Checkers.** 25 files (3,489 lines) are search programs with correctness proofs, mostly exponential and used on tiny examples. They helped to catch mistakes. They do not help anyone understand.

**It only ever moved forward.** Imports form a chain 53 files deep, where the real dependencies need 35. Of 1,917 theorems, 431 are used by nothing else in the area and 705 by one thing. The 431 include main results, so this measures sprawl, not waste.

**Everything is exact.** Of the 156 `Control` files, none contains a probability or an amount. Numbers of that kind appear only in the worked examples and four other files. This is serious because exact notions break under small errors. Two views that each ignore only tiny differences can together ignore everything (`near_views_cancel`).

## What to protect

Besides the results above:

* **Conflicts** (`ControlFactors`, `ControlRigid`): the parts are found from the smallest impossible demands, or from pairs of outcomes that cannot be mixed.
* **Scarce memory ties things together** (`service_cut_iff`): when a shared register is too small, everything that can vary becomes one block.
* **Naming a combination can fuse its parts** (`macro_fuses`), and **price can recover the elementary changes** (`Cost.canonical`).
* **Machines from behavior** (`machines_iff`, `probe_iff_joint`): remove redundant memory, and the parts of the behavior are the parts of the machine.
* **How many faults a trace survives** (`fanout_iff`): $e$ losses and $f$ lies, exactly when no $e+2f$ components touch every route.
* **Telling apart in pairs is not telling apart in time** (`testable_iff_finset`, `Delay`).

## What to do with the files

"Restate" means a short new file from which the good results follow. The old files go only once that builds.

| Group | Files | Lines | Proposal |
|---|---:|---:|---|
| Records: `Experiment`, `DecisionMemory`, `Delay`, `Trace`, `Propagation` | 5 | 966 | **Restate** around `pool`. Used outside. |
| Uses of records: `Decision`, `DecisionCheck`, `Sensing`, `LocalRecovery`, `SelfCalibration`, `WorldChanges`, `CalibrationMemory`, `CalibrationParity`, `CalibrationProbe` | 9 | 1,171 | **Keep** `DecisionCheck`, `Sensing`, `LocalRecovery` (used outside). Shorten the rest to corollaries. |
| Cuts of situations: `Control` + `Factors`, `Rigid`, `Limits`, `Localize`, `Width`, `Sharing`, `Requests`, `RequestBlocks` | 8 | 1,430 | **Keep**, on top of `classified` |
| Cuts of instructions: `Edit*` | 6 | 1,138 | **Keep**, on top of `classified` |
| Splits of a state: `Control` + `Decomposition`, `Center`, `Intrinsic`, `Full`, `Spectrum`, `Cuts`, `Compact`, `Families`, `FamilyCuts`, `FamilyProduct`, `EditSplit`, `Translations`, `Masks` | 13 | 2,469 | **Restate** once, for a plain set of changes |
| Guarantees: `Control` + `Rank`, `Resettable`, `Cells`, `Writable`, `WritableFeedback`, `Guarantees`, `Adaptive`, `Pair`, `Rendezvous`, `Recorder`, `Mark*` (without the two checkers) | 20 | 2,818 | **Restate**, about a third of the size |
| Feedback: `Control` + `FeedbackRank`, `Branch`, `Cut`, `Goals`, `Sensor`, `Diagnostic`, `NormalForm` | 7 | 820 | **Keep** |
| Closed machines: `Control` + `Histories`, `HistoryGroups`, `Probes`, `Joint`, `Machines`, `Reveal` | 6 | 1,172 | **Keep** |
| Streams: `Stream`, `StreamClock`, `BlockReader`, `PulseMemory`, `StreamLabels` | 5 | 806 | **Keep** the first three |
| Hidden groupings: `ControlHidden*` | 5 | 736 | **One example** |
| Unknown labels: `Relative*` | 6 | 867 | **Keep** `Calibration`, `Goals`, `Hidden`. Remove three. |
| Early standalone: `Forecast`, `Selection`, `Wires` | 3 | 324 | **Keep** |
| One controller: `Embedded`, `Control`, and `Control` + `Menu`, `Memory`, `Boundary`, `Bounds`, `Autonomy`, `Product`, `Components`, `Past`, `Now`, `Coloring`, `Simulation`, `ExtraSensor`, `Maximal`, `Select`, `Sensor`, `CellBound`, `Interface`, `Seeds` | 20 | 3,230 | **Keep** what `ControlMenu` needs (used outside) and `Autonomy`. Remove the rest. |
| Registers: `Control` + `Register`, `Anchors`, `Layout`, `Preparation`, `PreparedProduct`, `Initialization` | 6 | 1,101 | **Keep** `Register`. Remove the rest. |
| Programs: `ControlDriver*` (without `Release`) | 4 | 687 | **One file**: memory needed = number of different endings |
| Durations: `Control` + `Effects`, `Latency`, `Resets`, `Transport`, `Descent`, `Alphabet`, `Capacity`, `Gate`, `Horizon` | 9 | 1,698 | **Keep** `Effects`. Remove the rest. |
| Unknown register names: `ControlLabelling*` (without `Check`) | 5 | 702 | **Remove**, keep the counting result as a note |
| Clocks: `Control` + `Neutral`, `Offsets`, `FeedbackMenu`, `Period`, `CellPeriod`, `Clock`, `CellPairs`, `CellRows`, `ClockCut`, `ClockLoss`, `ClockGraph`, `Piece*`, `Untimed`, `SingleRows` | 16 | 1,732 | **One example** |
| Shift register: `ControlShift*` | 7 | 1,082 | **One example** |
| Release: `ControlRelease*`, `ControlDriverRelease` | 6 | 920 | **Remove** |
| Checkers: `Control` + `Check`, `Compute`, `Search`, `Saturate`, `WordSearch`, `RigidCheck`, `ClosedCheck`, `ClosedCompute`, `PrepareSearch`, `Program`, `EditCheck`, `MarkCheck`, `MarkCompute`, `RecorderCheck`, `PairCheck`, `LiftCheck`, `FeedbackCheck`, `PeriodCheck`, `CellSearch`, `CellCheck`, `SingleSearch`, `ClockCheck`, `Schedules`, `Postcondition`, `LabellingCheck` | 25 | 3,489 | **Remove** |
| Three reports: `PulseLoss`, `PulseRisk`, `FreshCoins`, `SharedCoins`, `DriftBounds`, `Convention*`, `CalibrationRisk` | 9 | 1,757 | **One example** |
| Two-tick circuit: `Copies`, `SelfLocation`, `Reliability`, `SelectiveFaults`, `Reconsideration`, `PartialUpdate`, `Warning`, `BranchMemory`, `MemoryLoss`, `BranchConcepts` | 10 | 2,345 | **Keep** `Copies` and `SelfLocation` as examples for the new version. Reduce the other eight to a note. |

My guess is that the area ends at 6,000 to 8,000 lines, down from 33,460. The docs would shrink to match, and nothing in the other areas should need to change. Examples of removed files would go with them.

## What the new version is for

The aim, from the project's owner: stop assuming a boundary between agent and world. There may well be a natural notion of agent, but decision theory should work even where nothing is cleanly an agent. Anthropics should become a question about physics that also makes sense for things that are not agents. The hard part is saying what an observation is, physically.

That splits into three questions, and they need different amounts of boundary.

**1. What would be better? This needs no boundary.** Take a set of ways the world could be changed and a score for how it goes. "What should this thermostat do?" means "which of the changes to its rule gives the best history?" The thermostat need not want anything. An agent is then a special case: a thing that works out the answer itself.

**2. Which world am I in, and how common am I? A bet settled by physics needs no observer.** A world has places, and some process pays tickets at some of them. Three things are proved in the [sketch](PhysicalBets.lean):

* How you divide the world into places matters only through how many tickets each world honors (`gain_eq`). Suppose a computer is built twice as thick, and someone asks whether that makes two observers. For any bet, the answer is whether the payer pays twice.
* The fair price is the share of honored tickets that win (`worthwhile_iff`).
* The fair prices for all questions carry one weight per world, up to a common factor, and nothing else (`same_prices_iff`).

Applied to Sleeping Beauty (one waking after heads, two after tails), the familiar answers belong to different payers:

| Who gets paid | Fair price of heads |
|---|---:|
| Every waking | 1/3 |
| One ticket per world | 1/2 |
| One waking, drawn at random | 1/2 |

The last two agree here. They differ once a waking can see something that only some wakings see. *My reading, not a theorem:* the dispute is about which weight to use, and a physical bet has to fix the weight. What is left over is a real question: does anything in the world single out a weight when nobody is paying?

**3. Which things change together? This is where a boundary still hides.** "Change its rule" assumes we can say where the rule is. A rough copy next door may or may not count. Idea 3 gives a candidate: a part is somewhere you can overwrite while leaving the rest alone. If two ways of drawing the boundary lead to nearly the same histories for every rule, they also nearly agree on which rule is best, so a decision can survive a fuzzy boundary. It fails when they disagree about which copies move together. Then the disagreement is about the decision itself.

## What the new version could ask

The new version needs few definitions: a set of states, a set of available changes, a view, a split, and places where a pattern can occur. The first four are enough for all four ideas. The last is new.

**The hard question: do parts stay canonical when the splits are only approximate?**

In a noisy world, "merging" becomes "the two futures overlap". Let $k$ be the number of steps in which some available action, done to one part alone, makes any two states overlap substantially. Let $\varepsilon$ be how far a split is from exact at each step.

* **Exact splits** ($\varepsilon=0$, finite world). *Argued, not yet in Lean:* they still fit together. Repeating the erasure forgets that part in the limit, and the argument from idea 3 applies to the limit.
* **Approximate splits.** *Guess:* two of them agree up to about $k\varepsilon$. Without erasure, small errors can add up to anything, as `near_views_cancel` shows.
* **This would be the right scale.** Small $\varepsilon$ alone is not enough. The hub's example: two bits each flip with probability $p$ per step, so differences fade at rate $2p$. "First bit, second bit" is an exact cut. "First bit, whether they agree" is off by $2p(1-p)(1-2p)$ per step, which is as small as you like. Yet the two cuts disagree completely. The error is small, but not small compared with the rate.

That would give what the exact theory cannot: a criterion for a natural cutout that survives small mistakes. **The parts of a thing are what can be erased separately, faster than they leak into each other.**

This does not conflict with memory. What matters is that a part *can* be erased, not that it fades. An ordinary memory cell can be overwritten and still lasts until someone does. (An earlier version of this page said that canonical boundaries want a world that forgets. That confused the two.) A link to zero-one laws would have to come from elsewhere, and I have not looked at it yet.

## What I need from you

1. **Is the table right?** I will remove nothing until you agree to the list.
2. **Should the new version start from the three questions above?** The first model would be a small world with places in it, where the same pattern can occur more than once.

## How this was checked

* I read definitions and statements in full. I read proofs only where the question depended on them.
* The dependency numbers come from Lean's own record of what each declaration uses, not from searching text. They cover `Rati.Physics` only, so uses in examples and other areas are not counted.
* The [checks](PatternPhysicsClaims.lean) and the [betting sketch](PhysicalBets.lean) hold the Lean proofs mentioned above. They are not part of the library.
