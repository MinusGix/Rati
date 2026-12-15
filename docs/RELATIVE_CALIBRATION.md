# Relative calibration

Replay a state that memory calls **0**. Press the same button twice. The sensor reads **0**, then **1**. Neither device has a trusted convention. Nobody supplied a rule for the button.

In a deterministic two-state world with stable one-to-one labels, the reader can already conclude three things.

1. The button toggles the physical state.
2. The second reading names the state from which the reader started.
3. Sensor 1 means memory 0, and sensor 0 means memory 1.

The first press alone could have done nothing, with both devices using the same names. The second press rules that out. If the first press had left the state unchanged, repeating it from that state would give the same reading. The first press therefore moved to the other state. The second moved again and must have returned to the start.

Which device is upside down? Either interpretation can explain everything. That question requires an additional reference.

## What the experiment assumes

The [self-calibration experiment](SELF_CALIBRATION.md) compared an old archive against later observations under a specified world law. Here both dictionaries and the entire transition table are unknown.

- A raw memory label can be used to replay its physical state. The sensor reports only **after** an action. There is no free simultaneous reading of both devices.
- Each device uses stable, one-to-one labels for all the states. Labels are drawn from the same alphabet. Every action has a fixed deterministic effect, which may depend arbitrarily on the state.
- The reader can repeat a command, recognize equality of labels within one device and retain the measured results. No particular command is assumed to preserve the state.
- Results about complete tables require access to all starting labels and actions. The single-trial result above needs just one starting label and one repeated command.

These assumptions supply the structure that makes learning possible. The last section examines a sensor that hides part of the state.

## Learning the dictionary and the physics together

Let $F(x,a)$ be the sensor reading after replaying archive label $x$ and applying action $a$. Let $H(x,a,b)$ be the reading after applying $a$ and then $b$. Call a proposed translation from sensor labels to memory labels $p$.

**Every permutation fits the first table alone.** For any proposed $p$, choose sensor labels as the names of physical states and define the physical update from state $y$ under action $a$ to be $F(p(y),a)$. This reproduces the measured first table.

The second table imposes an exact test.

$$
F\bigl(p(F(x,a)),b\bigr)=H(x,a,b)
\qquad\text{for every }x,a,b.
$$

[RelativeCalibration.lean](../Rati/Physics/RelativeCalibration.lean) proves that every permutation passing this test occurs in a physical model with exactly those measurements. If none pass, the data refute the assumptions taken together. They need not tell the reader which assumption failed.

For a single repeated command with readings $y,z$, the entire constraint is $p(y)=x\Rightarrow y=z$. A change rules out one entry. With only two labels that fixes the whole dictionary. Equal readings leave every permutation possible. See `trial_iff` and `binary_trial` in [RelativeTrial.lean](../Rati/Physics/RelativeTrial.lean).

### When is the whole translation unique?

For consistent tables, [RelativeIdentification.lean](../Rati/Physics/RelativeIdentification.lean) proves two necessary and sufficient conditions together.

1. **Different archive labels must have different responses to some action.** If two labels have identical rows $F(x,\cdot)$, exchanging them preserves all the observations.
2. **At most one sensor label can be missing from the first table.** A missing label can be assigned by elimination. Two missing labels can be exchanged without affecting any measurement.

For a sensor value that actually appears, its possible translations are exactly the archive labels whose response rows match what happens next. The reader can learn some entries with certainty while remaining uncertain about the rest.

When the translation is unique, the dynamics and both labelings are determined up to a common renaming of the hidden states. The theorem `any_sensor` shows that **any** proposed absolute sensor dictionary can be made consistent by changing the archive dictionary and the description of the physical rule together.

## Prediction can be easier than translation

All models that agree on the first two tables give identical sensor predictions for **every finite sequence of actions**, including policies that choose the next action after seeing the previous result. The proofs `experiments_iff` and `play_eq` use the fact that a sensor label completely specifies the state within each candidate model.

A small predictor follows directly. Store the current row $F(x,\cdot)$. When action $a$ arrives, output that row's entry for $a$. Find any archive label $u$ with the stored row, and replace it with $H(u,a,\cdot)$. Every matching choice gives the same next row.

[RelativePrediction.lean](../Rati/Physics/RelativePrediction.lean) implements both the predictor and an exhaustive search for compatible dictionaries. The predictor avoids the factorial search. With the measured tables available as fixed background, the minimum number of working states for exact future prediction is the number of distinct first-table rows. Different rows require different answers to some next action. The update stays inside this set of rows. The storage bound excludes the tables and the cost of learning them.

The [examples](../examples/RelativeCalibration.lean) include the following cases.

| Setup | Predictive states | Compatible translations |
|---|---:|---:|
| Two labels and a toggle | 2 | 1 |
| Three labels, two with identical responses | 2 | 2 |
| Three labels, distinct responses, one label never seen | 3 | 1 |
| Four labels, distinct responses, two labels never seen | 4 | 2 |
| All first readings 0, all second readings 1 | No fitting model | 0 |

## Can the reader tell whether it succeeded?

Suppose a command overwrites a switch with the requested bit. The sensor always echoes that bit. The goal is to restore the physical state that memory called **1**.

In one world the archive agrees with the sensor. In another it uses reversed labels. Even a perfect prediction of every possible sensor reading leaves two different goals in sensor coordinates.

| Final command | Sensor in both worlds | Original state restored with matching labels? | With reversed labels? |
|---|---|---|---|
| 0 | 0 | No | Yes |
| 1 | 1 | Yes | No |

The theorem `Restore.opposite` in [RelativeGoals.lean](../Rati/Physics/RelativeGoals.lean) proves this for any finite adaptive sequence of probes before the final command. The physical success criterion is evaluated externally. A visible success signal or a way to inspect the starting state before overwriting it would add evidence.

More generally, after reaching sensor label $y$, an archive-based score is known exactly when it agrees across all archive labels whose rows match the observed behavior from $y$. This is the distinction between predicting an observation and knowing what that observation means for a goal.

## What if the reader's physics is wrong?

If a single sensor label can hide several physical states, there need not be a unique update from that label. A counter hidden inside a device can faithfully echo the initial bit for four actions and reverse it on the fifth. It passes all one- and two-action tests for an unchanging switch.

[RelativeHidden.lean](../Rati/Physics/RelativeHidden.lean) gives two limits.

- **Unknown state bound.** For every terminating adaptive series of replay tests, there is a finite hidden counter that produces the same conclusion as the steady switch and disagrees later. This holds even when the actions and starting labels of later tests depend on earlier results.
- **Known bound of $N$ actual physical states.** Agreement with a proposed model on every nonempty action sequence through length $N+1$, from every starting label, suffices for all future sensor predictions. A shortest path to any state reachable after the first action never needs to repeat a hidden state. One more action tests the update there.

The second guarantee concerns prediction. It does not certify that the proposed state count, sensor dictionary or internal mechanism is correct. It still assumes deterministic, repeatable resets and transitions. Random corruption and changes of the rules during the experiment require other assumptions.

## Run it

```sh
lake build Rati.Physics
lake env lean examples/RelativeCalibration.lean
```
