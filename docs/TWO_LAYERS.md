# When the safeguards are only roughly right

We now have two safeguards. [Bounded pull](PULL.md) limits how much an agent wants for itself. [Plain dealing](CONVERSATION.md) removes its reward for exploiting our weak points. Each has an exact statement, and a trained agent will satisfy neither exactly.

This page asks what is left when both are approximate. The hope from the start was to **miss slightly without disaster**. Results cited by theorem name are in [TwoLayers.lean](../Rati/Irrationality/TwoLayers.lean).

## 1. A leak

A plainly dealing agent forecasts a listener without weak points. Suppose the training was imperfect, and with weight $\varepsilon$ it forecasts the real, manipulable listener. Call $\varepsilon$ the leak.

The previous page showed why this is worrying. Any leak can be worth using if the prize is large enough. Over $N$ turns, a leaky agent can earn up to $N\varepsilon$ times the range of what is at stake (`leaky_total_le`).

What follows depends on the agent's appetite.

## 2. First layer: the leak stays unused

Suppose dealing plainly is worth something. Manipulating instead costs the agent $\kappa$, as judged with the sound listener. Perhaps that listener would lose trust, or a useful reply was passed over. When does the prize outweigh this cost?

| The foreign value | Stakes at which the leak is still not worth using |
|---|---|
| Linear | Limited. For any leak and any cost, some prize suffices, **however little is left for us** (`linear_breaks`). |
| Pull at most $E$ | Its holdings can multiply by up to $\exp\dfrac{(1-\varepsilon)\,\kappa}{\varepsilon\,a\,E}$ (`safe_stakes`). |

The safe range grows **exponentially** as the leak shrinks. Take a foreign value with weight $a=1\%$ and pull 1, and a cost worth 1% of our share. A leak of 10% stays unused until the prize multiplies its holdings about 8,000 times. A leak of 1% stays unused up to a factor of $e^{99}$.

If that value already holds 1% of everything, nothing can multiply its holdings by more than 100. In this example a leak of up to about 17% is then never used.

**When plain dealing is worth nothing, this layer is gone.** With $\kappa=0$ any leak pays. The risky moments are idle ones, where the agent has nothing useful to do for us and a way to push. A good reason to end a conversation is that it has stopped being useful.

## 3. Second layer: what it would manipulate us into

Now suppose it manipulates us anyway. What does it bring about?

It still uses the leak for *its own score*. If it chooses manipulation, the real result scores at least as high as plain dealing (`target_is_better`). That score contains our share too, with weight $1-a$. An agent that wants us to have most of the world does not manipulate us into having little.

If its foreign value grows from $q$ to $q'$, we keep at least this fraction of what plain dealing would have left us (`kept_despite_leak`):

$$
\left(\frac{q}{q'}\right)^{aE/(1-a)}
$$

**The leak does not appear in this formula.** Neither does the strength of our weaknesses. Repeating the manipulation does not help the agent either, since only the overall gain counts (`many_steps`).

Let the foreign value start with a share equal to its weight and take *everything it can*:

| Weight $a$ | Pull | We still keep at least |
|---|---|---|
| 1% | 1 | **95%** (`one_percent`) |
| 1% | 10 | 63% |
| 10% | 1 | 77% |
| 50% | 1 | 50% |
| 1% | 100 | 1% |

The last row shows that this layer is only as good as the bound on pull. These figures cover any outcome the agent prefers, including all-or-nothing prizes. When it can divide things freely and picks its best division, `share_guaranteed_iff` gives more: 50% in the last row.

## 4. The two layers together

| | Plain dealing holds | Plain dealing leaks |
|---|---|---|
| **Pull is bounded** | No reward for manipulation, and our share is safe. | Rarely worth it. If it happens, we keep most of our share. |
| **Pull is unbounded** | No reward for manipulation. It can still take what it has the *power* to take. | Nothing here protects us. |

Pull is the more basic of the two. It covers for a failure of plain dealing, and the reverse is only true of harm that needs our cooperation. If one has to be right first, it should be pull.

This also answers a question from the start of this work. We asked for structure that makes a slightly misaligned agent go along with the plan. A small foreign value with a limited appetite does so twice. It finds manipulation unrewarding, and it would not want to push us far if it did.

## 5. What this does not cover

**Careless harm.** With no leak at all, a plan that a sound listener would ignore is credited exactly like silence (`exact_block_allows_ties`). The agent gains nothing from harming us, and its score does not object. The second layer gives no help, since it relies on the agent *aiming* at a good result. Charging for [harm to the real person](CONVERSATION.md#5-what-the-sound-forecast-ignores) is needed for this. An agent that is manipulative with a purpose can be the safer one.

**Mistakes about the result.** I have assumed that manipulation leads where the agent expects. If it misjudges how we will react, the outcome can be worse for both.

**A cause that breaks both layers.** Both use the agent's idea of *our share*. If it is wrong about what we value, it can keep 95% of the wrong thing for us. That is the deepest shared assumption in these pages. Fixing the target [in the past](PAST_VALUES.md) keeps manipulation from changing it. It does not make the agent's estimate correct.

**The weight is an assumption.** Everything needs our side to carry most of the weight. A small $a$ is a claim that training mostly succeeded.

## 6. What to formalize next

**Keeping the wrong thing safe.** Suppose the agent's picture of our values is itself slightly off. How much of what we *actually* value do we keep, and does its search find the difference? In [an earlier result](ENDORSED_CHANGE.md#6-how-good-does-the-rule-have-to-be) a picture that is nowhere far wrong was safe, and one that is rarely wrong was not. A product of many separate goods might do better than a single score, because losing any one of them entirely is costly.
