# Chart of the agent

A map of the agent this project is trying to understand. It covers whose values it serves, how it combines them, what it may say, what it does when it is slightly wrong, and which theorems say so.

* [agent.map](agent.map) is the source, a plain text file. Edit this one.
* `index.html` is the page. Download it or open it from a checkout.
* [build.py](build.py) turns one into the other. It needs only Python.

```sh
python3 docs/map/build.py          # rebuild the page
python3 docs/map/build.py --check  # only check the source
```

The build stops if a cited theorem or document does not exist, if a cited theorem has no grade, or if a Lean file is on no shelf. It does **not** check that the sentence beside a theorem describes it fairly.

## How to read it

Nothing here is marked as well understood. Each cited theorem has a grade for how far it reaches:

| Grade | Meaning |
| --- | --- |
| `restates` | It follows almost at once from how we defined things. |
| `example` | One worked situation, or a few. |
| `model` | Every case of one chosen formula, rule or mechanism. |
| `broad` | Anything that meets a stated condition. It can still answer a narrow question. |

An example is enough to show that something breaks. It is not enough to show that something holds, and the page says so where a "holds" has nothing better behind it.

Each variant also says what its results take for granted, and asks a question that nobody here has raised. Two sections look past the parts of an agent. One lists the six questions that everything rests on, such as what counts as one party. The other lists gaps that only show up when three things meet.

These are judgments and should be argued with: the grades, what is taken for granted, how central each open question is, and whether a meeting *holds*, *breaks* or *depends*. "Unknown" and "not asked yet" mean that I found nothing in the library. There may be something I missed.
