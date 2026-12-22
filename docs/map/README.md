# Chart of the agent

A map of the agent this project is trying to understand. It covers whose values it serves, how it combines them, what it may say, what it does when it is slightly wrong, and which theorems say so.

* [agent.map](agent.map) is the source, a plain text file. Edit this one.
* `index.html` is the page. Download it or open it from a checkout.
* [build.py](build.py) turns one into the other. It needs only Python.

```sh
python3 docs/map/build.py          # rebuild the page
python3 docs/map/build.py --check  # only check the source
```

The build stops if a cited theorem or document does not exist, or if a Lean file is on no shelf. It does **not** check that the sentence beside a theorem describes it fairly.

Three things in the source are judgments and should be argued with: how well studied each variant is, how central each open question is, and whether a meeting *holds*, *breaks* or *depends*. "Unknown" means that I found no result about the pair in the library. There may be one I missed.
