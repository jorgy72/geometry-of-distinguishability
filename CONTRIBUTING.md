# How to help

A short, independently checkable observation is valuable. See [the open problem](docs/CHALLENGES.md) and [the scope notes](docs/EVIDENCE.md) before choosing an entry point.

## Test a mathematical claim

Give the document name and statement, or the fully qualified Lean declaration. State the observation model in your own words. In particular, say whether two answers come from the same labeled draw. Give a proof, the smallest counterexample you have, or an earlier publication with the exact section where the results overlap.

For a four-pair design, include the four words, the command, the rank and the method used to obtain it. If you exclude a class of designs, explain how you know that class is exhausted. A modular lower bound alone cannot show failure over the rationals.

## Improve a proof or a check

- A Lean contribution can import `Challenge` in a new file and prove `Distinguishability.Seven.NestedFour` or its negation. The proposition is a definition. Do not silently turn it into a hypothesis. State any weaker result under its own name and list the assumptions.
- If you extend the formal inventory, update [the targets](verification/targets.txt), the expected size in [the audit](verification/Audit.lean) and the matching checks in [the source checker](scripts/check_release.py). Ensure all intended modules are imported. Regenerate the theorem index with `python3 scripts/formal.py --write-index`.
- For an enumeration or search, provide an independent replay or a certificate that can be checked without running the search. Distinguish mathematical exclusions from a search that ended without a result.
- For a change to the example graphs, keep the Python, Lean, browser and illustration inputs aligned. Run `python3 scripts/figure.py` to redraw the SVG.
- Keep raw logs, local paths, credentials, correspondence and private datasets out of the repository. Include only material you have authority to contribute.

## Before sending a change

Run the relevant [verification commands](verification/README.md). After deliberately changing research inputs, review the differences and regenerate their checksums.

```sh
python3 scripts/check_release.py --update-inputs
python3 scripts/check_release.py
git diff --check
```

Report the original outcome, the revised outcome, the environment, and any checks you could not run. Keep negative examples. When a calculation strengthens an earlier theorem, retain the earlier scope and make clear which argument gives the stronger claim.

The original project used AI throughout the research process. Please identify substantial automated assistance and describe what you independently checked. Attribution, correct statements and reproducible evidence matter more than the tool used.

Please contribute only work that you can share under the [license for that material](README.md#credit-and-reuse). Identify material from other sources and keep any required notices with it.
