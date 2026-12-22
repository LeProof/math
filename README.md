# LeProof Mathematics

We use [ProofGraph](https://github.com/prog529007/proofGraph) to investigate open mathematical questions. This collection brings together the arguments, the evidence a reader can check, and a short account of how each result developed.

## 001 · Strong majority edge colorings of Eulerian graphs

**Graph theory** · 22 December 2026 · [Read the preprint (6 pages)](preprints/eulerian-majority/paper.pdf)

Pick an edge and look at all the *other* edges touching either of its ends. Can we color the graph so that no color takes more than half of this neighborhood, whichever edge we pick?

For a finite simple Eulerian graph, **three colors always suffice**. We can also keep the three color classes within one edge of each other. The triangle shows why two colors cannot always work.

The proof starts by cycling through the colors on an Euler tour. The difficulty is what happens when the last color meets the first. If the edge count leaves a remainder and there is nowhere to pause, we split the edges into four trails and choose where each color sequence starts.

[Result and citation](preprints/eulerian-majority/) · [How the proof developed](preprints/eulerian-majority/discovery.md) · [Lean statement](lean/eulerian-majority/Statement.lean) · [Verify the proof](lean/eulerian-majority/) · [LaTeX](preprints/eulerian-majority/paper.tex)

## Reading the collection

Each numbered entry links to its manuscript in `preprints/`. When a formalization is available, the matching directory in `lean/` identifies the precise theorem and the toolchain used to check it. You can check the proofs locally without ProofGraph, a model account, or the original research machines.

The Eulerian result is a preprint. Lean checks the stated theorem under its explicit hypotheses. The correspondence with the published question, the exposition, and the literature record are open to review. We welcome corrections and references to related work. Please include the entry number and the relevant page or declaration when reporting an issue.

[Adding a result or recording a correction](CONTRIBUTING.md)
