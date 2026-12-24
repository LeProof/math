# LeProof Mathematics

We use [ProofGraph](https://github.com/prog529007/proofGraph) to investigate open mathematical questions. This collection brings together the arguments, the evidence a reader can check, and a short account of how each result developed.

## 001 · Strong majority edge colorings of Eulerian graphs

**Graph theory** · 22 December 2026 · [Read the preprint (6 pages)](preprints/eulerian-majority/paper.pdf)

Pick an edge and look at all the *other* edges touching either of its ends. Can we color the graph so that no color takes more than half of this neighborhood, whichever edge we pick?

For a finite simple Eulerian graph, **three colors always suffice**. We can also keep the three color classes within one edge of each other. The triangle shows why two colors cannot always work.

The proof starts by cycling through the colors on an Euler tour. The difficulty is what happens when the last color meets the first. If the edge count leaves a remainder and there is nowhere to pause, we split the edges into four trails and choose where each color sequence starts.

[Result and citation](preprints/eulerian-majority/) · [How the proof developed](preprints/eulerian-majority/discovery.md) · [Lean statement](lean/eulerian-majority/Statement.lean) · [Verify the proof](lean/eulerian-majority/) · [LaTeX](preprints/eulerian-majority/paper.tex)

## 002 · Twelve induced matchings at bipartite Ore-degree seven

**Graph theory** · 24 December 2026 · [Read the proposed proof (17 pages)](preprints/ore-7/paper.pdf)

Can we split the edges of a bipartite graph into twelve induced matchings whenever the degrees at the ends of each edge add up to at most seven? The complete bipartite graph with sides of size three and four needs all twelve.

The proposed proof separates a collection of stars from paths and cycles. Two neighboring edges on a path can end up competing for the same last color. A matching argument coordinates which stars may change when several paths need help at once.

[Result and citation](preprints/ore-7/) · [A six-edge obstruction and its repair](preprints/ore-7/discovery.md) · [Local tests](preprints/ore-7/checks/) · [LaTeX](preprints/ore-7/paper.tex)

## Reading the collection

Each numbered entry links to its manuscript in `preprints/`. When a formalization is available, the matching directory in `lean/` identifies the precise theorem and the toolchain used to check it. You can check the proofs locally without ProofGraph, a model account, or the original research machines.

Both entries are preprints. Lean checks the Eulerian theorem under its explicit hypotheses. Entry 002 has finite local tests and a written argument awaiting independent review. The correspondence with the published question, the exposition, and the literature record are open to review. We welcome corrections and references to related work. Please include the entry number and the relevant page or declaration when reporting an issue.

[Adding a result or recording a correction](CONTRIBUTING.md)
