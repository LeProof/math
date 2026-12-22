# Checking the Eulerian coloring theorem

[Manuscript](../../preprints/eulerian-majority/paper.pdf) · [Question](Statement.lean) · [Proof of the question](EulerianMajority.lean) · [Stronger theorem](Verify.lean)

## Run the checks

Install [Lean via elan](https://lean-lang.org/install/) and Python 3.9 or later. From this directory run

```sh
python3 check.py
```

The [toolchain file](lean-toolchain) pins Lean 4.32.2. Elan may download it on the first invocation. There are no external Lean or Python package dependencies. Once the toolchain is installed, verification can run offline.

The script builds with warnings treated as errors, reads the printed axiom reports, and checks that the central declarations are present. Only `propext`, `Classical.choice` and `Quot.sound` are permitted in these reports. It then replays both import trees from empty environments. A clean run of this edition reported **60 distinct declarations** and ended with `Both kernel replays passed.` The two replays can take several minutes. LeanChecker uses the Lean kernel.

To run the build and replays manually, use

```sh
lake build
lake env leanchecker --fresh -v EulerianMajority
lake env leanchecker --fresh -v Routes
```

## Where to start

[Statement.lean](Statement.lean) imports only `Std`. The vertices are listed once each. A symmetric Boolean adjacency function with a false diagonal specifies a simple graph. Reachability means a finite sequence of adjacent steps. Decidable equality lets us erase a vertex from a list.

For an edge $xy$, `otherColors` removes $y$ from the neighbors of $x$, removes $x$ from the neighbors of $y$, and concatenates the two lists of colors. The statement asks that twice the multiplicity of each color be at most the length of this list. [EulerianMajority.lean](EulerianMajority.lean) proves this as `EulerianMajority.conjecture5`.

The stronger theorem is `Splitting.adjacency_equity` in [Verify.lean](Verify.lean). Its edge bound adds the two full star counts. If the tested edge has color $i$, this counts it twice. With $h_i(x)$ the number of edges of color $i$ at $x$, the formal condition is

$$
2(h_i(x)+h_i(y))+2\le d(x)+d(y)+4\,\mathbf{1}_{c(xy)=i}.
$$

The same coloring witnesses all class sizes and vertex guarantees in Theorem 1. Color-class sizes and the edge count are determined by double counting. The list of unbalanced vertices is computed from the coloring.

## Map of the proof

| Part of the argument | Lean entry points |
| --- | --- |
| Periodic tour, marked visits and small graphs | [Euler](Euler.lean), [Exceptions](Exceptions.lean), [Root](Root.lean) |
| Choice of terminals and admissible splits | [Center](Center.lean), [Splitting](Splitting.lean), [Iteration](Iteration.lean) |
| Lifting trails and recovering the eight pieces | [Trails](Trails.lean), [Shape](Shape.lean), [Graph](Graph.lean), [Counting](Counting.lean), [Reduction](Reduction.lean) |
| Joining the pieces using an intermediate triangle | [TrailResidues](TrailResidues.lean), [Joining](Joining.lean) |
| Direct eight-row alternative from Section 4 | [Routes](Routes.lean), especially `direct_all` and `direct_four` |
| Periodic colors, incidences and the neighborhood bound | [Periodic](Periodic.lean), [Incidence](Incidence.lean), [Majority](Majority.lean) |
| Full theorem for a simple adjacency relation | [Verify](Verify.lean) |

The main proof and the direct alternative share the reduction and coloring lemmas. The examples and lower bounds in Section 6 are outside the formal theorem. The [Python table check](../../preprints/eulerian-majority/check_tables.py) reads the typeset data separately.

The 18 campaign modules are preserved as submitted. The two additional modules, `Statement.lean` and `EulerianMajority.lean`, were written for this edition to expose the original question directly.
