# Where the local choices interact

[Entry 002](README.md) · [Preprint](paper.pdf)

A tempting way to color a path is to finish all the edges around it first. Then each path edge has a short list of legal colors. There is a small example where this goes wrong even though each individual list is nonempty.

## Two edges competing for one color

Take a path of six edges with vertices numbered 0 through 6. Attach two new high vertices at each end and one at each internal position. Give every high vertex three private leaves. This makes a bipartite tree with 43 vertices and 42 edges. The four colors on the edges at a high vertex form its *star*. Its edge to the path is the *spoke*.

At both ends use stars **cesv** and **bqdv** with spokes **c** and **q**, respectively. Use these stars and spokes internally.

| Position | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| Star | dgut | cqtv | dgse | cqtv | dgut |
| Spoke | u | c | d | c | u |

Color the path **a p _ _ p a**. Each blank sees eleven forbidden colors. Both need **b**, and the two edges meet. Changing the first internal star from **dgut** to **dgst** and its spoke from **u** to **s** frees **u** on edge three. The path can now be colored **a p u b p a**.

This rules out freezing the indicated choices. The graph itself is easy to color. The point of Sections 3–8 is to make the needed flexibility available even when several paths depend on the same star.

## What came from the campaign

On 21–22 December 2026, ProofGraph workers first submitted an argument with finite case checks. A later branch gave a written argument. A subsequent review produced the version used here, including the six-edge example. The final synthesis preserved that manuscript verbatim. The preprint presents the existence argument from Sections 1–9.2, with new front matter, typesetting and references. It omits the separate algorithm proposal and the research log.

The two original diagnostics below came from the campaign. The direct graph check and the replay wrapper were added for this edition. All three are supplementary. None is a premise of the proof.

## How much the tests cover

* [Direct graph check](checks/path.py). Build the tree, check its bipartition and degree sums, and compare all pairs of edges using adjacency. All 144 assignments to the two blanks fail with the frozen stars. The repaired coloring passes.
* [Earlier construction](checks/parent.cpp). Test its local lists and restricted label words, including 46,080 path words and 2,640 cycle words. The rules changed in the later manuscript, so these counts belong to the earlier version.
* [Revised local tests](checks/audit.py). For links, each endpoint has 16 states. The 256 pairs include ten obstructions to the initial list choices. For a gap, each visit has 42 possible records per role and side. Three visits and two outer labels give 1,185,408 combinations per orientation and gap length. For two adjacent gaps, the program combines half-path records for all four-label words of length eight on a path and six on a cycle. It retains the availability and collision information needed by the local test. The reported collisions precede repair.
* For five-edge paths the same script considers both blocking bits, the permitted protected or late core stars and the endpoint omissions. It groups equal inner lists before testing distinct representatives. At one high vertex it starts from five possible roles in each of four label positions, filters by the reservation rules, then checks the permissible transfers.

Even an exhaustive test at one vertex cannot establish that all vertices can make compatible choices. In particular, the global matching argument in Section 7 needs a mathematical review of its own.
