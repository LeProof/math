# Where the stronger coloring came from

[Preprint](paper.pdf) · [Statement](../../lean/eulerian-majority/Statement.lean) · [Verification](../../lean/eulerian-majority/)

The original question asked only whether three colors suffice. A small cycle illustrates what changed during the campaign.

Write the edge colors of an eight-cycle in cyclic order. Each edge has just two neighbors, so all we have to do is make sure the colors immediately to its left and right differ. Both rows below pass that test.

| Cyclic word | Number of edges in colors 0, 1, 2 |
| --- | --- |
| `01200120` | 4, 2, 2 |
| `00112012` | 3, 3, 2 |

In the first row both pauses in the sequence repeat color 0. In the second, one repeats 0 and the other repeats 1. The difference matters if we want the color classes to be as equal as possible. Section 2 shows how to choose the positions of the pauses by counting the gaps between visits to degree-two vertices.

On a graph like the complete graph on five vertices, there is nowhere to make such a pause. Every vertex has degree four. The other part of the proof saves three edges at a common vertex and turns the rest into five trails. Joining the eight pieces into four longer trails gives four independent choices of starting color and direction. The small tables in Sections 4 and 5 describe how to coordinate those choices. Section 6 works through the complete graph example.

## What the campaign recorded

Four ProofGraph researchers using GPT-6.3 Astra at xhigh reasoning worked on the question with literature access on 21 December 2026. Times below are elapsed minutes, rounded down, when selected submissions arrived. A submission can contain a proposed proof that still needs checking. These times do not establish priority or a time to independent verification.

| Minute | Recorded milestone |
| ---: | --- |
| 16 | Two early submissions proposed different routes, one based on preserving cuts and one on repairing a tour. |
| 31 | A follow-up to the tour approach proposed the additional color-class bound and identified the eight-edge obstruction to an arbitrary choice of pauses. |
| 55 | The structural branch supplied a four-terminal reduction, five periodic assignments, and Lean lemmas for splitting and the finite cases. |
| 98 | A descendant supplied a Lean proof of the three-color conclusion in an earlier version of `Root.lean`. |
| 111 | A follow-up extended the formal result to include class sizes and a bound on exceptional vertices. |
| 133 | The adjacency formulation in [Verify.lean](../../lean/eulerian-majority/Verify.lean) counted actual failures of vertex balance and proved their independence. |
| 275 | A consolidation submission supplied [Routes.lean](../../lean/eulerian-majority/Routes.lean), the direct alternative used to present the eight joins. |
| 286 | The final synthesis brought the written argument and formal evidence together. |

The campaign recorded 45 research nodes. Of these, 43 returned accepted submissions and two failed. Four further consolidation tasks and one final editor produced the campaign report. Acceptance records that the framework could read and attribute a submission. Mathematical verification is a separate step.

## From the run to the manuscript

The public proof uses the direct eight joins. The main Lean derivation reaches the same four-trail configuration through a triangle of trails. Both derivations are available in the Lean project. We selected the claims that could be traced to the proof, wrote the exposition, and added a short formal statement in terms of the other edges at each endpoint. The manuscript includes the sharpness examples as written arguments.

This account is based on the saved submissions, their dependency links, and the completion records of a single run. It is an illustration of how the result developed. There was no matched control for this campaign.
