# 002 · Twelve induced matchings at bipartite Ore-degree seven

LeProof · 24 December 2026 · Version 1 · Graph theory

[Preprint (17 pages)](paper.pdf) · [LaTeX](paper.tex) · [Discovery note](discovery.md) · [Local tests](checks/) · [BibTeX](citation.bib)

**Status.** This is a proposed proof for review. The local computations are reproducible. The full argument has received neither independent peer review nor formal verification. We welcome corrections and references to related work.

## What the theorem says

Let $G$ be a finite simple undirected bipartite graph with $d(u)+d(v)\leq 7$ on every edge $uv$. We propose that its edges can be partitioned into at most **twelve induced matchings**. An induced matching consists of disjoint edges with no other edges between their endpoints. In $K_{3,4}$ every pair of edges conflicts, so all twelve colors are necessary.

This addresses the seven case of [Adnan and Wang, Conjecture 1.1](https://arxiv.org/abs/2612.15484) for a common palette. [Nakprasit and Nakprasit, Theorem 2.3](https://combinatorialpress.com/article/ars/Volume%20118/volume-118-paper-30.pdf#page=5) give nine for bipartite graphs of Ore-degree at most six. [Huang, Yu and Zhou, Theorem 1.5](https://arxiv.org/abs/1806.07017) give twelve under fixed degree bounds of three and four on the two sides. Here both sides may have vertices of degree four in the same component. The paper makes no claim of priority, running time, or resolution for larger Ore-degree.

## Where to check the argument

* Sections 1–3 reduce the graph to stars and low-degree components. Check that the initial five-gap modification and the two covers in Section 3.3 still work when multiple positions visit a common star.
* Sections 4–8 coordinate the choices. Track each change to a label, the multiplicity of the resources in the matching argument of Section 7, and the later omissions at endpoints.
* Section 9.2 finishes five-edge paths. In the tight case check the count of available colors for the middle edge when the two outer positions are blocked.

## Reproduce the checks

From this directory use Python 3.10 or later, GNU C++17 with libstdc++, and a temporary directory that allows running executables. Run the following command with assertions enabled.

~~~sh
python3 checks/check.py
~~~

The runner checks a [specific obstruction and repair](checks/path.py) directly on its graph. It then builds the [earlier diagnostic](checks/parent.cpp) and runs the [revised tests](checks/audit.py). Both generate their inputs locally and must reproduce the [C++](checks/cpp.expected) and [Python](checks/python.expected) output exactly. The [discovery note](discovery.md) explains what these computations cover and where they stop. No network or model access is required.

To rebuild the PDF, use TeX Live with pdfLaTeX, latexmk, Palatino, TikZ and the packages listed in the source.

~~~sh
latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
~~~

## Citation

LeProof. *Twelve induced matchings at bipartite Ore-degree seven*. LeProof Mathematics 002, version 1, 24 December 2026. Research preprint for review. [BibTeX](citation.bib)
