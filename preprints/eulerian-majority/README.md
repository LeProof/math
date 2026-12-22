# Strong majority edge colorings of Eulerian graphs

LeProof · Entry 001 · 22 December 2026 · Preprint, version 1

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Discovery note](discovery.md) · [Formal proof](../../lean/eulerian-majority/) · [BibTeX](citation.bib)

## Result

Antoniuk, Prorok and Salia asked whether three colors always suffice for a strong majority edge coloring of an Eulerian graph in [Conjecture 5](https://arxiv.org/pdf/2607.00212#page=3). Here we take a finite connected simple undirected graph with all degrees even. For each edge and each color, at most half of the **other** edges touching either endpoint may have that color.

**Theorem 1.** Write the edge count as $m=3q+r$ with $0\le r<3$. The graph admits one strong majority edge coloring with three colors satisfying both properties below.

- Exactly $r$ classes have size $q+1$. The rest have size $q$.
- At most $r$ vertices have a color on more than half their incident edges. These vertices have degree two and form an independent set.

If at most three vertices have degree two, we can keep every vertex balanced unless the graph has seven edges and exactly three vertices of degree two. The paper explains the exception. The graph in the theorem is simple. Parallel edges arise only within the reduction.

## Evidence

The [Lean project](../../lean/eulerian-majority/README.md) checks the three-color conclusion and all the guarantees in Theorem 1. The sharpness arguments in Section 6 are written proofs. This preprint has not undergone peer review.

The two tables in Sections 4 and 5 can also be checked with Python 3.9 or later, using the standard library. Run the following commands from this directory.

```sh
python3 check_tables.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The first command reads the rows directly from [paper.tex](paper.tex). It verifies the endpoints and partition of the eight pieces, then tests the periodic colors and all length residues with nonzero total modulo three. The expected output is

```text
8 routes and 5 palettes verified. All 162 inputs covered (489 valid joins).
```

This finite check concerns the tables. The argument that every graph in the remaining case has the required pieces is in Sections 3 and 4. The second command rebuilds the PDF using a TeX Live installation with pdfLaTeX, latexmk, AMS packages, TikZ, mathpazo and the standard LaTeX recommended packages.

## Related results

- [Kalinowski, Kamyczura, Pilśniak and Woźniak, Proposition 21](https://arxiv.org/pdf/2605.23828#page=11) gives four colors for graphs with even degrees and three in the connected case when the edge count is divisible by three.
- [Antoniuk, Prorok and Salia, Conjecture 5](https://arxiv.org/pdf/2607.00212#page=3) asks for the three-color bound for all Eulerian graphs.
- [Pękała and Przybyło, Theorem 4](https://arxiv.org/pdf/2608.04122#page=5) gives three colors for minimum degree at least five. The Eulerian question includes graphs with degrees two and four.

## Citation and revisions

LeProof. *Strong majority edge colorings of Eulerian graphs*. LeProof Mathematics, no. 001, version 1, 22 December 2026. [Download the citation](citation.bib).

Version 1 contains the six-page manuscript, the finite table check, and the Lean formalization. We welcome references to prior or concurrent proofs.
