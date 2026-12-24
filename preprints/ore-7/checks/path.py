"""A concrete six-edge path, its stars, and a failed strengthening.

Edges are pairs of vertex names. Check strong coloring directly on the graph,
without using the star exclusion formulas or the lookup tables in audit.py.
"""
from itertools import combinations, product

COLORS = "pabcdeqgstuv"
PATH = [(str(i), str(i + 1)) for i in range(6)]


def instance(repair):
    stars = [
        (0, "cesv", "c"), (0, "bqdv", "q"),
        (1, "dgst", "s") if repair else (1, "dgut", "u"),
        (2, "cqtv", "c"), (3, "dgse", "d"), (4, "cqtv", "c"),
        (5, "dgut", "u"), (6, "cesv", "c"), (6, "bqdv", "q"),
    ]
    edges = dict(zip(PATH, "ap..pa"))
    for j, (i, star, spoke) in enumerate(stars):
        high = f"h{j}"
        for color in star:
            leaf = str(i) if color == spoke else high + color
            edges[high, leaf] = color

    # Check the hypotheses, including the bipartition obtained by a traversal.
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    side, todo = {"0": 0}, ["0"]
    while todo:
        u = todo.pop()
        for v in adj[u]:
            if v not in side:
                side[v] = 1 - side[u]
                todo.append(v)
            assert side[u] != side[v]
    assert len(side) == len(adj) == 43 and len(edges) == 42
    assert max(len(adj[u]) + len(adj[v]) for u, v in edges) == 7
    conflicts = [(e, f) for e, f in combinations(edges, 2)
                 if any(u == v or v in adj[u] for u in e for v in f)]

    def valid(left=".", right="."):
        colors = {**edges, PATH[2]: left, PATH[3]: right}
        return all(c == "." or c in COLORS for c in colors.values()) and all(
            colors[e] == "." or colors[e] != colors[f] for e, f in conflicts
        )

    assert valid()
    return valid


if __name__ == "__main__":
    frozen, adjusted = instance(False), instance(True)
    assert [c for c in COLORS if frozen(c, ".")] == ["b"]
    assert [c for c in COLORS if frozen(".", c)] == ["b"]
    assert not any(frozen(x, y) for x, y in product(COLORS, repeat=2))
    assert adjusted("u", "b") and not adjusted("b", "b")
    print("43 vertices, 42 edges. Frozen: 0/144 completions. Repaired: apubpa.")
