"""Check the two finite tables directly from paper.tex. Python 3, no packages."""

from collections import Counter
from itertools import product
from pathlib import Path
import re


SOURCE = Path(__file__).with_name("paper.tex").read_text(encoding="utf-8")
PIECES = dict(zip("IJKXYZDF", ("vA", "vB", "vC", "vA", "AB", "AC", "BC", "BC")))


def rows(macro, fields):
    """Only the data rows start a line with the specified TeX command."""
    pattern = r"^\\" + macro + r"\{([^{}]+)\}" * fields + r"$"
    return re.findall(pattern, SOURCE, flags=re.MULTILINE)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def endpoint_pairs(u, v, closed):
    return [(u, u), (u, v), (v, v), (u, v)] if closed else [(u, v)] * 4


def check_route(number, u, v, words):
    require(Counter("".join(words)) == Counter(PIECES.keys()), f"pieces in {number}")
    require(u != v and len(words) == 4, f"bases or trail count in {number}")
    for word, (start, end) in zip(words, endpoint_pairs(u, v, number == 8)):
        at = start
        for letter in word:
            edge = PIECES[letter]
            require(at in edge, f"broken trail {word} in {number}")
            at = edge.replace(at, "")
        require(at == end, f"wrong endpoint of {word} in {number}")


def digits(values):
    return "".join(map(str, values))


def check_palette(lengths, codes, printed_u, printed_v, printed_extra):
    """Compute end colors, formal inward colors, and counts beyond full triples."""
    closed = lengths == "2222"
    require(len(lengths) == len(codes) == 4, f"palette width for {lengths}")
    ends = {"U": [], "V": []}
    extra = [0, 0, 0]
    for n, code, (start, end) in zip(map(int, lengths), codes, endpoint_pairs("U", "V", closed)):
        require(re.fullmatch(r"[012][+-]", code) and n < 3, f"invalid code {code} or residue {n}")
        c = int(code[0])
        step = 1 if code[1] == "+" else -1
        ends[start].append((c, (c + step) % 3))
        ends[end].append(((c + (n - 1) * step) % 3, (c + (n - 2) * step) % 3))
        for j in range(n):
            extra[(c + j * step) % 3] += 1
    require(digits(extra) == printed_extra and max(extra) - min(extra) <= 1,
            f"class sizes for {lengths}")
    repeats = set()
    for base, printed in (("U", printed_u), ("V", printed_v)):
        colors, inward = zip(*ends[base])
        require(digits(colors) + "/" + digits(inward) == printed, f"{base} in {lengths}")
        counts = Counter(colors)
        require(sorted(counts.values()) == [1, 1, 2], f"multiplicities for {lengths}")
        repeated = next(color for color in counts if counts[color] == 2)
        require(repeated not in inward, f"inward color at {base} in {lengths}")
        repeats.add(repeated)
    require(len(repeats) == 2, f"equal repeats for {lengths}")


def main():
    routes = rows("route", 4)
    palettes = rows("palette", 5)
    require([int(r[0]) for r in routes] == list(range(1, 9)), "expected eight routes")
    require([p[0] for p in palettes] == ["0001", "0022", "1202", "1211", "2222"],
            "expected five palettes")
    for number, u, v, words in routes:
        check_route(int(number), u, v, words.split())
    for lengths, codes, u, v, extra in palettes:
        check_palette(lengths, codes.split(), u, v, extra)

    accepted = {"".join(sorted(p[0])) for p in palettes[:-1]}
    covered = Counter()
    matches = 0
    for residues in product(range(3), repeat=5):
        remainder = sum(residues) % 3
        if remainder == 0:
            continue
        weight = dict(zip(PIECES, (1, 1, 1, *residues)))
        found = False
        for number, _, _, words in routes:
            lengths = sorted(sum(weight[t] for t in w) % 3 for w in words.split())
            allowed = {"2222"} if number == "8" else accepted
            if digits(lengths) in allowed:
                found = True
                matches += 1
        require(found, f"uncovered residues {residues}")
        covered[remainder] += 1
    require(covered == {1: 81, 2: 81}, f"unexpected coverage {covered}")
    print(f"8 routes and 5 palettes verified. All 162 inputs covered ({matches} valid joins).")


if __name__ == "__main__":
    main()
