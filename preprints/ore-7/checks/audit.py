"""Run python3 -B audit.py with assertions. No input files or dependencies."""
from itertools import combinations_with_replacement, combinations, product
from functools import cache
from collections import defaultdict

P = (("pbc", "aqe", "dst", "guv"), ("pad", "bqg", "csu", "etv"))
ordsp = ("cesv", "dgut")
allc = frozenset("pabcdeqgstuv")
W = frozenset("qegstuv")
extra = frozenset("stuv")
labels = range(4)


def stars(k, center):
    # Include all choices allowed by the stated guarantees, not just realizable stars.
    for word in product(*P[k]):
        for j in labels:
            if word[j] != ordsp[k][j]:
                continue
            if (not center or j != 1) and word[0] != ordsp[k][0]:
                continue
            if (center or j != 0) and word[1] != ordsp[k][1]:
                continue
            yield j, frozenset(word), word[j]


def switch(k, j, avoid):
    # Choose the member of our palette that differs in opposite index from avoid.
    goal, = [i for i in (2, 3) if avoid not in P[1-k][i]]
    t, = set(P[k][j]) & set(P[1-k][goal])
    assert t in extra
    return t


def scan(k):
    # k is the side of the initial endpoint, 1-k that of the first center.
    a, b = "ab"[k], "ba"[k]
    c, d = "cd"[k], "dc"[k]
    O = tuple(stars(k, False))
    F = tuple(stars(1-k, True))
    G = tuple(stars(k, True))
    assert len(O) == len(F) == len(G) == 42
    count3 = count5 = empty = 0
    halves = defaultdict(set)
    # Check both the isolated 3 and one half of the double 3.
    for u, v in product(labels, repeat=2):
        left, right = ordsp[1-k][u], ordsp[1-k][v]
        replacement = switch(1-k, u, right) if min(u,v) >= 2 else left
        for (r, R, tr), (m, M, tm), (s, S, ts) in product(O, F, O):
            count3 += 1
            A = allc.difference(R, M, [ts, left])
            B = allc.difference(S, M, [tr, right])
            assert b in A and b in B
            L, H = A & W, B & W
            many = len(L)+len(H) >= 2
            if not many:
                option = next(iter(L|H), None)
                if option is None:
                    empty += 1
                    assert u == v >= 2
                # Record where the option lies and which alternate colors work.
                signature = (option, bool(H), d in A or a in B, a in B or d in B)
            else:
                signature = ("many",)
            halves[u,r,m,s,v].add((signature, 'q' in B))
            # New optional choice at the leftmost position. Changes in the
            # end star do not affect these two lists.
            changed = replacement if r == 0 else left
            assert changed != tr and changed not in "pabq"
            assert H or W.difference(R,M,[ts,changed])
    # Check 5, allowing the optional change of t2 when t3 has label 1.
    for u, v in product(labels, repeat=2):
        left, right = ordsp[k][u], ordsp[k][v]
        replacement = switch(k, u, right) if min(u,v) >= 2 else left
        for j in labels:
            before = ordsp[1-k][j]
            if before == replacement:
                assert j >= 2
                before, = (extra & set(P[1-k][j])) - {replacement}
            assert before != replacement and before not in "pabq"
        allowed = allc.difference("pq"+b)
        for (r, R, tr), (m, M, tm), (s, S, ts) in product(F, G, F):
            count5 += 1
            A = allc.difference(R, M, [ts,left])
            B = allc.difference(S, M, [tr,right])
            assert 'q' in A and 'q' in B
            if not ((A|B) & allowed):
                assert u == v >= 2
            changed = replacement if r == 1 else left
            assert changed != tr and changed not in "pabq"
            assert B & allowed or allowed.difference(R,M,[ts,changed])
    print("side", k, "triples per gap length", count3, count5, "empty W pairs", empty)
    return halves


def compare(left, right, cycle):
    n = collisions = cases = 0
    for t in product(labels, repeat=6 if cycle else 8):
        n += 1
        word = t + t[:2] if cycle else t
        X, Y = left[word[:5]], right[word[3:][::-1]]
        assert X and Y
        for (x, qi), (y, qj) in product(X,Y):
            cases += 1
            if x[0] is None:
                assert x[2] and qj
            elif y[0] is None:
                assert y[2] and qi
            elif x[0] != "many" and x[:2] == y[:2] and (cycle or x[1]):
                collisions += 1
                if not x[1]:
                    # Reflection in the six-cycle puts the collision inward.
                    # This word is independently visited in that orientation.
                    rev = tuple(t[(4-i)%6] for i in range(6))
                    rev += rev[:2]
                    assert any(z[:2] == (x[0],True) for z,_ in left[rev[:5]])
                    assert any(z[:2] == (x[0],True) for z,_ in right[rev[3:][::-1]])
                elif x[0] == "q":
                    assert x[3] or y[3]
                else:
                    assert x[2]
    print("cycle" if cycle else "path", n, "signature pairs", cases, "collisions", collisions)


def links():
    # Positive index sets (one index can be grouped), possible sets of zeros.
    def ends(k):
        z = P[k][0][1:]
        yield (), z
        for i in range(1,4):
            for f in (*z,z):
                yield (i,), f
        for i in combinations_with_replacement(range(1,4),2):
            yield tuple(sorted(set(i))), ""
    def choices(k, L, Z):
        for omitted in product(*(P[k][i] for i in L)):
            yield frozenset(Z).union(*(set(P[k][i])-{x} for i,x in zip(L,omitted)))
    bad = []
    for (L,U),(R,V) in product(ends(0),ends(1)):
        ok = any(not X & Y for X in choices(0,L,U) for Y in choices(1,R,V))
        # Grouped 0 and variable split 0 have the same union of possible colors.
        obstruction = ((L == (3,) and len(U)==2 and R == (1,2)) or
                       (R == (3,) and len(V)==2 and L == (1,2)) or
                       (L == R == (1,) and "b" in U and "a" in V) or
                       (L == R == (2,) and "c" in U and "d" in V))
        assert ok != obstruction, (L,U,R,V)
        if not ok:
            bad.append((L,U,R,V))
    print("link patterns", len(list(ends(0)))**2, "obstructed", len(bad))



def cores(k, blocked):
    b, c = "ba"[k], "cd"[k]
    for late in (False, True):
        zero = b if blocked and late else c
        last = P[k][3] if late else ordsp[k][3]
        for pos in product(P[k][1], P[k][2], last):
            word = (zero,) + pos
            opts = zero + "q" + ordsp[k][2] + ("" if late else ordsp[k][3])
            for j,t in enumerate(opts):
                if word[j] == t:
                    yield late, frozenset(word), t


@cache
def outside(k, blocked, star, other):
    # Return every distinct side list, grouped by the outward spoke color.
    # Allow all endpoint pairs obeying just the indicated omissions.
    a, b, d, g = "ab"[k], "ba"[k], "dc"[k], "ge"[k]
    lists = defaultdict(set)
    for _,outer,t in stars(1-k, False):
        if (b in outer) != blocked:
            continue
        excluded = {a,t,"p" if blocked else b}
        if t == d:
            excluded.add(g)
        for X in combinations(sorted(allc-excluded),2):
            avail = allc.difference(outer, star, X, [a, other])
            if blocked:
                assert 'p' in avail
            else:
                assert b in avail
                avail = frozenset(b)
            lists[t].add(avail)
    return lists


def five():
    # Independently test the three distinct representatives, keeping p on
    # the middle or a blocked side and fixing every unblocked side.
    for left, right in product((False, True),repeat=2):
        jobs = choices = 0
        for (l,S,t),(r,T,u) in product(cores(0,left), cores(1,right)):
            if t == u == 'q' or (l and r and t not in "bc" and u not in "ad"):
                continue
            X, Y = outside(0,left,S,u), outside(1,right,T,t)
            for x,y in product(X,Y):
                jobs += 1
                middle = allc.difference(S,T,["a","b",x,y])
                assert 'p' in middle and t != u and x != t and y != u
                assert u != 'b' and t != 'a'
                for L,R in product(X[x],Y[y]):
                    choices += 1
                    assert any(len({f,g,h}) == 3 and "p" in (f,g,h)
                               for f,g,h in product(L,middle,R))
        print("five blocked", int(left), int(right), "core and outer spoke records", jobs, "list triples", choices)



def high():
    # Labels are coordinates. O is ordinary, C center, 4 and 5 are cores.
    # A dash can stand for any nonspoke, even a link slot for a transfer.
    n = ntransfer = 0
    for slots in product("-OC45",repeat=4):
        m = 4 - slots.count("-")
        cores = slots.count("4")+slots.count("5")
        late = cores == 1 and m == 1 + slots.count("C") and m <= 2
        sole = m == 1 and "C" in slots
        protected = bool(cores and not late)
        if late:
            if slots[0] not in "45" or (m == 2 and slots[1] != "C"):
                continue
        elif protected:
            if slots[3] not in "45" or slots[0] == "-" or (m >= 3 and slots[1] == "-"):
                continue
            if "5" in slots and slots[3] != "5":
                continue
            if slots[2] not in "-5" and "5" in slots[:2]:
                continue
        elif sole:
            if slots[1] != "C":
                continue
        else:
            if m and slots[0] == "-" or m >= 2 and slots[1] == "-":
                continue
        if slots[0] == "C" and slots[1] not in "-C":
            continue
        n += 1
        if "5" == slots[1]:
            assert slots[0] != "-" and slots[0] != "C"  # a matching decision
        for move in range(4):
            if move and (slots[0] == "-" or slots[move] != "-" or (move > 1 and not late)):
                continue
            ntransfer += bool(move)
            fin = list(slots)
            fin[0],fin[move] = fin[move],fin[0]
            free_zero = sole or (late and move != 3)
            ordinary_one = fin[1] in "OC4"
            if protected or move == 3:
                assert not free_zero and fin[3] in "45"
            for i, role in enumerate(fin):
                if role == "O":
                    assert not free_zero and (not i or ordinary_one)
                if role == "C":
                    assert ordinary_one and (not free_zero or i == 1)
                if late and role in "45":
                    assert i == move
            if move in (1,2):
                assert slots[1] == "-" or slots[1] == "C"
            if fin[1] == "5":
                assert move == 1 or slots[1] == "5"
    print("spoke patterns",n,"additional transfers",ntransfer)


def frozen():
    # Each record represents all colors at a separate high, followed by
    # its incidence at that low. Add private leaves for the other colors.
    end = (("cesv","c"),("bqdv","q"))
    rows = [end, (("dgut","u"),), (("cqtv","c"),), (("dgse","d"),),
            (("cqtv","c"),), (("dgut","u"),), end]
    def check():
        for i,row in enumerate(rows):
            for s,t in row:
                assert all(x in y for x,y in zip(s,P[i%2])) and t in s
                assert all(t not in h for h,_ in row if h != s)
                if i:
                    assert all(t != y for _,y in rows[i-1])
        masks=[]
        for i in range(1,7):
            blocked = set()
            for j in (i-1,i):
                for star,_ in rows[j]:
                    blocked.update(star)
            for j in (i-2,i+1):
                if 0 <= j < 7:
                    blocked.update(t for _,t in rows[j])
            masks.append(allc-blocked)
        return masks
    masks = check()
    assert all(c in masks[i] for i,c in enumerate("ap..pa") if c != ".")
    assert masks[2]-set("ap") == masks[3]-set("ap") == {"b"}
    rows[1] = (("dgst","s"),)
    word = "apubpa"
    assert all(c in A and c not in word[max(i-2,0):i] for i,(A,c) in enumerate(zip(check(),word)))
    print("frozen b b, repaired",word)


if __name__ == "__main__":
    assert __debug__
    links()
    A, B = scan(0), scan(1)
    compare(A, B, False)
    compare(A, B, True)
    five()
    high()
    frozen()
