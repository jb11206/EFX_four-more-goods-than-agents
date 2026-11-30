"""Check case inventories and homogeneous linear implications with exact arithmetic."""

from collections import Counter
from functools import reduce
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
CORE = "xuyvdep"


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def records(filename):
    for line in (HERE / filename).read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            yield [field.strip() for field in line.split("|")]


def inventory(label, blocks, pool, extra):
    blocks = ["".join(block) for block in blocks]
    goods = "".join(blocks) + pool
    require(Counter(goods) == Counter(CORE + extra), f"{label}: wrong inventory {goods}")
    require(all(len(set(block)) == len(block) for block in blocks), f"{label}: repeated good")
    require(len(set(extra)) == len(extra) and set(extra).isdisjoint(CORE),
            f"{label}: expected old goods must be distinct from the core")


def check_inventories():
    counts = Counter()
    for label, blocks, pool, extra in records("inventories.txt"):
        inventory(label, blocks.split(), pool.strip("-"), extra.strip("-"))
        counts[label[0]] += 1
    return counts


def check_variable_inventories():
    """Run the choices of residual good or deletion that vary within a layout."""
    counts = Counter()

    def run(label, blocks, pool="", old=""):
        inventory(label, blocks, pool, old)
        counts[label[0]] += 1

    # In B.4 (equation) and B.25 the higher of the final two goods at c
    # could have either physical name. Check both orders of those goods.
    for ref, fixed in (("B.4", "py"), ("B.25", "px")):
        rest = set(CORE) - set(fixed + "d")
        for pair in combinations(sorted(rest), 2):
            for high, low in permutations(sorted(rest - set(pair))):
                run(ref, [fixed, pair, "d"+high, "r"+low], old="r")
    for g0, g1, g2 in permutations("uve"):
        run("B.40", ["px", "y"+g0, "d"+g1], g2)
    for pair in combinations("uvye", 2):
        for chosen, other in permutations(sorted(set("uvye") - set(pair))):
            run("B.46", [pair, "px", "d"+chosen], other)
    for pair in combinations("xuve", 2):
        for assigned, free in permutations(sorted(set("xuve") - set(pair))):
            run("D.3", ["py", "d"+assigned, pair], free)
        run("D.17", ["py", "d", pair], "".join(sorted(set("xuve")-set(pair))))
    for pair in combinations("xuv", 2):
        tail, = set("xuv") - set(pair)
        run("D.16", ["py", pair, "de"], tail)
        run("D.21", ["h"+tail, "pd", "ye", pair], old="h")
        run("D.27", ["h"+tail, "py", "de", pair], old="h")
        run("D.28", ["py", pair, "h", "de"], tail, "h")
    for pair in combinations("ude", 2):
        tail, = set("ude") - set(pair)
        run("D.42", ["py", "xv", pair], tail)
        run("D.49", [pair, "py", "h"+tail, "xv"], old="h")
        run("D.73", [pair, "py", "h"+tail, "xv"], old="h")
    for f, t, r in permutations("ude"):
        run("D.50", ["p"+f, "y"+t, "h"+r, "xv"], old="h")
    for pair in combinations("uye", 2):
        tail, = set("uye") - set(pair)
        run("E.13", ["pd", "xv", pair], tail)
        run("E.33", [pair, "pd", "xv", "t"+tail, "r", "h"], old="hrt")
        run("E.33", [pair, "pd", "xv", "r", "t"+tail, "h"], old="hrt")
        run("E.33", [pair, "pd", "xv", "t", "r"+tail, "h"], old="hrt")
        run("E.36", ["pd", "xv", pair, "h", "r"+tail, "t"], old="hrt")
    for supported in ("yu", "ye"):
        rest = set(CORE) - set("pd"+supported)
        for pair in combinations(sorted(rest), 2):
            g, = rest - set(pair)
            run("E.37", [pair, "r", "h"+g, "pd", supported], old="hr")
            run("E.39", ["h", "r"+g, pair, "pd", supported], old="hr")
            for exposed, entry in (("z", "h"), ("h", "z")):
                run("E.54-55", ["pd", supported, pair, exposed, "r"+g, entry], old="hrz")
    for pair in combinations("dyu", 2):
        w, = set("dyu") - set(pair)
        run("E.76", ["h", "t"+w, pair, "px", "ev"], old="ht")
    return counts


def parse(comparison):
    match = re.fullmatch(r"([A-Za-z0-9]+)(>=|<=|>|<|=)([A-Za-z0-9]+)", comparison)
    require(match is not None, f"Unrecognised comparison {comparison}")
    left, op, right = match.groups()
    if op.startswith("<"):
        left, right = right, left
    return left, right, op in ("<", ">"), op == "="


def negate(comparison):
    match = re.fullmatch(r"([A-Za-z0-9]+)(>=|<=|>|<)([A-Za-z0-9]+)", comparison)
    require(match is not None, f"Split equality conclusions into two inequalities: {comparison}")
    left, op, right = match.groups()
    return left + {">": "<=", "<": ">=", ">=": "<", "<=": ">"}[op] + right


def feasible(comparisons):
    """Exact Fourier–Motzkin elimination. All named quantities are positive.

    A row (c, strict) denotes c.x >= 0 or c.x > 0. Opposite coefficients
    are eliminated with positive integer multipliers. The new bound is
    strict when either input is strict. A constant row 0 > 0 is impossible.
    """
    parsed = list(map(parse, comparisons))
    names = sorted({ch for left, right, _, _ in parsed for ch in left + right if ch != "0"})
    rows = {}

    def insert(target, coefficients, strict):
        divisor = reduce(gcd, map(abs, coefficients), 0)
        if divisor == 0:
            return not strict
        key = tuple(c // divisor for c in coefficients)
        target[key] = target.get(key, False) or strict
        return True

    for name in names:
        insert(rows, [int(c == name) for c in names], True)
    for left, right, strict, equality in parsed:
        vector = [left.count(c) - right.count(c) for c in names]
        if not insert(rows, vector, strict):
            return False
        if equality and not insert(rows, [-v for v in vector], False):
            return False
    while rows:
        dimensions = len(next(iter(rows)))
        # Choose the variable that produces the fewest pairs of bounds.
        def cost(k):
            return sum(x[k] > 0 for x in rows) * sum(x[k] < 0 for x in rows)
        k = min(range(dimensions), key=cost)
        pos, neg, reduced = [], [], {}
        for vector, strict in rows.items():
            coefficient = vector[k]
            short = vector[:k] + vector[k + 1:]
            if coefficient > 0:
                pos.append((coefficient, short, strict))
            elif coefficient < 0:
                neg.append((coefficient, short, strict))
            else:
                reduced[short] = strict
        for a, lo, s in pos:
            for b, hi, t in neg:
                result = [a*y - b*x for x, y in zip(lo, hi)]
                if not insert(reduced, result, s or t):
                    return False
        rows = reduced
    return True


def verify(label, assumptions, goals):
    require(feasible(assumptions), f"{label}: inconsistent premises")
    for goal in goals:
        require(not feasible(assumptions + [negate(goal)]), f"{label}: unsupported {goal}")
    return len(goals)


def check_arithmetic():
    counts = Counter()
    for label, assumptions, conclusions in records("row-checks.txt"):
        counts[label[0]] += verify(label, assumptions.split(), conclusions.split())
    return counts


def check_menu():
    # For arbitrary disjoint positive bundles T (triple), P and C (pairs),
    # "reject" means an actual foreign deletion exceeds the proposed bundle.
    t, p, c = "xuv", "py", "de"
    def tails(block):
        return [block[:i] + block[i+1:] for i in range(len(block))]
    def rejects(own, first, second):
        return [tail + ">" + own for tail in tails(first) + tails(second)]
    branches = valid = 0
    for r_t in rejects(t, p, c):
        for r_p in rejects(p, t, c):
            branches += 1
            facts = ["d>e", r_t, r_p]
            if not feasible(facts):
                continue
            valid += 1
            verify("B.1 common favourite", facts, ["d>xuv", "d>py"])
    require(valid > 0, "Empty menu test")
    return branches, valid


def check_marked_incidence():
    edges = list(permutations("abc", 2))
    kinds = Counter()
    for (a, b), (c, d) in combinations(edges, 2):
        if a == d and b == c:
            kind = "reverse"
        elif a == c:
            kind = "common tail"
        elif b == d:
            kind = "common head"
        else:
            require(b == c or a == d, "Missed edge incidence")
            kind = "successive"
        kinds[kind] += 1
    require(kinds == {"reverse": 3, "common tail": 3, "common head": 3, "successive": 6},
            f"Incorrect incidence classification: {kinds}")
    return sum(kinds.values())


def check_cut_restoration():
    """Exercise D.4.1 with all simple path choices on two disjoint small sets."""
    inside = ("i1", "i2", "i3", "i4")
    outside = ("j1", "j2", "j3")
    old = {i: ("old-"+i,) for i in inside + outside}
    rows = {"a", "b", "c", *old}
    ground = Counter([*CORE, *(g for block in old.values() for g in block)])
    count = 0
    for width in range(len(outside) + 1):
        for suffix in permutations(outside, width):
            anchor_path = ("a",) + suffix
            before = dict(old)
            for prev, nxt in zip(anchor_path, anchor_path[1:]):
                before[prev] = old[nxt]
            before[anchor_path[-1]] = tuple("py")
            before["c"] = tuple("de")
            require(set(before) == rows - {"b"}, "Initial cut vacancy")
            initial = Counter(g for block in before.values() for g in block)
            require(initial + Counter("xuv") == ground, "Initial matching and free set")
            for length in range(len(inside) + 1):
                for order in permutations(inside, length):
                    path = ("b",) + order
                    after = dict(before)
                    for prev, nxt in zip(path, path[1:]):
                        after[prev] = before[nxt]
                    after[path[-1]] = tuple("vd")
                    for j in outside:
                        after[j] = old[j]
                    after["a"], after["c"] = tuple("xue"), tuple("py")
                    require(set(after) == rows, "A restored agent lacks an assignment")
                    require(Counter(g for block in after.values() for g in block) == ground,
                            "D.4 restoration duplicates or omits a good")
                    count += 1
    return count


def check_three_vacancies():
    """Exhaust both reference matchings up to renaming the old goods in the first."""
    count = 0
    for n in range(3, 8):
        # Fix s=0, o=1 and k=2. Relabel goods by their owner under sigma.
        goods = tuple(range(3, n))
        sigma = {g: g for g in goods}  # row -> old good
        for t in range(1, n):
            available = [row for row in range(1, n) if row != t]
            for owners in permutations(available, len(goods)):
                nu_owner = dict(zip(goods, owners))  # good -> owner under nu
                matched = dict(sigma)
                if t in matched:
                    released = matched.pop(t)
                    seen = set()
                    while True:
                        require(released not in seen, "Alternating component cycled")
                        seen.add(released)
                        row = nu_owner[released]
                        previous = matched.get(row)
                        matched[row] = released
                        if previous is None:
                            break
                        released = previous
                vacancies = set(range(n)) - set(matched)
                require(any(vacancies == {0, t, last} and last != t for last in (1, 2)),
                        "Wrong vacancies in combined matching")
                require(Counter(matched.values()) == Counter(goods), "Wrong old-good set")
                require(all(sigma.get(row) == g or nu_owner[g] == row for row, g in matched.items()),
                        "Matching used an edge from neither reference")
                count += 1
    return count


def check_coverage():
    tex = (HERE.parent / "EFX_EXCESS_FOUR_MANUSCRIPT.tex").read_text(encoding="utf-8")
    # Numbering is per section. Count numbered rows, including labelled
    # rows of align, without treating an unnumbered display as an equation.
    chapters = re.split(r"(?m)^\\section\{", tex.split(r"\appendix", 1)[1])
    result = {}
    for letter, index in (("B", 2), ("D", 4), ("E", 5)):
        labels = re.findall(r"\\label\{(eq:[^}]+)\}", chapters[index])
        doc = (HERE / f"appendix-{letter}.md").read_text(encoding="utf-8")
        # Only the reference column and bold case captions identify coverage.
        # An incidental citation in another case or a subsection heading
        # cannot stand in for the case that explains a given equation.
        captions = re.findall(
            r"(?m)^(?:(?:\*|\d+\.) )?\*\*([^*\n]+)\*\*|^\| ([BDE]\.\d+[^|\n]*) \|", doc
        )
        pattern = rf"\b{letter}\.(\d+)(?:[–-]{letter}\.(\d+))?"
        covered = set()
        for bold, column in captions:
            for first, last in re.findall(pattern, bold or column):
                covered.update(range(int(first), int(last or first) + 1))
        require(covered == set(range(1, len(labels)+1)),
                f"{letter}: ledger numbering does not match the source")
        result[letter] = len(labels)
    return result


def main():
    require(feasible(["x>=y", "x<=y"]), "Sanity check on weak equality")
    require(not feasible(["xy>de", "de>=xy"]), "Sanity check on strictness")
    require(feasible(["x>y", "uu>x"]), "Sanity check on multiplicity")
    coverage = check_coverage()
    inv = check_inventories()
    variable = check_variable_inventories()
    arithmetic = check_arithmetic()
    branches, valid = check_menu()
    print("Appendix  Equations in notes  Inventory rows  Variable instances  Linear conclusions")
    for letter in "BDE":
        print(f"{letter:>8}{coverage[letter]:>20}{inv[letter]:>16}"
              f"{variable[letter]:>20}{arithmetic[letter]:>20}")
    print(f"{branches} menu rejection branches ({valid} feasible), "
          f"{check_marked_incidence()} marked-edge incidences")
    print(f"{check_cut_restoration()} cut restorations, "
          f"{check_three_vacancies()} reference-matching cases")


if __name__ == "__main__":
    main()
