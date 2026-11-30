"""Check the cross-references and the finite tables of Appendices F.1--F.3."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import re


SOURCE = Path(__file__).with_name("EFX_EXCESS_FOUR_MANUSCRIPT.tex")
L = frozenset(("x", "alpha", "y", "beta", "G"))
D0 = frozenset(("p", "F"))


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def table(tex, label):
    start = r"\begin{equation}\label{eq:" + label + "}"
    body = tex.split(start, 1)[1].split(r"\end{array}", 1)[0]
    data = body.split(r"\hline", 1)[1]
    return [tuple(cell.strip().rstrip(".") for cell in row.split("&"))
            for row in data.split(r"\\") if row.strip()]


def goods(cell):
    clean = cell.replace("\\", "").strip("{} ")
    return frozenset(part.strip() for part in clean.split(","))


def check_references(tex):
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    refs = re.findall(r"\\(?:ref|eqref|pageref)\{([^}]+)\}", tex)
    missing = set(refs) - set(labels)
    require(len(labels) == len(set(labels)), "Duplicate label")
    require(not missing, f"Unresolved references: {missing}")
    cited = {key.strip() for group in re.findall(r"\\cite\{([^}]+)\}", tex)
             for key in group.split(",")}
    items = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    require(len(items) == len(set(items)) and cited == set(items),
            "Bibliography and citations differ")
    results = re.findall(
        r"\\begin\{(?:theorem|proposition|lemma|corollary)\}\[[^\]]+\]\s*\\label\{([^}]+)\}", tex)
    directory = tex.split(r"\section*{Statement and proof directory}", 1)[1]
    entries = re.findall(r"^\\ref\{([^}]+)\} &", directory, flags=re.M)
    envs = re.findall(r"\\begin\{(?:theorem|proposition|lemma|corollary)\}", tex)
    require(results and len(results) == len(envs) and Counter(results) == Counter(entries),
            "Result directory and numbered statements differ")
    print(f"{len(results)} results indexed, {len(labels)} distinct labels, "
          f"{len(refs)} resolved references, {len(items)} bibliography entries")


def check_complements(tex):
    # Of ten pairs in L, the two old source pairs and the two no-switch
    # pairs are ruled out by Lemmas 15.1--15.2.
    excluded = [("x", "alpha"), ("y", "beta"), ("x", "G"), ("alpha", "G")]
    labels = {frozenset(p) for p in combinations(L, 2)} - set(map(frozenset, excluded))
    rows = table(tex, "six-complement-source-table")
    require(Counter(goods(row[0]) for row in rows) == Counter(labels), "Pair label list")
    for pair, triple, g_source, beta_source in rows:
        p, t = goods(pair), goods(triple)
        require(t == L - p, f"Wrong complement of {p}")
        for favourite, recipient in (("G", g_source), ("beta", beta_source)):
            if "y" in t:
                expected = "b"
            elif favourite in t:
                expected = "c"
            else:
                require({"x", "alpha"} <= t, "Fallback needs A in the triple")
                expected = "a"
            require(recipient == expected, "Source assignment")
    return labels


def check_fixed_holder(labels):
    # Each premise is (positive side, negative side, strict).
    bounds = {
        "pFG": (["p"], ["F", "G"], True), "Fy": (["F"], ["y"], True),
        "Fa": (["F"], ["alpha"], True), "Fx": (["F"], ["x"], True),
        "pxa": (["p"], ["x", "alpha"], True), "pxb": (["p"], ["x", "beta"], True),
        "pab": (["p"], ["alpha", "beta"], True), "FG": (["F"], ["G"], False),
    }
    certificates = {
        ("y", "alpha", "G"): ("pFG", "Fy", "Fa"),
        ("y", "x", "G"): ("pFG", "Fy", "Fx"),
        ("x", "y", "alpha"): ("pxa", "Fy"),
        ("alpha", "beta", "G"): ("pab", "FG"),
        ("x", "beta", "G"): ("pxb", "FG"),
        ("x", "alpha", "beta"): ("pxb", "Fa"),
    }
    require({L - p for p in labels} == set(map(frozenset, certificates)), "Missing certificate")
    for triple, keys in certificates.items():
        total = Counter()
        for key in keys:
            pos, neg, _ = bounds[key]
            total.update(pos)
            total.subtract(neg)
        target = Counter(D0)
        target.subtract(triple)
        require(total == target and any(bounds[key][2] for key in keys),
                f"Invalid strict linear certificate for {triple}")


def check_inventory(blocks, ground):
    counts = Counter(g for block in blocks for g in block)
    require(counts == Counter(ground), f"Repeated or missing good: {counts} versus {ground}")


def singleton(g):
    return frozenset([g])


def check_observers(blocks, tested, kind):
    """Prove each nonempty deletion comparison by containment or a stated bound."""
    source_blocks = dict(zip("abc", map(frozenset, blocks[-3:])))
    tails = {singleton(g) for block in blocks if len(block) == 2 for g in block}
    require(all(1 <= len(block) <= 2 for block in blocks), "Unexpected bundle size")
    h, r, z = map(singleton, ("h", "r", "z"))
    for observer in ("a", "b", "c", "ordinary"):
        # Each edge points from a quantity to a weak lower bound on it,
        # within the valuation of this observer. The ordinary row also
        # covers the fixed holder whenever the covered-z exit is invoked.
        edges = {("old", "core"), ("current", "old")}
        edges.update(("core", singleton(g)) for g in L | D0)
        edges.update((frozenset(b), singleton(g)) for b in blocks for g in b)
        entry_bounds = {
            "a": {(h, r), (r, "old")}, "b": {("old", r), (r, "core")},
            "c": {(h, "old"), ("old", r)}, "ordinary": {("old", r), ("old", h)},
        }
        edges.update(entry_bounds[observer])
        if kind == "low":
            upper = {"a": r, "b": r, "c": "old", "ordinary": "current"}
            edges.add((upper[observer], z))
        if observer == tested:
            actual = source_blocks[tested]
            if kind == "low" or tested == "c":
                edges.add((actual, "core"))
            if kind != "low":
                edges.add((actual, r))
        known = {source_blocks.get(observer, "current")}
        while True:
            more = {low for high, low in edges if high in known} - known
            if not more:
                break
            known.update(more)
        require(tails <= known, f"{observer} misses {tails - known} in {kind} test at {tested}")


def check_source_tests(tex, labels):
    names = ("family-three-source-tests", "free-old-high-source-table", "free-old-base-source-table")
    kinds = dict(zip(names, ("family", "high", "low")))
    tables = {name: table(tex, name) for name in names}
    checks = Counter()
    for name, rows in tables.items():
        require(len(rows) == 3, f"Expected one test per source in {name}")
        tested = [re.search(r"v_([abc])\(", row[0]).group(1) for row in rows]
        require(set(tested) == set("abc"), f"Missing source in {name}")
        for row, test in zip(rows, tested):
            fixed = list(map(goods, row[1:]))
            recipient = fixed["abc".index(test)]
            if name == names[0]:
                expected = {"E"}
            elif name == names[1]:
                expected = {"z"}
            else:
                expected = {"z", "e"}
            require(recipient == expected, f"Tested source does not receive {expected}")
            lhs = {"family": "E", "high": "z", "low": r"\{z,e\}"}[kinds[name]]
            rhs = rf"v_{test}(r)" if test != "c" else r"\max\{\kappa_c,v_c(r)\}"
            if kinds[name] == "low":
                rhs = rf"\kappa_{test}"
            formula = rf"v_{test}({lhs})\geq{rhs}"
            require("".join(row[0].split()) == formula, f"Source test changed: {row[0]}")
            for p in labels:
                for deletion in combinations(L - p, 2):
                    d = frozenset(deletion)
                    e, = L - p - d
                    blocks = [D0, p]
                    ground = L | D0 | {"h", "r"}
                    if name != names[0]:
                        blocks.append(d)
                        ground = ground | {"z"}
                    for block in fixed:
                        expanded = set()
                        for token in block:
                            if token == "E":
                                expanded.update(d)
                            else:
                                expanded.add(e if token in ("e", "w") else token)
                        blocks.append(expanded)
                    check_inventory(blocks, ground)
                    check_observers(blocks, test, kinds[name])
                    checks[name] += 1
    return sum(checks.values())


def check_exposure(tex, labels):
    r_pairs = {frozenset(("y", "x")), frozenset(("x", "G"))}
    possible = {(r, h, L - r - h) for r in r_pairs for h in labels if r.isdisjoint(h)}
    full = [(goods(r), goods(h), goods(e)) for r, h, e, _ in table(tex, "exposure-full-disjoint-table")]
    require(Counter(full) == Counter(possible), "Full disjoint-pair table")
    # F.3 constructs the exits for beta/alpha. Lemma 14.6 is the later
    # exclusion of an h-supported beta/G. Enumerate before and after both.
    h_exit = frozenset(("beta", "alpha"))
    after_exits = {row for row in possible if row[1] != h_exit}
    surviving = [(goods(r), goods(h), goods(e)) for h, r, e, _ in table(tex, "two-exposure-patterns")]
    require(Counter(surviving) == Counter(after_exits), "Two surviving patterns")
    final = {row for row in after_exits if row[1] != frozenset(("beta", "G"))}
    expected = (frozenset(("x", "G")), frozenset(("y", "alpha")), frozenset(("beta",)))
    require(final == {expected}, "Final orientation or remaining good")
    return len(full), len(surviving), len(final)


def main():
    tex = SOURCE.read_text(encoding="utf-8")
    check_references(tex)
    labels = check_complements(tex)
    check_fixed_holder(labels)
    count = check_source_tests(tex, labels)
    full, intermediate, final = check_exposure(tex, labels)
    print(f"{len(labels)} complements, {2 * len(labels)} source placements, "
          f"{len(labels)} strict fixed-holder inequalities")
    print(f"{count} source-test inventories and {4 * count} observer checks")
    print(f"{full} disjoint pair patterns, {intermediate} after the F.3 exits, "
          f"{final} after the source swap")


if __name__ == "__main__":
    main()
