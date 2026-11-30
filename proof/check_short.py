"""Check the pair labels, source table, physical allocations and row inequalities
in the standalone proof. A path length is its number of old envy edges.
The source table and four displayed pair labels are read from short-proof.tex.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re
import runpy


folder = Path(__file__).resolve().parent
tex = (folder / "short-proof.tex").read_text(encoding="utf-8")
verify = runpy.run_path(str(folder / "case-audit/check_cases.py"))["verify"]
core = frozenset("xuyvGFp")  # u = alpha, v = beta
ground = core - set("pF")
all_pairs = {frozenset(pair) for pair in combinations(ground, 2)}
h_pairs = all_pairs - {frozenset(p) for p in ("xu", "yv", "xG", "uG", "yG", "vG")}
r_pairs = all_pairs - {frozenset(p) for p in ("xu", "yv", "xv", "uv", "vG", "uy", "yG", "uG")}
assert h_pairs == {frozenset(p) for p in ("xy", "xv", "uy", "uv")}
assert r_pairs == {frozenset(p) for p in ("xy", "xG")}
display = tex.split(r"\label{eq:short-four}", 1)[1].split(r"\end{equation}", 1)[0]
display = display.replace(r"\alpha", "u").replace(r"\beta", "v")
printed_pairs = re.findall(r"\\\{([xu]),([yv])\\\}", display)
assert len(printed_pairs) == 4 and {frozenset(p) for p in printed_pairs} == h_pairs
exits = {(h, r) for h, r in product(h_pairs, r_pairs) if h.isdisjoint(r)}
assert len(exits) == 3

tested = Counter()


def inventory(scenario, blocks, pool="", extra=""):
    found = Counter(name for bundle in [*blocks, pool] for name in bundle)
    assert found == Counter([*core, *extra]), (scenario, found, extra)
    tested[scenario] += 1


for pair in h_pairs:
    triple = ground - pair
    for favourite_c in "vG":
        favourite = "y" if "v" in pair else favourite_c
        assert favourite in triple
        inventory("source favourite (partial)", [pair, "pF", "h", "r", favourite], triple-{favourite}, "hr")
        inventory("source triple", [pair, "pF", "h", "r", triple], extra="hr")
        for deletion in combinations(triple, 2):
            end, = triple - set(deletion)
            inventory("source bound", [pair, "pF", "h", "r"+end, deletion], extra="hr")
            inventory("high exposed source", [pair, "pF", deletion, "z", "h", "r"+end], extra="hrz")
            inventory("middle exposed source", [pair, "pF", deletion, "z"+end, "h", "r"], extra="hrz")
            if favourite in deletion:
                inventory("small exposure restored", [pair, "pF", deletion, "z"+end, "h", "r"], extra="hrz")

for h, r in exits:
    if r == frozenset("yx"):
        assert h == frozenset("uv")
        inventory("disjoint complete", [h, r, "h", "rp", "FG"], extra="hr")
    else:
        assert r == frozenset("xG") and h in {frozenset("uv"), frozenset("uy")}
        inventory("disjoint partial", ["u", r, "r", "y", "h"], "pFv", "hr")

# Crossed H guard reached by c while the other path stays outside R_c.
# The temporary notation d,e in Section 3 is represented by F,G here.
inventory("two-source additional exit", ["uy", "Gx", "Fv"], "p")

# Give all original path owners distinct physical old goods. The three
# path lengths can independently be zero. Check the concatenated transfer
# of s to the old owner of z as well as the exact terminal inventories.
for len_r, len_z, len_h in product(range(4), repeat=3):
    groups = [[root] + [root+str(i+1) for i in range(length)]
              for root, length in zip(("r", "z", "h"), (len_r, len_z, len_h))]
    all_old = sum(groups, [])
    route_r, route_z, route_h = groups
    route = route_r + route_z
    shifted = {pred: [succ] for path in (route, route_h) for pred, succ in zip(path, path[1:])}
    assert shifted[route_r[-1]] == ["z"]
    assert set(shifted) == set(all_old) - {route[-1], route_h[-1]}
    for h, r in exits:
        if r == frozenset("xy"):
            tail = [h, r, "h", "rp", "FG"]
            inventory("all old shifts plus complete exit", [*shifted.values(), *tail], extra=all_old)
        else:
            tail = ["u", r, "r", "y", "h"]
            inventory("all old shifts plus final partial exit", [*shifted.values(), *tail], "pFv", all_old)

# Logical arithmetic in the new parts. The older checker performs exact
# Fourier-Motzkin elimination over positive reals; translated row symbols
# k, U, m denote the core maximum, old floor and source standby floor.
checks = [
    ("a standby", ["h>r", "r>U", "U>=k"], ["h>k", "h>r", "r>k"]),
    ("b standby", ["r>y", "y=k"], ["r>k"]),
    ("c standby", ["h>U", "U>=k", "U>=r"], ["h>k", "h>r"]),
    ("standby covers exposed item", ["z<m", "h>=m", "m>=k"], ["h>z", "h>=k"]),
    ("distinguished source owns exposed pair", ["z>=k"], ["ze>k", "ze>z"]),
    ("distinguished source owns core favourite", ["z<k", "f=k"], ["fe>z", "fe>k"]),
    ("owner of restored singleton", ["z>=U", "U>=k"], ["ze>k", "ze>z"]),
    ("other row with restored singleton", ["V>=z", "V>=U", "U>=k"], ["V>=z", "V>=k"]),
    ("D.4.1 eliminates third case", ["x>y", "p<=E", "k>xuE"], ["k>y", "k>p", "k>x", "k>u", "k>E"]),
    ("D.4.1 guard cannot be a", ["D<=x", "v<u"], ["Dv<xu"]),
    ("two-source excluded endpoint", ["px>U", "xv<=U"], ["p>v"]),
    ("two-source reversal", ["pd>px", "px>U"], ["pd>U"]),
    ("c reached crossed guard", ["d>py", "yv=U"], ["dv>U"]),
    ("later row would prefer yG", ["px<=U", "xG>U", "y>=x"], ["G>p", "yG>U"]),
]
for mate in "yv":
    checks.append(("best pair at t", [mate+"u>="+mate+"x", mate+"u>="+mate+"G"], ["u>=x", "u>=G"]))
arithmetic = sum(verify(label, assumptions, goals) for label, assumptions, goals in checks)

# Extract each source's actual entry from the printed three-row table.
standby = {"a": ["h>r", "r>U", "U>=k"], "b": ["r>y", "y=k"],
           "c": ["h>U", "U>=k", "U>=r"]}
entry_table = tex.split(r"\paragraph{Source assignments.}", 1)[1].split(r"\end{array}", 1)[0]
rows = re.findall(r"^\s*([abc])\s*&\s*([*rh])\s*&\s*([*rh])\s*&\s*([*rh])", entry_table, re.M)
assert len(rows) == 3 and {row[0] for row in rows} == set("abc")
for distinguished, *entries in rows:
    assert sorted(entries) == ["*", "h", "r"]
    for label, entry in zip("abc", entries):
        if label == distinguished:
            assert entry == "*"
        else:
            arithmetic += verify("standby entry at "+label, standby[label], [entry+">=r", entry+">=k"])

labels = re.findall(r"\\label\{([^}]+)\}", tex)
refs = re.findall(r"\\(?:eqref|ref|pageref)\{([^}]+)\}", tex)
assert len(labels) == len(set(labels)) and set(refs) <= set(labels)
assert not re.search(r"\\(?:input|include|includegraphics|externaldocument)\s*\{", tex)
stack = []
for cmd, env in re.findall(r"\\(begin|end)\{([^}]+)\}", tex):
    if cmd == "begin":
        stack.append(env)
    else:
        assert stack.pop() == env, env
assert not stack
print("Audited pair labels:", len(h_pairs), "opposing labels:", len(r_pairs), "disjoint choices:", len(exits))
print("Core and old-good inventories:", sum(tested.values()), dict(tested))
print("Exact linear implications:", arithmetic, "LaTeX labels:", len(labels), "resolved references:", len(refs))
