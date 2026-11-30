"""Exhaust three-row capture and check longer paths on constructed profiles."""

from itertools import permutations, product


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def check_capture(values, selected, guard):
    # The ordinary singleton blocks come first, followed by P, then D.
    rows = range(len(selected))
    pair, deletion = len(selected) - 1, len(selected)
    holder = selected.index(pair)
    current = tuple(values[i][block] for i, block in enumerate(selected))
    edges = [
        [j for j, block in enumerate(selected) if values[i][block] > current[i]]
        for i in rows
    ]
    sources = [i for i in rows if all(i not in targets for targets in edges)]
    stack = [(i,) for i in sources]
    captures = []
    while stack:
        path = stack.pop()
        tail = path[-1]
        if tail == guard:
            require(holder not in path, "The P holder reaches a guard")
            z = selected[path[0]]
            require(z < pair, "A source exposed a pair")
            require(all(current[i] >= values[i][z] for i in rows),
                    "A selected row envies the exposed singleton")
            after = list(selected)
            for left, right in zip(path, path[1:]):
                after[left] = selected[right]
            after[guard] = deletion
            require(set(after) == set(range(deletion + 1)) - {z}, "Incorrect inventory")
            require(after[holder] == pair, "The P holder changed")
            require(all(values[i][after[i]] >= current[i] for i in rows),
                    "A selected utility fell")
            require(all(values[i][after[i]] > current[i] for i in path),
                    "A path vertex failed to improve")
            captures.append(len(path) - 1)
        for successor in edges[tail]:
            require(successor not in path, "The selected envy graph has a cycle")
            stack.append(path + (successor,))
    require(captures, "No source reaches the guard")
    return captures


def check_long_path(n):
    # In the initial matching row i holds block i. Singleton holders
    # strictly envy only the next singleton, and the last prefers D.
    # The pair holder ranks P first. Every ranking is strict.
    guard, pair, deletion = n - 2, n - 1, n
    selected = tuple(range(n))
    values = []
    for i in selected:
        row = list(range(n + 1))
        row[i] = n + 1
        if i < pair:
            row[deletion if i == guard else i + 1] = n + 2
        values.append(row)
    for variable_pair in (pair, deletion):
        for assignment in permutations((*range(pair), variable_pair)):
            if assignment == selected:
                continue
            require(any(values[i][b] < values[i][i] for i, b in enumerate(assignment)),
                    "Constructed chain matching is dominated")
    require(check_capture(values, selected, guard) == [n - 2], "Constructed chain length")


def main():
    choices = list(permutations((0, 1, 2))) + list(permutations((0, 1, 3)))
    rankings = list(permutations(range(1, 5)))
    profiles = candidates = guards = 0
    lengths = set()
    for values in product(rankings, repeat=3):
        profiles += 1
        utilities = [tuple(values[i][b] for i, b in enumerate(allocation))
                     for allocation in choices]
        for chosen, selected in enumerate(choices[:6]):
            current = utilities[chosen]
            dominated = any(other != current and all(x >= y for x, y in zip(other, current))
                            for other in utilities)
            if dominated:
                continue
            candidates += 1
            for guard in range(3):
                if values[guard][3] > current[guard]:
                    guards += 1
                    lengths.update(check_capture(values, selected, guard))
    require(profiles == 24**3 and lengths == {0, 1}, "Unexpected case coverage")
    print(f"{profiles:,} strict ranking profiles")
    print(f"{candidates:,} Pareto-undominated assignments using P")
    print(f"{guards:,} guard cases checked, including paths of lengths 0 and 1")
    for size in range(4, 8):
        check_long_path(size)
    print("Constructed four- through seven-row cases checked at path lengths 2 through 5")


if __name__ == "__main__":
    main()
