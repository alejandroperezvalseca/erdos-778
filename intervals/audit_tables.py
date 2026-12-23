"""Independent finite sanity check of the data in the Lean sources.

Run from the extracted project as python3 audit_tables.py. This program
needs only the Python standard library. The passage to arbitrarily many
columns and the game-theoretic implications are proved separately in Lean.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re
import sys


def require(condition, info):
    if not condition:
        raise ValueError(info)


def read_templates(folder):
    text = (folder / "Atlas.lean").read_text(encoding="utf-8")
    shapes = []
    for label, body in re.findall(r"^def shape(\d+) : Tile := ⟨(.*)⟩$", text, re.M):
        require(int(label) == len(shapes), label)
        n, marks, edges, red = literal_eval(body.replace("true", "True").replace("false", "False"))
        require(2 <= n and all(0 <= i < n for i in marks), label)
        require(all(0 <= x < y < n for x, y in edges), label)
        require(len(set(edges)) == len(edges) < 21, label)
        require(len(marks) == len(edges) + int(not red), label)
        shapes.append((n, Counter(marks), set(edges), red))
    require(len(shapes) == 32, "template count")
    require((2, Counter([0]), set(), False) in shapes, "terminal position")
    return shapes


def grow(shape, repeats=1):
    n, p, edges, red = shape
    for _ in range(repeats):
        p = p + Counter([0, 1, n, n+1])
        edges = edges | set(product((0, 1), (n, n+1)))
        n += 2
    return n, p, edges, red


def transversals(order):
    """The first edge goes to the player to move. A last singleton is conceded."""
    require(order, "empty line")
    return product(*(order[i:i+2] for i in range(1, len(order), 2)))


def play_fan(first, branches, free):
    replies = [edge for edge, _ in branches]
    require(branches and sorted([first, *replies]) == sorted(free), "coverage of replies")
    for attack, order in branches:
        require(sorted([attack, *order]) == sorted(replies), "bad continuation")
        for rest in transversals(order):
            yield (attack, *rest)


def verify_identification(spec, position, shapes, reserve):
    n, marks, free, red = position
    _, dest, extra, names = spec.split()
    names = literal_eval(names)
    m, q, edges, turn = grow(shapes[int(dest)], int(extra))
    require(m <= n and turn == red, "template size or turn")
    require(sorted(names) == list(range(n)), "not a permutation")
    require(not reserve or set(names[:2]) == {0, 1}, "unmatched attachment rows")
    require(Counter(names[i] for i in q.elements()) == marks, "credit mismatch")
    image = {tuple(sorted((names[i], names[j]))) for i, j in edges}
    require(image == free, "edge mismatch")


def degree(edges):
    return Counter(i for e in edges for i in e)


def verify_strategy(spec, position, stats):
    n, marks, free, red = position
    if spec.startswith(".stop (Plan.fixed "):
        order = literal_eval(spec[len(".stop (Plan.fixed "):-1])
        require(sorted(order) == sorted(free), "bad pairing")
        outcomes = transversals(order)
        stats["fixed"] += 1
    else:
        require(spec.startswith(".stop (Plan.fan "), "unknown strategy")
        first, branches = spec[len(".stop (Plan.fan "):-1].split(" ", 1)
        outcomes = play_fan(literal_eval(first), literal_eval(branches), free)
        stats["fan"] += 1
    for attack in outcomes:
        # Compute x directly from blue's final moves, regardless of whose turn it is.
        blue = attack if red else free.difference(attack)
        d = degree(blue)
        xs = [marks[i] - d[i] for i in range(n)] + [0]
        if red:
            require(max(xs) >= 2 and max(xs) + min(xs) >= 1, "red bound")
        else:
            require(min(xs) <= -1 and max(xs) + min(xs) <= 0, "blue bound")
        stats["transversals"] += 1


def audit_rows(folder):
    shapes = read_templates(folder)
    seen, stats = set(), Counter()
    pattern = r"private def row(\d+)([ab]) : List Answer :=\s*\[(.*?)\]\n\n"
    for file in sorted(folder.glob("Rows*.lean")):
        for index, variant, rows in re.findall(pattern, file.read_text(encoding="utf-8"), re.S):
            key = int(index), variant
            require(key not in seen, key)
            seen.add(key)
            reserve = variant == "b"
            n, p, edges, red = grow(shapes[int(index)], int(reserve))
            options = [e for e in combinations(range(n+2), 2) if e not in edges]
            answers = [s.strip().rstrip(",") for s in rows.splitlines()]
            require(len(answers) == len(options), (key, "row length"))
            for edge, answer in zip(options, answers):
                previous = n+2, (p + Counter(edge) if red else p), edges | {edge}, not red
                try:
                    if answer.startswith(".keep "):
                        verify_identification(answer, previous, shapes, reserve)
                        stats["keep"] += 1
                    else:
                        verify_strategy(answer, previous, stats)
                except (ValueError, SyntaxError, IndexError) as err:
                    raise ValueError((key, edge, str(err))) from err
    require(seen == set(product(range(32), "ab")), "incomplete rows")
    require((stats["keep"], stats["fixed"], stats["fan"]) == (151, 963, 4), stats)
    print(f"32 templates, {len(seen)} rows, {stats['keep']} identifications, "
          f"{stats['fixed']} fixed plans, {stats['fan']} adaptive plans, "
          f"{stats['transversals']} strategy transversals.")


def audit_six(folder):
    text = (folder / "Endpoint.lean").read_text(encoding="utf-8")
    first, body = re.search(r"def defense : Plan := \.fan (\(\d,\d\))\s+(\[.*?\])\n\n", text, re.S).groups()
    free = set(combinations(range(6), 2)) - {(0, 1)}
    count = 0
    for attack in play_fan(literal_eval(first), literal_eval(body), free):
        red = degree(((0, 1), *attack))
        blue = degree(free.difference(attack))
        require(max(red.values()) <= max(blue.values()), "Alice wins on six vertices")
        count += 1
    require(count == 416, "coverage on six vertices")
    print(f"K6 checked on {count} transversals after the first red edge.")


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 audit_tables.py [project-directory]")
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent
    folder = root / "Star" / "Gap"
    audit_rows(folder)
    audit_six(folder)


if __name__ == "__main__":
    main()
