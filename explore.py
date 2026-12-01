#!/usr/bin/env python3
"""Exact finite exploration for stability degeneracy. No random search is reported as proof.

Requires networkx. Outputs computation.json and explicit graph6 witnesses.
"""
from itertools import combinations
from pathlib import Path
import json
import networkx as nx


def masks(g):
    g = nx.convert_node_labels_to_integers(g)
    return [sum(1 << w for w in g[v]) for v in g]


def independent_number(adj, allowed):
    if not allowed:
        return 0
    v = (allowed & -allowed).bit_length() - 1
    rest = allowed & ~(1 << v)
    return max(independent_number(adj, rest),
               1 + independent_number(adj, rest & ~adj[v]))


def local_min(g):
    adj = masks(g)
    return min((independent_number(adj, s) for s in adj), default=None)


def induced_biclique(g, t):
    """Independent left side, followed by independent common neighbours."""
    adj = masks(g)
    n = len(adj)
    for left in combinations(range(n), t):
        lm = sum(1 << v for v in left)
        if any(adj[v] & lm for v in left):
            continue
        common = (1 << n) - 1
        for v in left:
            common &= adj[v]
        if independent_number(adj, common) >= t:
            return True
    return False


def is_proper_clique_subdivision(h, t):
    """Recognize the entire graph, including all lengthened paths."""
    n = len(h)
    if t == 1:
        return n == 1
    if t == 2:
        return n >= 3 and nx.is_tree(h) and max(dict(h.degree()).values()) <= 2
    if t == 3:
        return n >= 6 and nx.is_connected(h) and all(d == 2 for _, d in h.degree())
    if n < t * (t + 1) // 2 or not nx.is_connected(h):
        return False
    branches = {v for v, d in h.degree() if d == t - 1}
    if len(branches) != t or any(d not in (2, t - 1) for _, d in h.degree()):
        return False
    if any(v in branches for u in branches for v in h[u]):
        return False
    paths = set()
    visited = set()
    for start in branches:
        for first in h[start]:
            prev, cur = start, first
            inner = set()
            while cur not in branches:
                if cur in inner:
                    return False
                inner.add(cur)
                nxt = [v for v in h[cur] if v != prev]
                if len(nxt) != 1:
                    return False
                prev, cur = cur, nxt[0]
            if cur == start:
                return False
            key = frozenset((start, cur))
            # Every path is seen from its two ends. Reject parallel paths.
            if inner & visited:
                if not inner <= visited:
                    return False
            else:
                if key in paths:
                    return False
                paths.add(key)
                visited |= inner
    return len(paths) == t * (t - 1) // 2 and len(visited) == n - t


def induced_subdivision(g, t):
    k0 = t * (t + 1) // 2
    for k in range(k0, len(g) + 1):
        for subset in combinations(g.nodes, k):
            if is_proper_clique_subdivision(g.subgraph(subset), t):
                return True
    return False


def admissible(g, t):
    return bool(len(g)) and not induced_biclique(g, t) and not induced_subdivision(g, t)


def cycle_blowup(sizes):
    g = nx.Graph()
    parts = []
    for size in sizes:
        part = list(range(len(g), len(g) + size))
        g.add_nodes_from(part)
        parts.append(part)
    for i in range(5):
        g.add_edges_from((v, w) for v in parts[i] for w in parts[(i + 1) % 5])
    return g


def main():
    atlas = [g for g in nx.graph_atlas_g() if len(g)]
    result = {'scope': 'All unlabeled nonempty simple graphs of order at most 7 (NetworkX atlas)',
              'atlas_total': len(atlas), 'atlas': {}, 'examples': {}}
    for t in (1, 2, 3, 4):
        rows = []
        for n in range(1, 8):
            gs = [g for g in atlas if len(g) == n and admissible(g, t)]
            best = max((local_min(g) for g in gs), default=None)
            witness = next((nx.to_graph6_bytes(g, header=False).decode().strip()
                            for g in gs if local_min(g) == best), None)
            rows.append({'n': n, 'admissible': len(gs), 'maximum_local_min': best,
                         'witness_graph6': witness})
        result['atlas'][str(t)] = rows
    examples = {
        'C5_blowup_11222': (cycle_blowup([1, 1, 2, 2, 2]), 3),
        'C5_blowup_22222': (cycle_blowup([2] * 5), 3),
        'C5_blowup_33333': (cycle_blowup([3] * 5), 4),
        'star_20': (nx.star_graph(20), 3),
        'clique_20': (nx.complete_graph(20), 3),
    }
    for name, (g, t) in examples.items():
        result['examples'][name] = {
            'n': len(g), 't': t, 'admissible': admissible(g, t),
            'local_min': local_min(g),
            'local_max': max(independent_number(masks(g), s) for s in masks(g)),
            'minimum_degree': min(dict(g.degree()).values()),
            'graph6': nx.to_graph6_bytes(g, header=False).decode().strip(),
        }
        assert result['examples'][name]['admissible']
    Path('computation.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
