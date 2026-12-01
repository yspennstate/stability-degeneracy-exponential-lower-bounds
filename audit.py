#!/usr/bin/env python3
"""Independent audit: isomorphism, exact arithmetic, and probability bounds.

This intentionally does not reuse explore.py's subdivision recognizer for its
independent oracle. Finite checks supplement the symbolic proofs in the manuscript.
"""
from itertools import combinations, product
from math import comb, exp, log, isqrt
from decimal import Decimal, localcontext
from pathlib import Path
import json
import random
import networkx as nx
import explore


def iso_induced(g, h):
    return nx.algorithms.isomorphism.GraphMatcher(g, h).subgraph_is_isomorphic()


def slow_biclique(g, t):
    return iso_induced(g, nx.complete_bipartite_graph(t, t))


def slow_subdivision_small(g, t):
    if t == 1:
        return len(g) > 0
    if t == 2:
        return iso_induced(g, nx.path_graph(3))
    if t == 3:
        return any(iso_induced(g, nx.cycle_graph(k)) for k in range(6, len(g) + 1))
    assert len(g) < t * (t + 1) // 2
    return False


def make_model(t, inner_counts):
    g = nx.empty_graph(t)
    for (a, b), count in zip(combinations(range(t), 2), inner_counts):
        last = a
        for _ in range(count):
            v = len(g)
            g.add_edge(last, v)
            last = v
        g.add_edge(last, b)
    return g


def oracle_templates4(nmax):
    models = []
    for counts in product(range(1, nmax - 8), repeat=6):
        if 4 + sum(counts) <= nmax:
            h = make_model(4, counts)
            if not any(nx.is_isomorphic(h, old) for old in models):
                models.append(h)
    return models


def main():
    out = {}
    atlas = [g for g in nx.graph_atlas_g() if len(g)]
    comparisons = 0
    for g in atlas:
        for t in range(1, 5):
            assert explore.induced_biclique(g, t) == slow_biclique(g, t)
            assert explore.induced_subdivision(g, t) == slow_subdivision_small(g, t)
            # Independent brute force stable sets in every neighbourhood.
            actual = []
            for v in g:
                best = 0
                ns = list(g[v])
                for k in range(len(ns) + 1):
                    for s in combinations(ns, k):
                        if g.subgraph(s).number_of_edges() == 0:
                            best = max(best, k)
                actual.append(best)
            assert min(actual) == explore.local_min(g)
            comparisons += 1
    out['atlas_graph_parameter_comparisons'] = comparisons

    templates = oracle_templates4(12)
    rng = random.Random(495)
    candidates = list(templates)
    # Include a self-loop after suppression, parallel paths, direct branch
    # edges, chords, disconnected graphs, relabelings, and random graphs.
    for h in templates:
        candidates.append(nx.relabel_nodes(h, dict(zip(h, rng.sample(list(h), len(h))))))
        for _ in range(3):
            q = h.copy()
            a, b = rng.sample(list(q), 2)
            if q.has_edge(a, b):
                q.remove_edge(a, b)
            else:
                q.add_edge(a, b)
            candidates.append(q)
    bad = make_model(4, [1] * 6)
    bad.remove_edge(0, 4)
    bad.add_edge(1, 4)
    candidates.append(bad)
    for n in range(10, 13):
        for _ in range(20):
            candidates.append(nx.gnp_random_graph(n, 0.3, seed=rng))
    for g in candidates:
        expected = any(iso_induced(g, h) for h in templates if len(h) <= len(g))
        assert explore.induced_subdivision(g, 4) == expected
    out['t4_template_isomorphism_checks'] = len(candidates)
    out['nonisomorphic_t4_templates_through_12_vertices'] = len(templates)

    # Branch-part lower bound from explicitly generated path lengths;
    # check independent of the closed-form expression.
    parity_cases = 0
    for t in range(3, 9):
        pairs = list(combinations(range(t), 2))
        for x in range(t + 1):
            colours = [0] * x + [1] * (t - x)
            counts = [2 if colours[a] != colours[b] else 1 for a, b in pairs]
            h = make_model(t, counts)
            parts = nx.bipartite.color(h)
            # Match colour 0 to the chosen branch colour 0, even when empty.
            if x:
                flip = parts[0]
            else:
                flip = 1 - parts[0]
            a = sum((c ^ flip) == 0 for c in parts.values())
            b = len(h) - a
            assert a == x + comb(t - x, 2) + x * (t - x)
            assert b == t - x + comb(x, 2) + x * (t - x)
            assert a >= t and b >= t
            # A further bipartite subdivision adds one vertex to each part.
            u, v = next(iter(h.edges))
            h.remove_edge(u, v)
            z = len(h)
            h.add_edges_from([(u, z), (z, z + 1), (z + 1, v)])
            p = nx.bipartite.color(h)
            assert min(sum(c == 0 for c in p.values()), sum(c == 1 for c in p.values())) >= t
            parity_cases += 1
    out['explicit_path_parity_cases'] = parity_cases

    # Exact all 512 random outcomes for G(3,3,1/2).
    histogram = {}
    excluded = {'biclique': 0, 'subdivision': 0}
    for bits in range(1 << 9):
        g = nx.empty_graph(6)
        for a in range(3):
            for b in range(3):
                if (bits >> (3 * a + b)) & 1:
                    g.add_edge(a, 3 + b)
        assert explore.induced_biclique(g, 3) == slow_biclique(g, 3)
        assert explore.induced_subdivision(g, 3) == slow_subdivision_small(g, 3)
        excluded['biclique'] += int(slow_biclique(g, 3))
        excluded['subdivision'] += int(slow_subdivision_small(g, 3))
        if explore.admissible(g, 3):
            d = explore.local_min(g)
            histogram[d] = histogram.get(d, 0) + 1
    assert sum(1 for bits in range(1 << 9) if bin(bits).count('1') == 9) == 1
    assert histogram == {0: 247, 1: 231, 2: 27}
    assert excluded == {'biclique': 1, 'subdivision': 6}
    out['exact_3_by_3_admissible_local_min_histogram'] = histogram
    out['exact_3_by_3_excluded_counts'] = excluded

    # Independent numerical checks over a substantial finite interval.
    # Infinite ranges are justified by monotonicity in the paper.
    worst = {'biclique': (0, None), 'subdivision': (0, None), 'degree': (0, None)}
    max_log_sum = float('-inf')
    for t in range(16, 10001):
        log_m = log(t) + (t // 2 - 2) * log(2)
        log_r = log(4) + log_m - t * log(2)
        r = exp(log_r)
        k0 = t * (t + 1) // 2
        logs = {
            'biclique': 2 * t * (1 - log(4)),
            'subdivision': t * t * log(2) + k0 * log_r - log(1 - r),
            'degree': log(2) + log_m - exp(log_m) / 36 if log_m < 700 else float('-inf'),
        }
        assert r <= 1 / 16 + 1e-14
        assert logs['biclique'] < -log(4)
        assert logs['subdivision'] <= log(16 / 15) - (t * t + 2 * t) * log(2) + 1e-8
        assert logs['degree'] < -log(4)
        for name, value in logs.items():
            p = exp(value) if value > -745 else 0.0
            if p > worst[name][0]:
                worst[name] = (p, t)
        s = sum(exp(value) if value > -745 else 0 for value in logs.values())
        max_log_sum = max(max_log_sum, log(s) if s else float('-inf'))
    assert log(2) > 2 / 3 and exp(1) < 3
    assert 2 * 1024 * exp(-1024 / 36) < 1 / 4
    # Check the two-step ratio used for both parity subsequences.
    for t in range(16, 10000):
        assert (t + 2) / (2 * t) < 1
    out['probability_audit'] = {'t_interval': [16, 10000], 'worst_event_bounds': worst,
                                'largest_union_bound': exp(max_log_sum)}
    out['explicit_constants'] = []
    for t in (16, 17, 18, 20, 24, 32, 64):
        m = t * 2 ** (t // 2 - 2)
        out['explicit_constants'].append({'t': t, 'm': m, 'proved_lower_bound': (m + 2) // 3})
    # Golden-ratio construction. Integer floors use Lucas numbers; compare
    # against a separate high-precision calculation for t through 200.
    phi = (1 + 5 ** 0.5) / 2
    p = phi ** -2
    assert 3 / 8 < p < 1 / 2
    lucas = [2, 1]
    for t in range(2, 10001):
        lucas.append(lucas[-1] + lucas[-2])
    golden_rows = []
    worst_degree_log = float('-inf')
    with localcontext() as ctx:
        ctx.prec = 150
        dphi = (Decimal(1) + Decimal(5).sqrt()) / 2
        for t in range(18, 10001):
            m = (lucas[t] - (1 if t % 2 == 0 else 0)) // 16
            lower = (3 * m - isqrt(5 * m * m) + 3) // 4
            if t <= 200:
                assert m == int(dphi ** t / 16)
                real_lower = Decimal(m) / (2 * dphi ** 2)
                assert Decimal(lower - 1) < real_lower < Decimal(lower)
            lm = log(m)
            assert lm <= t * log(phi) - log(16) + 1e-10
            degree_log = log(2) + lm - 3 * m / 64 if lm < 700 else float('-inf')
            worst_degree_log = max(worst_degree_log, degree_log)
            assert degree_log < -log(4)
            subdivision_log = log(4 / 3) + t * t * log(phi / 2) - t * log(2)
            assert subdivision_log < -log(4)
            assert -2 * t * log(16) < -log(4)
            if t in (18, 20, 24, 32, 48, 64, 100):
                golden_rows.append({'t': t, 'm': m, 'proved_lower_bound': lower})
    out['golden_ratio_audit'] = {'t_interval': [18, 10000],
                                  'decimal_floor_cross_checks': [18, 200],
                                  'worst_degree_bound': exp(worst_degree_log),
                                  'explicit_constants': golden_rows}
    # Exact rational certificates used instead of a finite numerical claim
    # about an infinite range.
    assert 3 * 361 > 16 * 64
    assert 4 * 722 < 2 ** 16
    assert 1024 > 28 * 36
    assert 4 * 2048 < 2 ** 28
    assert 4 * 3 ** 32 < 4 ** 32
    assert 5 < (9 / 4) ** 2  # p > 3/8
    assert 5 < (5 / 2) ** 2  # phi < 7/4
    out['strongest_case_that_I_am_wrong'] = {
        'risk': 'Uncounted long subdivisions or invalid branch-part inequality',
        'tests': 'Isomorphism oracle, explicit parity paths, all atlas graphs, geometric tail bound',
        'unresolved_proof_flaws_found': [],
        'limitation': 'Finite computations do not certify novelty or settle the conjecture.'}
    Path('audit.json').write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
