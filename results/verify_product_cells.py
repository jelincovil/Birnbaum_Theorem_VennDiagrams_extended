#!/usr/bin/env python3
"""Exact independent checks for S25_ProductSCRedFailure.

Finite rational arithmetic only.  This is a numerical reproduction, not a
replacement for the Lean proof of the laminal-cell and non-relabelling results.
"""
from fractions import Fraction as F
from itertools import permutations


def proportional(v, w):
    assert all(x > 0 for x in v) and all(x > 0 for x in w)
    k = v[0] / w[0]
    return all(v[t] == k * w[t] for t in range(len(v)))


def classes(table):
    out = []
    for x in range(len(table[0])):
        v = tuple(row[x] for row in table)
        for members in out:
            if proportional(v, tuple(row[members[0]] for row in table)):
                members.append(x)
                break
        else:
            out.append([x])
    return out


def reduce_model(table):
    groups = classes(table)
    reduced = [[sum(row[x] for x in group) for group in groups] for row in table]
    return groups, reduced


def ancillary_events(table):
    n = len(table[0])
    return [
        {x for x in range(n) if (bits >> x) & 1}
        for bits in range(1 << n)
        if len({sum(row[x] for x in range(n) if (bits >> x) & 1) for row in table}) == 1
    ]


def central_events(table):
    anc = ancillary_events(table)
    return [s for s in anc if all(s & t in anc for t in anc)]


def laminal_cell(table, x):
    central = central_events(table)
    return {y for y in range(len(table[0]))
            if all((x in s) == (y in s) for s in central)}


def conditionals(table, cell):
    mass = [sum(row[x] for x in cell) for row in table]
    return [[row[x] / mass[t] if x in cell else F(0)
             for x in range(len(row))] for t, row in enumerate(table)]


I = [[F(1, 5), F(1, 5), F(3, 5)], [F(1, 5), F(2, 5), F(2, 5)]]
Ip = [[F(1, 5), F(2, 5), F(2, 5)], [F(1, 5), F(1, 5), F(3, 5)]]
J = [[F(1, 3), F(2, 3)], [F(1, 2), F(1, 2)]]


def product(a, b):
    return [[a[t][x] * b[t][y] for x in range(3) for y in range(2)] for t in range(2)]


P, Q = product(I, J), product(Ip, J)
pclasses, pred = reduce_model(P)
qclasses, qred = reduce_model(Q)
assert pclasses == [[0, 3], [1], [2], [4], [5]]
assert qclasses == [[0], [1, 2], [3], [4], [5]]
assert pred == [[F(1, 5), F(2, 15), F(1, 15), F(1, 5), F(2, 5)],
                [F(3, 10), F(1, 10), F(1, 5), F(1, 5), F(1, 5)]]
assert qred == [[F(1, 15), F(4, 15), F(4, 15), F(2, 15), F(4, 15)],
                [F(1, 10), F(1, 5), F(1, 10), F(3, 10), F(3, 10)]]
empty, universe = set(), set(range(5))
assert {frozenset(s) for s in central_events(pred)} == {
    frozenset(empty), frozenset({3}), frozenset({0, 1, 2, 4}), frozenset(universe)}
assert {frozenset(s) for s in central_events(qred)} == {
    frozenset(empty), frozenset({2, 3}), frozenset({0, 1, 4}), frozenset(universe)}
pcell, qcell = laminal_cell(pred, 0), laminal_cell(qred, 0)
assert (pcell, qcell) == ({0, 1, 2, 4}, {0, 1, 4})
cp, cq = conditionals(pred, pcell), conditionals(qred, qcell)
compatible = 0
for h in permutations(range(5)):
    if h[0] != 0:
        continue
    if all(cp[t][h[y]] == cq[t][y] for t in range(2) for y in range(5)):
        compatible += 1
assert compatible == 0
print('P likelihood classes:', pclasses)
print('Q likelihood classes:', qclasses)
print('central events P: [], {3}, {0,1,2,4}, univ')
print('central events Q: [], {2,3}, {0,1,4}, univ')
print('observed laminal cells:', sorted(pcell), sorted(qcell))
print('compatible relabellings fixing the observation: 0 of', 120)
print('all exact product checks passed')
