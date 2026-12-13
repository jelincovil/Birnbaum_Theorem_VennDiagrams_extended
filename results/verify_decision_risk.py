"""Independent exact-rational check of the decision-risk numbers of M6.

Reproduces, without Lean, the quantities certified in `DecisionRisk.lean` by the
`DecisionRisk.Witness` lemmas:

  * the two experiments `modelI`, `modelJ` of S18 (`StrictnessSC`),
  * which subsets are ancillary (exhaustive check over the 16 subsets),
  * the observed laminal cell of the outcome 0,
  * the laminal conditional pmf at 0,
  * the conditional and total risks of the two decision problems
    (`indZero`/`actZero` and `predLoss`/`betOne`).

Standard library only; all arithmetic exact (fractions.Fraction).
"""

from fractions import Fraction as F
from itertools import combinations

THETA = (0, 1)
X = (0, 1, 2, 3)

aI = {0: F(1, 8), 1: F(3, 8), 2: F(1, 4), 3: F(1, 4)}
bI = {0: F(1, 4), 1: F(1, 4), 2: F(1, 16), 3: F(7, 16)}
aJ = {0: F(1, 12), 1: F(1, 4), 2: F(1, 3), 3: F(1, 3)}
bJ = {0: F(1, 6), 1: F(1, 6), 2: F(1, 12), 3: F(7, 12)}

models = {"I": {0: aI, 1: bI}, "J": {0: aJ, 1: bJ}}

for name, m in models.items():
    for t in THETA:
        assert sum(m[t].values()) == 1, (name, t)
        assert all(v >= 0 for v in m[t].values()), (name, t)

subsets = [frozenset(s) for k in range(len(X) + 1) for s in combinations(X, k)]


def mass(m, t, s):
    return sum(m[t][x] for x in s)


def ancillary(m, s):
    return len({mass(m, t, s) for t in THETA}) == 1


def central(m, s):
    return ancillary(m, s) and all(ancillary(m, s & t) for t in subsets if ancillary(m, t))


def laminal_cell(m, x0):
    return frozenset(
        y for y in X if all((x0 in s) == (y in s) for s in subsets if central(m, s))
    )


def cond_pmf(m, x0, t):
    c = laminal_cell(m, x0)
    return {y: (m[t][y] / mass(m, t, c) if y in c else F(0)) for y in X}


def cond_risk(m, x0, loss, d, t):
    p = cond_pmf(m, x0, t)
    return sum(loss(d[y], y) * p[y] for y in X)


def total_risk(m, loss, d, t):
    return sum(loss(d[y], y) * m[t][y] for y in X)


def ind_zero(a, y):
    return F(1) if y == 0 else F(0)


def pred_loss(a, y):
    if a == 1:
        return F(0) if y == 1 else F(1)
    return F(1) if y == 1 else F(0)


act_zero = {y: 0 for y in X}
bet_one = {y: 1 for y in X}

report = {}
for name, m in models.items():
    cell = laminal_cell(m, 0)
    report[name] = {
        "ancillary_subsets": sorted(tuple(sorted(s)) for s in subsets if ancillary(m, s)),
        "laminal_cell_0": tuple(sorted(cell)),
        "cell_mass": {t: mass(m, t, cell) for t in THETA},
        "cond_pmf_0": {t: {y: str(cond_pmf(m, 0, t)[y]) for y in X} for t in THETA},
        "cond_risk_indZero": {t: str(cond_risk(m, 0, ind_zero, act_zero, t)) for t in THETA},
        "total_risk_indZero": {t: str(total_risk(m, ind_zero, act_zero, t)) for t in THETA},
        "cond_risk_predLoss": {t: str(cond_risk(m, 0, pred_loss, bet_one, t)) for t in THETA},
        "total_risk_predLoss": {t: str(total_risk(m, pred_loss, bet_one, t)) for t in THETA},
    }

for name in ("I", "J"):
    r = report[name]
    print(f"=== model{name} ===")
    print("  ancillary subsets :", r["ancillary_subsets"])
    print("  laminal cell of 0 :", r["laminal_cell_0"])
    print("  cell mass (theta) :", r["cell_mass"])
    print("  conditional pmf@0 :", r["cond_pmf_0"])
    print("  cond risk  indZero:", r["cond_risk_indZero"])
    print("  total risk indZero:", r["total_risk_indZero"])
    print("  cond risk  predLos:", r["cond_risk_predLoss"])
    print("  total risk predLos:", r["total_risk_predLoss"])

# the Lean-certified facts
assert report["I"]["laminal_cell_0"] == report["J"]["laminal_cell_0"] == (0, 1)
assert report["I"]["cell_mass"] == {0: F(1, 2), 1: F(1, 2)}
assert report["J"]["cell_mass"] == {0: F(1, 3), 1: F(1, 3)}
for t in THETA:
    assert report["I"]["cond_pmf_0"][t] == report["J"]["cond_pmf_0"][t]
    for key in ("cond_risk_indZero", "cond_risk_predLoss"):
        assert report["I"][key][t] == report["J"][key][t], (key, t)
    # total risks differ at every parameter
    assert report["I"]["total_risk_indZero"][t] != report["J"]["total_risk_indZero"][t]
    assert report["I"]["total_risk_predLoss"][t] != report["J"]["total_risk_predLoss"][t]
    # the split totalRisk = cellMass * condRisk + residual, residual = outside mass
    for loss, rule, key_c, key_t in (
        (ind_zero, act_zero, "cond_risk_indZero", "total_risk_indZero"),
        (pred_loss, bet_one, "cond_risk_predLoss", "total_risk_predLoss"),
    ):
        for name in ("I", "J"):
            m = models[name]
            cell = laminal_cell(m, 0)
            residual = sum(loss(rule[y], y) * m[t][y] for y in X if y not in cell)
            lhs = F(report[name][key_t][t])
            rhs = report[name]["cell_mass"][t] * F(report[name][key_c][t]) + residual
            assert lhs == rhs, (name, key_t, t, lhs, rhs)

# concrete values asserted in the report
assert report["I"]["cond_risk_indZero"] == {0: "1/4", 1: "1/2"}
assert report["J"]["cond_risk_indZero"] == {0: "1/4", 1: "1/2"}
assert report["I"]["total_risk_indZero"] == {0: "1/8", 1: "1/4"}
assert report["J"]["total_risk_indZero"] == {0: "1/12", 1: "1/6"}
assert report["I"]["total_risk_predLoss"] == {0: "5/8", 1: "3/4"}
assert report["J"]["total_risk_predLoss"] == {0: "3/4", 1: "5/6"}
print("all exact checks passed")
