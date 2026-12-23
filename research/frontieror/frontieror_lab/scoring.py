"""Local reference scoring from FrontierOR white paper v3, sections 5–6.

Use exact decimal/rational arithmetic. This never establishes feasibility.
"""
from fractions import Fraction
from decimal import Decimal

def number(value):
    if isinstance(value, bool) or not isinstance(value, (int, float, str, Decimal, Fraction)):
        raise ValueError("expected a finite number")
    return Fraction(str(value))

def instance_score(objective, reference, sense, *, accepted):
    if sense not in {"min", "max"}:
        raise ValueError("sense must be min or max")
    if not accepted:
        return Fraction(0)
    z, r = number(objective), number(reference)
    # Normalize to minimization. A positive cost and a negative cost use
    # reciprocal ratios, with an explicit sign-crossing rule.
    if sense == "max":
        z, r = -z, -r
    if z == r:
        return Fraction(1)
    if z * r <= 0:
        return Fraction(2 if z < r else 0)
    return min(Fraction(2), r / z if z > 0 else z / r)

def mean(values):
    values = list(values)
    if not values:
        raise ValueError("empty denominator")
    return sum(values, Fraction(0)) / len(values)

def round_score(problem_ids, scores):
    """Equal weight per released problem. Missing problem scores zero."""
    if len(set(problem_ids)) != len(problem_ids) or set(scores) - set(problem_ids):
        raise ValueError("duplicate or unexpected problem")
    problem_means = []
    for slug in problem_ids:
        vals = [number(x) for x in scores.get(slug, [0])]
        if any(v < 0 or v > 2 for v in vals):
            raise ValueError("instance score out of range")
        problem_means.append(mean(vals))
    return mean(problem_means)
