"""Wording that compares a computed area with 2π, for reports, figure titles and commit messages."""

import math


def versus_two_pi(area):
    """Return a phrase such as '55.2% below 2π'. An area of nan or inf is not a result."""
    if not math.isfinite(area):
        return "no result to compare with 2π"
    gap = area / (2 * math.pi) - 1
    if abs(gap) < 5e-4:
        return "within 0.1% of 2π"
    return f"{abs(gap):.1%} {'above' if gap > 0 else 'below'} 2π"


def breakdown_note(areas):
    """Return a sentence naming the first step whose area is nan or inf, or '' if there is none."""
    for step, area in enumerate(areas):
        if not math.isfinite(area):
            return f" The run broke down by step {step} of {len(areas)}, so it has no minimum."
    return ""
