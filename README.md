# Under the Bend: Concavity and the Odd-Degree Global Maximum of the Checkmark Error

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25368175.svg)](https://doi.org/10.5281/zenodo.25368175)

**Author:** Armandas Holm  
**Permanent DOI:** https://doi.org/10.5281/zenodo.25368175

## Overview

This repository contains a proof resolving both conjectures posed by P. D. Dragnev, A. R. Legg, and R. Orive (*On the best uniform polynomial approximation to the checkmark function*, Journal of Approximation Theory **275** (2022), 105698; [arXiv:2102.09502](https://arxiv.org/abs/2102.09502)):

1. **Theorem A (Quantitative strict concavity):** On every regular branch of the minimax error $E_n(a) = \min_{p \in \mathcal{P}_n} \max_{-1 \le x \le 1} |p(x) - |x - a||$,
   $$E_n''(a) \le -\frac{(E_n(a) + (1 - a)E_n'(a))(E_n(a) - (1 + a)E_n'(a))}{E_n(a)(1 - a^2)} < 0.$$
2. **Theorem B (Unique odd-degree global maximum):** For every odd $n \ge 1$, $E_n(a) < E_n(0)$ whenever $0 < |a| \le 1$.

The proofs were developed in collaboration with an AI research assistant (Astra/Codex). Independently, the core analytic and algebraic lemmas and all eleven small-degree rational certificates ($n \in \{3, 5, \dots, 23\}$ and the $n = 25$ base step) were machine-checked in Lean 4 / Mathlib with zero `sorry` and no custom axioms.

## Repository Contents

- `under_the_bend.tex` — LaTeX manuscript (`amsart`).
- `bend_rational.py` — Independent exact rational arithmetic verification script (Python 3 standard library).
- `lean/` — Lean 4.28.0 + Mathlib v4.28.0 formalization (`UnderTheBend/*.lean`, including `VerifyAxioms.lean`).

## Verification

```bash
# Exact rational certificates (Python 3, standard library only)
python bend_rational.py

# Lean 4 machine-checked lemmas and axiom audit
cd lean && lake build UnderTheBend UnderTheBend.VerifyAxioms
```

---
*Archived in the Age of Ahriman · Ahrimandas*
