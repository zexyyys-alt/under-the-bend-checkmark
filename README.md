# Under the Bend: Concavity and the Odd-Degree Global Maximum of the Checkmark Error

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25368175.svg)](https://doi.org/10.5281/zenodo.25368175)

This release package contains the pure-mathematics manuscript resolving both conjectures of Dragnev, Legg, and Orive (*Journal of Approximation Theory* **275** (2022), 105698; arXiv:2102.09502), together with exact rational arithmetic checks and Lean 4 / Mathlib machine-checked formalization of the core lemmas and finite certificates.

- **Permanent DOI:** https://doi.org/10.5281/zenodo.25368175

## Contents
- `under_the_bend.tex` — Clean pure-math `amsart` LaTeX manuscript (authored by Armandas Holm, with AI-assistance and Lean 4 formalization disclosure).
- `bend_rational.py` — Independent exact rational arithmetic verification script (Python 3 standard library).
- `lean/` — Lean 4.28.0 + Mathlib v4.28.0 formalization (`UnderTheBend/*.lean`, zero `sorry`, zero custom axioms).

## How to Publish & Lock Priority
1. Push this folder to a new public GitHub repository (e.g. `under-the-bend-checkmark`).
2. Connect the repository at [zenodo.org](https://zenodo.org) and publish a GitHub Release (`v1.0`) to mint a permanent, timestamped DOI.
3. Email Peter Dragnev, Alan Legg, and Ramon Orive with your Zenodo DOI and GitHub link to confirm the conjectures are still open and request arXiv `math.CA` endorsement.
4. Submit `under_the_bend.tex` to arXiv `math.CA` (arXiv compiles `.tex` directly to PDF).

## Suggested Email to the Original Authors (Send AFTER Zenodo DOI is live)

> Subject: Proposed proof of the two checkmark-function conjectures (JAT 2022)
>
> Dear Professors Dragnev, Legg, and Orive,
>
> While exploring a related moment-extremal problem with an AI research assistant (Astra/Codex), we found a proposed proof of both conjectures from page 18 of your 2022 JAT paper *On the best uniform polynomial approximation to the checkmark function*:
> 1. Strict concavity on every regular branch via a quantitative differential inequality for $E_n''(a)$.
> 2. Uniqueness of the global maximum at $a = 0$ for every odd degree $n$.
>
> The core analytic/algebraic lemmas and all eleven small-degree rational certificates ($n = 3, 5, \dots, 23$) have been machine-checked in Lean 4 / Mathlib with no `sorry` or custom axioms.
>
> Preprint and code (timestamped DOI): https://doi.org/10.5281/zenodo.25368175
> Repository: https://github.com/zexyyys-alt/under-the-bend-checkmark
>
> Could you let me know whether these conjectures are still open, and if the argument looks sound, whether one of you would be willing to endorse a submission to arXiv `math.CA`?
>
> Best regards,
> Armandas Holm
