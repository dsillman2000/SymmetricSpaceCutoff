# SymmetricSpaceCutoff

Standalone Lean 4 workspace targeting **Question 5.1** of Lucas Teyssier's
*Every cutoff profile is possible* (`arXiv:2509.23069`, *Electronic Journal of Probability* 31
(2026), [`10.1214/26-EJP1541`](https://doi.org/10.1214/26-EJP1541)):

> Can we find the total variation cutoff profiles for the Brownian motions on compact symmetric
> spaces (including the classical simple compact Lie groups, for which explicit density formulas
> and the total variation cutoff phenomenon were proved in Méliot [Mé14, Theorem 6])?

## Literature status (checked Dec 2026)

- **Status:** `open` for classical total variation (TV) cutoff profiles on compact Lie groups and
  compact symmetric spaces.
- **Baseline:** Méliot (2014), *The cut-off phenomenon for Brownian motions on compact symmetric
  spaces*, Potential Analysis 40, 427–509 (`arXiv:1210.0480`) proves TV cutoff times and explicit
  density formulas, but not limiting TV profiles.
- **Closest classical partial result:** Coulibaly-Pasquier (2026) computes **separation-distance**
  cutoff profiles (not TV) for rank-one spaces (flat torus, spheres $S^n$, and projective spaces
  $\mathbb{RP}^n, \mathbb{CP}^n, \mathbb{HP}^n$).
- **Quantum analogues:** Profiles are known for quantum Brownian motions on the unitary quantum
  group (right-side profile + lower bound) and reflection quantum groups (2026).

## Layout

- `EJP/Lib/` — Full self-contained library copied from `ejp-conjectures` (`Analysis`, `FinGraph`,
  `Probability`, `RandomWalk`).
- `SymmetricSpaceCutoff/Defs.lean` — Abstract cutoff profile definitions (`IsCutoffProfile`,
  `ScalingTriplet`, `HasCutoffProfile`).
- `paper/26-EJP1541.pdf` — Local copy of the source paper (`arXiv:2509.23069`).
- `ROADMAP.md` — Phased formalization & research roadmap toward Question 5.1.

## Build

```bash
lake build
```
