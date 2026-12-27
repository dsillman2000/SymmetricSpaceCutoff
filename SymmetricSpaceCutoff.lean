module

public import SymmetricSpaceCutoff.Defs
public import SymmetricSpaceCutoff.Distances
public import SymmetricSpaceCutoff.Benchmarks
public import SymmetricSpaceCutoff.Torus
public import SymmetricSpaceCutoff.Lindeberg
public import SymmetricSpaceCutoff.TorusTV
public import SymmetricSpaceCutoff.Sphere
public import SymmetricSpaceCutoff.SphereCutoff
public import SymmetricSpaceCutoff.SphereTV

/-!
# SymmetricSpaceCutoff

Lean 4 formalization workspace targeting **Question 5.1** of Lucas Teyssier's
*Every cutoff profile is possible* (`arXiv:2509.23069`, EJP 31 (2026), `10.1214/26-EJP1541`):

> Determine the total variation cutoff profiles for Brownian motions on compact symmetric spaces
> (including the classical simple compact Lie groups).

Includes the full self-contained `EJP.Lib` utility library copied from `ejp-conjectures`.
See `ROADMAP.md` for the phased formalization plan.
-/
