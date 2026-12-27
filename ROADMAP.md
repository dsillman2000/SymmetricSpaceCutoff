# Formalization Roadmap — `SymmetricSpaceCutoff`

Target: **Question 5.1** of Lucas Teyssier, *Every cutoff profile is possible* (`arXiv:2509.23069`,
EJP 31 (2026), `10.1214/26-EJP1541`, §5, p. 15):

> Determine the total variation (TV) cutoff profiles
> $$p(c) = \lim_{n \to \infty} d_{\mathrm{TV}}^{(n)}(t_n + c\, w_n) \qquad (c \in \mathbb{R})$$
> for Brownian motions on compact symmetric spaces (starting with the classical simple compact Lie
> groups $\mathrm{SO}(n), \mathrm{SU}(n), \mathrm{U}(n), \mathrm{Sp}(n)$ and rank-one spaces
> $S^n, \mathbb{RP}^n, \mathbb{CP}^n, \mathbb{HP}^n$).

> **Honesty note:** Because the general classical TV cutoff profile problem is **genuinely open**
> as of December 2026, this roadmap separates (a) *verifiable Lean foundations and known benchmarks*
> from (b) *new mathematical work required to close Question 5.1*. It is structured so every phase
> yields independently useful, `sorry`-free Lean artifacts.

---

## Phase 0 — Abstract Cutoff Framework (Immediate, Low Risk)

**Goal:** Lock down the exact mathematical definitions and basic inequalities with zero manifold
prerequisites.

- Extend `SymmetricSpaceCutoff/Defs.lean` with:
  - Continuous-time density-based TV distance:
    $d_{\mathrm{TV}}(\rho, \mu) = \frac{1}{2} \int |\rho - 1|\, d\mu = \int (\rho - 1)_+\, d\mu = \int (1 - \rho)_+\, d\mu$.
  - Separation distance: $d_{\mathrm{sep}}(\rho) = 1 - \inf_x \rho(x)$, and the standard inequality
    $d_{\mathrm{TV}}(\rho) \le d_{\mathrm{sep}}(\rho)$.
  - $L^2$ upper bound (Cauchy–Schwarz): $4\, d_{\mathrm{TV}}(\rho)^2 \le \int (\rho - 1)^2\, d\mu = \int \rho^2\, d\mu - 1$.
  - Cutoff profile stability under small perturbations ($|d_n(t) - \tilde{d}_n(t)| \to 0$) and
    equivalent scaling choices (changing $t_n$ by $o(w_n)$ or $w_n$ by $1 + o(1)$).
  - Basic benchmark lemma: the Gaussian / normal-TV profile
    $\mathrm{erf}(\alpha e^{-c})$ and the Gumbel profile $1 - \exp(-e^{-c})$ satisfy
    `IsCutoffProfile`.
- **Reused from `EJP/Lib`:** `Probability/TotalVariation.lean` (for discrete analogues and test
  harnesses), `Probability/Expect.lean`, `Probability/Concentration.lean`.

---

## Phase 1 — Rank-One Warmup: The Sphere $S^{n-1}$ & Flat Torus $\mathbb{T}^n$

**Goal:** Solve and formalize the *simplest* compact symmetric spaces completely before touching
higher-rank root systems.

### 1a. Flat torus $\mathbb{T}^n$ (product of circles)
- Heat kernel density factors as a product over $n$ independent circles:
  $$p_t^{(n)}(\theta_1, \dots, \theta_n) = \prod_{j=1}^n p_t^{(1)}(\theta_j), \qquad p_t^{(1)}(\theta) = 1 + 2\sum_{k \ge 1} e^{-k^2 t / 2} \cos(k\theta).$$
- **Target theorem (Lean-friendly & completely elementary!):**
  In the cutoff window $t_n = \log n + c$, compute the exact TV cutoff profile of Brownian motion
  on $\mathbb{T}^n$ via CLT / Lindeberg–Feller on $\sum_{j=1}^n \log p_t^{(1)}(\Theta_j)$ (where
  $\Theta_j \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(\mathbb{T})$).
  Because $p_t^{(n)}$ is an exact product density, the TV profile is **explicitly Gaussian**
  (via `d_TV(P, Q) = 1 - 2 Φ(-σ/2)` / `erf` from the log-likelihood ratio limit).
- **Reused from `EJP/Lib`:** `Probability/Fourier.lean`, `Analysis/PowerSum.lean`,
  `Analysis/AbelSummation.lean`.

### 1b. Unit sphere $S^{n-1}$ (rank-one compact symmetric space)
- The radial heat kernel depends only on the geodesic distance $\theta \in [0, \pi]$ and admits
  the ultraspherical / Gegenbauer expansion.
- **Sub-target 1 (Separation profile — Coulibaly-Pasquier 2026 benchmark):**
  Formalize the exact separation-distance cutoff profile $1 - \exp(-e^{-c})$ using the minimum
  density at the antipodal point $\theta = \pi$.
- **Sub-target 2 (TV profile on $S^{n-1}$ — likely first real Question 5.1 target!):**
  Under the uniform measure on $S^{n-1}$, $\cos\Theta \approx Z / \sqrt{n}$ with $Z \sim \mathcal{N}(0, 1)$.
  Check whether the heat kernel density ratio near the cutoff time is dominated by the first
  eigenvalue term $n e^{-\lambda_1 t} \cos\theta$ (yielding a shifted-normal TV profile in $c$),
  and verify the $L^2$ error bound on the higher spherical harmonics ($k \ge 2$).
  - If the $c < 0$ and $c > 0$ tails close cleanly, this produces a **complete, verified TV cutoff
    profile for $S^{n-1}$**.

---

## Phase 2 — Compact Lie Groups: Spectral / Weyl-Character Density Infrastructure

**Goal:** Express Méliot's Theorem 6 heat-kernel density on the classical compact Lie groups
(`U(n)`, `SU(n)`, `SO(n)`, `Sp(n)`) in Lean without building full differential geometry from scratch.

> **Key simplification:** For bi-invariant Brownian motion started at the identity on a compact
> Lie group $G$, the heat kernel density $p_t(g)$ is a **class function** — it depends only on the
> maximal torus angles $\theta = (\theta_1, \dots, \theta_r)$ and is given explicitly by the
> **Weyl character expansion**:
> $$p_t(\theta) = \sum_{\lambda \in \Lambda^+} d_\lambda\, e^{-c_2(\lambda) t / 2}\, \chi_\lambda(\theta),$$
> integrated against the **Weyl integration measure** (Vandermonde / squared-sine density).

This lets us work purely in **finite-dimensional real/complex analysis + combinatorics** on
$[0, 2\pi]^r$ (no Riemannian manifold bundle API required!).

- **Modules to build:**
  1. `SymmetricSpaceCutoff/WeylMeasure.lean`: Vandermonde / Weyl denominator densities for types
     $A_{n-1}$ ($\mathrm{U}(n), \mathrm{SU}(n)$), $B_n, D_n$ ($\mathrm{SO}(2n+1), \mathrm{SO}(2n)$),
     and $C_n$ ($\mathrm{Sp}(n)$).
  2. `SymmetricSpaceCutoff/HeatKernel.lean`: Class-function heat kernel series, $L^2$ norm
     $\|p_t - 1\|_{L^2}^2 = \sum_{\lambda \neq 0} d_\lambda^2 e^{-c_2(\lambda) t}$, and absolute
     convergence bounds for $t > 0$.
  3. `SymmetricSpaceCutoff/MeliotCutoff.lean`: Formalize Méliot's (2014) **cutoff-time bounds**
     (upper bound via $L^2$, lower bound via the fundamental trace observable $\mathrm{tr}(g)$).
- **Reused from `EJP/Lib`:** `RandomWalk/Spectral.lean`, `RandomWalk/SpectralLimit.lean` (spectral
  $L^2$ templates), `Probability/Fourier.lean`.

---

## Phase 3 — Attacking the TV Cutoff Profile for `U(n)` / `SO(n)` / `SU(n)` (Research Frontier)

This is the mathematical heart of Question 5.1. Before committing to full Lean proofs, run
**numerical + analytical exploration** (e.g. Python/Rust scripts outside Lean) on the explicit
Weyl-character heat kernel for moderate $n$:

1. **Test the "single observable" hypothesis (right window $c > 0$ and left window $c < 0$):**
   - For $\mathrm{U}(n)$ / $\mathrm{SO}(n)$, the first non-trivial character is the trace
     $\mathrm{tr}(g)$, whose distribution under Haar measure is asymptotically **complex/real
     Gaussian** (Diaconis–Shahshahani).
   - Compare $d_{\mathrm{TV}}(p_{t_n + c w_n}, 1)$ against the TV distance between a shifted
     Gaussian and a standard Gaussian (or Poissonian / Tracy–Widom / free-Meixner candidate) across
     $c \in [-5, 5]$.
2. **Identify the exact $c < 0$ cancellation obstruction:**
   - As Teyssier notes in §5 (p. 15), the main obstacle since Méliot (2014) is controlling the
     cancellations in the character sum when $c < 0$ (where the $L^2$ norm diverges!).
   - Candidate techniques:
     - **Probabilistic observable extraction** (Jain–Sawhney 2024 style) combined with a lower
       bound on the TV distance from the trace distribution.
     - **Moment / cumulant matching** on the log-density $\log p_t(\Theta)$ under Haar measure, or
       **Rains / Lévy–Maida** determinant formulas for the heat kernel on $\mathrm{U}(n)$.
     - **Free-probability limit** (Biane's free unitary Brownian motion / free multiplicative
       convolution) as a guide to the exact limiting density profile.
3. **Formalize the sharpest provable case first:**
   - Even a **one-sided** theorem (exact profile for $c > 0$ + sharp lower bound for all $c$) or the
     **complete TV profile for $\mathrm{U}(n)$** would be a major partial or full resolution of
     Question 5.1.

---

## Phase 4 — Higher-Rank Compact Symmetric Spaces & Unification

- Once the classical Lie groups (types $A, B, C, D$) have a working character-sum/observable
  template:
  - Generalize from characters $\chi_\lambda$ to **zonal spherical functions** $\phi_\lambda$ on
    compact symmetric spaces $G/K$ (starting with Grassmannians $\mathrm{Gr}_{k, n}$ and
    $\mathrm{SU}(n)/\mathrm{SO}(n)$).
  - Package all proved families as instances of `HasCutoffProfile` in
    `SymmetricSpaceCutoff/Main.lean`.

---

## Verification & Quality Criteria

- Every completed `.lean` module must build cleanly with `lake build` under `-DwarningAsError=true`.
- Keep all open research targets clearly labeled as hypotheses / `axiom`-free conjectures (no
  `sorry` in committed core library files).
- Record negative results and numerical findings in `NOTES.md` or `paper/` alongside citations to
  Méliot [Mé14] (`arXiv:1210.0480`), Coulibaly-Pasquier (2026), and Teyssier [Tey26]
  (`arXiv:2509.23069`).
