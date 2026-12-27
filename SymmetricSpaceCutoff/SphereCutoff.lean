module

public import SymmetricSpaceCutoff.Sphere
public import SymmetricSpaceCutoff.Lindeberg
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cutoff Profiles on the Unit Sphere `S^{n-1}` (Separation & Total Variation)

Completes **Phase 1b** of `ROADMAP.md` for Brownian motion (generator `(1/2) Δ_{S^{n-1}}`) on the
unit sphere `S^{n-1}` (`n ≥ 3`):

- `sphereHeatKernel n t u = ∑' k, d_{n,k} * exp(-λ_{n,k} t / 2) * φ_{n,k}(u)`.
- `sphereSep n t = sepDistance (sphereHeatKernel n t)` and
  `sphereTV n t = tvDistance (sphereRadialMeasure n) (sphereHeatKernel n t)`.
- **`hasCutoffProfile_sphereSep`** (Coulibaly-Pasquier 2026 benchmark):
  at `t_n = 2 log n / (n - 1)` and `w_n = 2 / (n - 1)`,
  `sphereSep n (t_n + c * w_n) → gumbelProfile c = 1 - exp(-exp(-c))`.
- **`hasCutoffProfile_sphereTV`** (Question 5.1 rank-one TV cutoff profile):
  at `t_n = log n / (n - 1)` and `w_n = 1 / (n - 1)`,
  `sphereTV n (t_n + c * w_n) → erf (exp(-c / 2) / (2 √2)) = gaussianTVProfile (1 / (2 √2)) (c / 2)`.
-/

open Filter Topology MeasureTheory BigOperators Polynomial

public section

namespace SymmetricSpaceCutoff

/-! ### 1. Multiplicity Bounds, Casimir Surplus, and Heat Kernel Series -/

instance : Nonempty SphereCoord := ⟨⟨0, by norm_num, by norm_num⟩⟩

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hfs (le_trans hfa hfga)

/-- Exact product formula for `(r + 1)! * d_{n, r + 1}` (`n ≥ 3`). -/
theorem sphereMult_mul_factorial_eq {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    (Nat.factorial (r + 1) : ℝ) * sphereMult n (r + 1) =
      ((2 * r + n : ℕ) : ℝ) * ∏ j ∈ Finset.range r, ((n - 1 + j : ℕ) : ℝ) := by
  induction r with
  | zero =>
    unfold sphereMult
    have hn2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch : Nat.choose (1 + n - 3) 1 = n - 2 := by
      have : 1 + n - 3 = n - 2 := by omega
      rw [this, Nat.choose_one_right]
    have h2 : ((2 * 1 + n - 2 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (show 2 * 1 + n - 2 = n by omega)
    rw [hch, h2]
    simp [div_mul_cancel₀ _ hn2]
  | succ r ih =>
    have hmult := sphereMult_succ_mul (k := r + 1) hn
    have hfac : (Nat.factorial (r + 2) : ℝ) = ((r + 2 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2r : ((2 * (r + 1) + n - 2 : ℕ) : ℝ) = ((2 * r + n : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (r + 1) + n - 2 = 2 * r + n by omega)
    have hrn : ((r + 1 + n - 2 : ℕ) : ℝ) = ((n - 1 + r : ℕ) : ℝ) := by
      exact_mod_cast (show r + 1 + n - 2 = n - 1 + r by omega)
    have h2r_ne : ((2 * r + n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h2r, hrn] at hmult
    have hstep : (Nat.factorial (r + 2) : ℝ) * sphereMult n (r + 2) * ((2 * r + n : ℕ) : ℝ) =
        ((2 * (r + 1) + n : ℕ) : ℝ) * ((n - 1 + r : ℕ) : ℝ) *
          ((Nat.factorial (r + 1) : ℝ) * sphereMult n (r + 1)) := by
      rw [hfac]
      calc
        ((r + 2 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ) * sphereMult n (r + 2) *
            ((2 * r + n : ℕ) : ℝ)
            = (Nat.factorial (r + 1) : ℝ) *
                (sphereMult n (r + 2) * (((2 * r + n : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) := by ring
        _ = (Nat.factorial (r + 1) : ℝ) *
              (sphereMult n (r + 1) * (((2 * (r + 1) + n : ℕ) : ℝ) * ((n - 1 + r : ℕ) : ℝ))) := by
              rw [hmult]
        _ = _ := by ring
    rw [ih] at hstep
    rw [Finset.prod_range_succ]
    apply mul_right_cancel₀ h2r_ne
    calc
      (Nat.factorial (r + 2) : ℝ) * sphereMult n (r + 2) * ((2 * r + n : ℕ) : ℝ)
          = ((2 * (r + 1) + n : ℕ) : ℝ) * ((n - 1 + r : ℕ) : ℝ) *
              (((2 * r + n : ℕ) : ℝ) * ∏ j ∈ Finset.range r, ((n - 1 + j : ℕ) : ℝ)) := hstep
      _ = ((2 * (r + 1) + n : ℕ) : ℝ) *
            ((∏ j ∈ Finset.range r, ((n - 1 + j : ℕ) : ℝ)) * ((n - 1 + r : ℕ) : ℝ)) *
            ((2 * r + n : ℕ) : ℝ) := by ring

/-- Elementary factorial-multiplicity bound for `S^{n-1}` (`n ≥ 3`, `k ≥ 0`):
`k! * d_{n,k} ≤ n^k * exp(k(k - 1) / (2n))`. -/
theorem sphereMult_mul_factorial_le {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (Nat.factorial k : ℝ) * sphereMult n k ≤
      (n : ℝ) ^ k * Real.exp (((k : ℝ) * ((k : ℝ) - 1)) / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  cases k with
  | zero =>
    rw [sphereMult_zero hn]
    simp
  | succ m =>
    rw [sphereMult_mul_factorial_eq hn m]
    -- Divide by `n^(m+1)`: `(1 + 2m/n) * ∏_{j=0}^{m-1} (1 + (j - 1)/n) ≤ exp(m(m+1)/(2n))`
    have hfactor1 : ((2 * m + n : ℕ) : ℝ) ≤ (n : ℝ) * Real.exp ((2 * (m : ℝ)) / (n : ℝ)) := by
      have h1 : 1 + (2 * (m : ℝ)) / (n : ℝ) ≤ Real.exp ((2 * (m : ℝ)) / (n : ℝ)) := by
        linarith [Real.add_one_le_exp ((2 * (m : ℝ)) / (n : ℝ))]
      have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have heq : (n : ℝ) * (1 + 2 * (m : ℝ) / (n : ℝ)) = ((2 * m + n : ℕ) : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
    have hfactor_j : ∀ j ∈ Finset.range m,
        ((n - 1 + j : ℕ) : ℝ) ≤ (n : ℝ) * Real.exp (((j : ℝ) - 1) / (n : ℝ)) := by
      intro j _
      have h1 : 1 + ((j : ℝ) - 1) / (n : ℝ) ≤ Real.exp (((j : ℝ) - 1) / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (((j : ℝ) - 1) / (n : ℝ))]
      have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have heq : (n : ℝ) * (1 + ((j : ℝ) - 1) / (n : ℝ)) = ((n - 1 + j : ℕ) : ℝ) := by
        have h1n : 1 ≤ n := by omega
        rw [Nat.cast_add, Nat.cast_sub h1n]; push_cast; field_simp [hn_pos.ne']; ring
      linarith
    have hprod_le : ∏ j ∈ Finset.range m, ((n - 1 + j : ℕ) : ℝ) ≤
        (n : ℝ) ^ m * Real.exp (∑ j ∈ Finset.range m, ((j : ℝ) - 1) / (n : ℝ)) := by
      have h1 : ∏ j ∈ Finset.range m, ((n - 1 + j : ℕ) : ℝ) ≤
          ∏ j ∈ Finset.range m, ((n : ℝ) * Real.exp (((j : ℝ) - 1) / (n : ℝ))) :=
        prod_le_prod_nn _ (fun j _ => by positivity) hfactor_j
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum] at h1
      exact h1
    have hsum_exp : (2 * (m : ℝ)) / (n : ℝ) + ∑ j ∈ Finset.range m, ((j : ℝ) - 1) / (n : ℝ) =
        (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) / (2 * (n : ℝ)) := by
      have hsum_j : ∀ r : ℕ, ∑ j ∈ Finset.range r, (j : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hrew : ∑ j ∈ Finset.range m, ((j : ℝ) - 1) / (n : ℝ) =
          (∑ j ∈ Finset.range m, ((j : ℝ) - 1)) / (n : ℝ) := (Finset.sum_div _ _ _).symm
      rw [hrew, Finset.sum_sub_distrib, hsum_j m]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      field_simp [hn_pos.ne']
      ring
    calc
      ((2 * m + n : ℕ) : ℝ) * ∏ j ∈ Finset.range m, ((n - 1 + j : ℕ) : ℝ)
          ≤ ((n : ℝ) * Real.exp ((2 * (m : ℝ)) / (n : ℝ))) *
              ((n : ℝ) ^ m * Real.exp (∑ j ∈ Finset.range m, ((j : ℝ) - 1) / (n : ℝ))) :=
            mul_le_mul hfactor1 hprod_le (Finset.prod_nonneg fun j _ => by positivity) (by positivity)
      _ = (n : ℝ) ^ (m + 1) *
            Real.exp ((2 * (m : ℝ)) / (n : ℝ) + ∑ j ∈ Finset.range m, ((j : ℝ) - 1) / (n : ℝ)) := by
            rw [Real.exp_add, pow_succ]; ring
      _ = (n : ℝ) ^ (m + 1) * Real.exp ((((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) / (2 * (n : ℝ))) := by
            rw [hsum_exp]

/-- Uniform exponential-factorial dominance in the cutoff window:
whenever `n ≥ 3` and `log n + c ≥ 1`, for **every** `k ≥ 0`,
`d_{n,k} * exp(-λ_{n,k} * (log n + c) / (n - 1)) ≤ exp(-k * c) / k!`. -/
theorem sphereMult_mul_exp_le_pow_div_factorial {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : 1 ≤ Real.log (n : ℝ) + c) (k : ℕ) :
    sphereMult n k * Real.exp (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))) ≤
      Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmult := sphereMult_mul_factorial_le hn k
  have hdk_le : sphereMult n k ≤
      (n : ℝ) ^ k * Real.exp (((k : ℝ) * ((k : ℝ) - 1)) / (2 * (n : ℝ))) / (Nat.factorial k : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]; exact hmult
  -- Split `λ_{n,k} = k(n - 1) + k(k - 1)`
  have hlam : sphereEigenval n k = (k : ℝ) * ((n : ℝ) - 1) + (k : ℝ) * ((k : ℝ) - 1) := by
    unfold sphereEigenval; ring
  have hexp_split :
      Real.exp (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))) =
        ((n : ℝ) ^ k)⁻¹ * Real.exp (-(k : ℝ) * c) *
        Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))) := by
    have h1 : -sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) =
        (-((k : ℝ) * Real.log (n : ℝ)) + -(k : ℝ) * c) +
        -((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) := by
      rw [hlam]; field_simp [hn1_pos.ne']; ring
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
  -- Check Casimir surplus: `k(k-1)/(2n) - k(k-1)*(log n + c)/(n - 1) ≤ 0`
  have hsurplus : ((k : ℝ) * ((k : ℝ) - 1)) / (2 * (n : ℝ)) -
      ((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) ≤ 0 := by
    have hkk_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => simp
      | succ m =>
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    have hfrac : (1 : ℝ) / (2 * (n : ℝ)) ≤ (Real.log (n : ℝ) + c) / ((n : ℝ) - 1) := by
      have h1 : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / ((n : ℝ) - 1) :=
        div_le_div_of_nonneg_left zero_le_one hn1_pos (by linarith)
      have h2 : 1 / ((n : ℝ) - 1) ≤ (Real.log (n : ℝ) + c) / ((n : ℝ) - 1) :=
        div_le_div_of_nonneg_right hc hn1_pos.le
      exact le_trans h1 h2
    have hmul := mul_le_mul_of_nonneg_left hfrac hkk_nn
    have heq : (k : ℝ) * ((k : ℝ) - 1) * (1 / (2 * (n : ℝ))) =
        (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ)) := by ring
    linarith
  have hexp_le1 : Real.exp (((k : ℝ) * ((k : ℝ) - 1)) / (2 * (n : ℝ))) *
      Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
  calc
    sphereMult n k * Real.exp (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)))
        ≤ ((n : ℝ) ^ k * Real.exp (((k : ℝ) * ((k : ℝ) - 1)) / (2 * (n : ℝ))) / (Nat.factorial k : ℝ)) *
            (((n : ℝ) ^ k)⁻¹ * Real.exp (-(k : ℝ) * c) *
              Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)))) := by
          rw [← hexp_split]
          exact mul_le_mul_of_nonneg_right hdk_le (Real.exp_pos _).le
    _ = (Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ)) *
          (Real.exp (((k : ℝ) * ((k : ℝ) - 1)) / (2 * (n : ℝ))) *
            Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)))) := by
          have hnk : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_pos.ne'
          field_simp [hnk, hfac_pos.ne']
    _ ≤ (Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
    _ = Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ) := mul_one _

/-- Individual `k`-th mode of the radial heat kernel on `S^{n-1}` (generator `(1/2) Δ_{S^{n-1}}`). -/
@[expose] noncomputable def sphereHeatKernelTerm (n : ℕ) (t : ℝ) (u : SphereCoord) (k : ℕ) : ℝ :=
  sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) * spherePhi n k u.1

/-- Radial heat kernel density on `S^{n-1}` at time `t > 0`:
`p_t(u) = ∑' k, d_{n,k} * exp(-λ_{n,k} t / 2) * φ_{n,k}(u)`. -/
@[expose] noncomputable def sphereHeatKernel (n : ℕ) (t : ℝ) (u : SphereCoord) : ℝ :=
  ∑' k : ℕ, sphereHeatKernelTerm n t u k

/-- Total variation distance to stationarity on `S^{n-1}` at time `t`. -/
@[expose] noncomputable def sphereTV (n : ℕ) (t : ℝ) : ℝ :=
  tvDistance (sphereRadialMeasure n) (sphereHeatKernel n t)

/-- Separation distance to stationarity on `S^{n-1}` at time `t`. -/
@[expose] noncomputable def sphereSep (n : ℕ) (t : ℝ) : ℝ :=
  sepDistance (sphereHeatKernel n t)

/-- Summability of the heat kernel terms for all `n ≥ 3` and `t > 0`. -/
theorem summable_sphereHeatKernelTerm {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (u : SphereCoord) :
    Summable (sphereHeatKernelTerm n t u) := by
  -- Use `sphereMult_mul_exp_le_pow_div_factorial` with `c = max (1 - log n) ((n - 1) * t / 2 - log n)`?
  -- Even simpler: for fixed `n, t > 0`, `λ_{n,k} t / 2 ≥ k² t / 2` and `d_{n,k} ≤ n^k exp(k² / (2n)) / k!`,
  -- wait: `sphereMult_mul_exp_le_pow_div_factorial` works whenever `(n - 1) * (t / 2) ≥ 1`,
  -- and for general `t > 0`, `d_{n,k} * exp(-λ_{n,k} t / 2)` is bounded by `C * exp(-k² t / 4)` for `k` large!
  -- Actually: `k! * d_{n,k} ≤ n^k * exp(k² / (2n))`, and `k! ≥ 1`, so `d_{n,k} ≤ (n * exp(k / (2n)))^k`?
  -- No, `exp(k(k-1)/(2n))` grows like `exp(k²/(2n))`, whereas `exp(-k² t / 2)` decays like `exp(-k² t / 2)` —
  -- if `t < 1/n`, `exp(k²/(2n))` beats `exp(-k² t / 2)`!
  -- Instead, for ANY `t > 0`, `d_{n,k}` is POLYNOMIAL in `k` (`d_{n,k} ≤ (k + n)^n`!),
  -- while `exp(-k² t / 2) ≤ exp(-k t / 2)` decays EXPONENTIALLY in `k`!
  -- Even better: `d_{n,k} ≤ (2k + n) * (k + n)^k`? No, `choose (k + n - 3) k = choose (k + n - 3) (n - 3) ≤ (k + n)^(n - 3)`!
  -- YES!! `Nat.choose (k + n - 3) k = Nat.choose (k + n - 3) (n - 3) ≤ (k + n)^(n - 3)`!
  -- And `((k + n)^n) * exp(-k * t / 2)` is summable for EVERY `t > 0`!
  have hpoly : ∀ k : ℕ, sphereMult n k ≤ ((2 * k + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) ^ (n - 3) := by
    intro k
    unfold sphereMult
    have hch_symm : Nat.choose (k + n - 3) k = Nat.choose (k + n - 3) (n - 3) := by
      have h1 : k + n - 3 - k = n - 3 := by omega
      rw [← h1]; exact (Nat.choose_symm (by omega)).symm
    have hch_le : Nat.choose (k + n - 3) (n - 3) ≤ (k + n) ^ (n - 3) := by
      calc Nat.choose (k + n - 3) (n - 3) ≤ (k + n - 3) ^ (n - 3) := Nat.choose_le_pow _ _
        _ ≤ (k + n) ^ (n - 3) := Nat.pow_le_pow_left (by omega) _
    have hn2_ge1 : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 2 by omega)
    have h2k_le : ((2 * k + n - 2 : ℕ) : ℝ) ≤ ((2 * k + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + n - 2 ≤ 2 * k + n)
    have hdiv_le : ((2 * k + n - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ ((2 * k + n : ℕ) : ℝ) :=
      le_trans (div_le_self (by positivity) hn2_ge1) h2k_le
    rw [hch_symm]
    exact mul_le_mul hdiv_le (by exact_mod_cast hch_le) (by positivity) (by positivity)
  -- Bound `((2k + n) * (k + n)^(n-3)) * exp(-k² t / 2)` by a geometric series `C * (exp(-t / 4))^k`
  -- Wait: for `k ≥ 1`, `exp(-λ_{n,k} t / 2) ≤ exp(-k * t / 2) = (exp(-t/4))^k * exp(-k * t / 4)`.
  -- And `((2k + n) * (k + n)^(n-3)) * exp(-k * t / 4) → 0` as `k → ∞`, hence bounded!
  have hlt : Real.exp (-t / 4) < 1 := by
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have htend : Tendsto (fun k : ℕ => ((2 * k + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) ^ (n - 3) *
      Real.exp (-(k : ℝ) * t / 4)) atTop (𝓝 0) := by
    -- Bound `(2k + n) * (k + n)^(n-3) ≤ 2 * (k + n)^(n - 2)` and use `x^m * exp(-a x) → 0`
    have hpow : Tendsto (fun x : ℝ => x ^ (n - 2) * Real.exp (-(t / 4) * x)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n - 2)
      have h2 : Tendsto (fun x : ℝ => (t / 4) * x) atTop atTop :=
        tendsto_id.const_mul_atTop (by linarith)
      have h3 : Tendsto (fun x : ℝ => ((t / 4) ^ (n - 2))⁻¹ *
          (((t / 4) * x) ^ (n - 2) * Real.exp (-((t / 4) * x)))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (h1.comp h2).const_mul ((t / 4) ^ (n - 2))⁻¹
      refine h3.congr fun x => ?_
      rw [mul_pow]
      have ht4 : (t / 4) ^ (n - 2) ≠ 0 := pow_ne_zero _ (by linarith)
      field_simp [ht4]
    have hcomp : Tendsto (fun k : ℕ => ((k + n : ℕ) : ℝ) ^ (n - 2) *
        Real.exp (-(t / 4) * ((k + n : ℕ) : ℝ))) atTop (𝓝 0) :=
      hpow.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n))
    have hdom : Tendsto (fun k : ℕ => (2 * Real.exp ((t / 4) * (n : ℝ))) *
        (((k + n : ℕ) : ℝ) ^ (n - 2) * Real.exp (-(t / 4) * ((k + n : ℕ) : ℝ)))) atTop (𝓝 0) := by
      simpa using hcomp.const_mul (2 * Real.exp ((t / 4) * (n : ℝ)))
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hdom
    have h2kn : ((2 * k + n : ℕ) : ℝ) ≤ 2 * ((k + n : ℕ) : ℝ) := by push_cast; linarith
    have hexp_eq : Real.exp (-(k : ℝ) * t / 4) =
        Real.exp ((t / 4) * (n : ℝ)) * Real.exp (-(t / 4) * ((k + n : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hpow_eq : ((k + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) ^ (n - 3) = ((k + n : ℕ) : ℝ) ^ (n - 2) := by
      rw [← pow_succ']; congr 1; omega
    rw [hexp_eq]
    have hstep1 : ((2 * k + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) ^ (n - 3) *
        (Real.exp ((t / 4) * (n : ℝ)) * Real.exp (-(t / 4) * ((k + n : ℕ) : ℝ))) ≤
        (2 * ((k + n : ℕ) : ℝ)) * ((k + n : ℕ) : ℝ) ^ (n - 3) *
        (Real.exp ((t / 4) * (n : ℝ)) * Real.exp (-(t / 4) * ((k + n : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2kn (by positivity)) (by positivity)
    have hstep2 : (2 * ((k + n : ℕ) : ℝ)) * ((k + n : ℕ) : ℝ) ^ (n - 3) *
        (Real.exp ((t / 4) * (n : ℝ)) * Real.exp (-(t / 4) * ((k + n : ℕ) : ℝ))) =
        (2 * Real.exp ((t / 4) * (n : ℝ))) *
          (((k + n : ℕ) : ℝ) ^ (n - 2) * Real.exp (-(t / 4) * ((k + n : ℕ) : ℝ))) := by
      rw [← hpow_eq]; ring
    linarith
  rcases eventually_atTop.mp (htend.eventually (Iio_mem_nhds one_pos)) with ⟨N, hN⟩
  refine (summable_nat_add_iff N).mp ?_
  have hgeom : Summable (fun k : ℕ => (Real.exp (-t / 4)) ^ (k + N)) := by
    have h1 := summable_geometric_of_lt_one (Real.exp_pos _).le hlt
    exact (summable_nat_add_iff N).mpr h1
  refine Summable.of_norm_bounded hgeom fun k => ?_
  unfold sphereHeatKernelTerm
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sphereMult_pos hn),
    abs_of_pos (Real.exp_pos _)]
  have hphi : |spherePhi n (k + N) u.1| ≤ 1 := abs_spherePhi_le_one hn (k + N) u.2
  have hlam_ge : ((k + N : ℕ) : ℝ) ≤ sphereEigenval n (k + N) := by
    unfold sphereEigenval
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hk_nn : (0 : ℝ) ≤ ((k + N : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hexp_le : Real.exp (-sphereEigenval n (k + N) * t / 2) ≤
      Real.exp (-((k + N : ℕ) : ℝ) * t / 4) * (Real.exp (-t / 4)) ^ (k + N) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hsmall : ((2 * (k + N) + n : ℕ) : ℝ) * ((k + N + n : ℕ) : ℝ) ^ (n - 3) *
      Real.exp (-((k + N : ℕ) : ℝ) * t / 4) ≤ 1 := (hN (k + N) (by omega)).le
  calc
    sphereMult n (k + N) * Real.exp (-sphereEigenval n (k + N) * t / 2) * |spherePhi n (k + N) u.1|
        ≤ sphereMult n (k + N) * Real.exp (-sphereEigenval n (k + N) * t / 2) * 1 :=
          mul_le_mul_of_nonneg_left hphi
            (mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le)
    _ = sphereMult n (k + N) * Real.exp (-sphereEigenval n (k + N) * t / 2) := mul_one _
    _ ≤ (((2 * (k + N) + n : ℕ) : ℝ) * ((k + N + n : ℕ) : ℝ) ^ (n - 3)) *
          (Real.exp (-((k + N : ℕ) : ℝ) * t / 4) * (Real.exp (-t / 4)) ^ (k + N)) :=
          mul_le_mul (hpoly (k + N)) hexp_le (Real.exp_pos _).le (by positivity)
    _ = (((2 * (k + N) + n : ℕ) : ℝ) * ((k + N + n : ℕ) : ℝ) ^ (n - 3) *
          Real.exp (-((k + N : ℕ) : ℝ) * t / 4)) * (Real.exp (-t / 4)) ^ (k + N) := by ring
    _ ≤ 1 * (Real.exp (-t / 4)) ^ (k + N) :=
          mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = (Real.exp (-t / 4)) ^ (k + N) := one_mul _

/-! ### 2. Exact Separation Distance Cutoff Profile on `S^{n-1}` (Coulibaly-Pasquier 2026) -/

/-- Fixed-`k` uniform convergence `φ_{n,k}(u) → u^k` on `[-1, 1]` as `n → ∞`. -/
theorem tendsto_spherePhi_pow (k : ℕ) :
    Tendsto (fun n : ℕ => ⨆ u : SphereCoord, |spherePhi n k u.1 - u.1 ^ k|) atTop (𝓝 0) := by
  -- Prove uniform bound `∀ ε > 0, ∀ᶠ n, ∀ u : SphereCoord, |φ_{n,k}(u) - u^k| < ε` by induction on `k`
  suffices hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ u : SphereCoord, |spherePhi n k u.1 - u.1 ^ k| ≤ ε by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnn : 0 ≤ ⨆ u : SphereCoord, |spherePhi n k u.1 - u.1 ^ k| :=
      le_ciSup_of_le ⟨ε / 2, by rintro _ ⟨u, rfl⟩; exact hN n hn u⟩ ⟨0, by norm_num, by norm_num⟩
        (abs_nonneg _)
    rw [abs_of_nonneg hnn]
    have hle : ⨆ u : SphereCoord, |spherePhi n k u.1 - u.1 ^ k| ≤ ε / 2 :=
      ciSup_le fun u => hN n hn u
    linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      intro ε hε
      filter_upwards with n u
      simp [spherePhi, spherePhiPoly, hε.le]
    | 1 =>
      intro ε hε
      filter_upwards with n u
      simp [spherePhi, spherePhiPoly, hε.le]
    | m + 2 =>
      intro ε hε
      have hih1 := ih (m + 1) (by omega) (ε / 4) (by linarith)
      have hcoeff1 : Tendsto (fun n : ℕ => ((2 * m + n : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ) - 1)
          atTop (𝓝 0) := by
        have hlim : Tendsto (fun n : ℕ => (((m + 1 : ℕ) : ℝ)) / ((m + n - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have hden : Tendsto (fun n : ℕ => ((m + n - 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩)
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul ((m + 1 : ℕ) : ℝ)
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hne : ((m + n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnum : ((2 * m + n : ℕ) : ℝ) - ((m + n - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
          have : 2 * m + n = (m + n - 1) + (m + 1) := by omega
          have hcast : ((2 * m + n : ℕ) : ℝ) = ((m + n - 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
        field_simp [hne]; linarith
      have hcoeff2 : Tendsto (fun n : ℕ => ((m + 1 : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ))
          atTop (𝓝 0) := by
        have hden : Tendsto (fun n : ℕ => ((m + n - 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩)
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul ((m + 1 : ℕ) : ℝ)
      have hc1 := hcoeff1.eventually (Metric.ball_mem_nhds (0 : ℝ) (by linarith : (0 : ℝ) < ε / 4))
      have hc2 := hcoeff2.eventually (Metric.ball_mem_nhds (0 : ℝ) (by linarith : (0 : ℝ) < ε / 4))
      filter_upwards [hih1, hc1, hc2, eventually_ge_atTop 3] with n hn1 h1 h2 hn3 u
      rw [Real.dist_eq, sub_zero] at h1 h2
      have hphi1 : |spherePhi n (m + 1) u.1| ≤ 1 := abs_spherePhi_le_one hn3 (m + 1) u.2
      have hphi0 : |spherePhi n m u.1| ≤ 1 := abs_spherePhi_le_one hn3 m u.2
      have hu1 : |u.1| ≤ 1 := abs_le.mpr u.2
      -- Expand `φ_{n, m+2}(u) - u^(m+2)` via recurrence
      have hrec : spherePhi n (m + 2) u.1 =
          (((2 * m + n : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ)) * u.1 * spherePhi n (m + 1) u.1 -
          (((m + 1 : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ)) * spherePhi n m u.1 := by
        unfold spherePhi; simp [spherePhiPoly]
      rw [hrec]
      have hsplit : (((2 * m + n : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ)) * u.1 * spherePhi n (m + 1) u.1 -
          (((m + 1 : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ)) * spherePhi n m u.1 - u.1 ^ (m + 2) =
          ((((2 * m + n : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ) - 1) * (u.1 * spherePhi n (m + 1) u.1) +
          u.1 * (spherePhi n (m + 1) u.1 - u.1 ^ (m + 1))) -
          (((m + 1 : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ)) * spherePhi n m u.1 := by
        rw [pow_succ']; ring
      rw [hsplit]
      have ht1 := abs_sub
        ((((2 * m + n : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ) - 1) * (u.1 * spherePhi n (m + 1) u.1) +
          u.1 * (spherePhi n (m + 1) u.1 - u.1 ^ (m + 1)))
        ((((m + 1 : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ)) * spherePhi n m u.1)
      have ht2 := abs_add_le
        ((((2 * m + n : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ) - 1) * (u.1 * spherePhi n (m + 1) u.1))
        (u.1 * (spherePhi n (m + 1) u.1 - u.1 ^ (m + 1)))
      have hb1 : |(((2 * m + n : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ) - 1) *
          (u.1 * spherePhi n (m + 1) u.1)| ≤ ε / 4 := by
        rw [abs_mul, abs_mul]
        have hprod1 : |u.1| * |spherePhi n (m + 1) u.1| ≤ 1 := by
          calc |u.1| * |spherePhi n (m + 1) u.1| ≤ 1 * 1 := mul_le_mul hu1 hphi1 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc
          |(((2 * m + n : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ) - 1)| * (|u.1| * |spherePhi n (m + 1) u.1|)
              ≤ (ε / 4) * 1 := mul_le_mul h1.le hprod1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith)
          _ = ε / 4 := mul_one _
      have hb2 : |u.1 * (spherePhi n (m + 1) u.1 - u.1 ^ (m + 1))| ≤ ε / 4 := by
        rw [abs_mul]
        calc |u.1| * |spherePhi n (m + 1) u.1 - u.1 ^ (m + 1)|
            ≤ 1 * (ε / 4) := mul_le_mul hu1 (hn1 u) (abs_nonneg _) zero_le_one
          _ = ε / 4 := one_mul _
      have hb3 : |(((m + 1 : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ)) * spherePhi n m u.1| ≤ ε / 4 := by
        rw [abs_mul]
        calc |(((m + 1 : ℕ) : ℝ) / ((m + n - 1 : ℕ) : ℝ))| * |spherePhi n m u.1|
            ≤ (ε / 4) * 1 := mul_le_mul h2.le hphi0 (abs_nonneg _) (by linarith)
          _ = ε / 4 := mul_one _
      linarith

/-- Fixed-`k` convergence of the spectral weight `d_{n,k} * exp(-λ_{n,k} * (log n + c) / (n - 1)) → exp(-k c) / k!`. -/
theorem tendsto_sphereMult_mul_exp (k : ℕ) (c : ℝ) :
    Tendsto
      (fun n : ℕ => sphereMult n k *
        Real.exp (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))))
      atTop (𝓝 (Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ))) := by
  -- Factor `d_{n,k} * exp(-λ_{n,k} (log n + c) / (n - 1))` as
  -- `(k! * d_{n,k} / n^k) * (exp(-k c) / k!) * exp(-k(k-1) (log n + c) / (n - 1))`
  have h1 : Tendsto (fun n : ℕ => (Nat.factorial k : ℝ) * sphereMult n k / (n : ℝ) ^ k)
      atTop (𝓝 1) := by
    cases k with
    | zero =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      simp [sphereMult_zero hn]
    | succ m =>
      -- Use exact formula `(m+1)! * d_{n, m+1} = (2m + n) * ∏_{j < m} (n - 1 + j)`
      -- Each factor divided by `n` tends to `1`!
      have hfactor_lim : Tendsto
          (fun n : ℕ => (((2 * m + n : ℕ) : ℝ) / (n : ℝ)) *
            ∏ j ∈ Finset.range m, (((n - 1 + j : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
        have hA : Tendsto (fun n : ℕ => ((2 * m + n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ => (2 * (m : ℝ)) / (n : ℝ) + 1) atTop (𝓝 1) := by
            have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
            simpa [div_eq_mul_inv] using (hinv.const_mul (2 * (m : ℝ))).add tendsto_const_nhds
          refine h0.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn_ne]
        have hB : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range m, (((n - 1 + j : ℕ) : ℝ) / (n : ℝ)))
            atTop (𝓝 1) := by
          have hpt : ∀ j : ℕ,
              Tendsto (fun n : ℕ => ((n - 1 + j : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
            intro j
            have h0 : Tendsto (fun n : ℕ => 1 + ((j : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
              have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
              simpa [div_eq_mul_inv] using tendsto_const_nhds.add (hinv.const_mul ((j : ℝ) - 1))
            refine h0.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_add, Nat.cast_sub hn]; push_cast; field_simp [hn_ne]; ring
          have hprod_tend : ∀ r : ℕ,
              Tendsto (fun n : ℕ => ∏ j ∈ Finset.range r, (((n - 1 + j : ℕ) : ℝ) / (n : ℝ)))
                atTop (𝓝 1) := by
            intro r
            induction r with
            | zero => simp
            | succ r ih =>
              simp_rw [Finset.prod_range_succ]
              simpa using ih.mul (hpt r)
          exact hprod_tend m
        simpa using hA.mul hB
      refine hfactor_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [sphereMult_mul_factorial_eq hn m, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_range, pow_succ']
      field_simp [hn_ne]
  have h2 : Tendsto
      (fun n : ℕ => Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))))
      atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun n : ℕ => (Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
      -- Bound `|log n + c| / (n - 1) ≤ (2 * √n + |c|) / (n - 1) → 0`
      have hsq : Tendsto (fun n : ℕ => (2 * Real.sqrt (n : ℝ) + |c|) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 2
        have h2 : Tendsto (fun n : ℕ => |c| / (n : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul |c|
        have h3 : Tendsto (fun n : ℕ => 2 * (2 / Real.sqrt (n : ℝ) + |c| / (n : ℝ))) atTop (𝓝 0) := by
          simpa using (h1.add h2).const_mul 2
        refine squeeze_zero' ?_ ?_ h3
        · filter_upwards [eventually_ge_atTop 2] with n hn
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact div_nonneg (by positivity) (by linarith)
        · filter_upwards [eventually_ge_atTop 2] with n hn
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hden : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
          have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
          calc
            (2 * Real.sqrt (n : ℝ) + |c|) / ((n : ℝ) - 1)
                ≤ (2 * Real.sqrt (n : ℝ) + |c|) / ((n : ℝ) / 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by linarith) hden
            _ = 2 * (2 / Real.sqrt (n : ℝ) + |c| / (n : ℝ)) := by
                  have hsq_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                    Real.mul_self_sqrt (by linarith)
                  field_simp [(by linarith : (n : ℝ) ≠ 0), hsqn_pos.ne']
                  nlinarith
      refine squeeze_zero_norm' ?_ hsq
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hn1_pos]
      refine div_le_div_of_nonneg_right ?_ hn1_pos.le
      have hlog_le : |Real.log (n : ℝ)| ≤ 2 * Real.sqrt (n : ℝ) := by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ)))
        have h2 : Real.log (Real.sqrt (n : ℝ)) = Real.log (n : ℝ) / 2 := Real.log_sqrt (by linarith)
        linarith
      linarith [abs_add_le (Real.log (n : ℝ)) c]
    have hmul : Tendsto
        (fun n : ℕ => -((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)))
        atTop (𝓝 0) := by
      simpa using hlog_div.const_mul (-((k : ℝ) * ((k : ℝ) - 1)))
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hmul
  have hcomb : Tendsto
      (fun n : ℕ => ((Nat.factorial k : ℝ) * sphereMult n k / (n : ℝ) ^ k) *
        (Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ)) *
        Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))))
      atTop (𝓝 (Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ))) := by
    simpa using (h1.mul tendsto_const_nhds).mul h2
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_ne : ((n : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hlam : sphereEigenval n k = (k : ℝ) * ((n : ℝ) - 1) + (k : ℝ) * ((k : ℝ) - 1) := by
    unfold sphereEigenval; ring
  have hexp_split :
      Real.exp (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))) =
        ((n : ℝ) ^ k)⁻¹ * Real.exp (-(k : ℝ) * c) *
        Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))) := by
    have harg : -sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) =
        (-((k : ℝ) * Real.log (n : ℝ)) + -(k : ℝ) * c) +
        -((k : ℝ) * ((k : ℝ) - 1)) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) := by
      rw [hlam]; field_simp [hn1_ne]; ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
  rw [hexp_split]
  have hnk : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_pos.ne'
  field_simp [hnk, hfac_ne]

/-- **Coulibaly-Pasquier (2026) Separation-Distance Cutoff Profile on `S^{n-1}`:**
at `t_n = 2 log n / (n - 1)` and `w_n = 2 / (n - 1)`,
`sphereSep n (t_n + c * w_n) → gumbelProfile c = 1 - exp(-exp(-c))`. -/
theorem hasCutoffProfile_sphereSep :
    HasCutoffProfile sphereSep
      (fun n => 2 * Real.log (n : ℝ) / ((n : ℝ) - 1))
      (fun n => 2 / ((n : ℝ) - 1))
      gumbelProfile := by
  intro c
  unfold sphereSep sepDistance gumbelProfile
  suffices hinf : Tendsto
      (fun n : ℕ => ⨅ u : SphereCoord,
        sphereHeatKernel n (2 * Real.log (n : ℝ) / ((n : ℝ) - 1) + c * (2 / ((n : ℝ) - 1))) u)
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinf
  -- Uniform convergence `p_{t_n}(u) → exp(exp(-c) * u)` on `SphereCoord = [-1, 1]`!
  set t : ℕ → ℝ := fun n => 2 * Real.log (n : ℝ) / ((n : ℝ) - 1) + c * (2 / ((n : ℝ) - 1))
  have ht_half : ∀ n : ℕ, t n / 2 = (Real.log (n : ℝ) + c) / ((n : ℝ) - 1) := by
    intro n; simp only [t]; ring
  suffices hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ u : SphereCoord, |sphereHeatKernel n (t n) u - Real.exp (Real.exp (-c) * u.1)| ≤ ε by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hlow : Real.exp (-Real.exp (-c)) - ε / 2 ≤
        ⨅ u : SphereCoord, sphereHeatKernel n (t n) u := by
      refine le_ciInf fun u => ?_
      have h1 := (abs_le.mp (hN n hn u)).1
      have h2 : Real.exp (-Real.exp (-c)) ≤ Real.exp (Real.exp (-c) * u.1) := by
        apply Real.exp_le_exp.mpr
        nlinarith [u.2.1, Real.exp_pos (-c)]
      linarith
    have hhi : ⨅ u : SphereCoord, sphereHeatKernel n (t n) u ≤
        Real.exp (-Real.exp (-c)) + ε / 2 := by
      have hbdd : BddBelow (Set.range (sphereHeatKernel n (t n))) :=
        ⟨Real.exp (-Real.exp (-c)) - ε / 2, by
          rintro _ ⟨u, rfl⟩
          have h1 := (abs_le.mp (hN n hn u)).1
          have h2 : Real.exp (-Real.exp (-c)) ≤ Real.exp (Real.exp (-c) * u.1) := by
            apply Real.exp_le_exp.mpr; nlinarith [u.2.1, Real.exp_pos (-c)]
          linarith⟩
      have hmin := ciInf_le hbdd ⟨-1, le_rfl, by norm_num⟩
      have h1 := (abs_le.mp (hN n hn ⟨-1, le_rfl, by norm_num⟩)).2
      simp only [mul_neg, mul_one] at h1
      linarith
    constructor <;> linarith
  -- Prove uniform convergence via arbitrary-`K` truncation + `sphereMult_mul_exp_le_pow_div_factorial`
  intro ε hε
  set a : ℝ := Real.exp (-c)
  have ha_pos : 0 < a := Real.exp_pos _
  -- Choose `K` so that the exponential tail `∑_{k ≥ K} a^k / k! < ε / 3`
  have hhasSum : HasSum (fun k : ℕ => a ^ k / (Nat.factorial k : ℝ)) (Real.exp a) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp a
  have htend_part : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, a ^ k / (Nat.factorial k : ℝ))
      atTop (𝓝 (Real.exp a)) := hhasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (htend_part.eventually (Ioi_mem_nhds (show Real.exp a - ε / 3 < Real.exp a by linarith)))
  have htail_K : ∑' k : ℕ, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) < ε / 3 := by
    have hsplit := hhasSum.summable.sum_add_tsum_nat_add K
    rw [hhasSum.tsum_eq] at hsplit
    linarith [hK K le_rfl]
  -- For each `k < K`, `d_{n,k} e^{-λ_{n,k} t_n / 2} φ_{n,k}(u) → (a^k / k!) u^k` uniformly on `[-1, 1]`
  have hfin_lim : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ u : SphereCoord,
        |sphereHeatKernelTerm n (t n) u k - a ^ k / (Nat.factorial k : ℝ) * u.1 ^ k| ≤
          ε / (3 * ((K : ℝ) + 1)) := by
    intro k
    have hcoeff := tendsto_sphereMult_mul_exp k c
    have hphi := tendsto_spherePhi_pow k
    have hpow_eq : Real.exp (-(k : ℝ) * c) = a ^ k := by
      simp only [a, ← Real.exp_nat_mul]; congr 1; ring
    rw [hpow_eq] at hcoeff
    set δ : ℝ := ε / (6 * ((K : ℝ) + 1) * (a ^ k / (Nat.factorial k : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have hc_ev := hcoeff.eventually (Metric.ball_mem_nhds _ hδ_pos)
    have hp_ev := hphi.eventually (Metric.ball_mem_nhds _ hδ_pos)
    filter_upwards [hc_ev, hp_ev, eventually_ge_atTop 3] with n hcn hpn hn3 u
    rw [Real.dist_eq] at hcn
    rw [Real.dist_eq, sub_zero] at hpn
    have hphi_u : |spherePhi n k u.1 - u.1 ^ k| ≤ δ := by
      have hbdd : BddAbove (Set.range fun v : SphereCoord => |spherePhi n k v.1 - v.1 ^ k|) :=
        ⟨2, by
          rintro _ ⟨v, rfl⟩
          have h1 := abs_spherePhi_le_one hn3 k v.2
          have h2 : |v.1 ^ k| ≤ 1 := by
            rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr v.2)
          linarith [abs_sub (spherePhi n k v.1) (v.1 ^ k)]⟩
      have hle := le_ciSup hbdd u
      have hnn : 0 ≤ ⨆ v : SphereCoord, |spherePhi n k v.1 - v.1 ^ k| :=
        le_trans (abs_nonneg _) hle
      rw [abs_of_nonneg hnn] at hpn
      linarith
    have hphi_le1 : |spherePhi n k u.1| ≤ 1 := abs_spherePhi_le_one hn3 k u.2
    unfold sphereHeatKernelTerm
    rw [show -sphereEigenval n k * t n / 2 =
      -sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) by rw [← ht_half]; ring]
    set w := sphereMult n k * Real.exp (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)))
    set w₀ := a ^ k / (Nat.factorial k : ℝ)
    have hsplit : w * spherePhi n k u.1 - w₀ * u.1 ^ k =
        (w - w₀) * spherePhi n k u.1 + w₀ * (spherePhi n k u.1 - u.1 ^ k) := by ring
    rw [hsplit]
    have ht := abs_add_le ((w - w₀) * spherePhi n k u.1) (w₀ * (spherePhi n k u.1 - u.1 ^ k))
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w₀)] at ht
    have hb1 : |w - w₀| * |spherePhi n k u.1| ≤ δ := by
      calc |w - w₀| * |spherePhi n k u.1| ≤ δ * 1 := mul_le_mul hcn.le hphi_le1 (abs_nonneg _) hδ_pos.le
        _ = δ := mul_one _
    have hb2 : w₀ * |spherePhi n k u.1 - u.1 ^ k| ≤ w₀ * δ :=
      mul_le_mul_of_nonneg_left hphi_u (by positivity)
    have hsum_le : δ + w₀ * δ = ε / (6 * ((K : ℝ) + 1)) := by
      simp only [δ, w₀]
      have hden1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hden2 : (0 : ℝ) < a ^ k / (Nat.factorial k : ℝ) + 1 := by positivity
      field_simp [hden1.ne', hden2.ne']
      ring
    linarith [show ε / (6 * ((K : ℝ) + 1)) ≤ ε / (3 * ((K : ℝ) + 1)) by
      exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)]
  have hfin_all : ∀ᶠ n : ℕ in atTop,
      ∀ k ∈ Finset.range K, ∀ u : SphereCoord,
        |sphereHeatKernelTerm n (t n) u k - a ^ k / (Nat.factorial k : ℝ) * u.1 ^ k| ≤
          ε / (3 * ((K : ℝ) + 1)) :=
    (eventually_all_finset (Finset.range K)).mpr fun k _ => hfin_lim k
  have hlog_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) + c :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hfin_all, hlog_ge1, eventually_ge_atTop 3] with n hfin hlc hn3 u
  have ht_pos : 0 < t n := by
    have h1 := ht_half n
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have : 0 < t n / 2 := by rw [h1]; exact div_pos (by linarith) hn1
    linarith
  have hs_n := summable_sphereHeatKernelTerm hn3 ht_pos u
  have hs_exp : HasSum (fun k : ℕ => a ^ k / (Nat.factorial k : ℝ) * u.1 ^ k) (Real.exp (a * u.1)) := by
    have h1 : HasSum (fun k : ℕ => (a * u.1) ^ k / (Nat.factorial k : ℝ)) (Real.exp (a * u.1)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (a * u.1)
    exact h1.congr_fun fun k => by rw [mul_pow, mul_div_right_comm]
  -- Split both series at `K`
  unfold sphereHeatKernel
  rw [← hs_n.sum_add_tsum_nat_add K, ← hs_exp.tsum_eq, ← hs_exp.summable.sum_add_tsum_nat_add K]
  have hsplit :
      (∑ k ∈ Finset.range K, sphereHeatKernelTerm n (t n) u k +
        ∑' k, sphereHeatKernelTerm n (t n) u (k + K)) -
      (∑ k ∈ Finset.range K, a ^ k / (Nat.factorial k : ℝ) * u.1 ^ k +
        ∑' k, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) * u.1 ^ (k + K)) =
      (∑ k ∈ Finset.range K, (sphereHeatKernelTerm n (t n) u k -
        a ^ k / (Nat.factorial k : ℝ) * u.1 ^ k)) +
      (∑' k, sphereHeatKernelTerm n (t n) u (k + K)) -
      (∑' k, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) * u.1 ^ (k + K)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have htri1 := abs_sub
    ((∑ k ∈ Finset.range K, (sphereHeatKernelTerm n (t n) u k -
      a ^ k / (Nat.factorial k : ℝ) * u.1 ^ k)) +
      ∑' k, sphereHeatKernelTerm n (t n) u (k + K))
    (∑' k, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) * u.1 ^ (k + K))
  have htri2 := abs_add_le
    (∑ k ∈ Finset.range K, (sphereHeatKernelTerm n (t n) u k -
      a ^ k / (Nat.factorial k : ℝ) * u.1 ^ k))
    (∑' k, sphereHeatKernelTerm n (t n) u (k + K))
  -- 1. Finite prefix bound `≤ ε / 3`
  have hpref_le : |∑ k ∈ Finset.range K, (sphereHeatKernelTerm n (t n) u k -
      a ^ k / (Nat.factorial k : ℝ) * u.1 ^ k)| ≤ ε / 3 := by
    calc
      |∑ k ∈ Finset.range K, _|
          ≤ ∑ k ∈ Finset.range K,
              |sphereHeatKernelTerm n (t n) u k - a ^ k / (Nat.factorial k : ℝ) * u.1 ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range K, (ε / (3 * ((K : ℝ) + 1))) :=
            Finset.sum_le_sum fun k hk => hfin k hk u
      _ = (K : ℝ) * (ε / (3 * ((K : ℝ) + 1))) := by simp
      _ ≤ ε / 3 := by
            have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
  -- 2. Heat kernel tail bound `≤ ∑' k, a^(k+K) / (k+K)! < ε / 3`
  have hs_tail_a : Summable (fun k : ℕ => a ^ (k + K) / (Nat.factorial (k + K) : ℝ)) :=
    (summable_nat_add_iff K).mpr hhasSum.summable
  have htail_n : |∑' k, sphereHeatKernelTerm n (t n) u (k + K)| ≤
      ∑' k, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) := by
    have hs_nK : Summable (fun k : ℕ => sphereHeatKernelTerm n (t n) u (k + K)) :=
      (summable_nat_add_iff K).mpr hs_n
    calc
      |∑' k, sphereHeatKernelTerm n (t n) u (k + K)|
          = ‖∑' k, sphereHeatKernelTerm n (t n) u (k + K)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k, ‖sphereHeatKernelTerm n (t n) u (k + K)‖ := norm_tsum_le_tsum_norm hs_nK.norm
      _ ≤ ∑' k, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) := by
            refine hs_nK.norm.tsum_le_tsum (fun k => ?_) hs_tail_a
            unfold sphereHeatKernelTerm
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sphereMult_pos hn3),
              abs_of_pos (Real.exp_pos _)]
            have hphi := abs_spherePhi_le_one hn3 (k + K) u.2
            have hdom := sphereMult_mul_exp_le_pow_div_factorial hn3 hlc (k + K)
            have hpow_eq : Real.exp (-((k + K : ℕ) : ℝ) * c) = a ^ (k + K) := by
              simp only [a, ← Real.exp_nat_mul]; congr 1; ring
            rw [hpow_eq] at hdom
            rw [show -sphereEigenval n (k + K) * t n / 2 =
              -sphereEigenval n (k + K) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) by
              rw [← ht_half]; ring]
            calc
              sphereMult n (k + K) *
                  Real.exp (-sphereEigenval n (k + K) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))) *
                  |spherePhi n (k + K) u.1|
                  ≤ sphereMult n (k + K) *
                      Real.exp (-sphereEigenval n (k + K) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))) * 1 :=
                    mul_le_mul_of_nonneg_left hphi
                      (mul_nonneg (sphereMult_pos hn3).le (Real.exp_pos _).le)
              _ ≤ a ^ (k + K) / (Nat.factorial (k + K) : ℝ) := by linarith
  -- 3. Exponential tail bound `≤ ∑' k, a^(k+K) / (k+K)! < ε / 3`
  have htail_e : |∑' k, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) * u.1 ^ (k + K)| ≤
      ∑' k, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) := by
    have hs_eK : Summable (fun k : ℕ => a ^ (k + K) / (Nat.factorial (k + K) : ℝ) * u.1 ^ (k + K)) :=
      (summable_nat_add_iff K).mpr hs_exp.summable
    calc
      |∑' k, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) * u.1 ^ (k + K)|
          = ‖∑' k, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) * u.1 ^ (k + K)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k, ‖a ^ (k + K) / (Nat.factorial (k + K) : ℝ) * u.1 ^ (k + K)‖ :=
            norm_tsum_le_tsum_norm hs_eK.norm
      _ ≤ ∑' k, a ^ (k + K) / (Nat.factorial (k + K) : ℝ) := by
            refine hs_eK.norm.tsum_le_tsum (fun k => ?_) hs_tail_a
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (div_nonneg (pow_nonneg ha_pos.le _) (Nat.cast_nonneg _)), abs_pow]
            have hu_pow : |u.1| ^ (k + K) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr u.2)
            calc
              a ^ (k + K) / (Nat.factorial (k + K) : ℝ) * |u.1| ^ (k + K)
                  ≤ a ^ (k + K) / (Nat.factorial (k + K) : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left hu_pow (by positivity)
              _ = a ^ (k + K) / (Nat.factorial (k + K) : ℝ) := mul_one _
  linarith

end SymmetricSpaceCutoff
