module

public import SymmetricSpaceCutoff.Defs
public import SymmetricSpaceCutoff.Distances
public import SymmetricSpaceCutoff.Benchmarks
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Unit Sphere `S^{n-1}` — Radial Measure, Zonal Spherical Harmonics, and Spectral Identities

Phase 1b foundations for Brownian motion on the unit sphere `S^{n-1} ⊂ ℝⁿ` (`n ≥ 3`) in the
radial coordinate `u = cos θ ∈ [-1, 1]`:

- `SphereCoord := Set.Icc (-1 : ℝ) 1`: domain subtype so `sepDistance` ranges over `[-1, 1]`.
- `sphereRadialMeasure n`: probability measure on `SphereCoord` with density proportional to
  `(1 - u²)^((n - 3) / 2)`.
- `sphereEigenval n k = k (k + n - 2)` and `sphereMult n k = ((2k + n - 2) / (n - 2)) * C(k + n - 3, k)`.
- `spherePhiPoly n k : Polynomial ℝ` and `spherePhi n k u`: normalized zonal spherical harmonics
  (normalized Gegenbauer polynomials) defined via the 3-term recurrence.
- **Fidelity certification:**
  - `spherePhi_one`: `φ_{n,k}(1) = 1`.
  - `spherePhi_neg`: `φ_{n,k}(-u) = (-1)^k φ_{n,k}(u)`.
  - `spherePhiPoly_ode`: radial Laplace–Beltrami ODE
    `(1 - X²) P'' - (n - 1) X P' = -k(k + n - 2) P`.
  - `abs_spherePhi_le_one`: `|φ_{n,k}(u)| ≤ 1` for all `u ∈ [-1, 1]` (via the ODE energy
    `E(u) = φ(u)² + ((1 - u²) / λ) φ'(u)²`).
  - `integral_spherePhi_mul_eq_zero`: Sturm–Liouville orthogonality for `j ≠ k`.
  - `integral_spherePhi_sq`: exact `L²` norm `∫ φ_{n,k}² dν_{n-1} = 1 / d_{n,k}`.
-/

open Filter Topology MeasureTheory Polynomial

public section

namespace SymmetricSpaceCutoff

/-! ### 1. Radial Probability Measure on `SphereCoord = [-1, 1]` -/

/-- Domain subtype `[-1, 1]` for the radial coordinate `u = cos θ` on `S^{n-1}`. -/
abbrev SphereCoord : Type := Set.Icc (-1 : ℝ) 1

/-- Unnormalized radial weight `(1 - u²)^((n - 3) / 2)` on `[-1, 1]` (for `n ≥ 3`). -/
@[expose] noncomputable def sphereWeight (n : ℕ) (u : ℝ) : ℝ :=
  (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)

/-- Normalization constant `Z_n = ∫_{-1}^{1} (1 - u²)^((n - 3) / 2) du`. -/
@[expose] noncomputable def sphereNormConst (n : ℕ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, sphereWeight n u

theorem sphereWeight_nonneg {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ sphereWeight n u := by
  unfold sphereWeight
  have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  exact Real.rpow_nonneg h1 _

theorem continuousOn_sphereWeight {n : ℕ} (hn : 3 ≤ n) :
    ContinuousOn (sphereWeight n) (Set.Icc (-1 : ℝ) 1) := by
  unfold sphereWeight
  have hexp : 0 ≤ ((n : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine ContinuousOn.rpow_const (by fun_prop) fun u _ => Or.inr hexp

theorem sphereNormConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < sphereNormConst n := by
  unfold sphereNormConst
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  -- Compare with indicator on `[0, 1/2]` where `1 - u² ≥ 3/4`
  have hsub : Set.Ioc (0 : ℝ) (1 / 2) ⊆ Set.Ioc (-1 : ℝ) 1 := by
    intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcont : ContinuousOn (sphereWeight n) (Set.Icc (-1 : ℝ) 1) := continuousOn_sphereWeight hn
  have hint : IntegrableOn (sphereWeight n) (Set.Ioc (-1 : ℝ) 1) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hlow : (0 : ℝ) < ((3 / 4 : ℝ) ^ (((n : ℝ) - 3) / 2)) * (1 / 2) := by positivity
  have hmono : ((3 / 4 : ℝ) ^ (((n : ℝ) - 3) / 2)) * (1 / 2) ≤
      ∫ u in Set.Ioc (0 : ℝ) (1 / 2), sphereWeight n u := by
    have hconst : ∫ _u in Set.Ioc (0 : ℝ) (1 / 2), ((3 / 4 : ℝ) ^ (((n : ℝ) - 3) / 2)) =
        ((3 / 4 : ℝ) ^ (((n : ℝ) - 3) / 2)) * (1 / 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
      ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Ioc fun u hu => ?_
    unfold sphereWeight
    have hexp : 0 ≤ ((n : ℝ) - 3) / 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact Real.rpow_le_rpow (by norm_num) (by nlinarith [hu.1, hu.2]) hexp
  have hset : ∫ u in Set.Ioc (0 : ℝ) (1 / 2), sphereWeight n u ≤
      ∫ u in Set.Ioc (-1 : ℝ) 1, sphereWeight n u :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        sphereWeight_nonneg ⟨hu.1.le, hu.2⟩)
      (Filter.Eventually.of_forall hsub)
  linarith

/-- Ambient probability measure on `ℝ` supported on `[-1, 1]` with density `Z_n⁻¹ (1 - u²)^((n-3)/2)`. -/
@[expose] noncomputable def sphereRadialMeasureReal (n : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity
    (fun u => ENNReal.ofReal ((sphereNormConst n)⁻¹ * sphereWeight n u))

/-- Normalized radial probability measure on `SphereCoord = [-1, 1]` for `S^{n-1}`. -/
@[expose] noncomputable def sphereRadialMeasure (n : ℕ) : Measure SphereCoord :=
  Measure.comap Subtype.val (sphereRadialMeasureReal n)

theorem isProbabilityMeasure_sphereRadialMeasureReal {n : ℕ} (hn : 3 ≤ n) :
    IsProbabilityMeasure (sphereRadialMeasureReal n) := by
  constructor
  unfold sphereRadialMeasureReal
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZ := sphereNormConst_pos hn
  have hcont : ContinuousOn (fun u => (sphereNormConst n)⁻¹ * sphereWeight n u) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_sphereWeight hn)
  have hint : IntegrableOn (fun u => (sphereNormConst n)⁻¹ * sphereWeight n u)
      (Set.Icc (-1 : ℝ) 1) volume := hcont.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun u hu =>
      mul_nonneg (inv_pos.mpr hZ).le (sphereWeight_nonneg hu))]
  rw [integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  change ENNReal.ofReal ((sphereNormConst n)⁻¹ * sphereNormConst n) = 1
  rw [inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

theorem isProbabilityMeasure_sphereRadialMeasure {n : ℕ} (hn : 3 ≤ n) :
    IsProbabilityMeasure (sphereRadialMeasure n) := by
  have := isProbabilityMeasure_sphereRadialMeasureReal hn
  constructor
  unfold sphereRadialMeasure
  have hemb : MeasurableEmbedding (Subtype.val : SphereCoord → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [Measure.comap_apply Subtype.val hemb.injective (fun s hs => hemb.measurableSet_image.mpr hs)
    _ MeasurableSet.univ]
  have himg : Subtype.val '' (Set.univ : Set SphereCoord) = Set.Icc (-1 : ℝ) 1 := by
    ext u; simp [SphereCoord]
  rw [himg]
  have huniv : sphereRadialMeasureReal n (Set.Icc (-1 : ℝ) 1) = sphereRadialMeasureReal n Set.univ := by
    unfold sphereRadialMeasureReal
    rw [withDensity_apply _ measurableSet_Icc, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_self, Measure.restrict_univ]
  rw [huniv]
  exact measure_univ (μ := sphereRadialMeasureReal n)

/-- Integral over `sphereRadialMeasure n` expressed as an interval integral on `[-1, 1]`. -/
theorem integral_sphereRadialMeasure {n : ℕ} (hn : 3 ≤ n) (f : ℝ → ℝ) :
    ∫ u : SphereCoord, f u.1 ∂(sphereRadialMeasure n) =
      (sphereNormConst n)⁻¹ * ∫ u in (-1 : ℝ)..1, f u * sphereWeight n u := by
  have hZ := sphereNormConst_pos hn
  have hemb : MeasurableEmbedding (Subtype.val : SphereCoord → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap : Measure.map (Subtype.val : SphereCoord → ℝ) (sphereRadialMeasure n) =
      sphereRadialMeasureReal n := by
    ext s hs
    rw [Measure.map_apply hemb.measurable hs]
    unfold sphereRadialMeasure
    rw [Measure.comap_apply Subtype.val hemb.injective (fun t ht => hemb.measurableSet_image.mpr ht)
      _ (hemb.measurable hs)]
    have himg : Subtype.val '' (Subtype.val ⁻¹' s : Set SphereCoord) = s ∩ Set.Icc (-1 : ℝ) 1 := by
      ext u
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
        exists_and_right, exists_eq_right, SphereCoord]
      tauto
    rw [himg]
    unfold sphereRadialMeasureReal
    rw [withDensity_apply _ (hs.inter measurableSet_Icc), withDensity_apply _ hs,
      Measure.restrict_restrict (hs.inter measurableSet_Icc),
      Measure.restrict_restrict hs]
    have hinter : (s ∩ Set.Icc (-1 : ℝ) 1) ∩ Set.Icc (-1 : ℝ) 1 = s ∩ Set.Icc (-1 : ℝ) 1 := by
      ext u; simp only [Set.mem_inter_iff]; tauto
    rw [hinter]
  rw [← hemb.integral_map, hmap]
  unfold sphereRadialMeasureReal
  have hmeas_w : Measurable (fun u => ENNReal.ofReal ((sphereNormConst n)⁻¹ * sphereWeight n u)) :=
    (measurable_const.mul ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w (Filter.Eventually.of_forall fun u => ENNReal.ofReal_lt_top)]
  have hpt : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      (ENNReal.ofReal ((sphereNormConst n)⁻¹ * sphereWeight n u)).toReal • f u =
        (sphereNormConst n)⁻¹ * (f u * sphereWeight n u) := by
    intro u hu
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_pos.mpr hZ).le (sphereWeight_nonneg hu)), smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_const_mul,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-! ### 2. Eigenvalues, Multiplicities, and Zonal Spherical Harmonic Polynomials -/

/-- `k`-th eigenvalue of `-\Delta_{S^{n-1}}`: `λ_{n,k} = k (k + n - 2)`. -/
@[expose] def sphereEigenval (n k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)

/-- Dimension `d_{n,k}` of the space of degree-`k` spherical harmonics on `S^{n-1}` (`n ≥ 3`):
`d_{n,k} = ((2k + n - 2) / (n - 2)) * C(k + n - 3, k)`. -/
@[expose] noncomputable def sphereMult (n k : ℕ) : ℝ :=
  (((2 * k + n - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) * (Nat.choose (k + n - 3) k : ℝ)

theorem sphereEigenval_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    0 < sphereEigenval n k := by
  unfold sphereEigenval
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

theorem sphereMult_zero {n : ℕ} (hn : 3 ≤ n) : sphereMult n 0 = 1 := by
  unfold sphereMult
  have hn2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [div_self hn2]

theorem sphereMult_pos {n k : ℕ} (hn : 3 ≤ n) : 0 < sphereMult n k := by
  unfold sphereMult
  have h1 : (0 : ℝ) < ((2 * k + n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3 : (0 : ℝ) < (Nat.choose (k + n - 3) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  positivity

/-- Ratio recurrence for `sphereMult`:
`d_{n, k+1} / d_{n, k} = ((2k + n) * (k + n - 2)) / ((2k + n - 2) * (k + 1))`. -/
theorem sphereMult_succ_mul {n k : ℕ} (hn : 3 ≤ n) :
    sphereMult n (k + 1) * (((2 * k + n - 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
      sphereMult n k * (((2 * k + n : ℕ) : ℝ) * ((k + n - 2 : ℕ) : ℝ)) := by
  unfold sphereMult
  have hchoose : (Nat.choose (k + 1 + n - 3) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (Nat.choose (k + n - 3) k : ℝ) * ((k + n - 2 : ℕ) : ℝ) := by
    have hnat : Nat.choose (k + 1 + n - 3) (k + 1) * (k + 1) =
        Nat.choose (k + n - 3) k * (k + n - 2) := by
      have h1 : k + 1 + n - 3 = (k + n - 3) + 1 := by omega
      have h2 : (k + n - 3) + 1 = k + n - 2 := by omega
      rw [h1]
      have hc := Nat.add_one_mul_choose_eq (k + n - 3) k
      rw [h2] at hc ⊢
      rw [mul_comm (Nat.choose (k + n - 3) k) (k + n - 2)]
      exact hc.symm
    exact_mod_cast hnat
  have hn2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k : ((2 * (k + 1) + n - 2 : ℕ) : ℝ) = ((2 * k + n : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * (k + 1) + n - 2 = 2 * k + n by omega)
  rw [h2k]
  calc
    (((2 * k + n : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) * (Nat.choose (k + 1 + n - 3) (k + 1) : ℝ)) *
        (((2 * k + n - 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
        = (((2 * k + n : ℕ) : ℝ) * ((2 * k + n - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) *
            ((Nat.choose (k + 1 + n - 3) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
    _ = (((2 * k + n : ℕ) : ℝ) * ((2 * k + n - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) *
          ((Nat.choose (k + n - 3) k : ℝ) * ((k + n - 2 : ℕ) : ℝ)) := by rw [hchoose]
    _ = (((2 * k + n - 2 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) * (Nat.choose (k + n - 3) k : ℝ)) *
          (((2 * k + n : ℕ) : ℝ) * ((k + n - 2 : ℕ) : ℝ)) := by ring

/-- Normalized zonal spherical harmonic polynomial `φ_{n,k} ∈ ℝ[X]` on `S^{n-1}` (`n ≥ 3`),
defined by the 3-term Gegenbauer recurrence:
- `φ_{n,0}(X) = 1`,
- `φ_{n,1}(X) = X`,
- `(k + n - 1) φ_{n,k+2}(X) = (2k + n) X φ_{n,k+1}(X) - (k + 1) φ_{n,k}(X)`. -/
@[expose] noncomputable def spherePhiPoly (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | k + 2 =>
      C (((2 * k + n : ℕ) : ℝ) / ((k + n - 1 : ℕ) : ℝ)) * X * spherePhiPoly n (k + 1) -
      C (((k + 1 : ℕ) : ℝ) / ((k + n - 1 : ℕ) : ℝ)) * spherePhiPoly n k

/-- Evaluation of the `k`-th normalized zonal spherical harmonic at `u ∈ ℝ`. -/
@[expose] noncomputable def spherePhi (n k : ℕ) (u : ℝ) : ℝ :=
  (spherePhiPoly n k).eval u

/-- Three-term recurrence in cleared-denominator polynomial form (valid for all `n ≥ 3`, `k ≥ 0`):
`C(k + n - 1) * P_{k+2} = C(2k + n) * X * P_{k+1} - C(k + 1) * P_k`. -/
theorem spherePhiPoly_rec {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    C (((k + n - 1 : ℕ) : ℝ)) * spherePhiPoly n (k + 2) =
      C (((2 * k + n : ℕ) : ℝ)) * X * spherePhiPoly n (k + 1) -
      C (((k + 1 : ℕ) : ℝ)) * spherePhiPoly n k := by
  simp only [spherePhiPoly, mul_sub]
  have hne : ((k + n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  · rw [← mul_assoc, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hne]
  · rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hne]

/-- `φ_{n,k}(1) = 1` for all `n ≥ 3` and `k ≥ 0`. -/
theorem spherePhi_one {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : spherePhi n k 1 = 1 := by
  unfold spherePhi
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [spherePhiPoly]
    | 1 => simp [spherePhiPoly]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [spherePhiPoly, eval_sub, eval_mul, eval_C, eval_X, h1, h0, mul_one]
      have hne : ((k + n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnum : ((2 * k + n : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = ((k + n - 1 : ℕ) : ℝ) := by
        have : 2 * k + n = (k + n - 1) + (k + 1) := by omega
        have hcast : ((2 * k + n : ℕ) : ℝ) = ((k + n - 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      rw [← sub_div, hnum, div_self hne]

/-- Parity: `φ_{n,k}(-u) = (-1)^k φ_{n,k}(u)`. -/
theorem spherePhi_neg (n k : ℕ) (u : ℝ) : spherePhi n k (-u) = (-1 : ℝ) ^ k * spherePhi n k u := by
  unfold spherePhi
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [spherePhiPoly]
    | 1 => simp [spherePhiPoly]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [spherePhiPoly, eval_sub, eval_mul, eval_C, eval_X, h1, h0]
      ring

/-- **Simultaneous Ladder Relation & Radial Laplace–Beltrami ODE** on `Polynomial ℝ`:
For all `n ≥ 3` and `k ≥ 0`:
1. `(1 - X²) * P_{k+1}' = C(k + 1) * (P_k - X * P_{k+1})`,
2. `(1 - X²) * P_{k+1}'' - C(n - 1) * X * P_{k+1}' = -C((k + 1)(k + n - 1)) * P_{k+1}`. -/
theorem spherePhiPoly_ladder_and_ode_succ {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    ((1 - X ^ 2) * (spherePhiPoly n (k + 1)).derivative =
      C ((k + 1 : ℕ) : ℝ) * (spherePhiPoly n k - X * spherePhiPoly n (k + 1))) ∧
    ((1 - X ^ 2) * (spherePhiPoly n (k + 1)).derivative.derivative -
      C ((n : ℝ) - 1) * X * (spherePhiPoly n (k + 1)).derivative =
      -C (sphereEigenval n (k + 1)) * spherePhiPoly n (k + 1)) := by
  induction k with
  | zero =>
    constructor
    · simp [spherePhiPoly]; ring
    · simp only [Nat.zero_add, spherePhiPoly, derivative_X, derivative_one, mul_zero, zero_sub,
        mul_one, sphereEigenval, Nat.cast_one, one_mul]
      have h1 : (1 : ℝ) + (n : ℝ) - 2 = (n : ℝ) - 1 := by ring
      rw [h1]; ring
  | succ k ih =>
    obtain ⟨hlad_1, hode_1⟩ := ih
    set P0 := spherePhiPoly n k
    set P1 := spherePhiPoly n (k + 1)
    set P2 := spherePhiPoly n (k + 2)
    have hrec : C ((k + n - 1 : ℕ) : ℝ) * P2 =
        C ((2 * k + n : ℕ) : ℝ) * X * P1 - C ((k + 1 : ℕ) : ℝ) * P0 :=
      spherePhiPoly_rec hn k
    -- Real-cast identities to keep polynomial algebra clean
    have hc_kn1 : ((k + n - 1 : ℕ) : ℝ) = (k : ℝ) + (n : ℝ) - 1 := by
      have : 1 ≤ k + n := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hc_2kn : ((2 * k + n : ℕ) : ℝ) = 2 * (k : ℝ) + (n : ℝ) := by push_cast; ring
    have hc_k1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hc_k2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have hc_eig1 : sphereEigenval n (k + 1) = ((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 1) := by
      unfold sphereEigenval; push_cast; ring
    have hc_eig2 : sphereEigenval n (k + 2) = ((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ)) := by
      unfold sphereEigenval; push_cast; ring
    have hkn1_ne : ((k : ℝ) + (n : ℝ) - 1) ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α := ℝ) k]
    -- Step 1: Differentiate `hlad_1` and subtract `hode_1` to get `P0'` in terms of `P1', P1`
    have hdiff_lad1 : (1 - X ^ 2) * P1.derivative.derivative - C 2 * X * P1.derivative =
        C ((k : ℝ) + 1) * (P0.derivative - P1 - X * P1.derivative) := by
      have hd := congrArg Polynomial.derivative hlad_1
      simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, derivative_C,
        derivative_X, zero_sub, zero_mul, zero_add, one_mul, Nat.cast_ofNat, Nat.reduceSub,
        pow_one, hc_k1] at hd
      calc
        (1 - X ^ 2) * P1.derivative.derivative - C 2 * X * P1.derivative
            = -(C 2 * X) * P1.derivative + (1 - X ^ 2) * P1.derivative.derivative := by ring
        _ = C ((k : ℝ) + 1) * (P0.derivative - (P1 + X * P1.derivative)) := hd
        _ = C ((k : ℝ) + 1) * (P0.derivative - P1 - X * P1.derivative) := by ring
    have hP0_deriv : C ((k : ℝ) + 1) * P0.derivative =
        C ((k : ℝ) + (n : ℝ) - 2) * X * P1.derivative -
        C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 2)) * P1 := by
      have hsub := congrArg₂ (· - ·) hdiff_lad1 hode_1
      rw [hc_eig1] at hsub
      have hL_coeff : C ((n : ℝ) - 1) - C 2 = C ((n : ℝ) - 3) := by
        rw [← C_sub]; congr 1; ring
      have hL : (1 - X ^ 2) * P1.derivative.derivative - C 2 * X * P1.derivative -
          ((1 - X ^ 2) * P1.derivative.derivative - C ((n : ℝ) - 1) * X * P1.derivative) =
          C ((n : ℝ) - 3) * X * P1.derivative := by
        calc
          (1 - X ^ 2) * P1.derivative.derivative - C 2 * X * P1.derivative -
              ((1 - X ^ 2) * P1.derivative.derivative - C ((n : ℝ) - 1) * X * P1.derivative)
              = (C ((n : ℝ) - 1) - C 2) * X * P1.derivative := by ring
          _ = C ((n : ℝ) - 3) * X * P1.derivative := by rw [hL_coeff]
      have hR : C ((k : ℝ) + 1) * (P0.derivative - P1 - X * P1.derivative) -
          -C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 1)) * P1 =
          C ((k : ℝ) + 1) * P0.derivative - C ((k : ℝ) + 1) * X * P1.derivative +
          C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 2)) * P1 := by
        have h1 : C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 1)) - C ((k : ℝ) + 1) =
            C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 2)) := by
          rw [← C_sub]; congr 1; ring
        calc
          C ((k : ℝ) + 1) * (P0.derivative - P1 - X * P1.derivative) -
              -C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 1)) * P1
              = C ((k : ℝ) + 1) * P0.derivative - C ((k : ℝ) + 1) * X * P1.derivative +
                  (C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 1)) - C ((k : ℝ) + 1)) * P1 := by ring
          _ = _ := by rw [h1]
      rw [hL, hR] at hsub
      have h2 : C ((n : ℝ) - 3) + C ((k : ℝ) + 1) = C ((k : ℝ) + (n : ℝ) - 2) := by
        rw [← C_add]; congr 1; ring
      calc
        C ((k : ℝ) + 1) * P0.derivative
            = (C ((k : ℝ) + 1) * P0.derivative - C ((k : ℝ) + 1) * X * P1.derivative +
                C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 2)) * P1) +
              C ((k : ℝ) + 1) * X * P1.derivative -
              C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 2)) * P1 := by ring
        _ = C ((n : ℝ) - 3) * X * P1.derivative + C ((k : ℝ) + 1) * X * P1.derivative -
              C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 2)) * P1 := by rw [← hsub]
        _ = (C ((n : ℝ) - 3) + C ((k : ℝ) + 1)) * X * P1.derivative -
              C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 2)) * P1 := by ring
        _ = _ := by rw [h2]
    -- Step 2: Differentiate `hrec` and substitute `hP0_deriv`
    have hP2_deriv : C ((k : ℝ) + (n : ℝ) - 1) * P2.derivative =
        C ((k : ℝ) + 2) * X * P1.derivative +
        C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) * P1 := by
      have hd := congrArg Polynomial.derivative hrec
      simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_mul, zero_add,
        hc_kn1, hc_2kn, hc_k1] at hd
      rw [hP0_deriv] at hd
      have h1 : C (2 * (k : ℝ) + (n : ℝ)) - C ((k : ℝ) + (n : ℝ) - 2) = C ((k : ℝ) + 2) := by
        rw [← C_sub]; congr 1; ring
      have h2 : C (2 * (k : ℝ) + (n : ℝ)) + C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 2)) =
          C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) := by
        rw [← C_add]; congr 1; ring
      calc
        C ((k : ℝ) + (n : ℝ) - 1) * P2.derivative
            = (C (2 * (k : ℝ) + (n : ℝ)) - C ((k : ℝ) + (n : ℝ) - 2)) * X * P1.derivative +
              (C (2 * (k : ℝ) + (n : ℝ)) + C (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ) - 2))) * P1 := by
                rw [hd]; ring
        _ = _ := by rw [h1, h2]
    -- Step 3: Prove `hlad_2` by multiplying `hP2_deriv` by `(1 - X²)` and cancelling `C(k + n - 1)`
    have hlad_2 : (1 - X ^ 2) * P2.derivative = C ((k + 2 : ℕ) : ℝ) * (P1 - X * P2) := by
      have hmul : C ((k : ℝ) + (n : ℝ) - 1) * ((1 - X ^ 2) * P2.derivative) =
          C ((k : ℝ) + (n : ℝ) - 1) * (C ((k : ℝ) + 2) * (P1 - X * P2)) := by
        have hstep : C ((k : ℝ) + (n : ℝ) - 1) * ((1 - X ^ 2) * P2.derivative) =
            (1 - X ^ 2) * (C ((k : ℝ) + (n : ℝ) - 1) * P2.derivative) := by ring
        rw [hstep, hP2_deriv]
        have hstep2 : (1 - X ^ 2) * (C ((k : ℝ) + 2) * X * P1.derivative +
            C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) * P1) =
            C ((k : ℝ) + 2) * X * ((1 - X ^ 2) * P1.derivative) +
            C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) * (1 - X ^ 2) * P1 := by ring
        rw [hstep2, hlad_1, hc_k1]
        have hrec' : C ((k : ℝ) + (n : ℝ) - 1) * P2 =
            C (2 * (k : ℝ) + (n : ℝ)) * X * P1 - C ((k : ℝ) + 1) * P0 := by
          simpa [hc_kn1, hc_2kn, hc_k1] using hrec
        have hcoeff : C ((k : ℝ) + (n : ℝ) - 1) + C ((k : ℝ) + 1) = C (2 * (k : ℝ) + (n : ℝ)) := by
          rw [← C_add]; congr 1; ring
        have hprod : C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) =
            C ((k : ℝ) + 2) * C ((k : ℝ) + (n : ℝ) - 1) := Polynomial.C_mul
        rw [hprod]
        calc
          C ((k : ℝ) + 2) * X * (C ((k : ℝ) + 1) * (P0 - X * P1)) +
              C ((k : ℝ) + 2) * C ((k : ℝ) + (n : ℝ) - 1) * (1 - X ^ 2) * P1
              = C ((k : ℝ) + 2) * C ((k : ℝ) + (n : ℝ) - 1) * P1 -
                C ((k : ℝ) + 2) * X *
                  ((C ((k : ℝ) + (n : ℝ) - 1) + C ((k : ℝ) + 1)) * X * P1 -
                    C ((k : ℝ) + 1) * P0) := by ring
          _ = C ((k : ℝ) + 2) * C ((k : ℝ) + (n : ℝ) - 1) * P1 -
                C ((k : ℝ) + 2) * X * (C ((k : ℝ) + (n : ℝ) - 1) * P2) := by
                rw [hcoeff, ← hrec']
          _ = C ((k : ℝ) + (n : ℝ) - 1) * (C ((k : ℝ) + 2) * (P1 - X * P2)) := by ring
      have hC_ne : C ((k : ℝ) + (n : ℝ) - 1) ≠ 0 := by
        intro h0; exact hkn1_ne (by simpa using congrArg (Polynomial.eval 0) h0)
      rw [hc_k2]
      exact mul_left_cancel₀ hC_ne hmul
    -- Step 4: Express `C(k + 2) * P1'` in terms of `P2', P2` and plug into `(hlad_2)'` for `hode_2`
    have hP1_deriv : C ((k : ℝ) + 2) * P1.derivative =
        C ((k : ℝ) + (n : ℝ) - 1) * X * P2.derivative -
        C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) * P2 := by
      have hrec' : C ((k : ℝ) + (n : ℝ) - 1) * P2 =
          C (2 * (k : ℝ) + (n : ℝ)) * X * P1 - C ((k : ℝ) + 1) * P0 := by
        simpa [hc_kn1, hc_2kn, hc_k1] using hrec
      have hcoeff : C ((k : ℝ) + (n : ℝ) - 1) + C ((k : ℝ) + 1) = C (2 * (k : ℝ) + (n : ℝ)) := by
        rw [← C_add]; congr 1; ring
      have hprod : C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) =
          C ((k : ℝ) + 2) * C ((k : ℝ) + (n : ℝ) - 1) := Polynomial.C_mul
      calc
        C ((k : ℝ) + 2) * P1.derivative
            = C ((k : ℝ) + 2) * ((1 - X ^ 2) * P1.derivative) +
              X * (C ((k : ℝ) + 2) * X * P1.derivative) := by ring
        _ = C ((k : ℝ) + 2) * (C ((k : ℝ) + 1) * (P0 - X * P1)) +
              X * (C ((k : ℝ) + (n : ℝ) - 1) * P2.derivative -
                C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) * P1) := by
              rw [hlad_1, hc_k1]
              have hsub : C ((k : ℝ) + 2) * X * P1.derivative =
                  C ((k : ℝ) + (n : ℝ) - 1) * P2.derivative -
                    C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) * P1 := by
                rw [hP2_deriv]; ring
              rw [hsub]
        _ = C ((k : ℝ) + (n : ℝ) - 1) * X * P2.derivative -
              C ((k : ℝ) + 2) *
                ((C ((k : ℝ) + (n : ℝ) - 1) + C ((k : ℝ) + 1)) * X * P1 -
                  C ((k : ℝ) + 1) * P0) := by
              rw [hprod]; ring
        _ = C ((k : ℝ) + (n : ℝ) - 1) * X * P2.derivative -
              C ((k : ℝ) + 2) * (C ((k : ℝ) + (n : ℝ) - 1) * P2) := by
              rw [hcoeff, ← hrec']
        _ = _ := by rw [hprod]; ring
    have hode_2 : (1 - X ^ 2) * P2.derivative.derivative - C ((n : ℝ) - 1) * X * P2.derivative =
        -C (sphereEigenval n (k + 2)) * P2 := by
      have hd := congrArg Polynomial.derivative hlad_2
      simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, derivative_C,
        derivative_X, zero_sub, zero_mul, zero_add, one_mul, Nat.cast_ofNat, Nat.reduceSub,
        pow_one, hc_k2] at hd
      have hdiff : (1 - X ^ 2) * P2.derivative.derivative - C 2 * X * P2.derivative =
          C ((k : ℝ) + 2) * P1.derivative - C ((k : ℝ) + 2) * P2 -
          C ((k : ℝ) + 2) * X * P2.derivative := by
        calc
          (1 - X ^ 2) * P2.derivative.derivative - C 2 * X * P2.derivative
              = -(C 2 * X) * P2.derivative + (1 - X ^ 2) * P2.derivative.derivative := by ring
          _ = C ((k : ℝ) + 2) * (P1.derivative - (P2 + X * P2.derivative)) := hd
          _ = _ := by ring
      rw [hP1_deriv] at hdiff
      -- Directly: `(1 - X²) P2'' - C(n-1) X P2' = ((1 - X²) P2'' - C 2 X P2') - C(n-3) X P2'`
      have hsub1 : C ((n : ℝ) - 1) - C 2 = C ((n : ℝ) - 3) := by rw [← C_sub]; congr 1; ring
      have hsub2 : C ((k : ℝ) + (n : ℝ) - 1) - C ((k : ℝ) + 2) - C ((n : ℝ) - 3) = 0 := by
        rw [← C_sub, ← C_sub]; convert C_0; ring
      have hsub3 : C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) + C ((k : ℝ) + 2) =
          C (sphereEigenval n (k + 2)) := by
        rw [← C_add, hc_eig2]; congr 1; ring
      calc
        (1 - X ^ 2) * P2.derivative.derivative - C ((n : ℝ) - 1) * X * P2.derivative
            = ((1 - X ^ 2) * P2.derivative.derivative - C 2 * X * P2.derivative) -
              (C ((n : ℝ) - 1) - C 2) * X * P2.derivative := by ring
        _ = (C ((k : ℝ) + (n : ℝ) - 1) * X * P2.derivative -
              C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) * P2 -
              C ((k : ℝ) + 2) * P2 - C ((k : ℝ) + 2) * X * P2.derivative) -
              C ((n : ℝ) - 3) * X * P2.derivative := by rw [hdiff, hsub1]
        _ = (C ((k : ℝ) + (n : ℝ) - 1) - C ((k : ℝ) + 2) - C ((n : ℝ) - 3)) * X * P2.derivative -
              (C (((k : ℝ) + 2) * ((k : ℝ) + (n : ℝ) - 1)) + C ((k : ℝ) + 2)) * P2 := by ring
        _ = -C (sphereEigenval n (k + 2)) * P2 := by rw [hsub2, hsub3]; ring
    exact ⟨hlad_2, hode_2⟩

/-- Radial Laplace–Beltrami ODE for `spherePhiPoly n k` (for all `n ≥ 3`, `k ≥ 0`):
`(1 - X²) P'' - (n - 1) X P' = -λ_{n,k} P`. -/
theorem spherePhiPoly_ode {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (1 - X ^ 2) * (spherePhiPoly n k).derivative.derivative -
      C ((n : ℝ) - 1) * X * (spherePhiPoly n k).derivative =
      -C (sphereEigenval n k) * spherePhiPoly n k := by
  cases k with
  | zero => simp [spherePhiPoly, sphereEigenval]
  | succ k => exact (spherePhiPoly_ladder_and_ode_succ hn k).2

/-! ### 3. Pointwise Bound `|φ_{n,k}(u)| ≤ 1` via ODE Energy -/

/-- **Uniform bound `|φ_{n,k}(u)| ≤ 1` on `[-1, 1]`** for all `n ≥ 3` and `k ≥ 0`, proved via the
ODE energy function `E(u) = φ(u)² + ((1 - u²) / λ) φ'(u)²`, which satisfies
`E'(u) = (2(n - 2) u / λ) φ'(u)²` (increasing on `[0, 1]`, decreasing on `[-1, 0]`). -/
theorem abs_spherePhi_le_one {n : ℕ} (hn : 3 ≤ n) (k : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |spherePhi n k u| ≤ 1 := by
  cases k with
  | zero => simp [spherePhi, spherePhiPoly]
  | succ k =>
    set P := spherePhiPoly n (k + 1)
    set lam : ℝ := sphereEigenval n (k + 1)
    have hlam_pos : 0 < lam := sphereEigenval_pos hn (Nat.succ_pos k)
    set E : ℝ → ℝ := fun x =>
      (P.eval x) ^ 2 + (1 - x ^ 2) / lam * (P.derivative.eval x) ^ 2
    have hE_deriv : ∀ x : ℝ, HasDerivAt E
        (2 * ((n : ℝ) - 2) * x / lam * (P.derivative.eval x) ^ 2) x := by
      intro x
      have hP : HasDerivAt (fun t => P.eval t) (P.derivative.eval x) x := P.hasDerivAt x
      have hP' : HasDerivAt (fun t => P.derivative.eval t) (P.derivative.derivative.eval x) x :=
        P.derivative.hasDerivAt x
      have h1 : HasDerivAt (fun t => (P.eval t) ^ 2) (2 * P.eval x * P.derivative.eval x) x := by
        convert hP.pow 2 using 1; ring
      have h2 : HasDerivAt (fun t => (1 - t ^ 2) / lam) (-2 * x / lam) x := by
        have hnum : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
          convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
        exact hnum.div_const lam
      have h3 : HasDerivAt (fun t => (P.derivative.eval t) ^ 2)
          (2 * P.derivative.eval x * P.derivative.derivative.eval x) x := by
        convert hP'.pow 2 using 1; ring
      have hode_x : (1 - x ^ 2) * P.derivative.derivative.eval x -
          ((n : ℝ) - 1) * x * P.derivative.eval x = -lam * P.eval x := by
        have h := congrArg (Polynomial.eval x) (spherePhiPoly_ode hn (k + 1))
        simpa [P, lam] using h
      convert h1.add (h2.mul h3) using 1
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'
      field_simp [hlam_ne]
      have hstep : lam * P.eval x + (-(x * P.derivative.eval x) +
          (1 - x ^ 2) * P.derivative.derivative.eval x) =
          ((n : ℝ) - 2) * x * P.derivative.eval x := by linarith [hode_x]
      calc
        ((n : ℝ) - 2) * x * P.derivative.eval x ^ 2
            = P.derivative.eval x * (((n : ℝ) - 2) * x * P.derivative.eval x) := by ring
        _ = P.derivative.eval x * (lam * P.eval x + (-(x * P.derivative.eval x) +
              (1 - x ^ 2) * P.derivative.derivative.eval x)) := by rw [← hstep]
    have hE_one : E 1 = 1 := by
      simp only [E, one_pow, sub_self, zero_div, zero_mul, add_zero]
      have : P.eval 1 = 1 := spherePhi_one hn (k + 1)
      rw [this, one_pow]
    have hE_neg_one : E (-1) = 1 := by
      simp only [E, neg_sq, one_pow, sub_self, zero_div, zero_mul, add_zero]
      have h1 : P.eval (-1) = (-1 : ℝ) ^ (k + 1) * P.eval 1 := spherePhi_neg n (k + 1) 1
      have h2 : P.eval 1 = 1 := spherePhi_one hn (k + 1)
      rw [h1, h2, mul_one, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
      norm_num
    have hE_le : E u ≤ 1 := by
      have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rcases le_or_gt 0 u with hu0 | hu0
      · -- `u ∈ [0, 1]`: `E' ≥ 0` on `[u, 1]`, so `E u ≤ E 1 = 1`
        have hmono : MonotoneOn E (Set.Icc 0 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun x _ => (hE_deriv x).continuousAt.continuousWithinAt)
            (fun x _ => (hE_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
          rw [(hE_deriv x).deriv]
          rw [interior_Icc] at hx
          have hx0 : 0 ≤ x := hx.1.le
          positivity
        rw [← hE_one]
        exact hmono ⟨hu0, hu.2⟩ ⟨zero_le_one, le_rfl⟩ hu.2
      · -- `u ∈ [-1, 0]`: `E' ≤ 0` on `[-1, 0]`, so `E u ≤ E (-1) = 1`
        have hanti : AntitoneOn E (Set.Icc (-1) 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
            (fun x _ => (hE_deriv x).continuousAt.continuousWithinAt)
            (fun x _ => (hE_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
          rw [(hE_deriv x).deriv]
          rw [interior_Icc] at hx
          have hx0 : x ≤ 0 := hx.2.le
          have hsq : 0 ≤ (P.derivative.eval x) ^ 2 := sq_nonneg _
          have hnum : 2 * ((n : ℝ) - 2) * x ≤ 0 := by nlinarith
          exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hlam_pos.le) hsq
        rw [← hE_neg_one]
        exact hanti ⟨le_rfl, by norm_num⟩ ⟨hu.1, hu0.le⟩ hu.1
    have hterm_nn : 0 ≤ (1 - u ^ 2) / lam * (P.derivative.eval u) ^ 2 := by
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      positivity
    have hsq_le : (spherePhi n (k + 1) u) ^ 2 ≤ 1 := by
      change (P.eval u) ^ 2 ≤ 1
      linarith [hE_le]
    nlinarith [sq_abs (spherePhi n (k + 1) u), abs_nonneg (spherePhi n (k + 1) u)]

/-! ### 4. Sturm–Liouville Orthogonality and Exact `L²` Norm -/

private lemma poly_continuous (P : Polynomial ℝ) : Continuous (fun u : ℝ => P.eval u) :=
  continuous_iff_continuousAt.mpr fun x => (P.hasDerivAt x).continuousAt

/-- Sturm–Liouville integration-by-parts identity on `[-1, 1]`:
`(λ_{n,j} - λ_{n,k}) ∫_{-1}^1 φ_{n,j}(u) φ_{n,k}(u) w_n(u) du = 0`. -/
theorem integral_spherePhi_mul_eq_zero {n : ℕ} (hn : 3 ≤ n) {j k : ℕ} (hjk : j ≠ k) :
    ∫ u : SphereCoord, spherePhi n j u.1 * spherePhi n k u.1 ∂(sphereRadialMeasure n) = 0 := by
  rw [integral_sphereRadialMeasure hn (fun u => spherePhi n j u * spherePhi n k u)]
  suffices hint : ∫ u in (-1 : ℝ)..1, spherePhi n j u * spherePhi n k u * sphereWeight n u = 0 by
    rw [hint, mul_zero]
  set P := spherePhiPoly n j
  set Q := spherePhiPoly n k
  -- Wronskian-weighted antiderivative:
  -- `W(u) = (1 - u²)^((n - 1) / 2) * (P'(u) Q(u) - P(u) Q'(u))`
  -- Satisfies `W'(u) = (λ_k - λ_j) * P(u) * Q(u) * (1 - u²)^((n - 3) / 2)` on `(-1, 1)`
  -- and `W(-1) = W(1) = 0` (since `(n - 1) / 2 ≥ 1 > 0`).
  set W : ℝ → ℝ := fun u =>
    (1 - u ^ 2) ^ (((n : ℝ) - 1) / 2) *
      (P.derivative.eval u * Q.eval u - P.eval u * Q.derivative.eval u)
  have hexp_pos : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hW_cont : ContinuousOn W (Set.Icc (-1 : ℝ) 1) := by
    unfold W
    have h1 := poly_continuous P.derivative
    have h2 := poly_continuous Q
    have h3 := poly_continuous P
    have h4 := poly_continuous Q.derivative
    refine ContinuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun u _ => Or.inr hexp_pos.le)
      (((h1.mul h2).sub (h3.mul h4)).continuousOn)
  have hW_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt W
        ((sphereEigenval n k - sphereEigenval n j) *
          (spherePhi n j u * spherePhi n k u * sphereWeight n u)) u := by
    intro u hu
    have h1u_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hpow : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ (((n : ℝ) - 1) / 2))
        ((((n : ℝ) - 1) / 2) * (1 - u ^ 2) ^ ((((n : ℝ) - 1) / 2) - 1) * (-2 * u)) u := by
      have hbase : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u) using 1; ring
      convert hbase.rpow_const (Or.inl h1u_pos.ne') using 1; ring
    have hwronsk : HasDerivAt
        (fun x : ℝ => P.derivative.eval x * Q.eval x - P.eval x * Q.derivative.eval x)
        (P.derivative.derivative.eval u * Q.eval u - P.eval u * Q.derivative.derivative.eval u) u := by
      have h1 := (P.derivative.hasDerivAt u).mul (Q.hasDerivAt u)
      have h2 := (P.hasDerivAt u).mul (Q.derivative.hasDerivAt u)
      convert h1.sub h2 using 1; ring
    have hode_P : (1 - u ^ 2) * P.derivative.derivative.eval u -
        ((n : ℝ) - 1) * u * P.derivative.eval u = -sphereEigenval n j * P.eval u := by
      have h := congrArg (Polynomial.eval u) (spherePhiPoly_ode hn j)
      simpa [P] using h
    have hode_Q : (1 - u ^ 2) * Q.derivative.derivative.eval u -
        ((n : ℝ) - 1) * u * Q.derivative.eval u = -sphereEigenval n k * Q.eval u := by
      have h := congrArg (Polynomial.eval u) (spherePhiPoly_ode hn k)
      simpa [Q] using h
    have hexp_split : (1 - u ^ 2) ^ (((n : ℝ) - 1) / 2) =
        (1 - u ^ 2) * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      have h1 : (((n : ℝ) - 1) / 2) = 1 + (((n : ℝ) - 3) / 2) := by ring
      rw [h1, Real.rpow_add h1u_pos, Real.rpow_one]
    have hexp_sub : (((n : ℝ) - 1) / 2) - 1 = (((n : ℝ) - 3) / 2) := by ring
    convert hpow.mul hwronsk using 1
    rw [hexp_sub, hexp_split]
    unfold spherePhi sphereWeight
    change (sphereEigenval n k - sphereEigenval n j) *
        (P.eval u * Q.eval u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) = _
    have hcomb :
        (1 - u ^ 2) * (P.derivative.derivative.eval u * Q.eval u -
          P.eval u * Q.derivative.derivative.eval u) -
        ((n : ℝ) - 1) * u * (P.derivative.eval u * Q.eval u -
          P.eval u * Q.derivative.eval u) =
        (sphereEigenval n k - sphereEigenval n j) * (P.eval u * Q.eval u) := by
      calc
        (1 - u ^ 2) * (P.derivative.derivative.eval u * Q.eval u -
            P.eval u * Q.derivative.derivative.eval u) -
          ((n : ℝ) - 1) * u * (P.derivative.eval u * Q.eval u -
            P.eval u * Q.derivative.eval u)
            = ((1 - u ^ 2) * P.derivative.derivative.eval u -
                ((n : ℝ) - 1) * u * P.derivative.eval u) * Q.eval u -
              P.eval u * ((1 - u ^ 2) * Q.derivative.derivative.eval u -
                ((n : ℝ) - 1) * u * Q.derivative.eval u) := by ring
        _ = (-sphereEigenval n j * P.eval u) * Q.eval u -
              P.eval u * (-sphereEigenval n k * Q.eval u) := by rw [hode_P, hode_Q]
        _ = (sphereEigenval n k - sphereEigenval n j) * (P.eval u * Q.eval u) := by ring
    calc
      (sphereEigenval n k - sphereEigenval n j) * (P.eval u * Q.eval u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2))
          = ((sphereEigenval n k - sphereEigenval n j) * (P.eval u * Q.eval u)) *
              (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by ring
      _ = ((1 - u ^ 2) * (P.derivative.derivative.eval u * Q.eval u -
              P.eval u * Q.derivative.derivative.eval u) -
            ((n : ℝ) - 1) * u * (P.derivative.eval u * Q.eval u -
              P.eval u * Q.derivative.eval u)) *
            (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by rw [← hcomb]
      _ = _ := by ring
  have hint_rhs : IntervalIntegrable
      (fun u => (sphereEigenval n k - sphereEigenval n j) *
        (spherePhi n j u * spherePhi n k u * sphereWeight n u)) volume (-1) 1 := by
    have hcont : ContinuousOn
        (fun u => (sphereEigenval n k - sphereEigenval n j) *
          (spherePhi n j u * spherePhi n k u * sphereWeight n u)) (Set.Icc (-1 : ℝ) 1) := by
      refine continuousOn_const.mul ((ContinuousOn.mul ?_ ?_).mul (continuousOn_sphereWeight hn))
      · exact (poly_continuous _).continuousOn
      · exact (poly_continuous _).continuousOn
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hW_cont hW_deriv hint_rhs
  have hW1 : W 1 = 0 := by simp [W, Real.zero_rpow hexp_pos.ne']
  have hWm1 : W (-1) = 0 := by simp [W, Real.zero_rpow hexp_pos.ne']
  rw [hW1, hWm1, sub_self, intervalIntegral.integral_const_mul] at hftc
  have heig_ne : sphereEigenval n k - sphereEigenval n j ≠ 0 := by
    unfold sphereEigenval
    intro h0
    have hn2 : (1 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hfac : ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ) + (n : ℝ) - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hjk (Nat.cast_injective (show (j : ℝ) = (k : ℝ) by linarith))
    · linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
  exact (mul_eq_zero.mp hftc).resolve_left heig_ne

/-- Exact `L²` norm of the normalized zonal spherical harmonics on `S^{n-1}`:
`∫ φ_{n,k}(u)² dν_{n-1}(u) = 1 / d_{n,k}` for all `n ≥ 3` and `k ≥ 0`. -/
theorem integral_spherePhi_sq {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    ∫ u : SphereCoord, (spherePhi n k u.1) ^ 2 ∂(sphereRadialMeasure n) =
      (sphereMult n k)⁻¹ := by
  have := isProbabilityMeasure_sphereRadialMeasure hn
  induction k with
  | zero =>
    rw [sphereMult_zero hn, inv_one]
    simp [spherePhi, spherePhiPoly, integral_const, probReal_univ]
  | succ k ih =>
    -- Use 3-term recurrence twice + orthogonality:
    -- `d_{n, k+1} * ‖φ_{k+1}‖² = d_{n, k} * ‖φ_k‖² = 1`!
    -- Wait: for `k = 0`, we need `∫ u² dν_{n-1} = 1 / n` (since `spherePhiPoly_rec` starts at `k + 2`).
    -- Actually `spherePhiPoly_rec` for `k = 0` IS `(n - 1) φ_2 = n u φ_1 - φ_0`,
    -- which gives `n ⟨u φ_1, φ_0⟩ = (n - 1) ⟨φ_2, φ_0⟩ + ⟨φ_0, φ_0⟩ = 1`!
    -- Wait: `φ_1(u) = u`, so `⟨u φ_1, φ_0⟩ = ⟨u², 1⟩ = ‖φ_1‖²`!
    -- So `n ‖φ_1‖² = 1`, i.e., `‖φ_1‖² = 1 / n = (sphereMult n 1)⁻¹`!
    -- That works uniformly for ALL `k ≥ 0`!
    have hint_poly : ∀ (P : Polynomial ℝ), Integrable (fun u : SphereCoord => P.eval u.1)
        (sphereRadialMeasure n) := by
      intro P
      have hcont : Continuous (fun u : SphereCoord => P.eval u.1) :=
        (poly_continuous P).comp continuous_subtype_val
      have hcomp : IsCompact (Set.univ : Set SphereCoord) := isCompact_univ
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
      exact Integrable.of_bound hcont.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun u => hM u (Set.mem_univ u))
    -- Recurrence at `k`: `C(k + n - 1) * P_{k+2} = C(2k + n) * X * P_{k+1} - C(k + 1) * P_k`
    have hrec_k : ∀ u : SphereCoord,
        ((2 * k + n : ℕ) : ℝ) * (u.1 * spherePhi n (k + 1) u.1) =
          ((k + n - 1 : ℕ) : ℝ) * spherePhi n (k + 2) u.1 +
          ((k + 1 : ℕ) : ℝ) * spherePhi n k u.1 := by
      intro u
      have h := congrArg (Polynomial.eval u.1) (spherePhiPoly_rec hn k)
      simp only [eval_mul, eval_sub, eval_C, eval_X] at h
      unfold spherePhi; linarith
    -- Multiply `hrec_k` by `φ_k` and integrate: `(2k + n) ⟨u φ_{k+1}, φ_k⟩ = (k + 1) ‖φ_k‖²`
    have hcross1 : ((2 * k + n : ℕ) : ℝ) *
        ∫ u : SphereCoord, u.1 * spherePhi n (k + 1) u.1 * spherePhi n k u.1
          ∂(sphereRadialMeasure n) =
        ((k + 1 : ℕ) : ℝ) * ∫ u : SphereCoord, (spherePhi n k u.1) ^ 2 ∂(sphereRadialMeasure n) := by
      have hpt : ∀ u : SphereCoord,
          ((2 * k + n : ℕ) : ℝ) * (u.1 * spherePhi n (k + 1) u.1 * spherePhi n k u.1) =
            ((k + n - 1 : ℕ) : ℝ) * (spherePhi n (k + 2) u.1 * spherePhi n k u.1) +
            ((k + 1 : ℕ) : ℝ) * (spherePhi n k u.1) ^ 2 := by
        intro u
        have h := congrArg (· * spherePhi n k u.1) (hrec_k u)
        linarith [show spherePhi n k u.1 * spherePhi n k u.1 = (spherePhi n k u.1) ^ 2 by ring]
      rw [← integral_const_mul]
      simp_rw [hpt]
      have hint1 : Integrable (fun u : SphereCoord =>
          ((k + n - 1 : ℕ) : ℝ) * (spherePhi n (k + 2) u.1 * spherePhi n k u.1))
          (sphereRadialMeasure n) := by
        have := hint_poly (C ((k + n - 1 : ℕ) : ℝ) * (spherePhiPoly n (k + 2) * spherePhiPoly n k))
        simpa [spherePhi] using this
      have hint2 : Integrable (fun u : SphereCoord =>
          ((k + 1 : ℕ) : ℝ) * (spherePhi n k u.1) ^ 2) (sphereRadialMeasure n) := by
        have := hint_poly (C ((k + 1 : ℕ) : ℝ) * (spherePhiPoly n k) ^ 2)
        simpa [spherePhi] using this
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
        integral_spherePhi_mul_eq_zero hn (by omega : k + 2 ≠ k), mul_zero, zero_add]
    -- Now relate `⟨u φ_{k+1}, φ_k⟩` to `‖φ_{k+1}‖²`:
    -- For `k = 0`: `φ_0 = 1`, `φ_1 = u`, so `u φ_1 φ_0 = φ_1²`!
    -- For `k = m + 1`: `hrec_m` gives `(m + n - 1) φ_{m+2} = (2m + n) u φ_{m+1} - (m + 1) φ_m`,
    -- multiply by `φ_{m+2}` and integrate: `(m + n - 1) ‖φ_{m+2}‖² = (2m + n) ⟨u φ_{m+1}, φ_{m+2}⟩`!
    have hcross2 : ((k + n - 2 : ℕ) : ℝ) *
        ∫ u : SphereCoord, (spherePhi n (k + 1) u.1) ^ 2 ∂(sphereRadialMeasure n) =
        ((2 * k + n - 2 : ℕ) : ℝ) *
        ∫ u : SphereCoord, u.1 * spherePhi n (k + 1) u.1 * spherePhi n k u.1
          ∂(sphereRadialMeasure n) := by
      cases k with
      | zero =>
        simp only [mul_zero, zero_add, spherePhi, spherePhiPoly, eval_one, eval_X, mul_one, sq]
      | succ m =>
        have hrec_m : ∀ u : SphereCoord,
            ((m + n - 1 : ℕ) : ℝ) * (spherePhi n (m + 2) u.1) ^ 2 =
              ((2 * m + n : ℕ) : ℝ) * (u.1 * spherePhi n (m + 2) u.1 * spherePhi n (m + 1) u.1) -
              ((m + 1 : ℕ) : ℝ) * (spherePhi n m u.1 * spherePhi n (m + 2) u.1) := by
          intro u
          have h := congrArg (Polynomial.eval u.1) (spherePhiPoly_rec hn m)
          simp only [eval_mul, eval_sub, eval_C, eval_X] at h
          unfold spherePhi
          have hm := congrArg (· * (spherePhiPoly n (m + 2)).eval u.1) h
          linarith [show (spherePhiPoly n (m + 2)).eval u.1 * (spherePhiPoly n (m + 2)).eval u.1 =
            ((spherePhiPoly n (m + 2)).eval u.1) ^ 2 by ring]
        have hcast1 : ((m + 1 + n - 2 : ℕ) : ℝ) = ((m + n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show m + 1 + n - 2 = m + n - 1 by omega)
        have hcast2 : ((2 * (m + 1) + n - 2 : ℕ) : ℝ) = ((2 * m + n : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * (m + 1) + n - 2 = 2 * m + n by omega)
        rw [hcast1, hcast2, ← integral_const_mul]
        simp_rw [hrec_m]
        have hint1 : Integrable (fun u : SphereCoord =>
            ((2 * m + n : ℕ) : ℝ) * (u.1 * spherePhi n (m + 2) u.1 * spherePhi n (m + 1) u.1))
            (sphereRadialMeasure n) := by
          have := hint_poly (C ((2 * m + n : ℕ) : ℝ) * (X * spherePhiPoly n (m + 2) * spherePhiPoly n (m + 1)))
          simpa [spherePhi] using this
        have hint2 : Integrable (fun u : SphereCoord =>
            ((m + 1 : ℕ) : ℝ) * (spherePhi n m u.1 * spherePhi n (m + 2) u.1))
            (sphereRadialMeasure n) := by
          have := hint_poly (C ((m + 1 : ℕ) : ℝ) * (spherePhiPoly n m * spherePhiPoly n (m + 2)))
          simpa [spherePhi] using this
        rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
          integral_spherePhi_mul_eq_zero hn (by omega : m ≠ m + 2), mul_zero, sub_zero]
    -- Combine `hcross1`, `hcross2`, `ih`, and `sphereMult_succ_mul`
    have hmult := sphereMult_succ_mul (k := k) hn
    have hpos_dk : 0 < sphereMult n k := sphereMult_pos hn
    have hpos_dk1 : 0 < sphereMult n (k + 1) := sphereMult_pos hn
    have hpos_2kn : (0 : ℝ) < ((2 * k + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos_kn2 : (0 : ℝ) < ((k + n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hEq : (((2 * k + n : ℕ) : ℝ) * ((k + n - 2 : ℕ) : ℝ)) *
        ∫ u : SphereCoord, (spherePhi n (k + 1) u.1) ^ 2 ∂(sphereRadialMeasure n) =
        (((2 * k + n - 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (sphereMult n k)⁻¹ := by
      rw [← ih]
      calc
        (((2 * k + n : ℕ) : ℝ) * ((k + n - 2 : ℕ) : ℝ)) *
            ∫ u : SphereCoord, (spherePhi n (k + 1) u.1) ^ 2 ∂(sphereRadialMeasure n)
            = ((2 * k + n : ℕ) : ℝ) * (((k + n - 2 : ℕ) : ℝ) *
                ∫ u : SphereCoord, (spherePhi n (k + 1) u.1) ^ 2 ∂(sphereRadialMeasure n)) := by ring
        _ = ((2 * k + n : ℕ) : ℝ) * (((2 * k + n - 2 : ℕ) : ℝ) *
                ∫ u : SphereCoord, u.1 * spherePhi n (k + 1) u.1 * spherePhi n k u.1
                  ∂(sphereRadialMeasure n)) := by rw [hcross2]
        _ = ((2 * k + n - 2 : ℕ) : ℝ) * (((2 * k + n : ℕ) : ℝ) *
                ∫ u : SphereCoord, u.1 * spherePhi n (k + 1) u.1 * spherePhi n k u.1
                  ∂(sphereRadialMeasure n)) := by ring
        _ = ((2 * k + n - 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) *
                ∫ u : SphereCoord, (spherePhi n k u.1) ^ 2 ∂(sphereRadialMeasure n)) := by
              rw [hcross1]
        _ = _ := by ring
    have hprod_ne : (((2 * k + n : ℕ) : ℝ) * ((k + n - 2 : ℕ) : ℝ)) ≠ 0 :=
      (mul_pos hpos_2kn hpos_kn2).ne'
    apply mul_left_cancel₀ hprod_ne
    rw [hEq]
    have h1 := congrArg (· * ((sphereMult n k)⁻¹ * (sphereMult n (k + 1))⁻¹)) hmult
    field_simp [hpos_dk.ne', hpos_dk1.ne'] at h1 ⊢
    linarith

end SymmetricSpaceCutoff
