module

public import SymmetricSpaceCutoff.Defs
public import SymmetricSpaceCutoff.Distances
public import SymmetricSpaceCutoff.Benchmarks
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Flat Torus `𝕋ⁿ` — Heat Kernel, `L²` Limit, and Separation Cutoff Profile

Phase 1a foundations for Brownian motion on the `n`-dimensional flat torus `𝕋ⁿ = (ℝ / 2πℤ)ⁿ`:

- `circleMeasure`: normalized uniform probability measure on `(0, 2π]`.
- `circleHeatKernel t θ = 1 + 2 ∑_{k ≥ 1} exp(-k² t / 2) cos(k θ)`: 1D circle heat kernel density.
- `torusMeasure n` & `torusHeatKernel n t`: product measure and product heat kernel on `Fin n → ℝ`.
- `integral_torusHeatKernel_sq`: exact Parseval `L²` formula
  `∫ (p_t^{(n)})² dμ_n = (1 + 2 ∑_{k ≥ 1} exp(-k² t))ⁿ`.
- `tendsto_torusHeatKernel_l2`: in the TV cutoff window `t_n = log n + c`,
  `∫ (p_{log n + c}^{(n)} - 1)² dμ_n → exp(2 exp(-c)) - 1`.
- `hasCutoffProfile_torusSep`: exact separation-distance cutoff profile on `𝕋ⁿ` at
  `t_n = 2 log(2n)`, `w_n = 2` with limiting profile `gumbelProfile`.
-/

open Filter Topology MeasureTheory BigOperators

public section

namespace SymmetricSpaceCutoff

/-! ### 1. Uniform probability measure on the circle `(0, 2π]` -/

/-- Normalized uniform probability measure on `(0, 2π]`, representing Haar measure on `𝕋¹`. -/
@[expose] noncomputable def circleMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

instance : IsProbabilityMeasure circleMeasure := by
  constructor
  unfold circleMeasure
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hpi, ENNReal.ofReal_one]

/-- Integral with respect to `circleMeasure` as an interval integral over `[0, 2π]`. -/
theorem integral_circleMeasure (f : ℝ → ℝ) :
    ∫ θ, f θ ∂circleMeasure = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  unfold circleMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by positivity)]

/-- `∫ cos(k θ) dμ₁ = 0` for every positive integer `k`. -/
theorem integral_cos_nat_mul_circleMeasure {k : ℕ} (hk : 0 < k) :
    ∫ θ, Real.cos ((k : ℝ) * θ) ∂circleMeasure = 0 := by
  rw [integral_circleMeasure]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun θ => Real.sin ((k : ℝ) * θ) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun θ : ℝ => (k : ℝ) * θ) (k : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (k : ℝ)
    have h2 : HasDerivAt (fun θ => Real.sin ((k : ℝ) * θ)) (Real.cos ((k : ℝ) * x) * (k : ℝ)) x :=
      h1.sin
    have h3 := h2.div_const (k : ℝ)
    simpa [mul_div_cancel_right₀ _ hk_ne] using h3
  have hint : IntervalIntegrable (fun θ => Real.cos ((k : ℝ) * θ)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    have : (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this]
    exact Real.sin_nat_mul_pi (2 * k)
  simp [hsin]

/-- Orthogonality of cosines under `circleMeasure`:
`∫ cos(j θ) cos(k θ) dμ₁ = 1/2` if `j = k > 0` and `0` if `j ≠ k` (`j, k > 0`). -/
theorem integral_cos_mul_cos_circleMeasure {j k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    ∫ θ, Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ) ∂circleMeasure =
      if j = k then (1 / 2 : ℝ) else 0 := by
  have hprod : ∀ θ : ℝ, Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos (((j + k : ℕ) : ℝ) * θ) +
        Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ)) := by
    intro θ
    have h := Real.two_mul_cos_mul_cos ((j : ℝ) * θ) ((k : ℝ) * θ)
    have h1 : (j : ℝ) * θ + (k : ℝ) * θ = ((j + k : ℕ) : ℝ) * θ := by push_cast; ring
    have h2 : (j : ℝ) * θ - (k : ℝ) * θ = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
    rw [h1, h2] at h
    linarith
  simp_rw [hprod]
  rw [integral_const_mul]
  have hint1 : Integrable (fun θ => Real.cos (((j + k : ℕ) : ℝ) * θ)) circleMeasure :=
    Integrable.of_bound
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => by simpa using Real.abs_cos_le_one _)
  have hint2 : Integrable (fun θ => Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ)) circleMeasure :=
    Integrable.of_bound
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => by simpa using Real.abs_cos_le_one _)
  rw [integral_add hint1 hint2]
  have hsum_zero : ∫ θ, Real.cos (((j + k : ℕ) : ℝ) * θ) ∂circleMeasure = 0 :=
    integral_cos_nat_mul_circleMeasure (Nat.add_pos_left hj k)
  rw [hsum_zero, zero_add]
  by_cases hjk : j = k
  · subst hjk
    simp [integral_const, probReal_univ]
  · simp only [hjk, ↓reduceIte]
    have hdiff_zero : ∫ θ, Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) ∂circleMeasure = 0 := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have heq : ∀ θ : ℝ, Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) =
            Real.cos (((k - j : ℕ) : ℝ) * θ) := by
          intro θ
          rw [← Real.cos_neg]
          congr 1
          have hle : j ≤ k := hlt.le
          rw [Nat.cast_sub hle]
          push_cast; ring
        simp_rw [heq]
        exact integral_cos_nat_mul_circleMeasure (Nat.sub_pos_of_lt hlt)
      · have heq : ∀ θ : ℝ, Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) =
            Real.cos (((j - k : ℕ) : ℝ) * θ) := by
          intro θ
          congr 1
          have hle : k ≤ j := hgt.le
          rw [Nat.cast_sub hle]
          push_cast; ring
        simp_rw [heq]
        exact integral_cos_nat_mul_circleMeasure (Nat.sub_pos_of_lt hgt)
    rw [hdiff_zero, mul_zero]

/-- `∫ (cos θ)² dμ₁ = 1/2`. -/
theorem integral_cos_sq_circleMeasure :
    ∫ θ, (Real.cos θ) ^ 2 ∂circleMeasure = 1 / 2 := by
  have h := integral_cos_mul_cos_circleMeasure (j := 1) (k := 1) one_pos one_pos
  simpa [sq, one_mul] using h

/-! ### 2. 1D Circle Heat Kernel -/

/-- The `k`-th Fourier mode (`k + 1 ≥ 1`) of the 1D circle heat kernel. -/
@[expose] noncomputable def circleHeatKernelTerm (t θ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t / 2) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)

/-- The 1D circle heat kernel density at time `t > 0`:
`p_t^{(1)}(θ) = 1 + 2 ∑_{k ≥ 1} exp(-k² t / 2) cos(k θ)`. -/
@[expose] noncomputable def circleHeatKernel (t θ : ℝ) : ℝ :=
  1 + 2 * ∑' k : ℕ, circleHeatKernelTerm t θ k

theorem norm_circleHeatKernelTerm_le {t : ℝ} (ht : 0 < t) (θ : ℝ) (k : ℕ) :
    ‖circleHeatKernelTerm t θ k‖ ≤ (Real.exp (-t / 2)) ^ (k + 1) := by
  unfold circleHeatKernelTerm
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t / 2) * |Real.cos (((k + 1 : ℕ) : ℝ) * θ)|
        ≤ Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t / 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t / 2) := mul_one _
    _ ≤ Real.exp (-((k + 1 : ℕ) : ℝ) * t / 2) := by
          apply Real.exp_le_exp.mpr
          have hge : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
            nlinarith [show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k]
          nlinarith
    _ = (Real.exp (-t / 2)) ^ (k + 1) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring

theorem summable_exp_neg_half_pow {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => (Real.exp (-t / 2)) ^ (k + 1)) := by
  have hlt : Real.exp (-t / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ => (Real.exp (-t / 2)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt
  simpa [pow_succ'] using hgeom.mul_left (Real.exp (-t / 2))

theorem summable_circleHeatKernelTerm {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    Summable (circleHeatKernelTerm t θ) :=
  Summable.of_norm_bounded (summable_exp_neg_half_pow ht) (norm_circleHeatKernelTerm_le ht θ)

/-- Continuity of `θ ↦ circleHeatKernel t θ` for `t > 0`. -/
theorem continuous_circleHeatKernel {t : ℝ} (ht : 0 < t) :
    Continuous (circleHeatKernel t) := by
  unfold circleHeatKernel
  refine continuous_const.add (continuous_const.mul ?_)
  refine continuous_tsum (fun k => ?_) (summable_exp_neg_half_pow ht)
    (fun k θ => norm_circleHeatKernelTerm_le ht θ k)
  unfold circleHeatKernelTerm
  fun_prop

/-- Uniform bound `|circleHeatKernel t θ| ≤ 1 + 2 * exp(-t/2) / (1 - exp(-t/2))` for `t > 0`. -/
theorem abs_circleHeatKernel_sub_one_le {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    |circleHeatKernel t θ - 1| ≤ 2 * Real.exp (-t / 2) / (1 - Real.exp (-t / 2)) := by
  unfold circleHeatKernel
  have hsub : 1 + 2 * ∑' k : ℕ, circleHeatKernelTerm t θ k - 1 =
      2 * ∑' k : ℕ, circleHeatKernelTerm t θ k := by ring
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlt : Real.exp (-t / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htsum_le : |∑' k : ℕ, circleHeatKernelTerm t θ k| ≤
      ∑' k : ℕ, (Real.exp (-t / 2)) ^ (k + 1) := by
    calc
      |∑' k : ℕ, circleHeatKernelTerm t θ k|
          = ‖∑' k : ℕ, circleHeatKernelTerm t θ k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖circleHeatKernelTerm t θ k‖ :=
            norm_tsum_le_tsum_norm (summable_circleHeatKernelTerm ht θ).norm
      _ ≤ ∑' k : ℕ, (Real.exp (-t / 2)) ^ (k + 1) :=
            (summable_circleHeatKernelTerm ht θ).norm.tsum_le_tsum
              (norm_circleHeatKernelTerm_le ht θ) (summable_exp_neg_half_pow ht)
  have hgeom_val : ∑' k : ℕ, (Real.exp (-t / 2)) ^ (k + 1) =
      Real.exp (-t / 2) / (1 - Real.exp (-t / 2)) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]
    ring
  rw [hgeom_val] at htsum_le
  have hmul := mul_le_mul_of_nonneg_left htsum_le (by norm_num : (0 : ℝ) ≤ 2)
  simpa [mul_div_assoc] using hmul

/-- First-mode approximation of `circleHeatKernel t θ` with `O(exp(-2t))` uniform remainder. -/
theorem abs_circleHeatKernel_sub_first_mode_le {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    |circleHeatKernel t θ - (1 + 2 * Real.exp (-t / 2) * Real.cos θ)| ≤
      2 * Real.exp (-2 * t) / (1 - Real.exp (-t / 2)) := by
  unfold circleHeatKernel
  have hsplit := (summable_circleHeatKernelTerm ht θ).tsum_eq_zero_add
  rw [hsplit]
  have h0 : circleHeatKernelTerm t θ 0 = Real.exp (-t / 2) * Real.cos θ := by
    unfold circleHeatKernelTerm; simp
  rw [h0]
  have hsub : 1 + 2 * (Real.exp (-t / 2) * Real.cos θ +
      ∑' k : ℕ, circleHeatKernelTerm t θ (k + 1)) -
      (1 + 2 * Real.exp (-t / 2) * Real.cos θ) =
      2 * ∑' k : ℕ, circleHeatKernelTerm t θ (k + 1) := by ring
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlt : Real.exp (-t / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hbound_k : ∀ k : ℕ, ‖circleHeatKernelTerm t θ (k + 1)‖ ≤
      Real.exp (-2 * t) * (Real.exp (-t / 2)) ^ k := by
    intro k
    unfold circleHeatKernelTerm
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t / 2) * |Real.cos (((k + 1 + 1 : ℕ) : ℝ) * θ)|
          ≤ Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t / 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t / 2) := mul_one _
      _ ≤ Real.exp (-(4 + (k : ℝ)) * t / 2) := by
            apply Real.exp_le_exp.mpr
            have hsq : (4 : ℝ) + (k : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) ^ 2 := by
              push_cast; nlinarith
            nlinarith
      _ = Real.exp (-2 * t) * (Real.exp (-t / 2)) ^ k := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; ring
  have hs_rhs : Summable (fun k : ℕ => Real.exp (-2 * t) * (Real.exp (-t / 2)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left _
  have hs_lhs : Summable (fun k : ℕ => circleHeatKernelTerm t θ (k + 1)) :=
    (summable_circleHeatKernelTerm ht θ).comp_injective Nat.succ_injective
  have htsum_le : |∑' k : ℕ, circleHeatKernelTerm t θ (k + 1)| ≤
      ∑' k : ℕ, Real.exp (-2 * t) * (Real.exp (-t / 2)) ^ k := by
    calc
      |∑' k : ℕ, circleHeatKernelTerm t θ (k + 1)|
          = ‖∑' k : ℕ, circleHeatKernelTerm t θ (k + 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖circleHeatKernelTerm t θ (k + 1)‖ := norm_tsum_le_tsum_norm hs_lhs.norm
      _ ≤ ∑' k : ℕ, Real.exp (-2 * t) * (Real.exp (-t / 2)) ^ k :=
            hs_lhs.norm.tsum_le_tsum hbound_k hs_rhs
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt] at htsum_le
  have hmul := mul_le_mul_of_nonneg_left htsum_le (by norm_num : (0 : ℝ) ≤ 2)
  calc
    2 * |∑' k : ℕ, circleHeatKernelTerm t θ (k + 1)|
        ≤ 2 * (Real.exp (-2 * t) * (1 - Real.exp (-t / 2))⁻¹) := hmul
    _ = 2 * Real.exp (-2 * t) / (1 - Real.exp (-t / 2)) := by ring

/-- For `t > 2 log 3`, `circleHeatKernel t θ` is strictly positive everywhere. -/
theorem circleHeatKernel_pos_of_gt {t : ℝ} (ht : 2 * Real.log 3 < t) (θ : ℝ) :
    0 < circleHeatKernel t θ := by
  have ht_pos : 0 < t := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hlt : Real.exp (-t / 2) < 1 / 3 := by
    have hlog : -t / 2 < -Real.log 3 := by linarith
    have h1 := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h1
    simpa [one_div] using h1
  have habs := abs_circleHeatKernel_sub_one_le ht_pos θ
  have hbound : 2 * Real.exp (-t / 2) / (1 - Real.exp (-t / 2)) < 1 := by
    have hden : 0 < 1 - Real.exp (-t / 2) := by linarith
    rw [div_lt_one hden]
    linarith
  linarith [(abs_le.mp habs).1]

/-- `circleHeatKernel t` integrates to `1` under `circleMeasure` for every `t > 0`. -/
theorem integral_circleHeatKernel_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ θ, circleHeatKernel t θ ∂circleMeasure = 1 := by
  unfold circleHeatKernel
  have hint_tsum : Integrable (fun θ => ∑' k : ℕ, circleHeatKernelTerm t θ k) circleMeasure := by
    have hcont : Continuous (fun θ => ∑' k : ℕ, circleHeatKernelTerm t θ k) :=
      continuous_tsum (fun k => by unfold circleHeatKernelTerm; fun_prop)
        (summable_exp_neg_half_pow ht) (fun k θ => norm_circleHeatKernelTerm_le ht θ k)
    have hlt : Real.exp (-t / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (Real.exp (-t / 2) / (1 - Real.exp (-t / 2))) (Filter.Eventually.of_forall fun θ => ?_)
    have h := abs_circleHeatKernel_sub_one_le ht θ
    unfold circleHeatKernel at h
    have hsub : 1 + 2 * ∑' k : ℕ, circleHeatKernelTerm t θ k - 1 =
        2 * ∑' k : ℕ, circleHeatKernelTerm t θ k := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    rw [Real.norm_eq_abs]
    linarith [show 2 * Real.exp (-t / 2) / (1 - Real.exp (-t / 2)) =
      2 * (Real.exp (-t / 2) / (1 - Real.exp (-t / 2))) by ring]
  rw [integral_add (integrable_const 1) (hint_tsum.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have htsum_int : ∫ θ, (∑' k : ℕ, circleHeatKernelTerm t θ k) ∂circleMeasure =
      ∑' k : ℕ, ∫ θ, circleHeatKernelTerm t θ k ∂circleMeasure := by
    refine integral_tsum (fun k => ?_) ?_
    · unfold circleHeatKernelTerm; fun_prop
    · have hne : ∑' k : ℕ, ∫⁻ θ, ‖circleHeatKernelTerm t θ k‖ₑ ∂circleMeasure ≤
          ∑' k : ℕ, ENNReal.ofReal ((Real.exp (-t / 2)) ^ (k + 1)) := by
        refine tsum_le_tsum (fun k => ?_)
        calc
          ∫⁻ θ, ‖circleHeatKernelTerm t θ k‖ₑ ∂circleMeasure
              ≤ ∫⁻ _θ, ENNReal.ofReal ((Real.exp (-t / 2)) ^ (k + 1)) ∂circleMeasure := by
                refine lintegral_mono fun θ => ?_
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (norm_circleHeatKernelTerm_le ht θ k)
          _ = ENNReal.ofReal ((Real.exp (-t / 2)) ^ (k + 1)) := by simp
      refine ne_of_lt (lt_of_le_of_lt hne ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (summable_exp_neg_half_pow ht)]
      exact ENNReal.ofReal_lt_top
  rw [htsum_int]
  have hzero : ∀ k : ℕ, ∫ θ, circleHeatKernelTerm t θ k ∂circleMeasure = 0 := by
    intro k
    unfold circleHeatKernelTerm
    rw [integral_const_mul, integral_cos_nat_mul_circleMeasure (Nat.succ_pos k), mul_zero]
  simp [hzero]

/-- For `t > 2 log 3`, `circleHeatKernel t` is a probability density w.r.t. `circleMeasure`. -/
theorem isProbabilityDensity_circleHeatKernel {t : ℝ} (ht : 2 * Real.log 3 < t) :
    IsProbabilityDensity circleMeasure (circleHeatKernel t) := by
  have ht_pos : 0 < t := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  refine ⟨?_, fun θ => (circleHeatKernel_pos_of_gt ht θ).le, integral_circleHeatKernel_eq_one ht_pos⟩
  have hM : 0 ≤ 1 + 2 * Real.exp (-t / 2) / (1 - Real.exp (-t / 2)) := by
    have hlt : Real.exp (-t / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have : 0 < 1 - Real.exp (-t / 2) := by linarith
    positivity
  refine Integrable.of_bound (continuous_circleHeatKernel ht_pos).aestronglyMeasurable
    (1 + 2 * Real.exp (-t / 2) / (1 - Real.exp (-t / 2))) (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs]
  have habs := abs_circleHeatKernel_sub_one_le ht_pos θ
  have h1 : |circleHeatKernel t θ| ≤ |circleHeatKernel t θ - 1| + 1 := by
    simpa [sub_add_cancel] using abs_add_le (circleHeatKernel t θ - 1) 1
  linarith

/-- Summability of the 1D `L²` Fourier coefficients `exp(-k² t)` for `t > 0`. -/
theorem summable_exp_neg_sq_mul {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t)) := by
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ => (Real.exp (-t)) ^ (k + 1)) := by
    simpa [pow_succ'] using
      (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-t))
  refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hge : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    nlinarith [show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k]
  nlinarith

/-- Parseval `L²` identity for the 1D circle heat kernel:
`∫ (p_t^{(1)})² dμ₁ = 1 + 2 ∑_{k ≥ 1} exp(-k² t)`. -/
theorem integral_circleHeatKernel_sq {t : ℝ} (ht : 0 < t) :
    ∫ θ, (circleHeatKernel t θ) ^ 2 ∂circleMeasure =
      1 + 2 * ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t) := by
  set S : ℝ → ℝ := fun θ => ∑' k : ℕ, circleHeatKernelTerm t θ k
  have hlt : Real.exp (-t / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set M : ℝ := Real.exp (-t / 2) / (1 - Real.exp (-t / 2))
  have hM_nn : 0 ≤ M := by
    have : 0 < 1 - Real.exp (-t / 2) := by linarith
    positivity
  have hS_bound : ∀ θ, |S θ| ≤ M := by
    intro θ
    have h := abs_circleHeatKernel_sub_one_le ht θ
    unfold circleHeatKernel at h
    have hsub : 1 + 2 * S θ - 1 = 2 * S θ := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith [show 2 * Real.exp (-t / 2) / (1 - Real.exp (-t / 2)) = 2 * M by ring]
  have hS_cont : Continuous S :=
    continuous_tsum (fun k => by unfold circleHeatKernelTerm; fun_prop)
      (summable_exp_neg_half_pow ht) (fun k θ => norm_circleHeatKernelTerm_le ht θ k)
  have hS_int : Integrable S circleMeasure :=
    Integrable.of_bound hS_cont.aestronglyMeasurable M (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs]; exact hS_bound θ)
  have hS2_int : Integrable (fun θ => (S θ) ^ 2) circleMeasure :=
    Integrable.of_bound (hS_cont.pow 2).aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hS_bound θ) 2)
  have hS_zero : ∫ θ, S θ ∂circleMeasure = 0 := by
    have h1 := integral_circleHeatKernel_eq_one ht
    unfold circleHeatKernel at h1
    change ∫ θ, (1 + 2 * S θ) ∂circleMeasure = 1 at h1
    rw [integral_add (integrable_const 1) (hS_int.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul] at h1
    linarith
  have hexp : ∀ θ, (circleHeatKernel t θ) ^ 2 = 1 + 4 * S θ + 4 * (S θ) ^ 2 := by
    intro θ
    unfold circleHeatKernel
    change (1 + 2 * S θ) ^ 2 = 1 + 4 * S θ + 4 * (S θ) ^ 2
    ring
  simp_rw [hexp]
  have h14_int : Integrable (fun θ => 1 + 4 * S θ) circleMeasure :=
    (integrable_const 1).add (hS_int.const_mul 4)
  rw [integral_add h14_int (hS2_int.const_mul 4),
    integral_add (integrable_const 1) (hS_int.const_mul 4),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hS_zero,
    mul_zero, add_zero]
  -- Now compute ∫ (S θ)² dμ₁ = (1/2) ∑' k, exp(-(k+1)² t) by termwise integration of S(θ) * term(k)
  have hS_sq_eq : ∫ θ, (S θ) ^ 2 ∂circleMeasure =
      (1 / 2 : ℝ) * ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t) := by
    have hpt : ∀ θ, (S θ) ^ 2 = ∑' k : ℕ, circleHeatKernelTerm t θ k * S θ := by
      intro θ
      rw [sq, tsum_mul_right]
    simp_rw [hpt]
    have htsum1 : ∫ θ, (∑' k : ℕ, circleHeatKernelTerm t θ k * S θ) ∂circleMeasure =
        ∑' k : ℕ, ∫ θ, circleHeatKernelTerm t θ k * S θ ∂circleMeasure := by
      refine integral_tsum (fun k => ?_) ?_
      · exact ((by unfold circleHeatKernelTerm; fun_prop : Continuous _).mul hS_cont).aestronglyMeasurable
      · have hne : ∑' k : ℕ, ∫⁻ θ, ‖circleHeatKernelTerm t θ k * S θ‖ₑ ∂circleMeasure ≤
            ∑' k : ℕ, ENNReal.ofReal ((Real.exp (-t / 2)) ^ (k + 1) * M) := by
          refine tsum_le_tsum (fun k => ?_)
          calc
            ∫⁻ θ, ‖circleHeatKernelTerm t θ k * S θ‖ₑ ∂circleMeasure
                ≤ ∫⁻ _θ, ENNReal.ofReal ((Real.exp (-t / 2)) ^ (k + 1) * M) ∂circleMeasure := by
                  refine lintegral_mono fun θ => ?_
                  rw [← ofReal_norm, norm_mul, Real.norm_eq_abs (S θ)]
                  exact ENNReal.ofReal_le_ofReal
                    (mul_le_mul (norm_circleHeatKernelTerm_le ht θ k) (hS_bound θ)
                      (abs_nonneg _) (by positivity))
            _ = ENNReal.ofReal ((Real.exp (-t / 2)) ^ (k + 1) * M) := by simp
        refine ne_of_lt (lt_of_le_of_lt hne ?_)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) hM_nn)
          ((summable_exp_neg_half_pow ht).mul_right M)]
        exact ENNReal.ofReal_lt_top
    rw [htsum1]
    have hterm : ∀ k : ℕ, ∫ θ, circleHeatKernelTerm t θ k * S θ ∂circleMeasure =
        (1 / 2 : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t) := by
      intro k
      have hpt2 : ∀ θ, circleHeatKernelTerm t θ k * S θ =
          ∑' j : ℕ, circleHeatKernelTerm t θ k * circleHeatKernelTerm t θ j := by
        intro θ; exact (tsum_mul_left).symm
      simp_rw [hpt2]
      have htsum2 : ∫ θ, (∑' j : ℕ, circleHeatKernelTerm t θ k * circleHeatKernelTerm t θ j)
          ∂circleMeasure =
          ∑' j : ℕ, ∫ θ, circleHeatKernelTerm t θ k * circleHeatKernelTerm t θ j ∂circleMeasure := by
        refine integral_tsum (fun j => ?_) ?_
        · unfold circleHeatKernelTerm; fun_prop
        · have hne : ∑' j : ℕ,
              ∫⁻ θ, ‖circleHeatKernelTerm t θ k * circleHeatKernelTerm t θ j‖ₑ ∂circleMeasure ≤
              ∑' j : ℕ, ENNReal.ofReal
                ((Real.exp (-t / 2)) ^ (k + 1) * (Real.exp (-t / 2)) ^ (j + 1)) := by
            refine tsum_le_tsum (fun j => ?_)
            calc
              ∫⁻ θ, ‖circleHeatKernelTerm t θ k * circleHeatKernelTerm t θ j‖ₑ ∂circleMeasure
                  ≤ ∫⁻ _θ, ENNReal.ofReal
                      ((Real.exp (-t / 2)) ^ (k + 1) * (Real.exp (-t / 2)) ^ (j + 1))
                      ∂circleMeasure := by
                    refine lintegral_mono fun θ => ?_
                    rw [← ofReal_norm, norm_mul]
                    exact ENNReal.ofReal_le_ofReal
                      (mul_le_mul (norm_circleHeatKernelTerm_le ht θ k)
                        (norm_circleHeatKernelTerm_le ht θ j) (norm_nonneg _) (by positivity))
              _ = ENNReal.ofReal
                    ((Real.exp (-t / 2)) ^ (k + 1) * (Real.exp (-t / 2)) ^ (j + 1)) := by simp
          refine ne_of_lt (lt_of_le_of_lt hne ?_)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
            ((summable_exp_neg_half_pow ht).mul_left _)]
          exact ENNReal.ofReal_lt_top
      rw [htsum2]
      have hortho : ∀ j : ℕ, ∫ θ, circleHeatKernelTerm t θ k * circleHeatKernelTerm t θ j
          ∂circleMeasure = if j = k then (1 / 2 : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t)
            else 0 := by
        intro j
        unfold circleHeatKernelTerm
        have hrew : ∀ θ,
            Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t / 2) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) *
            (Real.exp (-((j + 1 : ℕ) : ℝ) ^ 2 * t / 2) * Real.cos (((j + 1 : ℕ) : ℝ) * θ)) =
            (Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t / 2) *
              Real.exp (-((j + 1 : ℕ) : ℝ) ^ 2 * t / 2)) *
            (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos (((j + 1 : ℕ) : ℝ) * θ)) := by
          intro θ; ring
        simp_rw [hrew]
        rw [integral_const_mul,
          integral_cos_mul_cos_circleMeasure (Nat.succ_pos k) (Nat.succ_pos j)]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, ← Real.exp_add]
          ring_nf
        · simp [hjk, Ne.symm hjk]
      simp_rw [hortho]
      rw [tsum_ite_eq]
    simp_rw [hterm]
    rw [tsum_mul_left]
  rw [hS_sq_eq]
  ring

/-! ### 3. `n`-Dimensional Flat Torus `𝕋ⁿ` -/

/-- Normalized Haar (uniform) probability measure on `𝕋ⁿ` modeled on `Fin n → ℝ`. -/
@[expose] noncomputable def torusMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => circleMeasure)

instance (n : ℕ) : IsProbabilityMeasure (torusMeasure n) := by
  unfold torusMeasure
  infer_instance

/-- Product heat kernel density on the `n`-dimensional flat torus `𝕋ⁿ`. -/
@[expose] noncomputable def torusHeatKernel (n : ℕ) (t : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, circleHeatKernel t (θ j)

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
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

/-- Continuity of `θ ↦ torusHeatKernel n t θ` for `t > 0`. -/
theorem continuous_torusHeatKernel (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous (torusHeatKernel n t) := by
  unfold torusHeatKernel
  have h1 := continuous_circleHeatKernel ht
  fun_prop

/-- `torusHeatKernel n t` is a probability density w.r.t. `torusMeasure n` for `t > 2 log 3`.
(Pointwise positivity holds for all `t > 0` via Poisson summation / wrapped Gaussian, while the
elementary triangle-inequality threshold `t > 2 log 3` suffices for all `atTop` cutoff results.) -/
theorem isProbabilityDensity_torusHeatKernel (n : ℕ) {t : ℝ} (ht : 2 * Real.log 3 < t) :
    IsProbabilityDensity (torusMeasure n) (torusHeatKernel n t) := by
  have ht_pos : 0 < t := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have h1 := isProbabilityDensity_circleHeatKernel ht
  refine ⟨?_, fun θ => Finset.prod_nonneg fun j _ => h1.nonneg (θ j), ?_⟩
  · have hlt : Real.exp (-t / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    set B : ℝ := 1 + 2 * Real.exp (-t / 2) / (1 - Real.exp (-t / 2))
    have hB_nn : 0 ≤ B := by
      have : 0 < 1 - Real.exp (-t / 2) := by linarith
      positivity
    refine Integrable.of_bound (continuous_torusHeatKernel n ht_pos).aestronglyMeasurable
      (B ^ n) (Filter.Eventually.of_forall fun θ => ?_)
    unfold torusHeatKernel
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc
      ∏ j : Fin n, |circleHeatKernel t (θ j)|
          ≤ ∏ _j : Fin n, B := by
            refine finset_prod_le_prod_nonneg _ (fun j _ => abs_nonneg _) fun j _ => ?_
            have habs := abs_circleHeatKernel_sub_one_le ht_pos (θ j)
            have hle : |circleHeatKernel t (θ j)| ≤ |circleHeatKernel t (θ j) - 1| + 1 := by
              simpa [sub_add_cancel] using abs_add_le (circleHeatKernel t (θ j) - 1) 1
            linarith
      _ = B ^ n := by simp
  · unfold torusMeasure torusHeatKernel
    rw [integral_fintype_prod_eq_pow (f := circleHeatKernel t) (μ := circleMeasure)]
    simp [integral_circleHeatKernel_eq_one ht_pos]

/-- Exact `L²` norm of the `n`-torus heat kernel:
`∫ (p_t^{(n)})² dμ_n = (1 + 2 ∑_{k ≥ 1} exp(-k² t))ⁿ`. -/
theorem integral_torusHeatKernel_sq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ θ, (torusHeatKernel n t θ) ^ 2 ∂(torusMeasure n) =
      (1 + 2 * ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t)) ^ n := by
  have hsq : ∀ θ : Fin n → ℝ, (torusHeatKernel n t θ) ^ 2 =
      ∏ j : Fin n, (circleHeatKernel t (θ j)) ^ 2 := by
    intro θ
    unfold torusHeatKernel
    rw [Finset.prod_pow]
  simp_rw [hsq]
  unfold torusMeasure
  rw [integral_fintype_prod_eq_pow (f := fun x => (circleHeatKernel t x) ^ 2) (μ := circleMeasure)]
  simp [integral_circleHeatKernel_sq ht]

/-! ### 4. Exact `L²` Limit in the TV Cutoff Window `t_n = log n + c` -/

/-- Elementary log bound: `|log(1 + u) - u| ≤ 2 u²` for all `|u| ≤ 1/2`. -/
theorem abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hlo : -1 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have hpos : 0 < 1 + u := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 + u := by linarith
  rw [abs_le]
  constructor
  · have h1 : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      linarith
    have h2 : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      have hdiff : 1 - (1 + u)⁻¹ - (u - 2 * u ^ 2) = u ^ 2 * (2 * (1 + u) - 1) / (1 + u) := by
        field_simp [hpos.ne']
        ring
      have hnn : 0 ≤ u ^ 2 * (2 * (1 + u) - 1) / (1 + u) := by
        have h2u : 0 ≤ 2 * (1 + u) - 1 := by linarith
        positivity
      linarith
    linarith
  · have hup : Real.log (1 + u) ≤ u := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hsq : 0 ≤ 2 * u ^ 2 := by positivity
    linarith

/-- Helper: `(1 + a_n / n)^n → exp(L)` whenever `a_n → L`. -/
theorem tendsto_one_add_div_pow_exp {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1 + a n / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp L)) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ha.mul hinv
  have hlog_lim : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + a n / (n : ℝ))) atTop (𝓝 L) := by
    have hdiff_zero : Tendsto
        (fun n : ℕ => (n : ℝ) * Real.log (1 + a n / (n : ℝ)) - a n) atTop (𝓝 0) := by
      have hbound_lim : Tendsto (fun n : ℕ => 2 * (a n) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => 2 * (a n) ^ 2) atTop (𝓝 (2 * L ^ 2)) :=
          (ha.pow 2).const_mul 2
        simpa [div_eq_mul_inv] using h1.mul hinv
      refine squeeze_zero_norm' ?_ hbound_lim
      have hsmall : ∀ᶠ n : ℕ in atTop, |a n / (n : ℝ)| ≤ 1 / 2 := by
        have := hratio.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
        filter_upwards [this] with n hn
        rw [Real.dist_eq, sub_zero] at hn
        exact hn.le
      filter_upwards [hsmall, eventually_ge_atTop 1] with n hsn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [Real.norm_eq_abs]
      have heq : (n : ℝ) * Real.log (1 + a n / (n : ℝ)) - a n =
          (n : ℝ) * (Real.log (1 + a n / (n : ℝ)) - a n / (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [heq, abs_mul, abs_of_pos hn_pos]
      have hle := abs_log_one_add_sub_le hsn
      calc
        (n : ℝ) * |Real.log (1 + a n / (n : ℝ)) - a n / (n : ℝ)|
            ≤ (n : ℝ) * (2 * (a n / (n : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hle hn_pos.le
        _ = 2 * (a n) ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
    have hadd := hdiff_zero.add ha
    simpa [sub_add_cancel] using hadd
  have hexp_lim : Tendsto
      (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (1 + a n / (n : ℝ)))) atTop (𝓝 (Real.exp L)) :=
    (Real.continuous_exp.tendsto L).comp hlog_lim
  refine hexp_lim.congr' ?_
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < 1 + a n / (n : ℝ) := by
    have := hratio.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [this] with n hn
    linarith
  filter_upwards [hpos] with n hn
  rw [Real.exp_nat_mul, Real.exp_log hn]

/-- Exact `L²` limit of the `n`-torus heat kernel in the TV cutoff window `t_n = log n + c`:
`∫ (p_{log n + c}^{(n)} - 1)² dμ_n → exp(2 exp(-c)) - 1`. -/
theorem tendsto_torusHeatKernel_l2 (c : ℝ) :
    Tendsto
      (fun n : ℕ => ∫ θ, (torusHeatKernel n (Real.log n + c) θ - 1) ^ 2 ∂(torusMeasure n))
      atTop (𝓝 (Real.exp (2 * Real.exp (-c)) - 1)) := by
  set a : ℕ → ℝ := fun n =>
    (n : ℝ) * (2 * ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * (Real.log n + c)))
  have ha_lim : Tendsto a atTop (𝓝 (2 * Real.exp (-c))) := by
    have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ) + c) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    -- Split k = 0 mode (`2 * n * exp(-(log n + c)) = 2 * exp(-c)`) from tail `k ≥ 1` (`O(n * exp(-4(log n + c))) = O(n⁻³)`)
    have htail_lim : Tendsto
        (fun n : ℕ => a n - 2 * Real.exp (-c)) atTop (𝓝 0) := by
      have hbound_lim : Tendsto
          (fun n : ℕ => 4 * Real.exp (-4 * c) / ((n : ℝ) ^ 3)) atTop (𝓝 0) := by
        have hpow : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
            tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv] using hpow.const_mul (4 * Real.exp (-4 * c))
      refine squeeze_zero_norm' ?_ hbound_lim
      have ht_large : ∀ᶠ n : ℕ in atTop, Real.log 2 < Real.log (n : ℝ) + c :=
        hlog_atTop.eventually (eventually_gt_atTop (Real.log 2))
      filter_upwards [ht_large, eventually_ge_atTop 1] with n htn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      set t : ℝ := Real.log (n : ℝ) + c
      have ht_pos : 0 < t := lt_trans (Real.log_pos (by norm_num)) htn
      have hlt : Real.exp (-t) < 1 / 2 := by
        have h1 := Real.exp_lt_exp.mpr (neg_lt_neg htn)
        rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
        simpa [one_div] using h1
      have hsplit := (summable_exp_neg_sq_mul ht_pos).tsum_eq_zero_add
      have h0 : Real.exp (-((0 + 1 : ℕ) : ℝ) ^ 2 * t) = Real.exp (-c) / (n : ℝ) := by
        have : -((0 + 1 : ℕ) : ℝ) ^ 2 * t = -c + -Real.log (n : ℝ) := by
          simp only [t]; push_cast; ring
        rw [this, Real.exp_add, Real.exp_neg (Real.log (n : ℝ)), Real.exp_log hn_pos,
          div_eq_mul_inv]
      have ha_eq : a n - 2 * Real.exp (-c) =
          2 * (n : ℝ) * ∑' k : ℕ, Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t) := by
        show (n : ℝ) * (2 * ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * t)) -
            2 * Real.exp (-c) = _
        rw [hsplit, h0]
        set S' := ∑' k : ℕ, Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t)
        field_simp [hn_pos.ne']
        ring
      rw [ha_eq, Real.norm_eq_abs]
      have htsum_nn : 0 ≤ ∑' k : ℕ, Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t) :=
        tsum_nonneg fun k => (Real.exp_pos _).le
      rw [abs_of_nonneg (mul_nonneg (by positivity) htsum_nn)]
      have hterm_le : ∀ k : ℕ, Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t) ≤
          Real.exp (-4 * t) * (Real.exp (-t)) ^ k := by
        intro k
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq : (4 : ℝ) + (k : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith
        nlinarith
      have hs_lhs : Summable (fun k : ℕ => Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t)) :=
        (summable_exp_neg_sq_mul ht_pos).comp_injective Nat.succ_injective
      have hs_rhs : Summable (fun k : ℕ => Real.exp (-4 * t) * (Real.exp (-t)) ^ k) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
      have hsum_le : ∑' k : ℕ, Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t) ≤
          2 * Real.exp (-4 * t) := by
        calc
          ∑' k : ℕ, Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t)
              ≤ ∑' k : ℕ, Real.exp (-4 * t) * (Real.exp (-t)) ^ k :=
                hs_lhs.tsum_le_tsum hterm_le hs_rhs
          _ = Real.exp (-4 * t) * (1 - Real.exp (-t))⁻¹ := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
          _ ≤ Real.exp (-4 * t) * 2 := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                have hden : (1 / 2 : ℝ) < 1 - Real.exp (-t) := by linarith
                rw [inv_le_comm₀ (by linarith) (by norm_num)]
                linarith
          _ = 2 * Real.exp (-4 * t) := by ring
      have hexp4 : Real.exp (-4 * t) = Real.exp (-4 * c) / (n : ℝ) ^ 4 := by
        have : -4 * t = -4 * c + -((4 : ℕ) * Real.log (n : ℝ)) := by
          simp only [t]; push_cast; ring
        rw [this, Real.exp_add, Real.exp_neg ((4 : ℕ) * Real.log (n : ℝ)),
          Real.exp_nat_mul, Real.exp_log hn_pos, div_eq_mul_inv]
      calc
        2 * (n : ℝ) * ∑' k : ℕ, Real.exp (-((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t)
            ≤ 2 * (n : ℝ) * (2 * Real.exp (-4 * t)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 4 * Real.exp (-4 * c) / (n : ℝ) ^ 3 := by
              rw [hexp4]
              field_simp [hn_pos.ne']
              ring
    have hadd := htail_lim.add (tendsto_const_nhds (x := 2 * Real.exp (-c)))
    simpa [sub_add_cancel] using hadd
  have hpow_lim := (tendsto_one_add_div_pow_exp ha_lim).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine hpow_lim.congr' ?_
  have hlog_large : ∀ᶠ n : ℕ in atTop, 2 * Real.log 3 < Real.log (n : ℝ) + c :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add
      tendsto_const_nhds).eventually (eventually_gt_atTop (2 * Real.log 3))
  filter_upwards [hlog_large, eventually_ge_atTop 1] with n htn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have ht_pos : 0 < Real.log (n : ℝ) + c :=
    lt_trans (mul_pos two_pos (Real.log_pos (by norm_num))) htn
  have hρ := isProbabilityDensity_torusHeatKernel n htn
  have hρ2 : Integrable (fun θ => (torusHeatKernel n (Real.log (n : ℝ) + c) θ) ^ 2)
      (torusMeasure n) := by
    have hlt : Real.exp (-(Real.log (n : ℝ) + c) / 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    set B : ℝ := 1 + 2 * Real.exp (-(Real.log (n : ℝ) + c) / 2) /
        (1 - Real.exp (-(Real.log (n : ℝ) + c) / 2))
    refine Integrable.of_bound
      ((continuous_torusHeatKernel n ht_pos).pow 2).aestronglyMeasurable ((B ^ n) ^ 2)
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    unfold torusHeatKernel
    rw [Finset.abs_prod]
    calc
      ∏ j : Fin n, |circleHeatKernel (Real.log (n : ℝ) + c) (θ j)|
          ≤ ∏ _j : Fin n, B := by
            refine finset_prod_le_prod_nonneg _ (fun j _ => abs_nonneg _) fun j _ => ?_
            have habs := abs_circleHeatKernel_sub_one_le ht_pos (θ j)
            have hle : |circleHeatKernel (Real.log (n : ℝ) + c) (θ j)| ≤
                |circleHeatKernel (Real.log (n : ℝ) + c) (θ j) - 1| + 1 := by
              simpa [sub_add_cancel] using
                abs_add_le (circleHeatKernel (Real.log (n : ℝ) + c) (θ j) - 1) 1
            linarith
      _ = B ^ n := by simp
  rw [integral_sub_one_sq_eq hρ hρ2, integral_torusHeatKernel_sq n ht_pos]
  congr 2
  show 1 + a n / (n : ℝ) = _
  simp only [a, mul_div_cancel_left₀ _ hn_pos.ne']

/-! ### 5. Exact Separation Distance Cutoff Profile on `𝕋ⁿ` -/

/-- Total variation distance to stationarity on `𝕋ⁿ` at time `t`. -/
@[expose] noncomputable def torusTV (n : ℕ) (t : ℝ) : ℝ :=
  tvDistance (torusMeasure n) (torusHeatKernel n t)

/-- Separation distance to stationarity on `𝕋ⁿ` at time `t`. -/
@[expose] noncomputable def torusSep (n : ℕ) (t : ℝ) : ℝ :=
  sepDistance (torusHeatKernel n t)

/-- Exact separation-distance cutoff profile on `𝕋ⁿ`:
at `t_n = 2 log(2n)` and `w_n = 2`, `torusSep n (2 log(2n) + 2 c) → gumbelProfile c`. -/
theorem hasCutoffProfile_torusSep :
    HasCutoffProfile torusSep (fun n => 2 * Real.log (2 * (n : ℝ))) (fun _ => 2) gumbelProfile := by
  intro c
  unfold torusSep sepDistance gumbelProfile
  -- It suffices to show `⨅ θ, torusHeatKernel n t_n θ → exp(-exp(-c))`
  suffices hinf : Tendsto
      (fun n : ℕ => ⨅ θ : Fin n → ℝ, torusHeatKernel n (2 * Real.log (2 * (n : ℝ)) + c * 2) θ)
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinf
  -- Sandwich `⨅ θ, torusHeatKernel n t θ` between `(1 - 2 e^{-t/2} - R_t)^n` and `(1 - 2 e^{-t/2} + R_t)^n`
  set t : ℕ → ℝ := fun n => 2 * Real.log (2 * (n : ℝ)) + c * 2
  have ht_atTop : Tendsto t atTop atTop := by
    have h2n : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
    exact ((Real.tendsto_log_atTop.comp h2n).const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  set R : ℕ → ℝ := fun n => 2 * Real.exp (-2 * t n) / (1 - Real.exp (-t n / 2))
  have hR_mul_n : Tendsto (fun n : ℕ => (n : ℝ) * R n) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ => 4 * Real.exp (-4 * c) / (16 * (n : ℝ) ^ 3)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          tendsto_natCast_atTop_atTop)
      have hconst : Tendsto (fun n : ℕ => (4 * Real.exp (-4 * c) / 16) * ((n : ℝ) ^ 3)⁻¹)
          atTop (𝓝 0) := by
        simpa using hpow.const_mul (4 * Real.exp (-4 * c) / 16)
      refine hconst.congr fun n => ?_
      ring
    refine squeeze_zero_norm' ?_ hbound
    have ht_large : ∀ᶠ n : ℕ in atTop, 2 * Real.log 2 < t n :=
      ht_atTop.eventually (eventually_gt_atTop (2 * Real.log 2))
    filter_upwards [ht_large, eventually_ge_atTop 1] with n htn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlt : Real.exp (-t n / 2) < 1 / 2 := by
      have h1 := Real.exp_lt_exp.mpr (show -t n / 2 < -Real.log 2 by linarith)
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
      simpa [one_div] using h1
    have hden : (1 / 2 : ℝ) < 1 - Real.exp (-t n / 2) := by linarith
    have hR_nn : 0 ≤ R n := div_nonneg (by positivity) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn_pos.le hR_nn)]
    have hexp4 : Real.exp (-2 * t n) = Real.exp (-4 * c) / (2 * (n : ℝ)) ^ 4 := by
      have : -2 * t n = -4 * c + -((4 : ℕ) * Real.log (2 * (n : ℝ))) := by
        simp only [t]; push_cast; ring
      rw [this, Real.exp_add, Real.exp_neg ((4 : ℕ) * Real.log (2 * (n : ℝ))),
        Real.exp_nat_mul, Real.exp_log (by positivity), div_eq_mul_inv]
    calc
      (n : ℝ) * R n
          = (n : ℝ) * (2 * Real.exp (-2 * t n) / (1 - Real.exp (-t n / 2))) := rfl
      _ ≤ (n : ℝ) * (2 * Real.exp (-2 * t n) / (1 / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden.le
      _ = 4 * Real.exp (-4 * c) / (16 * (n : ℝ) ^ 3) := by
            rw [hexp4]
            field_simp [hn_pos.ne']
            ring
  have hlo_lim : Tendsto (fun n : ℕ => (1 + (-Real.exp (-c) - (n : ℝ) * R n) / (n : ℝ)) ^ n)
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
    refine tendsto_one_add_div_pow_exp ?_
    simpa using (tendsto_const_nhds (x := -Real.exp (-c))).sub hR_mul_n
  have hhi_lim : Tendsto (fun n : ℕ => (1 + (-Real.exp (-c) + (n : ℝ) * R n) / (n : ℝ)) ^ n)
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
    refine tendsto_one_add_div_pow_exp ?_
    simpa using (tendsto_const_nhds (x := -Real.exp (-c))).add hR_mul_n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · have ht_large : ∀ᶠ n : ℕ in atTop, 2 * Real.log 3 < t n :=
      ht_atTop.eventually (eventually_gt_atTop (2 * Real.log 3))
    have hR_small : ∀ᶠ n : ℕ in atTop, (n : ℝ) * R n < 1 / 4 :=
      hR_mul_n.eventually (Iio_mem_nhds (by norm_num))
    have hexp_small : ∀ᶠ n : ℕ in atTop, Real.exp (-c) / (n : ℝ) < 1 / 4 := by
      have h0 : Tendsto (fun n : ℕ => Real.exp (-c) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.exp (-c))
      exact h0.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [ht_large, hR_small, hexp_small, eventually_ge_atTop 1] with n htn hRn hEn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have ht_pos : 0 < t n := lt_trans (mul_pos two_pos (Real.log_pos (by norm_num))) htn
    have hmode : 2 * Real.exp (-t n / 2) = Real.exp (-c) / (n : ℝ) := by
      have : -t n / 2 = -c + -Real.log (2 * (n : ℝ)) := by simp only [t]; ring
      rw [this, Real.exp_add, Real.exp_neg (Real.log (2 * (n : ℝ))), Real.exp_log (by positivity)]
      field_simp [hn_pos.ne']
    have hbase_nn : 0 ≤ 1 + (-Real.exp (-c) - (n : ℝ) * R n) / (n : ℝ) := by
      have hR_le : R n < 1 / 4 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith [show 0 ≤ R n by
          unfold R
          have hlt : Real.exp (-t n / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          have : 0 < 1 - Real.exp (-t n / 2) := by linarith
          positivity]
      have heq : 1 + (-Real.exp (-c) - (n : ℝ) * R n) / (n : ℝ) =
          1 - Real.exp (-c) / (n : ℝ) - R n := by field_simp [hn_pos.ne']; ring
      linarith
    refine le_ciInf fun θ => ?_
    unfold torusHeatKernel
    calc
      (1 + (-Real.exp (-c) - (n : ℝ) * R n) / (n : ℝ)) ^ n
          = ∏ _j : Fin n, (1 + (-Real.exp (-c) - (n : ℝ) * R n) / (n : ℝ)) := by simp
      _ ≤ ∏ j : Fin n, circleHeatKernel (t n) (θ j) := by
            refine finset_prod_le_prod_nonneg _ (fun _ _ => hbase_nn) fun j _ => ?_
            have habs := abs_circleHeatKernel_sub_first_mode_le ht_pos (θ j)
            have hcos : -1 ≤ Real.cos (θ j) := Real.neg_one_le_cos (θ j)
            have h1 : 1 - 2 * Real.exp (-t n / 2) ≤ 1 + 2 * Real.exp (-t n / 2) * Real.cos (θ j) := by
              nlinarith [Real.exp_pos (-t n / 2)]
            have heq : 1 + (-Real.exp (-c) - (n : ℝ) * R n) / (n : ℝ) =
                1 - 2 * Real.exp (-t n / 2) - R n := by
              rw [hmode]; field_simp [hn_pos.ne']; ring
            rw [heq]
            linarith [(abs_le.mp habs).1]
  · have ht_large : ∀ᶠ n : ℕ in atTop, 2 * Real.log 3 < t n :=
      ht_atTop.eventually (eventually_gt_atTop (2 * Real.log 3))
    filter_upwards [ht_large, eventually_ge_atTop 1] with n htn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have ht_pos : 0 < t n := lt_trans (mul_pos two_pos (Real.log_pos (by norm_num))) htn
    have hbdd : BddBelow (Set.range (torusHeatKernel n (t n))) :=
      ⟨0, by rintro _ ⟨θ, rfl⟩; exact (isProbabilityDensity_torusHeatKernel n htn).nonneg θ⟩
    have hle_pi : ⨅ θ : Fin n → ℝ, torusHeatKernel n (t n) θ ≤
        torusHeatKernel n (t n) (fun _ => Real.pi) :=
      ciInf_le hbdd (fun _ => Real.pi)
    have hmode : 2 * Real.exp (-t n / 2) = Real.exp (-c) / (n : ℝ) := by
      have : -t n / 2 = -c + -Real.log (2 * (n : ℝ)) := by simp only [t]; ring
      rw [this, Real.exp_add, Real.exp_neg (Real.log (2 * (n : ℝ))), Real.exp_log (by positivity)]
      field_simp [hn_pos.ne']
    have hpi_le : circleHeatKernel (t n) Real.pi ≤
        1 + (-Real.exp (-c) + (n : ℝ) * R n) / (n : ℝ) := by
      have habs := abs_circleHeatKernel_sub_first_mode_le ht_pos Real.pi
      rw [Real.cos_pi] at habs
      have heq : 1 + (-Real.exp (-c) + (n : ℝ) * R n) / (n : ℝ) =
          1 - 2 * Real.exp (-t n / 2) + R n := by
        rw [hmode]; field_simp [hn_pos.ne']; ring
      rw [heq]
      linarith [(abs_le.mp habs).2]
    calc
      ⨅ θ : Fin n → ℝ, torusHeatKernel n (t n) θ
          ≤ torusHeatKernel n (t n) (fun _ => Real.pi) := hle_pi
      _ = (circleHeatKernel (t n) Real.pi) ^ n := by unfold torusHeatKernel; simp
      _ ≤ (1 + (-Real.exp (-c) + (n : ℝ) * R n) / (n : ℝ)) ^ n :=
            pow_le_pow_left₀ (circleHeatKernel_pos_of_gt htn Real.pi).le hpi_le n

end SymmetricSpaceCutoff
