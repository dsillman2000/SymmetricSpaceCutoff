module

public import SymmetricSpaceCutoff.Benchmarks
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lindeberg Central Limit Theorem for Bounded Lipschitz Observables

A self-contained, elementary proof of the Central Limit Theorem for i.i.d. bounded mean-zero
unit-variance random variables tested against bounded Lipschitz functions, via Gaussian smoothing
and the Lindeberg semigroup telescoping method:

- `stdGaussianPDF`: standard normal density `φ(x) = (2π)⁻¹/² exp(-x² / 2)`.
- `stdGaussian_expect_max_one_sub_exp`: exact TV formula
  `∫ max (1 - exp(σ x - σ² / 2)) 0 * φ(x) dx = erf (σ / (2 √2))`.
- `gaussianSmooth v g w`: Gaussian convolution `∫ g(w + √v z) φ(z) dz` for `v > 0`.
- `lindeberg_tendsto_expect_lipschitz`: for any probability measure `μ`, bounded measurable `X`
  with `∫ X dμ = 0` and `∫ X² dμ = 1`, and any bounded `L`-Lipschitz function `g : ℝ → ℝ`,
  `∫ θ : Fin n → α, g ((∑ j, X (θ j)) / √n) ∂(Measure.pi (fun _ => μ)) → ∫ z, g z * φ(z) dz`.
-/

open Filter Topology MeasureTheory BigOperators

public section

namespace SymmetricSpaceCutoff

/-! ### 1. Standard Gaussian Density and Moments -/

/-- Standard normal probability density `φ(x) = (2π)⁻¹/² exp(-x² / 2)`. -/
@[expose] noncomputable def stdGaussianPDF (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

theorem stdGaussianPDF_pos (x : ℝ) : 0 < stdGaussianPDF x := by
  unfold stdGaussianPDF
  have hpi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpi)) (Real.exp_pos _)

theorem continuous_stdGaussianPDF : Continuous stdGaussianPDF := by
  unfold stdGaussianPDF; fun_prop

theorem stdGaussianPDF_neg (x : ℝ) : stdGaussianPDF (-x) = stdGaussianPDF x := by
  unfold stdGaussianPDF; ring_nf

theorem integrable_stdGaussianPDF : Integrable stdGaussianPDF volume := by
  unfold stdGaussianPDF
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have heq : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
    funext fun x => by ring_nf
  rw [heq]
  exact h.const_mul _

/-- `∫ φ(x) dx = 1`. -/
theorem integral_stdGaussianPDF : ∫ x : ℝ, stdGaussianPDF x = 1 := by
  unfold stdGaussianPDF
  rw [integral_const_mul]
  have heq : (fun x : ℝ => Real.exp (-x ^ 2 / 2)) = fun x => Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
    funext fun x => by ring_nf
  rw [heq, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  exact inv_mul_cancel₀ hpos.ne'

/-- Polynomial-times-Gaussian integrability: `|x|^k * exp(-x² / 2)` is integrable on `ℝ`. -/
theorem integrable_abs_pow_mul_stdGaussianPDF (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * stdGaussianPDF x) volume := by
  unfold stdGaussianPDF
  have hrew : (fun x : ℝ => |x| ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ k * Real.exp (-x ^ 2 / 2)) :=
    funext fun x => by ring
  rw [hrew]
  refine Integrable.const_mul ?_ _
  -- Bound `|x|^k * exp(-x² / 2) ≤ (4k)^k * exp(-x² / 4)` using `u^k ≤ k! * exp(u)` on `u = x² / 4`
  have hbase : Integrable (fun x : ℝ => ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
      Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine hbase.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (Real.exp_pos _).le)]
  have hexp_split : Real.exp (-x ^ 2 / 2) =
      Real.exp (-(1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  have hpow_le : |x| ^ k ≤ (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
    -- Wait: `(x^2 / 4)^k / k! ≤ exp(x^2 / 4)`, and `|x| ≤ 1 + x^2` so `|x|^k ≤ (1 + x^2)^k`...
    -- Even simpler: `|x| ≤ 1 + x^2 / 4`? No, `(|x| / 2)^2 = x^2 / 4`, and for `u = |x| / 2`:
    -- If `u ≤ 1`, `u^k ≤ 1 ≤ exp(u^2)`. If `u ≥ 1`, `u^k ≤ u^(2k) = (u^2)^k ≤ k! * exp(u^2)`.
    -- In both cases, `u^k ≤ k! * exp(u^2)`, so `|x|^k = 2^k * u^k ≤ 2^k * k! * exp(x^2 / 4) ≤ 4^k * k! * exp(x^2 / 4)`!
    set u : ℝ := |x| / 2
    have hu_nn : 0 ≤ u := by positivity
    have hfac_pos : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hu_le : u ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (u ^ 2) := by
      rcases le_or_gt u 1 with hle | hgt
      · calc
          u ^ k ≤ 1 ^ k := pow_le_pow_left₀ hu_nn hle k
          _ = 1 := one_pow k
          _ ≤ (Nat.factorial k : ℝ) * 1 := by linarith
          _ ≤ (Nat.factorial k : ℝ) * Real.exp (u ^ 2) :=
                mul_le_mul_of_nonneg_left (Real.one_le_exp (sq_nonneg u)) (by positivity)
      · have h1 : u ^ k ≤ (u ^ 2) ^ k := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hgt.le (by omega)
        have h2 : (u ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (u ^ 2) :=
          Real.pow_div_factorial_le_exp (u ^ 2) (sq_nonneg u) k
        have h3 : (u ^ 2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (u ^ 2) := by
          rwa [div_le_iff₀ (by positivity), mul_comm] at h2
        exact le_trans h1 h3
    have hx_eq : |x| ^ k = (2 : ℝ) ^ k * u ^ k := by
      rw [← mul_pow]; congr 1; simp only [u]; ring
    have hu2 : u ^ 2 = (1 / 4 : ℝ) * x ^ 2 := by
      simp only [u]; rw [div_pow, sq_abs]; ring
    rw [hx_eq]
    rw [hu2] at hu_le
    have h24 : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    calc
      (2 : ℝ) ^ k * u ^ k
          ≤ (4 : ℝ) ^ k * ((Nat.factorial k : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2)) :=
            mul_le_mul h24 hu_le (pow_nonneg hu_nn k) (by positivity)
      _ = (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by ring
  have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos (-(1 / 4 : ℝ) * x ^ 2)).le
  have hcancel : Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hstep : |x| ^ k * Real.exp (-(1 / 4 : ℝ) * x ^ 2) ≤
      (4 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
    calc
      |x| ^ k * Real.exp (-(1 / 4 : ℝ) * x ^ 2)
          ≤ (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) *
              Real.exp (-(1 / 4 : ℝ) * x ^ 2) := hmul
      _ = (4 : ℝ) ^ k * (Nat.factorial k : ℝ) *
            (Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by ring
      _ = (4 : ℝ) ^ k * (Nat.factorial k : ℝ) := by rw [hcancel, mul_one]
  calc
    |x| ^ k * (Real.exp (-(1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2))
        = (|x| ^ k * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
    _ ≤ (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le

theorem integrable_pow_mul_stdGaussianPDF (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * stdGaussianPDF x) volume := by
  refine (integrable_abs_pow_mul_stdGaussianPDF k).mono' (by unfold stdGaussianPDF; fun_prop)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (stdGaussianPDF_pos x)]

/-- `∫ x * φ(x) dx = 0`. -/
theorem integral_id_mul_stdGaussianPDF : ∫ x : ℝ, x * stdGaussianPDF x = 0 := by
  have hodd : ∫ x : ℝ, (-x) * stdGaussianPDF (-x) = ∫ x : ℝ, x * stdGaussianPDF x := by
    have h := Measure.integral_comp_mul_left (fun x : ℝ => x * stdGaussianPDF x) (-1 : ℝ)
    simpa [smul_eq_mul] using h
  have hneg : ∫ x : ℝ, (-x) * stdGaussianPDF (-x) = -(∫ x : ℝ, x * stdGaussianPDF x) := by
    have : (fun x : ℝ => (-x) * stdGaussianPDF (-x)) = fun x => -(x * stdGaussianPDF x) :=
      funext fun x => by rw [stdGaussianPDF_neg]; ring
    rw [this, integral_neg]
  linarith

/-- `∫ x² * φ(x) dx = 1`. -/
theorem integral_sq_mul_stdGaussianPDF : ∫ x : ℝ, x ^ 2 * stdGaussianPDF x = 1 := by
  -- Use FTC on `F(x) = -x * φ(x)`, whose derivative is `(x² - 1) * φ(x)`
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -t * stdGaussianPDF t)
      ((x ^ 2 - 1) * stdGaussianPDF x) x := by
    intro x
    unfold stdGaussianPDF
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      convert this using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
        (Real.exp (-x ^ 2 / 2) * (-x)) x := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * (-x))) x := h2.const_mul _
    have h4 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    convert h4.mul h3 using 1
    ring
  have hint_diff : Integrable (fun x : ℝ => (x ^ 2 - 1) * stdGaussianPDF x) volume := by
    have : (fun x : ℝ => (x ^ 2 - 1) * stdGaussianPDF x) =
        fun x => x ^ 2 * stdGaussianPDF x - stdGaussianPDF x := funext fun x => by ring
    rw [this]
    exact (integrable_pow_mul_stdGaussianPDF 2).sub integrable_stdGaussianPDF
  have htend_top : Tendsto (fun x : ℝ => -x * stdGaussianPDF x) atTop (𝓝 0) := by
    have hbound : Tendsto (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        ((2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ 2))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ => -(1 / 4 : ℝ) * x ^ 2) atTop atBot := by
        have h1 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        exact h1.const_mul_atTop_of_neg (by norm_num : -(1 / 4 : ℝ) < 0)
      simpa using ((Real.tendsto_exp_atBot.comp hsq).const_mul 2).const_mul _
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    unfold stdGaussianPDF
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx,
      abs_of_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _))]
    have hle : x * Real.exp (-x ^ 2 / 2) ≤ 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      have hsplit : Real.exp (-x ^ 2 / 2) =
          Real.exp (-(1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hx_le : x ≤ 2 * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
        have h1 : (x / 2) ≤ 1 + (x / 2) ^ 2 := by nlinarith [sq_nonneg (x / 2 - 1)]
        have h2 : 1 + (x / 2) ^ 2 ≤ Real.exp ((x / 2) ^ 2) := by
          linarith [Real.add_one_le_exp ((x / 2) ^ 2)]
        have h3 : (x / 2) ^ 2 = (1 / 4 : ℝ) * x ^ 2 := by ring
        rw [h3] at h2
        linarith
      have hmul := mul_le_mul_of_nonneg_right hx_le (Real.exp_pos (-(1 / 4 : ℝ) * x ^ 2)).le
      have hcancel : Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hstep : x * Real.exp (-(1 / 4 : ℝ) * x ^ 2) ≤ 2 := by
        calc
          x * Real.exp (-(1 / 4 : ℝ) * x ^ 2)
              ≤ 2 * Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := hmul
          _ = 2 * (Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by ring
          _ = 2 := by rw [hcancel, mul_one]
      calc
        x * (Real.exp (-(1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2))
            = (x * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
        _ ≤ 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
              mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
    have hinv_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    calc
      x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-x ^ 2 / 2)) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
            mul_le_mul_of_nonneg_left hle hinv_nn
  have htend_bot : Tendsto (fun x : ℝ => -x * stdGaussianPDF x) atBot (𝓝 0) := by
    have hcomp := (htend_top.comp tendsto_neg_atBot_atTop).neg
    simpa [Function.comp_def, stdGaussianPDF_neg] using hcomp
  have hzero : ∫ x : ℝ, (x ^ 2 - 1) * stdGaussianPDF x = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv hint_diff htend_bot htend_top
    simpa using h
  have hsplit : ∫ x : ℝ, (x ^ 2 - 1) * stdGaussianPDF x =
      (∫ x : ℝ, x ^ 2 * stdGaussianPDF x) - ∫ x : ℝ, stdGaussianPDF x := by
    have : (fun x : ℝ => (x ^ 2 - 1) * stdGaussianPDF x) =
        fun x => x ^ 2 * stdGaussianPDF x - stdGaussianPDF x := funext fun x => by ring
    rw [this, integral_sub (integrable_pow_mul_stdGaussianPDF 2) integrable_stdGaussianPDF]
  rw [hsplit, integral_stdGaussianPDF] at hzero
  linarith

/-! ### 2. Exact Gaussian TV Identity -/

/-- Exact Gaussian total variation identity: for `σ > 0`,
`∫ max (1 - exp(σ x - σ² / 2)) 0 * φ(x) dx = erf (σ / (2 √2))`. -/
theorem stdGaussian_expect_max_one_sub_exp {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, max (1 - Real.exp (σ * x - σ ^ 2 / 2)) 0 * stdGaussianPDF x =
      erf (σ / (2 * Real.sqrt 2)) := by
  have hsplit_pt : ∀ x : ℝ,
      max (1 - Real.exp (σ * x - σ ^ 2 / 2)) 0 * stdGaussianPDF x =
        Set.indicator (Set.Iic (σ / 2))
          (fun x => stdGaussianPDF x - stdGaussianPDF (x - σ)) x := by
    intro x
    have hshift : Real.exp (σ * x - σ ^ 2 / 2) * stdGaussianPDF x = stdGaussianPDF (x - σ) := by
      unfold stdGaussianPDF
      rw [← mul_assoc, mul_comm (Real.exp _) ((Real.sqrt _)⁻¹), mul_assoc, ← Real.exp_add]
      congr 2; ring
    by_cases hx : x ≤ σ / 2
    · have hle : σ * x - σ ^ 2 / 2 ≤ 0 := by nlinarith
      have hexp : Real.exp (σ * x - σ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr hle
      rw [Set.indicator_of_mem hx, max_eq_left (by linarith), sub_mul, one_mul, hshift]
    · push Not at hx
      have hgt : 0 < σ * x - σ ^ 2 / 2 := by nlinarith
      have hexp : 1 < Real.exp (σ * x - σ ^ 2 / 2) := Real.one_lt_exp_iff.mpr hgt
      rw [Set.indicator_of_notMem (by simpa using hx), max_eq_right (by linarith), zero_mul]
  simp_rw [hsplit_pt]
  rw [integral_indicator measurableSet_Iic]
  have hint1 : IntegrableOn stdGaussianPDF (Set.Iic (σ / 2)) volume :=
    integrable_stdGaussianPDF.integrableOn
  have hint2 : IntegrableOn (fun x => stdGaussianPDF (x - σ)) (Set.Iic (σ / 2)) volume :=
    (integrable_stdGaussianPDF.comp_sub_right σ).integrableOn
  rw [integral_sub hint1 hint2]
  -- Translate the second integral: `∫_{x ≤ σ/2} φ(x - σ) dx = ∫_{u ≤ -σ/2} φ(u) du`
  have htrans : ∫ x in Set.Iic (σ / 2), stdGaussianPDF (x - σ) =
      ∫ u in Set.Iic (-σ / 2), stdGaussianPDF u := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ => Set.indicator (Set.Iic (-σ / 2)) stdGaussianPDF u) σ
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ≤ σ / 2
    · have hx' : x - σ ≤ -σ / 2 := by linarith
      simp [Set.indicator_of_mem, hx, hx']
    · have hx' : ¬(x - σ ≤ -σ / 2) := by linarith
      simp [Set.indicator_of_notMem, hx, hx']
  rw [htrans]
  -- Difference of `Iic (σ/2)` and `Iic (-σ/2)` is `Ioc (-σ/2) (σ/2)`
  have hdiff : (∫ x in Set.Iic (σ / 2), stdGaussianPDF x) -
      (∫ u in Set.Iic (-σ / 2), stdGaussianPDF u) =
      ∫ x in (-σ / 2)..(σ / 2), stdGaussianPDF x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hunion : Set.Iic (σ / 2) = Set.Iic (-σ / 2) ∪ Set.Ioc (-σ / 2) (σ / 2) :=
      (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
    have hdisj : Disjoint (Set.Iic (-σ / 2)) (Set.Ioc (-σ / 2) (σ / 2)) :=
      Set.Iic_disjoint_Ioc le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      integrable_stdGaussianPDF.integrableOn integrable_stdGaussianPDF.integrableOn]
    ring
  rw [hdiff]
  -- Split `[-σ/2, σ/2]` into `[-σ/2, 0]` + `[0, σ/2]` and use evenness of `φ`
  have hint_c : Continuous stdGaussianPDF := continuous_stdGaussianPDF
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_c.intervalIntegrable (-σ / 2) 0) (hint_c.intervalIntegrable 0 (σ / 2))]
  have heven : ∫ x in (-σ / 2)..(0 : ℝ), stdGaussianPDF x =
      ∫ x in (0 : ℝ)..(σ / 2), stdGaussianPDF x := by
    have h := intervalIntegral.integral_comp_neg stdGaussianPDF (a := 0) (b := σ / 2)
    simpa [stdGaussianPDF_neg, neg_div] using h.symm
  rw [heven, ← two_mul]
  -- Change variable `x = √2 * u` to match `erf (σ / (2 √2))`
  unfold erf stdGaussianPDF
  rw [intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (a := (0 : ℝ)) (b := σ / (2 * Real.sqrt 2))
    (c := Real.sqrt 2) (Real.sqrt_pos.mpr two_pos).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hmul_b : Real.sqrt 2 * (σ / (2 * Real.sqrt 2)) = σ / 2 := by
    field_simp [hsqrt2_ne]
  have hmul_0 : Real.sqrt 2 * (0 : ℝ) = 0 := mul_zero _
  have hsimp_int : ∀ u : ℝ, Real.exp (-(Real.sqrt 2 * u) ^ 2 / 2) = Real.exp (-u ^ 2) := by
    intro u
    congr 1
    rw [mul_pow, Real.sq_sqrt two_pos.le]
    ring
  simp_rw [hsimp_int] at hsub
  rw [hmul_0, hmul_b] at hsub
  -- `hsub : ∫ u in 0..(σ / (2√2)), exp(-u²) = (√2)⁻¹ • ∫ x in 0..(σ/2), exp(-x²/2)`
  rw [smul_eq_mul] at hsub
  have hpi_split : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul two_pos.le Real.pi
  rw [hpi_split, mul_inv]
  calc
    2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(σ / 2), Real.exp (-x ^ 2 / 2))
        = (2 / Real.sqrt Real.pi) *
            ((Real.sqrt 2)⁻¹ * ∫ x in (0 : ℝ)..(σ / 2), Real.exp (-x ^ 2 / 2)) := by ring
    _ = (2 / Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..(σ / (2 * Real.sqrt 2)), Real.exp (-u ^ 2) := by
          rw [hsub]

/-! ### 3. Gaussian Smoothing Semigroup and 3rd-Order Taylor Bound -/

/-- Gaussian smoothing of `g : ℝ → ℝ` at variance `v > 0`:
`gaussianSmooth v g w = ∫ z, g (w + √v * z) * φ(z) dz`. -/
@[expose] noncomputable def gaussianSmooth (v : ℝ) (g : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ z : ℝ, g (w + Real.sqrt v * z) * stdGaussianPDF z

/-- Uniform approximation of a bounded `L`-Lipschitz function by its Gaussian smoothing. -/
theorem abs_gaussianSmooth_sub_le {g : ℝ → ℝ} {L : ℝ}
    (hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y|)
    (hg_cont : Continuous g) {M : ℝ} (hg_bdd : ∀ x, |g x| ≤ M)
    (v w : ℝ) :
    |gaussianSmooth v g w - g w| ≤ L * Real.sqrt v * ∫ z : ℝ, |z| * stdGaussianPDF z := by
  unfold gaussianSmooth
  have hint1 : Integrable (fun z : ℝ => g (w + Real.sqrt v * z) * stdGaussianPDF z) volume := by
    refine (integrable_stdGaussianPDF.const_mul M).mono'
      (by exact (hg_cont.comp (by fun_prop)).mul continuous_stdGaussianPDF |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
    exact mul_le_mul_of_nonneg_right (hg_bdd _) (stdGaussianPDF_pos z).le
  have hint2 : Integrable (fun z : ℝ => g w * stdGaussianPDF z) volume :=
    integrable_stdGaussianPDF.const_mul (g w)
  have hgw : g w = ∫ z : ℝ, g w * stdGaussianPDF z := by
    rw [integral_const_mul, integral_stdGaussianPDF, mul_one]
  conv_lhs => rw [hgw]
  rw [← integral_sub hint1 hint2]
  have hsub_pt : ∀ z : ℝ,
      g (w + Real.sqrt v * z) * stdGaussianPDF z - g w * stdGaussianPDF z =
      (g (w + Real.sqrt v * z) - g w) * stdGaussianPDF z := fun z => by ring
  simp_rw [hsub_pt]
  calc
    |∫ z : ℝ, (g (w + Real.sqrt v * z) - g w) * stdGaussianPDF z|
        ≤ ∫ z : ℝ, |(g (w + Real.sqrt v * z) - g w) * stdGaussianPDF z| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ, (L * Real.sqrt v * |z|) * stdGaussianPDF z := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
            (((integrable_abs_pow_mul_stdGaussianPDF 1).const_mul (L * Real.sqrt v)).congr
              (Filter.Eventually.of_forall fun z => by simp [pow_one, mul_assoc]))
            (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
          refine mul_le_mul_of_nonneg_right ?_ (stdGaussianPDF_pos z).le
          have hl := hg_lip (w + Real.sqrt v * z) w
          simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hl
          linarith
    _ = L * Real.sqrt v * ∫ z : ℝ, |z| * stdGaussianPDF z := by
          have : (fun z : ℝ => (L * Real.sqrt v * |z|) * stdGaussianPDF z) =
              fun z => (L * Real.sqrt v) * (|z| * stdGaussianPDF z) := funext fun z => by ring
          rw [this, integral_const_mul]

/-- Gaussian smoothing preserves uniform bounds `|g| ≤ M`. -/
theorem abs_gaussianSmooth_le {g : ℝ → ℝ} {M : ℝ}
    (hg_bdd : ∀ x, |g x| ≤ M) (v w : ℝ) :
    |gaussianSmooth v g w| ≤ M := by
  unfold gaussianSmooth
  calc
    |∫ z : ℝ, g (w + Real.sqrt v * z) * stdGaussianPDF z|
        ≤ ∫ z : ℝ, |g (w + Real.sqrt v * z) * stdGaussianPDF z| := abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ, M * stdGaussianPDF z := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
            (integrable_stdGaussianPDF.const_mul M) (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
          exact mul_le_mul_of_nonneg_right (hg_bdd _) (stdGaussianPDF_pos z).le
    _ = M := by rw [integral_const_mul, integral_stdGaussianPDF, mul_one]

/-- Semigroup property of Gaussian smoothing:
`gaussianSmooth v₁ (gaussianSmooth v₂ g) w = gaussianSmooth (v₁ + v₂) g w` for `v₁, v₂ > 0`. -/
theorem gaussianSmooth_semigroup {g : ℝ → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (w : ℝ) :
    gaussianSmooth v₁ (gaussianSmooth v₂ g) w = gaussianSmooth (v₁ + v₂) g w := by
  -- Use orthogonal rotation in `ℝ²` with `a = √v₁ / √(v₁ + v₂)`, `b = √v₂ / √(v₁ + v₂)`
  set r : ℝ := Real.sqrt (v₁ + v₂)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  set a : ℝ := Real.sqrt v₁ / r
  set b : ℝ := Real.sqrt v₂ / r
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [a, b, r, div_pow, Real.sq_sqrt hv₁.le, Real.sq_sqrt hv₂.le,
      Real.sq_sqrt (by linarith : 0 ≤ v₁ + v₂)]
    field_simp [(by linarith : v₁ + v₂ ≠ 0)]
  -- Express RHS as 2D Gaussian integral of `g (w + r * u) * φ(u) * φ(t)`
  have hrhs : gaussianSmooth (v₁ + v₂) g w =
      ∫ p : ℝ × ℝ, g (w + r * p.1) * (stdGaussianPDF p.1 * stdGaussianPDF p.2) ∂(volume.prod volume) := by
    have hint : Integrable (fun p : ℝ × ℝ =>
        g (w + r * p.1) * (stdGaussianPDF p.1 * stdGaussianPDF p.2)) (volume.prod volume) := by
      have hprod : Integrable (fun p : ℝ × ℝ =>
          (M * stdGaussianPDF p.1) * stdGaussianPDF p.2) (volume.prod volume) :=
        (integrable_stdGaussianPDF.const_mul M).mul_prod integrable_stdGaussianPDF
      refine hprod.mono' (by exact ((hg_cont.comp (by fun_prop)).mul
        ((continuous_stdGaussianPDF.comp continuous_fst).mul
          (continuous_stdGaussianPDF.comp continuous_snd))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (stdGaussianPDF_pos _) (stdGaussianPDF_pos _))]
      have := mul_le_mul_of_nonneg_right (hg_bdd (w + r * p.1))
        (mul_pos (stdGaussianPDF_pos p.1) (stdGaussianPDF_pos p.2)).le
      linarith
    rw [MeasureTheory.integral_prod _ hint]
    unfold gaussianSmooth
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have : (fun t : ℝ => g (w + r * u) * (stdGaussianPDF u * stdGaussianPDF t)) =
        fun t => (g (w + r * u) * stdGaussianPDF u) * stdGaussianPDF t := funext fun t => by ring
    rw [this, integral_const_mul, integral_stdGaussianPDF, mul_one]
  -- Express LHS as 2D Gaussian integral of `g (w + √v₁ * x + √v₂ * y) * φ(x) * φ(y)`
  have hlhs : gaussianSmooth v₁ (gaussianSmooth v₂ g) w =
      ∫ p : ℝ × ℝ, g (w + Real.sqrt v₁ * p.1 + Real.sqrt v₂ * p.2) *
        (stdGaussianPDF p.1 * stdGaussianPDF p.2) ∂(volume.prod volume) := by
    have hint : Integrable (fun p : ℝ × ℝ =>
        g (w + Real.sqrt v₁ * p.1 + Real.sqrt v₂ * p.2) *
          (stdGaussianPDF p.1 * stdGaussianPDF p.2)) (volume.prod volume) := by
      have hprod : Integrable (fun p : ℝ × ℝ =>
          (M * stdGaussianPDF p.1) * stdGaussianPDF p.2) (volume.prod volume) :=
        (integrable_stdGaussianPDF.const_mul M).mul_prod integrable_stdGaussianPDF
      refine hprod.mono' (by exact ((hg_cont.comp (by fun_prop)).mul
        ((continuous_stdGaussianPDF.comp continuous_fst).mul
          (continuous_stdGaussianPDF.comp continuous_snd))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (stdGaussianPDF_pos _) (stdGaussianPDF_pos _))]
      have := mul_le_mul_of_nonneg_right (hg_bdd (w + Real.sqrt v₁ * p.1 + Real.sqrt v₂ * p.2))
        (mul_pos (stdGaussianPDF_pos p.1) (stdGaussianPDF_pos p.2)).le
      linarith
    rw [MeasureTheory.integral_prod _ hint]
    unfold gaussianSmooth
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have : (fun y : ℝ => g (w + Real.sqrt v₁ * x + Real.sqrt v₂ * y) *
        (stdGaussianPDF x * stdGaussianPDF y)) =
        fun y => (g (w + Real.sqrt v₁ * x + Real.sqrt v₂ * y) * stdGaussianPDF y) *
          stdGaussianPDF x := funext fun y => by ring
    rw [this, integral_mul_const]
  rw [hlhs, hrhs]
  -- Orthogonal change of variables `T(u, t) = (a*u - b*t, b*u + a*t)` has det = a² + b² = 1
  -- Do it in two elementary 1D shear/scale steps (no linear-map determinant API needed!):
  -- Step 1: substitute `y = (u - √v₁ * x) / √v₂`? Even cleaner:
  -- For fixed `u`, `x = a * u - b * t` and `y = b * u + a * t`:
  -- Let's prove `∫ x, ∫ y, F(a x + b y, -b x + a y) = ∫ u, ∫ t, F(u, t)` by Fubini + 1D affine change!
  have hb_ne : b ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hv₂).ne' hr_pos.ne'
  have ha_ne : a ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hv₁).ne' hr_pos.ne'
  have hpdf_rot : ∀ x y : ℝ,
      stdGaussianPDF x * stdGaussianPDF y =
        stdGaussianPDF (a * x + b * y) * stdGaussianPDF (-b * x + a * y) := by
    intro x y
    unfold stdGaussianPDF
    have hsq : (a * x + b * y) ^ 2 + (-b * x + a * y) ^ 2 = x ^ 2 + y ^ 2 := by
      have h1 : (a * x + b * y) ^ 2 + (-b * x + a * y) ^ 2 =
          (a ^ 2 + b ^ 2) * x ^ 2 + (a ^ 2 + b ^ 2) * y ^ 2 := by ring
      rw [h1, hab]; ring
    have hexp : Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) =
        Real.exp (-(a * x + b * y) ^ 2 / 2) * Real.exp (-(-b * x + a * y) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; linarith
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-(a * x + b * y) ^ 2 / 2) * Real.exp (-(-b * x + a * y) ^ 2 / 2)) := by
            rw [hexp]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a * x + b * y) ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(-b * x + a * y) ^ 2 / 2)) := by ring
  have harg : ∀ x y : ℝ, w + Real.sqrt v₁ * x + Real.sqrt v₂ * y = w + r * (a * x + b * y) := by
    intro x y
    simp only [a, b]
    field_simp [hr_pos.ne']
    ring
  -- Now reduce both 2D integrals to iterated integrals and do 2 elementary 1D substitutions!
  have hint_L : Integrable (fun p : ℝ × ℝ =>
      g (w + r * (a * p.1 + b * p.2)) *
        (stdGaussianPDF (a * p.1 + b * p.2) * stdGaussianPDF (-b * p.1 + a * p.2)))
      (volume.prod volume) := by
    have hprod : Integrable (fun p : ℝ × ℝ =>
        (M * stdGaussianPDF p.1) * stdGaussianPDF p.2) (volume.prod volume) :=
      (integrable_stdGaussianPDF.const_mul M).mul_prod integrable_stdGaussianPDF
    refine hprod.mono' (by exact ((hg_cont.comp (by fun_prop)).mul
      ((continuous_stdGaussianPDF.comp (by fun_prop)).mul
        (continuous_stdGaussianPDF.comp (by fun_prop)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [← hpdf_rot p.1 p.2, Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (stdGaussianPDF_pos _) (stdGaussianPDF_pos _))]
    have := mul_le_mul_of_nonneg_right (hg_bdd (w + r * (a * p.1 + b * p.2)))
      (mul_pos (stdGaussianPDF_pos p.1) (stdGaussianPDF_pos p.2)).le
    linarith
  have hint_R : Integrable (fun p : ℝ × ℝ =>
      g (w + r * p.1) * (stdGaussianPDF p.1 * stdGaussianPDF p.2)) (volume.prod volume) := by
    have hprod : Integrable (fun p : ℝ × ℝ =>
        (M * stdGaussianPDF p.1) * stdGaussianPDF p.2) (volume.prod volume) :=
      (integrable_stdGaussianPDF.const_mul M).mul_prod integrable_stdGaussianPDF
    refine hprod.mono' (by exact ((hg_cont.comp (by fun_prop)).mul
      ((continuous_stdGaussianPDF.comp continuous_fst).mul
        (continuous_stdGaussianPDF.comp continuous_snd))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (stdGaussianPDF_pos _) (stdGaussianPDF_pos _))]
    have := mul_le_mul_of_nonneg_right (hg_bdd (w + r * p.1))
      (mul_pos (stdGaussianPDF_pos p.1) (stdGaussianPDF_pos p.2)).le
    linarith
  have hrew_L : (fun p : ℝ × ℝ => g (w + Real.sqrt v₁ * p.1 + Real.sqrt v₂ * p.2) *
      (stdGaussianPDF p.1 * stdGaussianPDF p.2)) =
      fun p => g (w + r * (a * p.1 + b * p.2)) *
        (stdGaussianPDF (a * p.1 + b * p.2) * stdGaussianPDF (-b * p.1 + a * p.2)) :=
    funext fun p => by rw [harg, hpdf_rot]
  rw [hrew_L, MeasureTheory.integral_prod _ hint_L, MeasureTheory.integral_prod _ hint_R]
  -- Step 1: in the inner `y` integral, substitute `u = a * x + b * y` (so `y = (u - a * x) / b`,
  -- `-b * x + a * y = (a * u - x) / b` since `a² + b² = 1`)
  have hstep1 : ∀ x : ℝ,
      ∫ y : ℝ, g (w + r * (a * x + b * y)) *
          (stdGaussianPDF (a * x + b * y) * stdGaussianPDF (-b * x + a * y)) =
      |b|⁻¹ * ∫ u : ℝ, g (w + r * u) *
          (stdGaussianPDF u * stdGaussianPDF ((a * u - x) / b)) := by
    intro x
    have hsub := Measure.integral_comp_mul_left
      (fun u : ℝ => g (w + r * (u + a * x)) *
        (stdGaussianPDF (u + a * x) * stdGaussianPDF ((a * (u + a * x) - x) / b))) b
    have hadd := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ => g (w + r * u) * (stdGaussianPDF u * stdGaussianPDF ((a * u - x) / b))) (a * x)
    rw [hadd] at hsub
    have hsimp : ∀ y : ℝ,
        (a * (b * y + a * x) - x) / b = -b * x + a * y := by
      intro y
      have h1 : a * (b * y + a * x) - x = b * (-b * x + a * y) := by
        calc a * (b * y + a * x) - x
            = a * b * y + (a ^ 2 - 1) * x := by ring
          _ = a * b * y + (-(b ^ 2)) * x := by rw [show a ^ 2 - 1 = -(b ^ 2) by linarith]
          _ = b * (-b * x + a * y) := by ring
      rw [h1, mul_div_cancel_left₀ _ hb_ne]
    simp_rw [hsimp, add_comm (b * _) (a * x)] at hsub
    simpa [smul_eq_mul, abs_inv] using hsub
  simp_rw [hstep1]
  rw [integral_const_mul]
  -- Swap `x` and `u` via Fubini
  have hint_swap_ux : Integrable (fun p : ℝ × ℝ =>
      g (w + r * p.1) * (stdGaussianPDF p.1 * stdGaussianPDF ((a * p.1 - p.2) / b)))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ =>
        M * stdGaussianPDF p.1 * stdGaussianPDF ((a * p.1 - p.2) / b)) (volume.prod volume) := by
      rw [integrable_prod_iff (by exact ((continuous_const.mul
        (continuous_stdGaussianPDF.comp continuous_fst)).mul
        (continuous_stdGaussianPDF.comp (by fun_prop))).aestronglyMeasurable)]
      refine ⟨Filter.Eventually.of_forall fun u => ?_, ?_⟩
      · -- For fixed `u`, `x ↦ φ((a*u - x)/b)` is an affine rescaling of `φ`
        have hcomp : Integrable (fun x : ℝ => stdGaussianPDF ((-b⁻¹) * x + a * u / b)) volume :=
          (integrable_stdGaussianPDF.comp_add_right (a * u / b)).comp_mul_left'
            (neg_ne_zero.mpr (inv_ne_zero hb_ne))
        have heq : (fun x : ℝ => M * stdGaussianPDF u * stdGaussianPDF ((a * u - x) / b)) =
            fun x => (M * stdGaussianPDF u) * stdGaussianPDF ((-b⁻¹) * x + a * u / b) :=
          funext fun x => by congr 2; ring
        rw [heq]
        exact hcomp.const_mul _
      · -- `∫ x, ‖M * φ(u) * φ((a*u - x)/b)‖ = M * |b| * φ(u)`, integrable in `u`
        have heval : ∀ u : ℝ,
            ∫ x : ℝ, ‖M * stdGaussianPDF u * stdGaussianPDF ((a * u - x) / b)‖ =
              (M * |b|) * stdGaussianPDF u := by
          intro u
          have hnn : ∀ x : ℝ,
              ‖M * stdGaussianPDF u * stdGaussianPDF ((a * u - x) / b)‖ =
                (M * stdGaussianPDF u) * stdGaussianPDF ((-b⁻¹) * x + a * u / b) := by
            intro x
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hM (stdGaussianPDF_pos _).le)
              (stdGaussianPDF_pos _).le)]
            congr 2; ring
          simp_rw [hnn]
          rw [integral_const_mul,
            Measure.integral_comp_mul_left (fun y => stdGaussianPDF (y + a * u / b)) (-b⁻¹),
            MeasureTheory.integral_add_right_eq_self (μ := volume) stdGaussianPDF (a * u / b),
            integral_stdGaussianPDF]
          simp [smul_eq_mul, abs_neg]
          ring
        simp_rw [heval]
        exact integrable_stdGaussianPDF.const_mul _
    refine hdom.mono' (by exact ((hg_cont.comp (by fun_prop)).mul
      ((continuous_stdGaussianPDF.comp continuous_fst).mul
        (continuous_stdGaussianPDF.comp (by fun_prop)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (stdGaussianPDF_pos _) (stdGaussianPDF_pos _))]
    have := mul_le_mul_of_nonneg_right (hg_bdd (w + r * p.1))
      (mul_pos (stdGaussianPDF_pos p.1) (stdGaussianPDF_pos ((a * p.1 - p.2) / b))).le
    linarith
  have hint_swap : Integrable (fun p : ℝ × ℝ =>
      g (w + r * p.2) * (stdGaussianPDF p.2 * stdGaussianPDF ((a * p.2 - p.1) / b)))
      (volume.prod volume) := hint_swap_ux.swap
  rw [MeasureTheory.integral_integral_swap hint_swap]
  -- Evaluate the inner `x` integral: `∫ x, φ((a*u - x)/b) = |b|`
  have hstep2 : ∀ u : ℝ,
      ∫ x : ℝ, g (w + r * u) * (stdGaussianPDF u * stdGaussianPDF ((a * u - x) / b)) =
      |b| * (g (w + r * u) * stdGaussianPDF u) := by
    intro u
    have hrew : (fun x : ℝ => g (w + r * u) * (stdGaussianPDF u * stdGaussianPDF ((a * u - x) / b))) =
        fun x => (g (w + r * u) * stdGaussianPDF u) * stdGaussianPDF ((-b⁻¹) * x + a * u / b) :=
      funext fun x => by
        rw [← mul_assoc]; congr 2; ring
    rw [hrew, integral_const_mul,
      Measure.integral_comp_mul_left (fun y => stdGaussianPDF (y + a * u / b)) (-b⁻¹),
      MeasureTheory.integral_add_right_eq_self (μ := volume) stdGaussianPDF (a * u / b),
      integral_stdGaussianPDF]
    simp [smul_eq_mul, abs_neg, mul_comm]
  simp_rw [hstep2]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hb_ne).ne', one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  have : (fun t : ℝ => g (w + r * u) * (stdGaussianPDF u * stdGaussianPDF t)) =
      fun t => (g (w + r * u) * stdGaussianPDF u) * stdGaussianPDF t := funext fun t => by ring
  rw [this, integral_const_mul, integral_stdGaussianPDF, mul_one]

/-! ### 4. Third-Order Taylor Expansion of `gaussianSmooth` -/

/-- Explicit 1st, 2nd, and 3rd derivatives of `stdGaussianPDF`:
- `φ'(u) = -u * φ(u)`
- `φ''(u) = (u² - 1) * φ(u)`
- `φ'''(u) = (3u - u³) * φ(u)` -/
theorem hasDerivAt_stdGaussianPDF (u : ℝ) :
    HasDerivAt stdGaussianPDF (-u * stdGaussianPDF u) u := by
  unfold stdGaussianPDF
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-u) u := by
    convert ((hasDerivAt_pow 2 u).neg).div_const 2 using 1; ring
  convert (h1.exp.const_mul _) using 1; ring

theorem hasDerivAt_stdGaussianPDF_deriv1 (u : ℝ) :
    HasDerivAt (fun t : ℝ => -t * stdGaussianPDF t) ((u ^ 2 - 1) * stdGaussianPDF u) u := by
  have h1 : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
  convert h1.mul (hasDerivAt_stdGaussianPDF u) using 1; ring

theorem hasDerivAt_stdGaussianPDF_deriv2 (u : ℝ) :
    HasDerivAt (fun t : ℝ => (t ^ 2 - 1) * stdGaussianPDF t)
      ((3 * u - u ^ 3) * stdGaussianPDF u) u := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * u) u := by
    convert (hasDerivAt_pow 2 u).sub_const 1 using 1; ring
  convert h1.mul (hasDerivAt_stdGaussianPDF u) using 1; ring

/-- Integral Taylor remainder for `stdGaussianPDF`:
`φ(u + s) = φ(u) + (-u φ(u)) s + (1/2) (u² - 1) φ(u) s² + (1/2) ∫₀ˢ (s - t)² (3(u+t) - (u+t)³) φ(u+t) dt`. -/
theorem stdGaussianPDF_taylor3 (u s : ℝ) :
    stdGaussianPDF (u + s) =
      stdGaussianPDF u + (-u * stdGaussianPDF u) * s +
      (1 / 2 : ℝ) * ((u ^ 2 - 1) * stdGaussianPDF u) * s ^ 2 +
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s,
        (s - t) ^ 2 * ((3 * (u + t) - (u + t) ^ 3) * stdGaussianPDF (u + t)) := by
  -- Define `F(t) = φ(u+t) + (s-t) φ'(u+t) + (1/2) (s-t)² φ''(u+t)`.
  -- Then `F'(t) = (1/2) (s-t)² φ'''(u+t)`, `F(s) = φ(u+s)`, `F(0) = φ(u) + s φ'(u) + (1/2) s² φ''(u)`!
  set F : ℝ → ℝ := fun t =>
    stdGaussianPDF (u + t) +
    (s - t) * (-(u + t) * stdGaussianPDF (u + t)) +
    (1 / 2 : ℝ) * (s - t) ^ 2 * (((u + t) ^ 2 - 1) * stdGaussianPDF (u + t))
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt F ((1 / 2 : ℝ) * ((s - t) ^ 2 *
        ((3 * (u + t) - (u + t) ^ 3) * stdGaussianPDF (u + t)))) t := by
    intro t _
    have hadd : HasDerivAt (fun x : ℝ => u + x) 1 t := (hasDerivAt_id t).const_add u
    have h0 : HasDerivAt (fun x : ℝ => stdGaussianPDF (u + x))
        (-(u + t) * stdGaussianPDF (u + t)) t := by
      simpa [Function.comp_def] using (hasDerivAt_stdGaussianPDF (u + t)).comp t hadd
    have h1 : HasDerivAt (fun x : ℝ => -(u + x) * stdGaussianPDF (u + x))
        (((u + t) ^ 2 - 1) * stdGaussianPDF (u + t)) t := by
      convert (hadd.neg).mul h0 using 1
      simp only [Pi.neg_apply]; ring
    have h2 : HasDerivAt (fun x : ℝ => ((u + x) ^ 2 - 1) * stdGaussianPDF (u + x))
        ((3 * (u + t) - (u + t) ^ 3) * stdGaussianPDF (u + t)) t := by
      have hsq : HasDerivAt (fun x : ℝ => (u + x) ^ 2 - 1) (2 * (u + t)) t := by
        convert (hadd.pow 2).sub_const 1 using 1; ring
      convert hsq.mul h0 using 1; ring
    have hst : HasDerivAt (fun x : ℝ => s - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub s
    have hst2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (s - x) ^ 2) (-(s - t)) t := by
      have hsq := (hst.pow 2).const_mul (1 / 2 : ℝ)
      convert hsq using 1; ring
    have hterm1 := hst.mul h1
    have hterm2 := hst2.mul h2
    convert (h0.add hterm1).add hterm2 using 1
    ring
  have hint : IntervalIntegrable
      (fun t => (1 / 2 : ℝ) * ((s - t) ^ 2 *
        ((3 * (u + t) - (u + t) ^ 3) * stdGaussianPDF (u + t)))) volume 0 s :=
    (by unfold stdGaussianPDF; fun_prop : Continuous _).intervalIntegrable 0 s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hFs : F s = stdGaussianPDF (u + s) := by simp [F]
  have hF0 : F 0 = stdGaussianPDF u + (-u * stdGaussianPDF u) * s +
      (1 / 2 : ℝ) * ((u ^ 2 - 1) * stdGaussianPDF u) * s ^ 2 := by
    simp only [F, add_zero, sub_zero]; ring
  linarith

/-- Constant `C₃ = ∫ |3u - u³| φ(u) du` controlling the 3rd-order Taylor remainder of `φ`. -/
@[expose] noncomputable def stdGaussianDeriv3L1 : ℝ :=
  ∫ u : ℝ, |3 * u - u ^ 3| * stdGaussianPDF u

theorem stdGaussianDeriv3L1_nonneg : 0 ≤ stdGaussianDeriv3L1 :=
  integral_nonneg fun u => mul_nonneg (abs_nonneg _) (stdGaussianPDF_pos u).le

theorem integrable_abs_deriv3_stdGaussianPDF :
    Integrable (fun u : ℝ => |3 * u - u ^ 3| * stdGaussianPDF u) volume := by
  have hdom : Integrable (fun u : ℝ => (3 * |u| + |u| ^ 3) * stdGaussianPDF u) volume := by
    have : (fun u : ℝ => (3 * |u| + |u| ^ 3) * stdGaussianPDF u) =
        fun u => 3 * (|u| ^ 1 * stdGaussianPDF u) + |u| ^ 3 * stdGaussianPDF u :=
      funext fun u => by ring
    rw [this]
    exact ((integrable_abs_pow_mul_stdGaussianPDF 1).const_mul 3).add
      (integrable_abs_pow_mul_stdGaussianPDF 3)
  refine hdom.mono' (by unfold stdGaussianPDF; fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (stdGaussianPDF_pos u)]
  refine mul_le_mul_of_nonneg_right ?_ (stdGaussianPDF_pos u).le
  calc
    |3 * u - u ^ 3| ≤ |3 * u| + |u ^ 3| := abs_sub _ _
    _ = 3 * |u| + |u| ^ 3 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]

/-- Third-order Taylor bound for `gaussianSmooth v g (w + h)` with explicit coefficients
depending only on `(v, g, w)` and remainder bounded by `(M * C₃ / (6 * v^(3/2))) * |h|³`. -/
theorem gaussianSmooth_taylor3_bound {g : ℝ → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    {v : ℝ} (hv : 0 < v) (w h : ℝ) :
    let σ := Real.sqrt v
    let a₁ := -(1 / σ) * ∫ u : ℝ, g (w + σ * u) * (-u * stdGaussianPDF u)
    let a₂ := (1 / (2 * v)) * ∫ u : ℝ, g (w + σ * u) * ((u ^ 2 - 1) * stdGaussianPDF u)
    |gaussianSmooth v g (w + h) - (gaussianSmooth v g w + a₁ * h + a₂ * h ^ 2)| ≤
      (M * stdGaussianDeriv3L1 / (6 * σ ^ 3)) * |h| ^ 3 := by
  intro σ a₁ a₂
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv.le
  set s : ℝ := -h / σ
  -- Rewrite `gaussianSmooth v g (w + h)` via change of variable `z = u + s` (so `w + h + σ z = w + σ u`)
  have hshift : gaussianSmooth v g (w + h) =
      ∫ u : ℝ, g (w + σ * u) * stdGaussianPDF (u + s) := by
    unfold gaussianSmooth
    have hcomp := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ => g (w + σ * u) * stdGaussianPDF (u + s)) (-s)
    -- `hcomp : ∫ z, g(w + σ(z - s)) * φ(z) = ∫ u, g(w + σ u) * φ(u + s)`
    have heq : (fun z : ℝ => g (w + σ * (z + -s)) * stdGaussianPDF (z + -s + s)) =
        fun z => g (w + h + σ * z) * stdGaussianPDF z := by
      funext z
      have harg : w + σ * (z + -s) = w + h + σ * z := by
        simp only [s]; field_simp [hσ_pos.ne']; ring
      rw [harg, neg_add_cancel_right]
    rw [← hcomp, heq]
  -- Define the Taylor remainder function `rem u = (1/2) ∫₀ˢ (s - t)² φ'''(u + t) dt`
  set rem : ℝ → ℝ := fun u =>
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s,
      (s - t) ^ 2 * ((3 * (u + t) - (u + t) ^ 3) * stdGaussianPDF (u + t))
  have hpt_sub : ∀ u : ℝ,
      g (w + σ * u) * stdGaussianPDF (u + s) -
      (g (w + σ * u) * stdGaussianPDF u +
       g (w + σ * u) * (-u * stdGaussianPDF u) * s +
       (1 / 2 : ℝ) * (g (w + σ * u) * ((u ^ 2 - 1) * stdGaussianPDF u)) * s ^ 2) =
      g (w + σ * u) * rem u := by
    intro u
    rw [stdGaussianPDF_taylor3 u s]
    ring
  -- Integrability of each term
  have hint_g0 : Integrable (fun u : ℝ => g (w + σ * u) * stdGaussianPDF u) volume := by
    refine (integrable_stdGaussianPDF.const_mul M).mono'
      (by exact ((hg_cont.comp (by fun_prop)).mul continuous_stdGaussianPDF).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussianPDF_pos u)]
    exact mul_le_mul_of_nonneg_right (hg_bdd _) (stdGaussianPDF_pos u).le
  have hint_g1 : Integrable (fun u : ℝ => g (w + σ * u) * (-u * stdGaussianPDF u)) volume := by
    refine ((integrable_abs_pow_mul_stdGaussianPDF 1).const_mul M).mono'
      (by exact ((hg_cont.comp (by fun_prop)).mul (by unfold stdGaussianPDF; fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (stdGaussianPDF_pos u), pow_one]
    calc
      |g (w + σ * u)| * (|u| * stdGaussianPDF u)
          ≤ M * (|u| * stdGaussianPDF u) :=
            mul_le_mul_of_nonneg_right (hg_bdd _) (mul_nonneg (abs_nonneg u) (stdGaussianPDF_pos u).le)
      _ = M * (|u| * stdGaussianPDF u) := rfl
  have hint_g2 : Integrable (fun u : ℝ => g (w + σ * u) * ((u ^ 2 - 1) * stdGaussianPDF u)) volume := by
    have hdom : Integrable (fun u : ℝ => M * ((|u| ^ 2 + 1) * stdGaussianPDF u)) volume := by
      have : (fun u : ℝ => M * ((|u| ^ 2 + 1) * stdGaussianPDF u)) =
          fun u => M * (|u| ^ 2 * stdGaussianPDF u) + M * stdGaussianPDF u :=
        funext fun u => by ring
      rw [this]
      exact ((integrable_abs_pow_mul_stdGaussianPDF 2).const_mul M).add
        (integrable_stdGaussianPDF.const_mul M)
    refine hdom.mono'
      (by exact ((hg_cont.comp (by fun_prop)).mul (by unfold stdGaussianPDF; fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussianPDF_pos u)]
    have hu2 : |u ^ 2 - 1| ≤ |u| ^ 2 + 1 := by
      calc |u ^ 2 - 1| ≤ |u ^ 2| + |1| := abs_sub _ _
        _ = |u| ^ 2 + 1 := by rw [abs_pow, abs_one]
    exact mul_le_mul (hg_bdd _)
      (mul_le_mul_of_nonneg_right hu2 (stdGaussianPDF_pos u).le)
      (mul_nonneg (abs_nonneg _) (stdGaussianPDF_pos u).le) hM
  have hint_gs : Integrable (fun u : ℝ => g (w + σ * u) * stdGaussianPDF (u + s)) volume := by
    have hcomp : Integrable (fun u : ℝ => M * stdGaussianPDF (u + s)) volume :=
      (integrable_stdGaussianPDF.comp_add_right s).const_mul M
    refine hcomp.mono'
      (by exact ((hg_cont.comp (by fun_prop)).mul
        (continuous_stdGaussianPDF.comp (by fun_prop))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussianPDF_pos _)]
    exact mul_le_mul_of_nonneg_right (hg_bdd _) (stdGaussianPDF_pos _).le
  -- Express the LHS as `|∫ u, g(w + σ u) * rem u|`
  have hlhs_eq : gaussianSmooth v g (w + h) - (gaussianSmooth v g w + a₁ * h + a₂ * h ^ 2) =
      ∫ u : ℝ, g (w + σ * u) * rem u := by
    have ha1_eq : a₁ * h = (∫ u : ℝ, g (w + σ * u) * (-u * stdGaussianPDF u)) * s := by
      simp only [a₁, s]; field_simp [hσ_pos.ne']
    have ha2_eq : a₂ * h ^ 2 =
        (1 / 2 : ℝ) * (∫ u : ℝ, g (w + σ * u) * ((u ^ 2 - 1) * stdGaussianPDF u)) * s ^ 2 := by
      simp only [a₂, s, ← hσ_sq]; field_simp [hσ_pos.ne']
    rw [hshift, ha1_eq, ha2_eq]
    unfold gaussianSmooth
    change (∫ u : ℝ, g (w + σ * u) * stdGaussianPDF (u + s)) -
      ((∫ z : ℝ, g (w + σ * z) * stdGaussianPDF z) +
       (∫ u : ℝ, g (w + σ * u) * (-u * stdGaussianPDF u)) * s +
       1 / 2 * (∫ u : ℝ, g (w + σ * u) * ((u ^ 2 - 1) * stdGaussianPDF u)) * s ^ 2) =
      ∫ u : ℝ, g (w + σ * u) * rem u
    rw [← integral_mul_const s, ← integral_const_mul (1 / 2 : ℝ), ← integral_mul_const (s ^ 2)]
    have hint_g1s : Integrable (fun u : ℝ => g (w + σ * u) * (-u * stdGaussianPDF u) * s) volume :=
      hint_g1.mul_const s
    have hint_g2s : Integrable
        (fun u : ℝ => (1 / 2 : ℝ) * (g (w + σ * u) * ((u ^ 2 - 1) * stdGaussianPDF u)) * s ^ 2)
        volume := (hint_g2.const_mul (1 / 2 : ℝ)).mul_const (s ^ 2)
    have hint_01 : Integrable
        (fun u : ℝ => g (w + σ * u) * stdGaussianPDF u + g (w + σ * u) * (-u * stdGaussianPDF u) * s)
        volume := hint_g0.add hint_g1s
    have hcomb : Integrable
        (fun u : ℝ => (g (w + σ * u) * stdGaussianPDF u + g (w + σ * u) * (-u * stdGaussianPDF u) * s) +
          (1 / 2 : ℝ) * (g (w + σ * u) * ((u ^ 2 - 1) * stdGaussianPDF u)) * s ^ 2) volume :=
      hint_01.add hint_g2s
    rw [← integral_add hint_g0 hint_g1s, ← integral_add hint_01 hint_g2s,
      ← integral_sub hint_gs hcomb]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simpa [mul_assoc] using hpt_sub u
  rw [hlhs_eq]
  -- Bound `|∫ u, g(w + σ u) * rem u| ≤ M * (1/2) * ∫ u, ∫ t in Ioc (min 0 s) (max 0 s), (s - t)² |φ'''(u+t)|`
  set I : Set ℝ := Set.Ioc (min 0 s) (max 0 s)
  have hrem_le : ∀ u : ℝ, |g (w + σ * u) * rem u| ≤
      (M / 2) * ∫ t in I, (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t)) := by
    intro u
    rw [abs_mul]
    have habs_rem : |rem u| ≤
        (1 / 2 : ℝ) * ∫ t in I,
          (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t)) := by
      unfold rem
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rcases le_or_gt 0 s with hs | hs
      · have hI : I = Set.Ioc 0 s := by simp [I, min_eq_left hs, max_eq_right hs]
        rw [hI, ← intervalIntegral.integral_of_le hs]
        calc
          |∫ t in (0 : ℝ)..s, (s - t) ^ 2 * ((3 * (u + t) - (u + t) ^ 3) * stdGaussianPDF (u + t))|
              ≤ ∫ t in (0 : ℝ)..s,
                  |(s - t) ^ 2 * ((3 * (u + t) - (u + t) ^ 3) * stdGaussianPDF (u + t))| :=
                intervalIntegral.abs_integral_le_integral_abs hs
          _ = ∫ t in (0 : ℝ)..s,
                (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t)) := by
                refine intervalIntegral.integral_congr fun t _ => ?_
                rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
                  abs_of_pos (stdGaussianPDF_pos _)]
      · have hI : I = Set.Ioc s 0 := by simp [I, min_eq_right hs.le, max_eq_left hs.le]
        rw [hI, ← intervalIntegral.integral_of_le hs.le]
        conv_lhs => rw [intervalIntegral.integral_symm s 0, abs_neg]
        calc
          |∫ t in s..(0 : ℝ), (s - t) ^ 2 * ((3 * (u + t) - (u + t) ^ 3) * stdGaussianPDF (u + t))|
              ≤ ∫ t in s..(0 : ℝ),
                  |(s - t) ^ 2 * ((3 * (u + t) - (u + t) ^ 3) * stdGaussianPDF (u + t))| :=
                intervalIntegral.abs_integral_le_integral_abs hs.le
          _ = ∫ t in s..(0 : ℝ),
                (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t)) := by
                refine intervalIntegral.integral_congr fun t _ => ?_
                rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
                  abs_of_pos (stdGaussianPDF_pos _)]
    calc
      |g (w + σ * u)| * |rem u|
          ≤ M * ((1 / 2 : ℝ) * ∫ t in I,
              (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t))) :=
            mul_le_mul (hg_bdd _) habs_rem (abs_nonneg _) hM
      _ = (M / 2) * ∫ t in I,
            (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t)) := by ring
  -- Fubini on `volume.prod (volume.restrict I)` for the nonnegative integrand `(s - t)² |φ'''(u+t)|`
  have hint_prod : Integrable
      (fun p : ℝ × ℝ => (s - p.2) ^ 2 * (|3 * (p.1 + p.2) - (p.1 + p.2) ^ 3| *
        stdGaussianPDF (p.1 + p.2))) (volume.prod (volume.restrict I)) := by
    have hsw : Integrable
        (fun p : ℝ × ℝ => (s - p.1) ^ 2 * (|3 * (p.2 + p.1) - (p.2 + p.1) ^ 3| *
          stdGaussianPDF (p.2 + p.1))) ((volume.restrict I).prod volume) := by
      rw [integrable_prod_iff (by unfold stdGaussianPDF; fun_prop)]
      refine ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
      · dsimp only
        exact (integrable_abs_deriv3_stdGaussianPDF.comp_add_right t).const_mul _
      · have heval : ∀ t : ℝ,
            ∫ u : ℝ, ‖(s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t))‖ =
              (s - t) ^ 2 * stdGaussianDeriv3L1 := by
          intro t
          have hnn : ∀ u : ℝ,
              ‖(s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t))‖ =
                (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t)) := fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
              (mul_nonneg (abs_nonneg _) (stdGaussianPDF_pos _).le))]
          simp_rw [hnn]
          rw [integral_const_mul, MeasureTheory.integral_add_right_eq_self
            (fun u => |3 * u - u ^ 3| * stdGaussianPDF u) t]
          rfl
        simp_rw [heval]
        exact (by fun_prop : Continuous (fun t : ℝ => (s - t) ^ 2 * stdGaussianDeriv3L1)).integrableOn_Ioc
    exact hsw.swap
  have hint_outer : Integrable
      (fun u : ℝ => (M / 2) * ∫ t in I,
        (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t))) volume :=
    (hint_prod.integral_prod_left).const_mul (M / 2)
  have hfubini : ∫ u : ℝ, ∫ t in I,
      (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t)) =
      (|s| ^ 3 / 3) * stdGaussianDeriv3L1 := by
    rw [MeasureTheory.integral_integral_swap hint_prod]
    have hinner : ∀ t : ℝ,
        ∫ u : ℝ, (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t)) =
          (s - t) ^ 2 * stdGaussianDeriv3L1 := by
      intro t
      rw [integral_const_mul, MeasureTheory.integral_add_right_eq_self
        (fun u => |3 * u - u ^ 3| * stdGaussianPDF u) t]
      rfl
    simp_rw [hinner]
    rw [integral_mul_const]
    congr 1
    -- Compute `∫ t in I, (s - t)² = |s|³ / 3`
    have hderiv_sq : ∀ x ∈ Set.uIcc (min 0 s) (max 0 s),
        HasDerivAt (fun t : ℝ => -((s - t) ^ 3) / 3) ((s - x) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => s - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub s
      convert ((h1.pow 3).neg).div_const 3 using 1; ring
    have hint_sq : IntervalIntegrable (fun t : ℝ => (s - t) ^ 2) volume (min 0 s) (max 0 s) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_of_le (min_le_max : min 0 s ≤ max 0 s),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq hint_sq]
    rcases le_or_gt 0 s with hs | hs
    · rw [min_eq_left hs, max_eq_right hs, abs_of_nonneg hs]; ring
    · rw [min_eq_right hs.le, max_eq_left hs.le, abs_of_neg hs]; ring
  calc
    |∫ u : ℝ, g (w + σ * u) * rem u|
        ≤ ∫ u : ℝ, |g (w + σ * u) * rem u| := abs_integral_le_integral_abs
    _ ≤ ∫ u : ℝ, (M / 2) * ∫ t in I,
          (s - t) ^ 2 * (|3 * (u + t) - (u + t) ^ 3| * stdGaussianPDF (u + t)) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => abs_nonneg _)
            hint_outer (Filter.Eventually.of_forall hrem_le)
    _ = (M / 2) * ((|s| ^ 3 / 3) * stdGaussianDeriv3L1) := by
          rw [integral_const_mul, hfubini]
    _ = (M * stdGaussianDeriv3L1 / (6 * σ ^ 3)) * |h| ^ 3 := by
          simp only [s, abs_div, abs_neg, abs_of_pos hσ_pos, div_pow]
          field_simp [hσ_pos.ne']
          ring

/-! ### 5. Lindeberg Semigroup Replacement & CLT for Bounded Lipschitz Observables -/

section LindebergCLT

variable {α : Type*} [MeasurableSpace α]

/-- Single-step convolution operator `(T_X f)(w) = ∫ x, f (w + s * X x) ∂μ`. -/
@[expose] noncomputable def stepOp (μ : Measure α) (X : α → ℝ) (s : ℝ) (f : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ x, f (w + s * X x) ∂μ

/-- `m`-fold iteration of `stepOp` equals expectation over `Measure.pi (fun _ : Fin m => μ)`. -/
theorem stepOp_iterate_eq_pi_integral {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX_meas : Measurable X) (s : ℝ)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M)
    (m : ℕ) (w : ℝ) :
    (stepOp μ X s)^[m] f w =
      ∫ θ : Fin m → α, f (w + s * ∑ j : Fin m, X (θ j)) ∂(Measure.pi (fun _ : Fin m => μ)) := by
  induction m generalizing w with
  | zero =>
    simp [integral_const, probReal_univ]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change (∫ x, (stepOp μ X s)^[m] f (w + s * X x) ∂μ) = _
    -- Use `measurePreserving_piFinSuccAbove` at index 0 to split `Fin (m + 1) → α` into `α × (Fin m → α)`
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
    rw [← hmp.integral_comp']
    have hint_prod : Integrable (fun p : α × (Fin m → α) =>
        f (w + s * ∑ j : Fin (m + 1), X ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm p j)))
        (μ.prod (Measure.pi (fun _ : Fin m => μ))) := by
      have hmeas : Measurable (fun p : α × (Fin m → α) =>
          f (w + s * ∑ j : Fin (m + 1), X ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm p j))) := by
        refine hf_cont.measurable.comp (measurable_const.add (measurable_const.mul ?_))
        refine Finset.measurable_sum Finset.univ fun j _ => ?_
        exact hX_meas.comp ((measurable_pi_apply j).comp
          (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm.measurable)
      exact Integrable.of_bound hmeas.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hf_bdd _)
    rw [MeasureTheory.integral_prod _ hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ih (w + s * X x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
    ring

/-- One-step Lindeberg replacement error for `gaussianSmooth v g`. -/
theorem abs_stepOp_sub_gaussianSmooth_le {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX_meas : Measurable X) {B : ℝ} (hX_bdd : ∀ x, |X x| ≤ B)
    (hX_mean : ∫ x, X x ∂μ = 0) (hX_var : ∫ x, (X x) ^ 2 ∂μ = 1)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    {v : ℝ} (hv : 0 < v) {s : ℝ} (hs : 0 < s) (w : ℝ) :
    |stepOp μ X s (gaussianSmooth v g) w - gaussianSmooth (v + s ^ 2) g w| ≤
      (M * stdGaussianDeriv3L1 / (6 * (Real.sqrt v) ^ 3)) * s ^ 3 *
        (B ^ 3 + ∫ z : ℝ, |z| ^ 3 * stdGaussianPDF z) := by
  -- Write `gaussianSmooth (v + s²) g w = ∫ z, gaussianSmooth v g (w + s * z) * φ(z) dz`
  have hsemi : gaussianSmooth (v + s ^ 2) g w =
      ∫ z : ℝ, gaussianSmooth v g (w + s * z) * stdGaussianPDF z := by
    have h1 := (gaussianSmooth_semigroup hg_cont hM hg_bdd (sq_pos_of_pos hs) hv w).symm
    rw [add_comm (s ^ 2) v] at h1
    rw [h1]
    unfold gaussianSmooth
    simp [Real.sqrt_sq hs.le]
  rw [hsemi]
  unfold stepOp
  set σ : ℝ := Real.sqrt v
  set a₁ : ℝ := -(1 / σ) * ∫ u : ℝ, g (w + σ * u) * (-u * stdGaussianPDF u)
  set a₂ : ℝ := (1 / (2 * v)) * ∫ u : ℝ, g (w + σ * u) * ((u ^ 2 - 1) * stdGaussianPDF u)
  set C : ℝ := M * stdGaussianDeriv3L1 / (6 * σ ^ 3)
  have hC_nn : 0 ≤ C := by
    have : 0 < σ := Real.sqrt_pos.mpr hv
    have := stdGaussianDeriv3L1_nonneg
    positivity
  -- Compare both integrals against the common quadratic approximation `G(w) + a₂ * s²`
  have hX_int : Integrable X μ :=
    Integrable.of_bound hX_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hX_bdd x)
  have hX2_int : Integrable (fun x => (X x) ^ 2) μ :=
    Integrable.of_bound (hX_meas.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hX_bdd x) 2)
  have hG_cont : Continuous (gaussianSmooth v g) := by
    -- Continuity of `gaussianSmooth v g` from dominated convergence or uniform Lipschitz
    -- Actually, we can prove `Continuous (gaussianSmooth v g)` directly using `gaussianSmooth_taylor3_bound`!
    -- Even simpler: `|G(w + h) - G(w)| ≤ |a₁| |h| + |a₂| h² + C |h|³`!
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    set a₁' := -(1 / σ) * ∫ u : ℝ, g (x₀ + σ * u) * (-u * stdGaussianPDF u)
    set a₂' := (1 / (2 * v)) * ∫ u : ℝ, g (x₀ + σ * u) * ((u ^ 2 - 1) * stdGaussianPDF u)
    set K : ℝ := |a₁'| + |a₂'| + C + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨min 1 (ε / K), lt_min one_pos (div_pos hε hK_pos), fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    set h : ℝ := x - x₀
    have hh1 : |h| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hh2 : |h| < ε / K := lt_of_lt_of_le hx (min_le_right _ _)
    have htay := gaussianSmooth_taylor3_bound hg_cont hM hg_bdd hv x₀ h
    have hx_eq : x₀ + h = x := by simp [h]
    rw [hx_eq] at htay
    have htri : |gaussianSmooth v g x - gaussianSmooth v g x₀| ≤
        |gaussianSmooth v g x - (gaussianSmooth v g x₀ + a₁' * h + a₂' * h ^ 2)| +
        |a₁' * h + a₂' * h ^ 2| := by
      have : gaussianSmooth v g x - gaussianSmooth v g x₀ =
          (gaussianSmooth v g x - (gaussianSmooth v g x₀ + a₁' * h + a₂' * h ^ 2)) +
          (a₁' * h + a₂' * h ^ 2) := by ring
      rw [this]; exact abs_add_le _ _
    have hpow2 : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h]
    have hpow3 : |h| ^ 3 ≤ |h| := by nlinarith [abs_nonneg h, sq_nonneg |h|]
    have hmid : |a₁' * h + a₂' * h ^ 2| ≤ (|a₁'| + |a₂'|) * |h| := by
      calc |a₁' * h + a₂' * h ^ 2| ≤ |a₁' * h| + |a₂' * h ^ 2| := abs_add_le _ _
        _ = |a₁'| * |h| + |a₂'| * |h| ^ 2 := by rw [abs_mul a₁' h, abs_mul a₂' (h ^ 2), abs_pow]
        _ ≤ |a₁'| * |h| + |a₂'| * |h| := by nlinarith [abs_nonneg a₂']
        _ = (|a₁'| + |a₂'|) * |h| := by ring
    have hbound : |gaussianSmooth v g x - gaussianSmooth v g x₀| ≤ K * |h| := by
      have hC_le : C * |h| ^ 3 ≤ C * |h| := mul_le_mul_of_nonneg_left hpow3 hC_nn
      have hK_def : K * |h| = (|a₁'| + |a₂'|) * |h| + C * |h| + |h| := by simp only [K]; ring
      linarith [abs_nonneg h]
    calc |gaussianSmooth v g x - gaussianSmooth v g x₀|
        ≤ K * |h| := hbound
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hh2 hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  -- Bound `|∫ x, G(w + s X x) dμ - (G(w) + a₂ s²)| ≤ C s³ B³`
  have h1_bound : |(∫ x, gaussianSmooth v g (w + s * X x) ∂μ) -
      (gaussianSmooth v g w + a₂ * s ^ 2)| ≤ C * s ^ 3 * B ^ 3 := by
    have hquad_int : ∫ x, (gaussianSmooth v g w + a₁ * (s * X x) + a₂ * (s * X x) ^ 2) ∂μ =
        gaussianSmooth v g w + a₂ * s ^ 2 := by
      have hrew : (fun x => gaussianSmooth v g w + a₁ * (s * X x) + a₂ * (s * X x) ^ 2) =
          fun x => (gaussianSmooth v g w + (a₁ * s) * X x) + (a₂ * s ^ 2) * (X x) ^ 2 :=
        funext fun x => by ring
      have hint_01 : Integrable (fun x => gaussianSmooth v g w + (a₁ * s) * X x) μ :=
        (integrable_const _).add (hX_int.const_mul _)
      rw [hrew, integral_add hint_01 (hX2_int.const_mul _),
        integral_add (integrable_const _) (hX_int.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        hX_mean, hX_var]
      ring
    have hint_L : Integrable (fun x => gaussianSmooth v g (w + s * X x)) μ :=
      Integrable.of_bound
        (hG_cont.measurable.comp (measurable_const.add (measurable_const.mul hX_meas))).aestronglyMeasurable
        M (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact abs_gaussianSmooth_le hg_bdd v _)
    have hint_R : Integrable (fun x => gaussianSmooth v g w + a₁ * (s * X x) + a₂ * (s * X x) ^ 2) μ := by
      have hrew : (fun x => gaussianSmooth v g w + a₁ * (s * X x) + a₂ * (s * X x) ^ 2) =
          fun x => (gaussianSmooth v g w + (a₁ * s) * X x) + (a₂ * s ^ 2) * (X x) ^ 2 :=
        funext fun x => by ring
      rw [hrew]
      exact ((integrable_const _).add (hX_int.const_mul _)).add (hX2_int.const_mul _)
    rw [← hquad_int, ← integral_sub hint_L hint_R]
    calc
      |∫ x, (gaussianSmooth v g (w + s * X x) -
          (gaussianSmooth v g w + a₁ * (s * X x) + a₂ * (s * X x) ^ 2)) ∂μ|
          ≤ ∫ x, |gaussianSmooth v g (w + s * X x) -
              (gaussianSmooth v g w + a₁ * (s * X x) + a₂ * (s * X x) ^ 2)| ∂μ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _x, (C * s ^ 3 * B ^ 3) ∂μ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
            have ht := gaussianSmooth_taylor3_bound hg_cont hM hg_bdd hv w (s * X x)
            have hpow : |s * X x| ^ 3 ≤ s ^ 3 * B ^ 3 := by
              rw [abs_mul, abs_of_pos hs, mul_pow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) (hX_bdd x) 3) (pow_nonneg hs.le 3)
            calc
              |gaussianSmooth v g (w + s * X x) -
                  (gaussianSmooth v g w + a₁ * (s * X x) + a₂ * (s * X x) ^ 2)|
                  ≤ C * |s * X x| ^ 3 := ht
              _ ≤ C * (s ^ 3 * B ^ 3) := mul_le_mul_of_nonneg_left hpow hC_nn
              _ = C * s ^ 3 * B ^ 3 := by ring
      _ = C * s ^ 3 * B ^ 3 := by rw [integral_const, probReal_univ, one_smul]
  -- Bound `|∫ z, G(w + s z) φ(z) - (G(w) + a₂ s²)| ≤ C s³ ∫ |z|³ φ(z)`
  have h2_bound : |(∫ z : ℝ, gaussianSmooth v g (w + s * z) * stdGaussianPDF z) -
      (gaussianSmooth v g w + a₂ * s ^ 2)| ≤
      C * s ^ 3 * ∫ z : ℝ, |z| ^ 3 * stdGaussianPDF z := by
    have hquad_int : ∫ z : ℝ, (gaussianSmooth v g w + a₁ * (s * z) + a₂ * (s * z) ^ 2) *
        stdGaussianPDF z = gaussianSmooth v g w + a₂ * s ^ 2 := by
      have hrew : (fun z : ℝ => (gaussianSmooth v g w + a₁ * (s * z) + a₂ * (s * z) ^ 2) *
          stdGaussianPDF z) =
          fun z => (gaussianSmooth v g w * stdGaussianPDF z + (a₁ * s) * (z * stdGaussianPDF z)) +
            (a₂ * s ^ 2) * (z ^ 2 * stdGaussianPDF z) := funext fun z => by ring
      have hint_z1 : Integrable (fun z : ℝ => z * stdGaussianPDF z) volume := by
        simpa [pow_one] using integrable_pow_mul_stdGaussianPDF 1
      have hint_01 : Integrable
          (fun z : ℝ => gaussianSmooth v g w * stdGaussianPDF z + (a₁ * s) * (z * stdGaussianPDF z))
          volume := (integrable_stdGaussianPDF.const_mul _).add (hint_z1.const_mul _)
      rw [hrew, integral_add hint_01 ((integrable_pow_mul_stdGaussianPDF 2).const_mul _),
        integral_add (integrable_stdGaussianPDF.const_mul _) (hint_z1.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_stdGaussianPDF, integral_id_mul_stdGaussianPDF, integral_sq_mul_stdGaussianPDF]
      ring
    have hint_L : Integrable (fun z : ℝ => gaussianSmooth v g (w + s * z) * stdGaussianPDF z) volume := by
      refine (integrable_stdGaussianPDF.const_mul M).mono'
        (by exact ((hG_cont.comp (by fun_prop)).mul continuous_stdGaussianPDF).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
      exact mul_le_mul_of_nonneg_right (abs_gaussianSmooth_le hg_bdd v _) (stdGaussianPDF_pos z).le
    have hint_R : Integrable (fun z : ℝ =>
        (gaussianSmooth v g w + a₁ * (s * z) + a₂ * (s * z) ^ 2) * stdGaussianPDF z) volume := by
      have hrew : (fun z : ℝ => (gaussianSmooth v g w + a₁ * (s * z) + a₂ * (s * z) ^ 2) *
          stdGaussianPDF z) =
          fun z => (gaussianSmooth v g w * stdGaussianPDF z + (a₁ * s) * (z * stdGaussianPDF z)) +
            (a₂ * s ^ 2) * (z ^ 2 * stdGaussianPDF z) := funext fun z => by ring
      have hint_z1 : Integrable (fun z : ℝ => z * stdGaussianPDF z) volume := by
        simpa [pow_one] using integrable_pow_mul_stdGaussianPDF 1
      rw [hrew]
      exact ((integrable_stdGaussianPDF.const_mul _).add (hint_z1.const_mul _)).add
        ((integrable_pow_mul_stdGaussianPDF 2).const_mul _)
    rw [← hquad_int, ← integral_sub hint_L hint_R]
    have hsub_pt : ∀ z : ℝ,
        gaussianSmooth v g (w + s * z) * stdGaussianPDF z -
        (gaussianSmooth v g w + a₁ * (s * z) + a₂ * (s * z) ^ 2) * stdGaussianPDF z =
        (gaussianSmooth v g (w + s * z) -
          (gaussianSmooth v g w + a₁ * (s * z) + a₂ * (s * z) ^ 2)) * stdGaussianPDF z :=
      fun z => by ring
    simp_rw [hsub_pt]
    calc
      |∫ z : ℝ, (gaussianSmooth v g (w + s * z) -
          (gaussianSmooth v g w + a₁ * (s * z) + a₂ * (s * z) ^ 2)) * stdGaussianPDF z|
          ≤ ∫ z : ℝ, |(gaussianSmooth v g (w + s * z) -
              (gaussianSmooth v g w + a₁ * (s * z) + a₂ * (s * z) ^ 2)) * stdGaussianPDF z| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, (C * s ^ 3) * (|z| ^ 3 * stdGaussianPDF z) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
              ((integrable_abs_pow_mul_stdGaussianPDF 3).const_mul _)
              (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
            have ht : |gaussianSmooth v g (w + s * z) -
                (gaussianSmooth v g w + a₁ * (s * z) + a₂ * (s * z) ^ 2)| ≤ C * |s * z| ^ 3 :=
              gaussianSmooth_taylor3_bound hg_cont hM hg_bdd hv w (s * z)
            have hpow : |s * z| ^ 3 = s ^ 3 * |z| ^ 3 := by
              rw [abs_mul, abs_of_pos hs, mul_pow]
            rw [hpow] at ht
            have hmul := mul_le_mul_of_nonneg_right ht (stdGaussianPDF_pos z).le
            linarith
      _ = C * s ^ 3 * ∫ z : ℝ, |z| ^ 3 * stdGaussianPDF z := integral_const_mul _ _
  -- Combine via triangle inequality
  have htri : |(∫ x, gaussianSmooth v g (w + s * X x) ∂μ) -
      ∫ z : ℝ, gaussianSmooth v g (w + s * z) * stdGaussianPDF z| ≤
      |(∫ x, gaussianSmooth v g (w + s * X x) ∂μ) - (gaussianSmooth v g w + a₂ * s ^ 2)| +
      |(∫ z : ℝ, gaussianSmooth v g (w + s * z) * stdGaussianPDF z) -
        (gaussianSmooth v g w + a₂ * s ^ 2)| := by
    have : (∫ x, gaussianSmooth v g (w + s * X x) ∂μ) -
        ∫ z : ℝ, gaussianSmooth v g (w + s * z) * stdGaussianPDF z =
        ((∫ x, gaussianSmooth v g (w + s * X x) ∂μ) - (gaussianSmooth v g w + a₂ * s ^ 2)) -
        ((∫ z : ℝ, gaussianSmooth v g (w + s * z) * stdGaussianPDF z) -
          (gaussianSmooth v g w + a₂ * s ^ 2)) := by ring
    rw [this]; exact abs_sub _ _
  linarith

/-- `gaussianSmooth v g` is continuous whenever `g` is continuous and bounded. -/
theorem continuous_gaussianSmooth {g : ℝ → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M) {v : ℝ} (hv : 0 < v) :
    Continuous (gaussianSmooth v g) := by
  set σ : ℝ := Real.sqrt v
  set C : ℝ := M * stdGaussianDeriv3L1 / (6 * σ ^ 3)
  have hC_nn : 0 ≤ C := by
    have : 0 < σ := Real.sqrt_pos.mpr hv
    have := stdGaussianDeriv3L1_nonneg
    positivity
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  set a₁' := -(1 / σ) * ∫ u : ℝ, g (x₀ + σ * u) * (-u * stdGaussianPDF u)
  set a₂' := (1 / (2 * v)) * ∫ u : ℝ, g (x₀ + σ * u) * ((u ^ 2 - 1) * stdGaussianPDF u)
  set K : ℝ := |a₁'| + |a₂'| + C + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min one_pos (div_pos hε hK_pos), fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  set h : ℝ := x - x₀
  have hh1 : |h| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hh2 : |h| < ε / K := lt_of_lt_of_le hx (min_le_right _ _)
  have htay := gaussianSmooth_taylor3_bound hg_cont hM hg_bdd hv x₀ h
  have hx_eq : x₀ + h = x := by simp [h]
  rw [hx_eq] at htay
  have htri : |gaussianSmooth v g x - gaussianSmooth v g x₀| ≤
      |gaussianSmooth v g x - (gaussianSmooth v g x₀ + a₁' * h + a₂' * h ^ 2)| +
      |a₁' * h + a₂' * h ^ 2| := by
    have : gaussianSmooth v g x - gaussianSmooth v g x₀ =
        (gaussianSmooth v g x - (gaussianSmooth v g x₀ + a₁' * h + a₂' * h ^ 2)) +
        (a₁' * h + a₂' * h ^ 2) := by ring
    rw [this]; exact abs_add_le _ _
  have hpow2 : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h]
  have hpow3 : |h| ^ 3 ≤ |h| := by nlinarith [abs_nonneg h, sq_nonneg |h|]
  have hmid : |a₁' * h + a₂' * h ^ 2| ≤ (|a₁'| + |a₂'|) * |h| := by
    calc |a₁' * h + a₂' * h ^ 2| ≤ |a₁' * h| + |a₂' * h ^ 2| := abs_add_le _ _
      _ = |a₁'| * |h| + |a₂'| * |h| ^ 2 := by rw [abs_mul a₁' h, abs_mul a₂' (h ^ 2), abs_pow]
      _ ≤ |a₁'| * |h| + |a₂'| * |h| := by nlinarith [abs_nonneg a₂']
      _ = (|a₁'| + |a₂'|) * |h| := by ring
  have hbound : |gaussianSmooth v g x - gaussianSmooth v g x₀| ≤ K * |h| := by
    have hC_le : C * |h| ^ 3 ≤ C * |h| := mul_le_mul_of_nonneg_left hpow3 hC_nn
    have hK_def : K * |h| = (|a₁'| + |a₂'|) * |h| + C * |h| + |h| := by simp only [K]; ring
    linarith [abs_nonneg h]
  calc |gaussianSmooth v g x - gaussianSmooth v g x₀|
      ≤ K * |h| := hbound
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hh2 hK_pos
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- `stepOp` preserves Lipschitz continuity and uniform bounds. -/
theorem stepOp_lipschitz {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX_meas : Measurable X) (s : ℝ)
    {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf_lip : ∀ x y, |f x - f y| ≤ L * |x - y|)
    {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    (∀ w₁ w₂, |stepOp μ X s f w₁ - stepOp μ X s f w₂| ≤ L * |w₁ - w₂|) ∧
    (∀ w, |stepOp μ X s f w| ≤ M) := by
  have hf_cont : Continuous f := by
    refine Metric.continuous_iff.mpr fun x ε hε => ?_
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |f y - f x| ≤ L * |y - x| := hf_lip y x
      _ ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hint : ∀ w, Integrable (fun x => f (w + s * X x)) μ := fun w =>
    Integrable.of_bound
      (hf_cont.measurable.comp (measurable_const.add (measurable_const.mul hX_meas))).aestronglyMeasurable
      M (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf_bdd _)
  constructor
  · intro w₁ w₂
    unfold stepOp
    rw [← integral_sub (hint w₁) (hint w₂)]
    calc
      |∫ x, (f (w₁ + s * X x) - f (w₂ + s * X x)) ∂μ|
          ≤ ∫ x, |f (w₁ + s * X x) - f (w₂ + s * X x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (L * |w₁ - w₂|) ∂μ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            have h := hf_lip (w₁ + s * X x) (w₂ + s * X x)
            simpa [add_sub_add_right_eq_sub] using h
      _ = L * |w₁ - w₂| := by rw [integral_const, probReal_univ, one_smul]
  · intro w
    unfold stepOp
    calc
      |∫ x, f (w + s * X x) ∂μ|
          ≤ ∫ x, |f (w + s * X x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x, M ∂μ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
              (integrable_const M) (Filter.Eventually.of_forall fun x => hf_bdd _)
      _ = M := by rw [integral_const, probReal_univ, one_smul]

theorem gaussianSmooth_lipschitz {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y|)
    {M : ℝ} (hg_bdd : ∀ x, |g x| ≤ M) (v : ℝ) :
    ∀ w₁ w₂, |gaussianSmooth v g w₁ - gaussianSmooth v g w₂| ≤ L * |w₁ - w₂| := by
  have hg_cont : Continuous g := by
    refine Metric.continuous_iff.mpr fun x ε hε => ?_
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |g y - g x| ≤ L * |y - x| := hg_lip y x
      _ ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hint : ∀ w, Integrable (fun z : ℝ => g (w + Real.sqrt v * z) * stdGaussianPDF z) volume := by
    intro w
    refine (integrable_stdGaussianPDF.const_mul M).mono'
      (by exact ((hg_cont.comp (by fun_prop)).mul continuous_stdGaussianPDF).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
    exact mul_le_mul_of_nonneg_right (hg_bdd _) (stdGaussianPDF_pos z).le
  intro w₁ w₂
  unfold gaussianSmooth
  rw [← integral_sub (hint w₁) (hint w₂)]
  have hpt : ∀ z : ℝ,
      g (w₁ + Real.sqrt v * z) * stdGaussianPDF z - g (w₂ + Real.sqrt v * z) * stdGaussianPDF z =
      (g (w₁ + Real.sqrt v * z) - g (w₂ + Real.sqrt v * z)) * stdGaussianPDF z := fun z => by ring
  simp_rw [hpt]
  calc
    |∫ z : ℝ, (g (w₁ + Real.sqrt v * z) - g (w₂ + Real.sqrt v * z)) * stdGaussianPDF z|
        ≤ ∫ z : ℝ, |(g (w₁ + Real.sqrt v * z) - g (w₂ + Real.sqrt v * z)) * stdGaussianPDF z| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ, (L * |w₁ - w₂|) * stdGaussianPDF z := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
            (integrable_stdGaussianPDF.const_mul _) (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
          refine mul_le_mul_of_nonneg_right ?_ (stdGaussianPDF_pos z).le
          simpa [add_sub_add_right_eq_sub] using hg_lip (w₁ + Real.sqrt v * z) (w₂ + Real.sqrt v * z)
    _ = L * |w₁ - w₂| := by rw [integral_const_mul, integral_stdGaussianPDF, mul_one]

/-- Telescoping Lindeberg bound for `m` i.i.d. steps on `gaussianSmooth v₀ g`. -/
theorem abs_stepOp_iterate_sub_gaussianSmooth_le {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX_meas : Measurable X) {B : ℝ} (hB : 0 ≤ B) (hX_bdd : ∀ x, |X x| ≤ B)
    (hX_mean : ∫ x, X x ∂μ = 0) (hX_var : ∫ x, (X x) ^ 2 ∂μ = 1)
    {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y|)
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {s : ℝ} (hs : 0 < s) (m : ℕ) (w : ℝ) :
    |(stepOp μ X s)^[m] (gaussianSmooth v₀ g) w - gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g w| ≤
      (m : ℝ) * ((M * stdGaussianDeriv3L1 / (6 * (Real.sqrt v₀) ^ 3)) * s ^ 3 *
        (B ^ 3 + ∫ z : ℝ, |z| ^ 3 * stdGaussianPDF z)) := by
  have hg_cont : Continuous g := by
    refine Metric.continuous_iff.mpr fun x ε hε => ?_
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |g y - g x| ≤ L * |y - x| := hg_lip y x
      _ ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hiter_lip_bdd : ∀ k : ℕ,
      (∀ w₁ w₂, |(stepOp μ X s)^[k] (gaussianSmooth v₀ g) w₁ -
        (stepOp μ X s)^[k] (gaussianSmooth v₀ g) w₂| ≤ L * |w₁ - w₂|) ∧
      (∀ w, |(stepOp μ X s)^[k] (gaussianSmooth v₀ g) w| ≤ M) := by
    intro k
    induction k with
    | zero => exact ⟨gaussianSmooth_lipschitz hL hg_lip hg_bdd v₀, abs_gaussianSmooth_le hg_bdd v₀⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact stepOp_lipschitz hX_meas s hL ih.1 ih.2
  set E : ℝ := (M * stdGaussianDeriv3L1 / (6 * (Real.sqrt v₀) ^ 3)) * s ^ 3 *
      (B ^ 3 + ∫ z : ℝ, |z| ^ 3 * stdGaussianPDF z)
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hv_m : 0 < v₀ + (m : ℝ) * s ^ 2 := by positivity
    have hcont_m : Continuous ((stepOp μ X s)^[m] (gaussianSmooth v₀ g)) := by
      refine Metric.continuous_iff.mpr fun x ε hε => ?_
      refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      calc |(stepOp μ X s)^[m] (gaussianSmooth v₀ g) y -
            (stepOp μ X s)^[m] (gaussianSmooth v₀ g) x|
          ≤ L * |y - x| := (hiter_lip_bdd m).1 y x
        _ ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hcont_G : Continuous (gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g) :=
      continuous_gaussianSmooth hg_cont hM hg_bdd hv_m
    have hint1 : Integrable (fun x => (stepOp μ X s)^[m] (gaussianSmooth v₀ g) (w + s * X x)) μ :=
      Integrable.of_bound
        (hcont_m.measurable.comp (measurable_const.add (measurable_const.mul hX_meas))).aestronglyMeasurable
        M (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact (hiter_lip_bdd m).2 _)
    have hint2 : Integrable (fun x => gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g (w + s * X x)) μ :=
      Integrable.of_bound
        (hcont_G.measurable.comp (measurable_const.add (measurable_const.mul hX_meas))).aestronglyMeasurable
        M (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact abs_gaussianSmooth_le hg_bdd _ _)
    have hstep1 : |stepOp μ X s ((stepOp μ X s)^[m] (gaussianSmooth v₀ g)) w -
        stepOp μ X s (gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g) w| ≤ (m : ℝ) * E := by
      change |(∫ x, (stepOp μ X s)^[m] (gaussianSmooth v₀ g) (w + s * X x) ∂μ) -
        (∫ x, gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g (w + s * X x) ∂μ)| ≤ (m : ℝ) * E
      rw [← integral_sub hint1 hint2]
      calc
        |∫ x, ((stepOp μ X s)^[m] (gaussianSmooth v₀ g) (w + s * X x) -
            gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g (w + s * X x)) ∂μ|
            ≤ ∫ x, |(stepOp μ X s)^[m] (gaussianSmooth v₀ g) (w + s * X x) -
                gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g (w + s * X x)| ∂μ :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _x, ((m : ℝ) * E) ∂μ :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun x => ih (w + s * X x))
        _ = (m : ℝ) * E := by rw [integral_const, probReal_univ, one_smul]
    have hstep2 : |stepOp μ X s (gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g) w -
        gaussianSmooth (v₀ + ((m + 1 : ℕ) : ℝ) * s ^ 2) g w| ≤ E := by
      have harg : v₀ + ((m + 1 : ℕ) : ℝ) * s ^ 2 = (v₀ + (m : ℝ) * s ^ 2) + s ^ 2 := by
        push_cast; ring
      rw [harg]
      have h1 := abs_stepOp_sub_gaussianSmooth_le hX_meas hX_bdd hX_mean hX_var
        hg_cont hM hg_bdd hv_m hs w
      have hsqrt_le : Real.sqrt v₀ ≤ Real.sqrt (v₀ + (m : ℝ) * s ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
      have hpow_le : (Real.sqrt v₀) ^ 3 ≤ (Real.sqrt (v₀ + (m : ℝ) * s ^ 2)) ^ 3 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
      have hdiv_le : M * stdGaussianDeriv3L1 / (6 * (Real.sqrt (v₀ + (m : ℝ) * s ^ 2)) ^ 3) ≤
          M * stdGaussianDeriv3L1 / (6 * (Real.sqrt v₀) ^ 3) := by
        refine div_le_div_of_nonneg_left (mul_nonneg hM stdGaussianDeriv3L1_nonneg)
          (by have := Real.sqrt_pos.mpr hv₀; positivity) (by linarith)
      have htail_nn : 0 ≤ B ^ 3 + ∫ z : ℝ, |z| ^ 3 * stdGaussianPDF z := by
        have hint_nn : 0 ≤ ∫ z : ℝ, |z| ^ 3 * stdGaussianPDF z :=
          integral_nonneg fun z => mul_nonneg (pow_nonneg (abs_nonneg z) 3) (stdGaussianPDF_pos z).le
        positivity
      exact le_trans h1
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hs.le 3)) htail_nn)
    have htri : |stepOp μ X s ((stepOp μ X s)^[m] (gaussianSmooth v₀ g)) w -
        gaussianSmooth (v₀ + ((m + 1 : ℕ) : ℝ) * s ^ 2) g w| ≤
        |stepOp μ X s ((stepOp μ X s)^[m] (gaussianSmooth v₀ g)) w -
          stepOp μ X s (gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g) w| +
        |stepOp μ X s (gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g) w -
          gaussianSmooth (v₀ + ((m + 1 : ℕ) : ℝ) * s ^ 2) g w| := by
      have : stepOp μ X s ((stepOp μ X s)^[m] (gaussianSmooth v₀ g)) w -
          gaussianSmooth (v₀ + ((m + 1 : ℕ) : ℝ) * s ^ 2) g w =
          (stepOp μ X s ((stepOp μ X s)^[m] (gaussianSmooth v₀ g)) w -
            stepOp μ X s (gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g) w) +
          (stepOp μ X s (gaussianSmooth (v₀ + (m : ℝ) * s ^ 2) g) w -
            gaussianSmooth (v₀ + ((m + 1 : ℕ) : ℝ) * s ^ 2) g w) := by ring
      rw [this]; exact abs_add_le _ _
    have hcast : ((m + 1 : ℕ) : ℝ) * E = (m : ℝ) * E + E := by push_cast; ring
    linarith

/-- **Lindeberg Central Limit Theorem for bounded Lipschitz observables**:
if `X` is bounded, measurable, mean-zero, and unit-variance under `μ`, and `g : ℝ → ℝ` is bounded
and Lipschitz, then
`∫ θ : Fin n → α, g ((∑ j, X (θ j)) / √n) ∂(Measure.pi (fun _ => μ)) → ∫ z, g z * φ(z) dz`. -/
theorem lindeberg_tendsto_expect_lipschitz {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX_meas : Measurable X) {B : ℝ} (hB : 0 ≤ B) (hX_bdd : ∀ x, |X x| ≤ B)
    (hX_mean : ∫ x, X x ∂μ = 0) (hX_var : ∫ x, (X x) ^ 2 ∂μ = 1)
    {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y|)
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M) :
    Tendsto
      (fun n : ℕ => ∫ θ : Fin n → α,
        g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)) ∂(Measure.pi (fun _ : Fin n => μ)))
      atTop (𝓝 (∫ z : ℝ, g z * stdGaussianPDF z)) := by
  have hg_cont : Continuous g := by
    refine Metric.continuous_iff.mpr fun x ε hε => ?_
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |g y - g x| ≤ L * |y - x| := hg_lip y x
      _ ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  set m₁ : ℝ := ∫ z : ℝ, |z| * stdGaussianPDF z
  have hm₁_nn : 0 ≤ m₁ :=
    integral_nonneg fun z => mul_nonneg (abs_nonneg z) (stdGaussianPDF_pos z).le
  set m₃ : ℝ := ∫ z : ℝ, |z| ^ 3 * stdGaussianPDF z
  have hm₃_nn : 0 ≤ m₃ :=
    integral_nonneg fun z => mul_nonneg (pow_nonneg (abs_nonneg z) 3) (stdGaussianPDF_pos z).le
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  -- Choose `δ > 0` small enough that `2 * L * δ * m₁ < ε / 2`
  set δ : ℝ := ε / (4 * (L * m₁ + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hδ_bound : 2 * L * δ * m₁ < ε / 2 := by
    have h1 : 2 * L * δ * m₁ = (ε / 2) * (L * m₁ / (L * m₁ + 1)) := by
      simp only [δ]; field_simp [(by positivity : 0 < L * m₁ + 1).ne']; ring
    rw [h1]
    have hfrac : L * m₁ / (L * m₁ + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  -- Choose `N` large enough that `C_δ / √N < ε / 2`
  set Cδ : ℝ := (M * stdGaussianDeriv3L1 / (6 * δ ^ 3)) * (B ^ 3 + m₃)
  have hCδ_nn : 0 ≤ Cδ := by
    have := stdGaussianDeriv3L1_nonneg
    positivity
  have hsqrt_tend : Tendsto (fun n : ℕ => Cδ / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hinv.const_mul Cδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hsqrt_tend.eventually (Iio_mem_nhds (half_pos hε))).and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hCδ_lt, hn1⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set s : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hsqn_pos
  have hns2 : (n : ℝ) * s ^ 2 = 1 := by
    simp only [s, inv_pow, Real.sq_sqrt hn_pos.le]
    exact mul_inv_cancel₀ hn_pos.ne'
  -- Step 1: `|E[g(S_n)] - E[G_{δ²} g(S_n)]| ≤ L * δ * m₁`
  have hG_cont : Continuous (gaussianSmooth (δ ^ 2) g) :=
    continuous_gaussianSmooth hg_cont hM hg_bdd (sq_pos_of_pos hδ_pos)
  have hmeas_sum : Measurable (fun θ : Fin n → α => (∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)) :=
    (Finset.measurable_sum Finset.univ fun j _ => hX_meas.comp (measurable_pi_apply j)).div_const _
  have hint_g : Integrable (fun θ : Fin n → α => g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)))
      (Measure.pi (fun _ : Fin n => μ)) :=
    Integrable.of_bound (hg_cont.measurable.comp hmeas_sum).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hg_bdd _)
  have hint_G : Integrable
      (fun θ : Fin n → α => gaussianSmooth (δ ^ 2) g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)))
      (Measure.pi (fun _ : Fin n => μ)) :=
    Integrable.of_bound (hG_cont.measurable.comp hmeas_sum).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs]; exact abs_gaussianSmooth_le hg_bdd _ _)
  have h1 : |(∫ θ : Fin n → α, g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))
        ∂(Measure.pi (fun _ : Fin n => μ))) -
      (∫ θ : Fin n → α, gaussianSmooth (δ ^ 2) g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))
        ∂(Measure.pi (fun _ : Fin n => μ)))| ≤ L * δ * m₁ := by
    rw [← integral_sub hint_g hint_G]
    calc
      |∫ θ : Fin n → α, (g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)) -
          gaussianSmooth (δ ^ 2) g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)))
          ∂(Measure.pi (fun _ : Fin n => μ))|
          ≤ ∫ θ : Fin n → α, |g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)) -
              gaussianSmooth (δ ^ 2) g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))|
              ∂(Measure.pi (fun _ : Fin n => μ)) := abs_integral_le_integral_abs
      _ ≤ ∫ _θ : Fin n → α, (L * δ * m₁) ∂(Measure.pi (fun _ : Fin n => μ)) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => abs_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [abs_sub_comm]
            have h := abs_gaussianSmooth_sub_le hg_lip hg_cont hg_bdd (δ ^ 2)
              ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))
            simpa [Real.sqrt_sq hδ_pos.le, m₁] using h
      _ = L * δ * m₁ := by
            rw [integral_const]
            have h1 : (Measure.pi (fun _ : Fin n => μ)).real Set.univ = 1 := probReal_univ
            rw [h1, one_smul]
  -- Step 2: `|E[G_{δ²} g(S_n)] - G_{δ² + 1} g(0)| ≤ C_δ / √n`
  have h2 : |(∫ θ : Fin n → α, gaussianSmooth (δ ^ 2) g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))
        ∂(Measure.pi (fun _ : Fin n => μ))) - gaussianSmooth (δ ^ 2 + 1) g 0| ≤
      Cδ / Real.sqrt (n : ℝ) := by
    have hiter := stepOp_iterate_eq_pi_integral (μ := μ) hX_meas s hG_cont
      (abs_gaussianSmooth_le hg_bdd (δ ^ 2)) n 0
    have harg_eq : (fun θ : Fin n → α =>
        gaussianSmooth (δ ^ 2) g (0 + s * ∑ j : Fin n, X (θ j))) =
        fun θ => gaussianSmooth (δ ^ 2) g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)) := by
      funext θ; congr 1; simp only [s, zero_add, div_eq_mul_inv, mul_comm]
    rw [harg_eq] at hiter
    rw [← hiter, ← hns2]
    have hlind := abs_stepOp_iterate_sub_gaussianSmooth_le hX_meas hB hX_bdd hX_mean hX_var
      hL hg_lip hM hg_bdd (sq_pos_of_pos hδ_pos) hs_pos n 0
    rw [Real.sqrt_sq hδ_pos.le] at hlind
    have hsimpl : (n : ℝ) * ((M * stdGaussianDeriv3L1 / (6 * δ ^ 3)) * s ^ 3 * (B ^ 3 + m₃)) =
        Cδ / Real.sqrt (n : ℝ) := by
      have hns3 : (n : ℝ) * s ^ 3 = (Real.sqrt (n : ℝ))⁻¹ := by
        simp only [s, inv_pow]
        have hpow3 : (Real.sqrt (n : ℝ)) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [pow_succ, Real.sq_sqrt hn_pos.le]
        rw [hpow3]
        field_simp [hn_pos.ne', hsqn_pos.ne']
      simp only [Cδ, div_eq_mul_inv]
      calc
        (n : ℝ) * (M * stdGaussianDeriv3L1 / (6 * δ ^ 3) * s ^ 3 * (B ^ 3 + m₃))
            = (M * stdGaussianDeriv3L1 / (6 * δ ^ 3) * (B ^ 3 + m₃)) * ((n : ℝ) * s ^ 3) := by ring
        _ = (M * stdGaussianDeriv3L1 / (6 * δ ^ 3) * (B ^ 3 + m₃)) * (Real.sqrt (n : ℝ))⁻¹ := by
              rw [hns3]
    rwa [hsimpl] at hlind
  -- Step 3: `|G_{δ² + 1} g(0) - ∫ g(z) φ(z) dz| ≤ L * δ * m₁`
  have h3 : |gaussianSmooth (δ ^ 2 + 1) g 0 - ∫ z : ℝ, g z * stdGaussianPDF z| ≤ L * δ * m₁ := by
    unfold gaussianSmooth
    have hint_a : Integrable (fun z : ℝ => g (0 + Real.sqrt (δ ^ 2 + 1) * z) * stdGaussianPDF z) volume := by
      refine (integrable_stdGaussianPDF.const_mul M).mono'
        (by exact ((hg_cont.comp (by fun_prop)).mul continuous_stdGaussianPDF).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
      exact mul_le_mul_of_nonneg_right (hg_bdd _) (stdGaussianPDF_pos z).le
    have hint_b : Integrable (fun z : ℝ => g z * stdGaussianPDF z) volume := by
      refine (integrable_stdGaussianPDF.const_mul M).mono'
        (by exact (hg_cont.mul continuous_stdGaussianPDF).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
      exact mul_le_mul_of_nonneg_right (hg_bdd _) (stdGaussianPDF_pos z).le
    rw [← integral_sub hint_a hint_b]
    have hpt : ∀ z : ℝ,
        g (0 + Real.sqrt (δ ^ 2 + 1) * z) * stdGaussianPDF z - g z * stdGaussianPDF z =
        (g (Real.sqrt (δ ^ 2 + 1) * z) - g z) * stdGaussianPDF z := fun z => by
      simp only [zero_add]; ring
    simp_rw [hpt]
    have hsqrt_diff : Real.sqrt (δ ^ 2 + 1) - 1 ≤ δ := by
      have hsq : δ ^ 2 + 1 ≤ (1 + δ) ^ 2 := by nlinarith [hδ_pos]
      have hle : Real.sqrt (δ ^ 2 + 1) ≤ 1 + δ := by
        calc Real.sqrt (δ ^ 2 + 1) ≤ Real.sqrt ((1 + δ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 1 + δ := Real.sqrt_sq (by linarith)
      linarith
    have hsqrt_ge : 1 ≤ Real.sqrt (δ ^ 2 + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (δ ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
    calc
      |∫ z : ℝ, (g (Real.sqrt (δ ^ 2 + 1) * z) - g z) * stdGaussianPDF z|
          ≤ ∫ z : ℝ, |(g (Real.sqrt (δ ^ 2 + 1) * z) - g z) * stdGaussianPDF z| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, (L * δ) * (|z| * stdGaussianPDF z) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
              (((integrable_abs_pow_mul_stdGaussianPDF 1).const_mul (L * δ)).congr
                (Filter.Eventually.of_forall fun z => by simp [pow_one]))
              (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
            have hl := hg_lip (Real.sqrt (δ ^ 2 + 1) * z) z
            have hdiff : Real.sqrt (δ ^ 2 + 1) * z - z = (Real.sqrt (δ ^ 2 + 1) - 1) * z := by ring
            rw [hdiff, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (δ ^ 2 + 1) - 1)] at hl
            have hle : L * ((Real.sqrt (δ ^ 2 + 1) - 1) * |z|) ≤ L * (δ * |z|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_diff (abs_nonneg z)) hL
            have hmul := mul_le_mul_of_nonneg_right (le_trans hl hle) (stdGaussianPDF_pos z).le
            linarith
      _ = L * δ * m₁ := by rw [integral_const_mul]
  -- Combine all 3 steps
  rw [Real.dist_eq]
  have htri : |(∫ θ : Fin n → α, g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))
        ∂(Measure.pi (fun _ : Fin n => μ))) - ∫ z : ℝ, g z * stdGaussianPDF z| ≤
      |(∫ θ : Fin n → α, g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))
          ∂(Measure.pi (fun _ : Fin n => μ))) -
        (∫ θ : Fin n → α, gaussianSmooth (δ ^ 2) g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))
          ∂(Measure.pi (fun _ : Fin n => μ)))| +
      |(∫ θ : Fin n → α, gaussianSmooth (δ ^ 2) g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))
          ∂(Measure.pi (fun _ : Fin n => μ))) - gaussianSmooth (δ ^ 2 + 1) g 0| +
      |gaussianSmooth (δ ^ 2 + 1) g 0 - ∫ z : ℝ, g z * stdGaussianPDF z| := by
    set A := ∫ θ : Fin n → α, g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))
        ∂(Measure.pi (fun _ : Fin n => μ))
    set B' := ∫ θ : Fin n → α, gaussianSmooth (δ ^ 2) g ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))
        ∂(Measure.pi (fun _ : Fin n => μ))
    set C' := gaussianSmooth (δ ^ 2 + 1) g 0
    set D := ∫ z : ℝ, g z * stdGaussianPDF z
    have hAB : |A - D| ≤ |A - B'| + |B' - D| := by
      have : A - D = (A - B') + (B' - D) := by ring
      rw [this]; exact abs_add_le _ _
    have hBD : |B' - D| ≤ |B' - C'| + |C' - D| := by
      have : B' - D = (B' - C') + (C' - D) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  linarith

end LindebergCLT

end SymmetricSpaceCutoff
