module

public import SymmetricSpaceCutoff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Benchmark Cutoff Profiles

Concrete continuous cutoff profiles that arise in the literature cited in `ROADMAP.md`:

- `gumbelProfile c = 1 - exp(-exp(-c))`: Coulibaly-Pasquier (2026) separation cutoff profile for
  Brownian motion on spheres `S^{n-1}`, and Teyssier's Conjecture 5.3 for random transpositions.
- `gumbelProfileHalf c = 1 - exp(-exp(-c / 2))`: Coulibaly-Pasquier (2026) separation cutoff
  profile for projective spaces.
- `logisticProfile c = 1 / (1 + exp c)`: standard smooth sigmoid benchmark profile.
- `gaussianTVProfile α c = erf (α * exp (-c))`: Gaussian / normal-TV cutoff profile arising from
  `d_TV(N(0, 1), N(2√2 α e^{-c}, 1))` (e.g., hypercube, riffle shuffle, and flat torus `𝕋ⁿ`).
-/

open Filter Topology MeasureTheory

public section

namespace SymmetricSpaceCutoff

/-- Positive rescaling of the cutoff coordinate preserves `IsCutoffProfile`. -/
theorem IsCutoffProfile.comp_mul_pos {p : ℝ → ℝ} (hp : IsCutoffProfile p) {a : ℝ} (ha : 0 < a) :
    IsCutoffProfile (fun c => p (a * c)) where
  mem_Icc c := hp.mem_Icc (a * c)
  antitone _ _ hab := hp.antitone (mul_le_mul_of_nonneg_left hab ha.le)
  tendsto_atBot := hp.tendsto_atBot.comp (tendsto_id.const_mul_atBot ha)
  tendsto_atTop := hp.tendsto_atTop.comp (tendsto_id.const_mul_atTop ha)

/-- The complementary Gumbel CDF `c ↦ 1 - exp(-exp(-c))`. -/
@[expose] noncomputable def gumbelProfile (c : ℝ) : ℝ :=
  1 - Real.exp (-Real.exp (-c))

/-- The rescaled complementary Gumbel CDF `c ↦ 1 - exp(-exp(-c / 2))`. -/
@[expose] noncomputable def gumbelProfileHalf (c : ℝ) : ℝ :=
  1 - Real.exp (-Real.exp (-c / 2))

/-- The logistic cutoff profile `c ↦ 1 / (1 + exp c)`. -/
@[expose] noncomputable def logisticProfile (c : ℝ) : ℝ :=
  1 / (1 + Real.exp c)

theorem continuous_gumbelProfile : Continuous gumbelProfile := by
  unfold gumbelProfile
  fun_prop

theorem isCutoffProfile_gumbel : IsCutoffProfile gumbelProfile where
  mem_Icc c := by
    unfold gumbelProfile
    refine ⟨?_, ?_⟩
    · have : Real.exp (-Real.exp (-c)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [Real.exp_pos (-c)]
      linarith
    · linarith [Real.exp_pos (-Real.exp (-c))]
  antitone a b hab := by
    unfold gumbelProfile
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.exp (-a)) ≤ Real.exp (-Real.exp (-b)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  tendsto_atBot := by
    unfold gumbelProfile
    have h1 : Tendsto (fun c : ℝ => -c) atBot atTop := tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun c : ℝ => -Real.exp (-c)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp h1)
    have h3 : Tendsto (fun c : ℝ => Real.exp (-Real.exp (-c))) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  tendsto_atTop := by
    unfold gumbelProfile
    have h1 : Tendsto (fun c : ℝ => -c) atTop atBot := tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun c : ℝ => -Real.exp (-c)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
    have h3 : Tendsto (fun c : ℝ => Real.exp (-Real.exp (-c))) atTop (𝓝 1) := by
      have h := Real.continuous_exp.continuousAt.tendsto.comp h2
      simpa [Function.comp_def] using h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3

theorem continuous_gumbelProfileHalf : Continuous gumbelProfileHalf := by
  unfold gumbelProfileHalf
  fun_prop

theorem isCutoffProfile_gumbelHalf : IsCutoffProfile gumbelProfileHalf where
  mem_Icc c := by
    unfold gumbelProfileHalf
    refine ⟨?_, ?_⟩
    · have : Real.exp (-Real.exp (-c / 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [Real.exp_pos (-c / 2)]
      linarith
    · linarith [Real.exp_pos (-Real.exp (-c / 2))]
  antitone a b hab := by
    unfold gumbelProfileHalf
    have h1 : Real.exp (-b / 2) ≤ Real.exp (-a / 2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.exp (-a / 2)) ≤ Real.exp (-Real.exp (-b / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  tendsto_atBot := by
    unfold gumbelProfileHalf
    have h1 : Tendsto (fun c : ℝ => -c / 2) atBot atTop :=
      (tendsto_neg_atBot_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h2 : Tendsto (fun c : ℝ => -Real.exp (-c / 2)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp h1)
    have h3 : Tendsto (fun c : ℝ => Real.exp (-Real.exp (-c / 2))) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  tendsto_atTop := by
    unfold gumbelProfileHalf
    have h1 : Tendsto (fun c : ℝ => -c / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0 : ℝ) < 2))
    have h2 : Tendsto (fun c : ℝ => -Real.exp (-c / 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
    have h3 : Tendsto (fun c : ℝ => Real.exp (-Real.exp (-c / 2))) atTop (𝓝 1) := by
      have h := Real.continuous_exp.continuousAt.tendsto.comp h2
      simpa [Function.comp_def] using h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3

theorem continuous_logisticProfile : Continuous logisticProfile := by
  unfold logisticProfile
  refine continuous_const.div (continuous_const.add Real.continuous_exp) fun c => ?_
  linarith [Real.exp_pos c]

theorem isCutoffProfile_logistic : IsCutoffProfile logisticProfile where
  mem_Icc c := by
    unfold logisticProfile
    have hpos : 0 < 1 + Real.exp c := by linarith [Real.exp_pos c]
    refine ⟨div_nonneg zero_le_one hpos.le, ?_⟩
    rw [div_le_one hpos]
    linarith [Real.exp_pos c]
  antitone a b hab := by
    unfold logisticProfile
    have ha : 0 < 1 + Real.exp a := by linarith [Real.exp_pos a]
    have hle : 1 + Real.exp a ≤ 1 + Real.exp b := by linarith [Real.exp_le_exp.mpr hab]
    exact one_div_le_one_div_of_le ha hle
  tendsto_atBot := by
    unfold logisticProfile
    have hden : Tendsto (fun c : ℝ => 1 + Real.exp c) atBot (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_exp_atBot
    simpa [one_div] using hden.inv₀ one_ne_zero
  tendsto_atTop := by
    unfold logisticProfile
    have hden : Tendsto (fun c : ℝ => 1 + Real.exp c) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden

/-- The Gaussian error function `erf x = (2 / √π) ∫₀ˣ exp(-u²) du`. -/
@[expose] noncomputable def erf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2)

/-- The Gaussian / normal-TV cutoff profile `c ↦ erf (α * exp (-c))`. -/
@[expose] noncomputable def gaussianTVProfile (α c : ℝ) : ℝ :=
  erf (α * Real.exp (-c))

theorem erf_zero : erf 0 = 0 := by
  unfold erf
  simp

theorem continuous_erf : Continuous erf := by
  unfold erf
  have hcont : Continuous (fun u : ℝ => Real.exp (-u ^ 2)) := by fun_prop
  have hint : Continuous (fun x : ℝ => ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2)) :=
    intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0
  exact continuous_const.mul hint

theorem monotone_erf : Monotone erf := by
  intro a b hab
  unfold erf
  have hconst : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hconst
  have hcont : Continuous (fun u : ℝ => Real.exp (-u ^ 2)) := by fun_prop
  have hadd : (∫ u in (0 : ℝ)..a, Real.exp (-u ^ 2)) + (∫ u in a..b, Real.exp (-u ^ 2)) =
      ∫ u in (0 : ℝ)..b, Real.exp (-u ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 a)
      (hcont.intervalIntegrable a b)
  have hnn : 0 ≤ ∫ u in a..b, Real.exp (-u ^ 2) :=
    intervalIntegral.integral_nonneg hab fun u _ => (Real.exp_pos _).le
  linarith

theorem erf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erf x := by
  rw [← erf_zero]
  exact monotone_erf hx

theorem tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  unfold erf
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2)) (Set.Ioi 0) volume := by
    simpa [one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).integrableOn
  have hlim : Tendsto (fun x : ℝ => ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2)) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hval : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa [one_mul, div_one] using integral_gaussian_Ioi (1 : ℝ)
  rw [hval] at hlim
  have hmul := hlim.const_mul (2 / Real.sqrt Real.pi)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by field_simp [hpi]
  simpa [h1] using hmul

theorem erf_le_one (x : ℝ) : erf x ≤ 1 :=
  monotone_erf.ge_of_tendsto tendsto_erf_atTop x

theorem continuous_gaussianTVProfile (α : ℝ) : Continuous (gaussianTVProfile α) := by
  unfold gaussianTVProfile
  exact continuous_erf.comp (continuous_const.mul (Real.continuous_exp.comp continuous_neg))

theorem isCutoffProfile_gaussianTV {α : ℝ} (hα : 0 < α) :
    IsCutoffProfile (gaussianTVProfile α) where
  mem_Icc c := by
    unfold gaussianTVProfile
    exact ⟨erf_nonneg (mul_nonneg hα.le (Real.exp_pos (-c)).le), erf_le_one _⟩
  antitone a b hab := by
    unfold gaussianTVProfile
    exact monotone_erf (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hα.le)
  tendsto_atBot := by
    unfold gaussianTVProfile
    have h1 : Tendsto (fun c : ℝ => α * Real.exp (-c)) atBot atTop :=
      (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop hα
    exact tendsto_erf_atTop.comp h1
  tendsto_atTop := by
    unfold gaussianTVProfile
    have h1 : Tendsto (fun c : ℝ => α * Real.exp (-c)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul α
    have h2 := continuous_erf.continuousAt.tendsto.comp h1
    simpa [Function.comp_def, erf_zero] using h2

end SymmetricSpaceCutoff
