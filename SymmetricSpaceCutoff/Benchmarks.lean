module

public import SymmetricSpaceCutoff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Benchmark Cutoff Profiles

Concrete continuous cutoff profiles that arise in the literature cited in `ROADMAP.md`:

- `gumbelProfile c = 1 - exp(-exp(-c))`: Coulibaly-Pasquier (2026) separation cutoff profile for
  Brownian motion on spheres `S^{n-1}`, and Teyssier's Conjecture 5.3 for random transpositions.
- `gumbelProfileHalf c = 1 - exp(-exp(-c / 2))`: Coulibaly-Pasquier (2026) separation cutoff
  profile for projective spaces.
- `logisticProfile c = 1 / (1 + exp c)`: standard smooth sigmoid benchmark profile.
-/

open Filter Topology

public section

namespace SymmetricSpaceCutoff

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

end SymmetricSpaceCutoff
