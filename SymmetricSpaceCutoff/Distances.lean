module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Continuous-Space Mixing Distances

Total variation distance, separation distance, and the standard `L²` (Cauchy–Schwarz) upper bound
for a probability density `ρ : α → ℝ` with respect to a reference probability measure `μ`.

These APIs are intentionally independent of manifolds or Lie groups so they instantiate directly on:
- rank-one spaces (`𝕋ⁿ`, `S^{n-1}`, projective spaces) in Phase 1, and
- Weyl integration measures on maximal tori of compact Lie groups in Phase 2.
-/

open MeasureTheory

public section

namespace SymmetricSpaceCutoff

variable {α : Type*} [MeasurableSpace α]

/-- A real-valued function `ρ` is a probability density with respect to `μ` if it is integrable,
non-negative everywhere, and integrates to `1`. -/
structure IsProbabilityDensity (μ : Measure α) (ρ : α → ℝ) : Prop where
  integrable : Integrable ρ μ
  nonneg : ∀ x, 0 ≤ ρ x
  integral_eq_one : ∫ x, ρ x ∂μ = 1

/-- Total variation distance between `ρ dμ` and `μ`: `(1 / 2) ∫ |ρ - 1| dμ`. -/
@[expose] noncomputable def tvDistance (μ : Measure α) (ρ : α → ℝ) : ℝ :=
  (1 / 2) * ∫ x, |ρ x - 1| ∂μ

/-- Separation distance between `ρ dμ` and `μ`: `1 - ⨅ x, ρ x`. -/
@[expose] noncomputable def sepDistance (ρ : α → ℝ) : ℝ :=
  1 - ⨅ x, ρ x

theorem tvDistance_nonneg (μ : Measure α) (ρ : α → ℝ) : 0 ≤ tvDistance μ ρ := by
  unfold tvDistance
  exact mul_nonneg (by norm_num) (integral_nonneg fun x => abs_nonneg _)

/-- `tvDistance μ ρ = ∫ max (ρ x - 1) 0 ∂μ` for any probability density `ρ`. -/
theorem tvDistance_eq_integral_posPart {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → ℝ}
    (hρ : IsProbabilityDensity μ ρ) :
    tvDistance μ ρ = ∫ x, max (ρ x - 1) 0 ∂μ := by
  have hint_sub : Integrable (fun x => ρ x - 1) μ := hρ.integrable.sub (integrable_const 1)
  have hzero : ∫ x, (ρ x - 1) ∂μ = 0 := by
    rw [integral_sub hρ.integrable (integrable_const 1), hρ.integral_eq_one,
      integral_const, probReal_univ, one_smul, sub_self]
  have hpt : ∀ x, |ρ x - 1| = 2 * max (ρ x - 1) 0 - (ρ x - 1) := by
    intro x
    rcases le_or_gt (ρ x - 1) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_pos h, max_eq_left h.le]; ring
  have hint_pos : Integrable (fun x => max (ρ x - 1) 0) μ := hint_sub.sup (integrable_const 0)
  unfold tvDistance
  calc
    (1 / 2) * ∫ x, |ρ x - 1| ∂μ
        = (1 / 2) * ∫ x, (2 * max (ρ x - 1) 0 - (ρ x - 1)) ∂μ := by simp_rw [hpt]
    _ = (1 / 2) * ((∫ x, 2 * max (ρ x - 1) 0 ∂μ) - ∫ x, (ρ x - 1) ∂μ) := by
          rw [integral_sub (hint_pos.const_mul 2) hint_sub]
    _ = (1 / 2) * (2 * ∫ x, max (ρ x - 1) 0 ∂μ) := by
          rw [hzero, sub_zero, integral_const_mul]
    _ = ∫ x, max (ρ x - 1) 0 ∂μ := by ring

/-- `tvDistance μ ρ = ∫ max (1 - ρ x) 0 ∂μ` for any probability density `ρ`. -/
theorem tvDistance_eq_integral_negPart {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → ℝ}
    (hρ : IsProbabilityDensity μ ρ) :
    tvDistance μ ρ = ∫ x, max (1 - ρ x) 0 ∂μ := by
  have hint_sub : Integrable (fun x => 1 - ρ x) μ := (integrable_const 1).sub hρ.integrable
  have hzero : ∫ x, (1 - ρ x) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) hρ.integrable, hρ.integral_eq_one,
      integral_const, probReal_univ, one_smul, sub_self]
  have hpt : ∀ x, |ρ x - 1| = 2 * max (1 - ρ x) 0 - (1 - ρ x) := by
    intro x
    rcases le_or_gt (1 - ρ x) 0 with h | h
    · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left h.le, abs_of_neg (by linarith)]; ring
  have hint_neg : Integrable (fun x => max (1 - ρ x) 0) μ := hint_sub.sup (integrable_const 0)
  unfold tvDistance
  calc
    (1 / 2) * ∫ x, |ρ x - 1| ∂μ
        = (1 / 2) * ∫ x, (2 * max (1 - ρ x) 0 - (1 - ρ x)) ∂μ := by simp_rw [hpt]
    _ = (1 / 2) * ((∫ x, 2 * max (1 - ρ x) 0 ∂μ) - ∫ x, (1 - ρ x) ∂μ) := by
          rw [integral_sub (hint_neg.const_mul 2) hint_sub]
    _ = (1 / 2) * (2 * ∫ x, max (1 - ρ x) 0 ∂μ) := by
          rw [hzero, sub_zero, integral_const_mul]
    _ = ∫ x, max (1 - ρ x) 0 ∂μ := by ring

/-- Total variation distance of any probability density is at most `1`. -/
theorem tvDistance_le_one {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → ℝ}
    (hρ : IsProbabilityDensity μ ρ) :
    tvDistance μ ρ ≤ 1 := by
  rw [tvDistance_eq_integral_negPart hρ]
  have hint_neg : Integrable (fun x => max (1 - ρ x) 0) μ :=
    ((integrable_const 1).sub hρ.integrable).sup (integrable_const 0)
  calc
    ∫ x, max (1 - ρ x) 0 ∂μ
        ≤ ∫ _x, (1 : ℝ) ∂μ := by
          refine integral_mono hint_neg (integrable_const 1) fun x => ?_
          exact max_le (by linarith [hρ.nonneg x]) (by norm_num)
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

omit [MeasurableSpace α] in
/-- `sepDistance ρ ≤ 1` whenever `ρ` is non-negative everywhere. -/
theorem sepDistance_le_one {ρ : α → ℝ} [Nonempty α] (hnn : ∀ x, 0 ≤ ρ x) :
    sepDistance ρ ≤ 1 := by
  unfold sepDistance
  have h : 0 ≤ ⨅ x, ρ x := le_ciInf hnn
  linarith

/-- `0 ≤ sepDistance ρ` for any probability density `ρ`. -/
theorem sepDistance_nonneg {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → ℝ}
    (hρ : IsProbabilityDensity μ ρ) :
    0 ≤ sepDistance ρ := by
  unfold sepDistance
  have hbdd : BddBelow (Set.range ρ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hρ.nonneg x⟩
  have hinf_le_one : ⨅ x, ρ x ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hpos : ∀ x, 0 < ρ x - 1 := fun x => by linarith [ciInf_le hbdd x]
    have hdiff_pos : 0 < ∫ x, (ρ x - 1) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le)
        (hρ.integrable.sub (integrable_const 1))]
      have hsupp : Function.support (fun x => ρ x - 1) = Set.univ := by
        ext x; exact iff_of_true (hpos x).ne' (Set.mem_univ x)
      rw [hsupp, measure_univ]
      exact zero_lt_one
    rw [integral_sub hρ.integrable (integrable_const 1), hρ.integral_eq_one,
      integral_const, probReal_univ, one_smul] at hdiff_pos
    linarith
  linarith

/-- Standard comparison between total variation and separation distance:
`d_TV(ρ dμ, μ) ≤ d_sep(ρ)`. -/
theorem tvDistance_le_sepDistance {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → ℝ}
    (hρ : IsProbabilityDensity μ ρ) :
    tvDistance μ ρ ≤ sepDistance ρ := by
  have hbdd : BddBelow (Set.range ρ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hρ.nonneg x⟩
  rw [tvDistance_eq_integral_negPart hρ]
  have hsep_nn : 0 ≤ sepDistance ρ := sepDistance_nonneg hρ
  unfold sepDistance at hsep_nn ⊢
  have hint_neg : Integrable (fun x => max (1 - ρ x) 0) μ :=
    ((integrable_const 1).sub hρ.integrable).sup (integrable_const 0)
  calc
    ∫ x, max (1 - ρ x) 0 ∂μ
        ≤ ∫ _x, (1 - ⨅ y, ρ y) ∂μ := by
          refine integral_mono hint_neg (integrable_const _) fun x => ?_
          exact max_le (by linarith [ciInf_le hbdd x]) hsep_nn
    _ = 1 - ⨅ y, ρ y := by rw [integral_const, probReal_univ, one_smul]

/-- Lower bound on total variation distance from any measurable test set `s`:
`|∫ x in s, (ρ x - 1) ∂μ| ≤ tvDistance μ ρ`. -/
theorem abs_integral_set_sub_one_le_tvDistance {μ : Measure α} [IsProbabilityMeasure μ]
    {ρ : α → ℝ} (hρ : IsProbabilityDensity μ ρ) {s : Set α} :
    |∫ x in s, (ρ x - 1) ∂μ| ≤ tvDistance μ ρ := by
  have hint_sub : Integrable (fun x => ρ x - 1) μ := hρ.integrable.sub (integrable_const 1)
  have hint_pos : Integrable (fun x => max (ρ x - 1) 0) μ := hint_sub.sup (integrable_const 0)
  have hint_neg : Integrable (fun x => max (1 - ρ x) 0) μ :=
    ((integrable_const 1).sub hρ.integrable).sup (integrable_const 0)
  rw [abs_le]
  constructor
  · rw [tvDistance_eq_integral_negPart hρ]
    have h1 : -(∫ x in s, (ρ x - 1) ∂μ) = ∫ x in s, (1 - ρ x) ∂μ := by
      rw [← integral_neg]; congr 1; ext x; ring
    have h2 : ∫ x in s, (1 - ρ x) ∂μ ≤ ∫ x in s, max (1 - ρ x) 0 ∂μ :=
      integral_mono ((integrable_const 1).sub hρ.integrable).integrableOn hint_neg.integrableOn
        fun x => le_max_left _ _
    have h3 : ∫ x in s, max (1 - ρ x) 0 ∂μ ≤ ∫ x, max (1 - ρ x) 0 ∂μ :=
      setIntegral_le_integral hint_neg (Filter.Eventually.of_forall fun x => le_max_right _ _)
    linarith
  · rw [tvDistance_eq_integral_posPart hρ]
    have h2 : ∫ x in s, (ρ x - 1) ∂μ ≤ ∫ x in s, max (ρ x - 1) 0 ∂μ :=
      integral_mono hint_sub.integrableOn hint_pos.integrableOn fun x => le_max_left _ _
    have h3 : ∫ x in s, max (ρ x - 1) 0 ∂μ ≤ ∫ x, max (ρ x - 1) 0 ∂μ :=
      setIntegral_le_integral hint_pos (Filter.Eventually.of_forall fun x => le_max_right _ _)
    linarith

/-- `L²` identity for a square-integrable probability density:
`∫ (ρ - 1)² dμ = (∫ ρ² dμ) - 1`. -/
theorem integral_sub_one_sq_eq {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → ℝ}
    (hρ : IsProbabilityDensity μ ρ)
    (hρ2 : Integrable (fun x => (ρ x) ^ 2) μ) :
    ∫ x, (ρ x - 1) ^ 2 ∂μ = (∫ x, (ρ x) ^ 2 ∂μ) - 1 := by
  have hexp : ∀ x, (ρ x - 1) ^ 2 = (ρ x) ^ 2 - 2 * ρ x + 1 := fun x => by ring
  calc
    ∫ x, (ρ x - 1) ^ 2 ∂μ
        = ∫ x, ((ρ x) ^ 2 - 2 * ρ x + 1) ∂μ := by simp_rw [hexp]
    _ = (∫ x, ((ρ x) ^ 2 - 2 * ρ x) ∂μ) + ∫ _x, (1 : ℝ) ∂μ := by
          exact integral_add (hρ2.sub (hρ.integrable.const_mul 2)) (integrable_const 1)
    _ = ((∫ x, (ρ x) ^ 2 ∂μ) - 2 * ∫ x, ρ x ∂μ) + 1 := by
          rw [integral_sub hρ2 (hρ.integrable.const_mul 2), integral_const_mul,
            integral_const, probReal_univ, one_smul]
    _ = (∫ x, (ρ x) ^ 2 ∂μ) - 1 := by rw [hρ.integral_eq_one]; ring

/-- Cauchy–Schwarz `L²` upper bound on total variation distance:
`4 * (tvDistance μ ρ)² ≤ ∫ (ρ - 1)² dμ`. -/
theorem four_mul_tvDistance_sq_le_l2 {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → ℝ}
    (hρ : IsProbabilityDensity μ ρ)
    (hρ2 : Integrable (fun x => (ρ x) ^ 2) μ) :
    4 * (tvDistance μ ρ) ^ 2 ≤ ∫ x, (ρ x - 1) ^ 2 ∂μ := by
  have hint_sub : Integrable (fun x => ρ x - 1) μ := hρ.integrable.sub (integrable_const 1)
  have hint_abs : Integrable (fun x => |ρ x - 1|) μ := hint_sub.abs
  have hint_sq : Integrable (fun x => (ρ x - 1) ^ 2) μ := by
    have : (fun x => (ρ x - 1) ^ 2) = fun x => (ρ x) ^ 2 - 2 * ρ x + 1 := funext fun x => by ring
    rw [this]
    exact (hρ2.sub (hρ.integrable.const_mul 2)).add (integrable_const 1)
  set m : ℝ := ∫ x, |ρ x - 1| ∂μ
  have hnonneg : 0 ≤ ∫ x, (|ρ x - 1| - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hvar : ∫ x, (|ρ x - 1| - m) ^ 2 ∂μ = (∫ x, (ρ x - 1) ^ 2 ∂μ) - m ^ 2 := by
    have hexp : ∀ x, (|ρ x - 1| - m) ^ 2 = (ρ x - 1) ^ 2 - 2 * m * |ρ x - 1| + m ^ 2 := by
      intro x
      have hsq : |ρ x - 1| ^ 2 = (ρ x - 1) ^ 2 := sq_abs (ρ x - 1)
      linarith [show (|ρ x - 1| - m) ^ 2 = |ρ x - 1| ^ 2 - 2 * m * |ρ x - 1| + m ^ 2 by ring]
    calc
      ∫ x, (|ρ x - 1| - m) ^ 2 ∂μ
          = ∫ x, ((ρ x - 1) ^ 2 - 2 * m * |ρ x - 1| + m ^ 2) ∂μ := by simp_rw [hexp]
      _ = (∫ x, ((ρ x - 1) ^ 2 - 2 * m * |ρ x - 1|) ∂μ) + ∫ _x, m ^ 2 ∂μ := by
            exact integral_add (hint_sq.sub (hint_abs.const_mul (2 * m))) (integrable_const (m ^ 2))
      _ = ((∫ x, (ρ x - 1) ^ 2 ∂μ) - (2 * m) * ∫ x, |ρ x - 1| ∂μ) + m ^ 2 := by
            rw [integral_sub hint_sq (hint_abs.const_mul (2 * m)), integral_const_mul,
              integral_const, probReal_univ, one_smul]
      _ = (∫ x, (ρ x - 1) ^ 2 ∂μ) - m ^ 2 := by change _ - 2 * m * m + m ^ 2 = _; ring
  have hmsq : m ^ 2 ≤ ∫ x, (ρ x - 1) ^ 2 ∂μ := by linarith
  have h4 : 4 * (tvDistance μ ρ) ^ 2 = m ^ 2 := by
    unfold tvDistance
    change 4 * ((1 / 2) * m) ^ 2 = m ^ 2
    ring
  linarith

/-- Square-root form of the `L²` upper bound on total variation distance:
`tvDistance μ ρ ≤ (1 / 2) * √((∫ ρ² dμ) - 1)`. -/
theorem tvDistance_le_half_sqrt_l2 {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → ℝ}
    (hρ : IsProbabilityDensity μ ρ)
    (hρ2 : Integrable (fun x => (ρ x) ^ 2) μ) :
    tvDistance μ ρ ≤ (1 / 2) * Real.sqrt ((∫ x, (ρ x) ^ 2 ∂μ) - 1) := by
  have h4 := four_mul_tvDistance_sq_le_l2 hρ hρ2
  rw [integral_sub_one_sq_eq hρ hρ2] at h4
  have htv_nn : 0 ≤ tvDistance μ ρ := tvDistance_nonneg μ ρ
  have hsq : (2 * tvDistance μ ρ) ^ 2 ≤ (∫ x, (ρ x) ^ 2 ∂μ) - 1 := by linarith
  have hle : 2 * tvDistance μ ρ ≤ Real.sqrt ((∫ x, (ρ x) ^ 2 ∂μ) - 1) :=
    (Real.le_sqrt (by linarith) (le_trans (sq_nonneg _) hsq)).mpr hsq
  linarith

end SymmetricSpaceCutoff
