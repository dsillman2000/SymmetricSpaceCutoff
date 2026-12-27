module

public import SymmetricSpaceCutoff.SphereCutoff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Exact Total Variation Cutoff Profile on the Unit Sphere `S^{n-1}`

Completes **Phase 1b** of `ROADMAP.md` by proving the exact total variation cutoff profile for
Brownian motion (generator `(1/2) Δ_{S^{n-1}}`) on the unit sphere `S^{n-1}` (`n ≥ 3`):

At `t_n = log n / (n - 1)` and `w_n = 1 / (n - 1)`,
`sphereTV n (t_n + c * w_n) → erf (exp (-c / 2) / (2 √2)) = gaussianTVProfile (1 / (2 √2)) (c / 2)`.
-/

open Filter Topology MeasureTheory BigOperators Polynomial

public section

namespace SymmetricSpaceCutoff

/-! ### 0. Elementary Helpers -/

private lemma polynomial_continuous (P : Polynomial ℝ) : Continuous (fun x : ℝ => P.eval x) :=
  continuous_iff_continuousAt.mpr fun x => (P.hasDerivAt x).continuousAt

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma tendsto_finset_prod_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.prod_insert ha]
    exact h1.mul h2

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma eval_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (z : ℝ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
  map_sum (Polynomial.evalRingHom z) f s

private lemma exists_poly_abs_bound (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |P.eval z| ≤ C * (1 + |z| ^ P.natDegree) := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc
    |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i|
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * z ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * |z| ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (1 + |z| ^ P.natDegree) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rcases le_or_gt |z| 1 with hz | hz
          · have h1 : |z| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg _) hz
            have h2 : 0 ≤ |z| ^ P.natDegree := pow_nonneg (abs_nonneg _) _
            linarith
          · have h1 : |z| ^ i ≤ |z| ^ P.natDegree := pow_le_pow_right₀ hz.le hi_le
            linarith
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (1 + |z| ^ P.natDegree) := by
          rw [Finset.sum_mul]

private lemma integrable_poly_mul_stdGaussianPDF (P : Polynomial ℝ) :
    Integrable (fun z : ℝ => P.eval z * stdGaussianPDF z) volume := by
  obtain ⟨C, hC, hbound⟩ := exists_poly_abs_bound P
  have hdom : Integrable (fun z : ℝ => C * (stdGaussianPDF z + |z| ^ P.natDegree * stdGaussianPDF z)) volume :=
    (integrable_stdGaussianPDF.add (integrable_abs_pow_mul_stdGaussianPDF P.natDegree)).const_mul C
  refine hdom.mono' ((polynomial_continuous P).mul continuous_stdGaussianPDF).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
  have h1 := mul_le_mul_of_nonneg_right (hbound z) (stdGaussianPDF_pos z).le
  linarith

private lemma tendsto_abs_pow_mul_stdGaussianPDF_atTop (k : ℕ) :
    Tendsto (fun z : ℝ => |z| ^ k * stdGaussianPDF z) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hsq : Tendsto (fun z : ℝ => z ^ 2 / 2) atTop atTop := by
    have hpow : Tendsto (fun z : ℝ => z ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    simpa [div_eq_mul_inv] using hpow.atTop_mul_const (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hdom : Tendsto (fun z : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ * 2 ^ k) *
      ((z ^ 2 / 2) ^ k * Real.exp (-(z ^ 2 / 2)))) atTop (𝓝 0) := by
    simpa using (h1.comp hsq).const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * 2 ^ k)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards with z
    exact mul_nonneg (pow_nonneg (abs_nonneg _) _) (stdGaussianPDF_pos z).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have habs : |z| = z := abs_of_nonneg (by linarith)
    have hzk : |z| ^ k ≤ (z ^ 2) ^ k := by
      rw [habs]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith) k
    have h2 : (z ^ 2) ^ k = 2 ^ k * (z ^ 2 / 2) ^ k := by
      rw [← mul_pow]; congr 1; ring
    unfold stdGaussianPDF
    have hexp : -(z ^ 2) / 2 = -(z ^ 2 / 2) := by ring
    rw [hexp]
    have hinv_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    calc
      |z| ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))
          ≤ (2 ^ k * (z ^ 2 / 2) ^ k) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) := by
            rw [← h2]
            exact mul_le_mul_of_nonneg_right hzk (mul_nonneg hinv_nn (Real.exp_pos _).le)
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * 2 ^ k) * ((z ^ 2 / 2) ^ k * Real.exp (-(z ^ 2 / 2))) := by ring

private lemma tendsto_poly_mul_stdGaussianPDF_atTop (P : Polynomial ℝ) :
    Tendsto (fun z : ℝ => P.eval z * stdGaussianPDF z) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_poly_abs_bound P
  have h0 : Tendsto (fun z : ℝ => stdGaussianPDF z) atTop (𝓝 0) := by
    simpa using tendsto_abs_pow_mul_stdGaussianPDF_atTop 0
  have hd : Tendsto (fun z : ℝ => |z| ^ P.natDegree * stdGaussianPDF z) atTop (𝓝 0) :=
    tendsto_abs_pow_mul_stdGaussianPDF_atTop P.natDegree
  have hdom : Tendsto (fun z : ℝ => C * (stdGaussianPDF z + |z| ^ P.natDegree * stdGaussianPDF z)) atTop (𝓝 0) := by
    simpa using (h0.add hd).const_mul C
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
  have h1 := mul_le_mul_of_nonneg_right (hbound z) (stdGaussianPDF_pos z).le
  linarith

private lemma tendsto_poly_mul_stdGaussianPDF_atBot (P : Polynomial ℝ) :
    Tendsto (fun z : ℝ => P.eval z * stdGaussianPDF z) atBot (𝓝 0) := by
  have h := (tendsto_poly_mul_stdGaussianPDF_atTop (P.comp (-Polynomial.X))).comp tendsto_neg_atBot_atTop
  refine h.congr fun z => ?_
  simp [Polynomial.eval_comp, stdGaussianPDF_neg]

/-- Cauchy–Schwarz `L¹ ≤ √(L²)` on any probability space:
`∫ |f| dμ ≤ √(∫ f² dμ)`. -/
private lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    ∫ x, |f x| ∂μ ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  set I := ∫ x, (f x) ^ 2 ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  set s := Real.sqrt I
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg I
  have hs_sq : s ^ 2 = I := Real.sq_sqrt hI_nn
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hI0 : I = 0 := by rw [← hs_sq, ← hs0]; ring
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ∫ x, |f x| ∂μ := by linarith
    set ε := (∫ x, |f x| ∂μ) / 2
    have hε : 0 < ε := half_pos hpos
    have hpt : ∀ x, |f x| ≤ ε + (f x) ^ 2 / (4 * ε) := by
      intro x
      have hsq : 0 ≤ (|f x| - 2 * ε) ^ 2 := sq_nonneg _
      have hdiv : 4 * ε * (ε + (f x) ^ 2 / (4 * ε) - |f x|) = (|f x| - 2 * ε) ^ 2 := by
        have hne : (4 * ε : ℝ) ≠ 0 := by linarith
        field_simp [hne]; rw [← sq_abs (f x)]; ring
      nlinarith
    have hint_rhs : Integrable (fun x => ε + (f x) ^ 2 / (4 * ε)) μ :=
      (integrable_const ε).add (hf2.div_const (4 * ε))
    have hle := integral_mono hf.abs hint_rhs hpt
    rw [integral_add (integrable_const ε) (hf2.div_const (4 * ε)),
      integral_const, probReal_univ, one_smul, integral_div] at hle
    change ∫ x, |f x| ∂μ ≤ ε + I / (4 * ε) at hle
    rw [hI0, zero_div, add_zero] at hle
    dsimp only [ε] at hle
    linarith
  · have hpt : ∀ x, |f x| ≤ s / 2 + (f x) ^ 2 / (2 * s) := by
      intro x
      have hsq : 0 ≤ (|f x| - s) ^ 2 := sq_nonneg _
      have hdiv : 2 * s * (s / 2 + (f x) ^ 2 / (2 * s) - |f x|) = (|f x| - s) ^ 2 := by
        have hne : (2 * s : ℝ) ≠ 0 := by linarith
        field_simp [hne]; rw [← sq_abs (f x)]; ring
      nlinarith
    have hint_rhs : Integrable (fun x => s / 2 + (f x) ^ 2 / (2 * s)) μ :=
      (integrable_const (s / 2)).add (hf2.div_const (2 * s))
    have hle := integral_mono hf.abs hint_rhs hpt
    rw [integral_add (integrable_const (s / 2)) (hf2.div_const (2 * s)),
      integral_const, probReal_univ, one_smul, integral_div] at hle
    have heq : s / 2 + I / (2 * s) = s := by
      rw [← hs_sq]
      field_simp [hs_pos.ne']
      ring
    linarith

/-! ### 1. Probabilists' Hermite Polynomials and Gaussian `L²` Approximation -/

/-- Probabilists' Hermite polynomials `He_k(X)` defined by the 3-term recurrence
`He_0 = 1`, `He_1 = X`, `He_{k+2} = X * He_{k+1} - (k + 1) * He_k`. -/
@[expose] noncomputable def hermiteHePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 => Polynomial.X * hermiteHePoly (k + 1) - Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteHePoly k

/-- Evaluation of the `k`-th probabilists' Hermite polynomial. -/
@[expose] noncomputable def hermiteHe (k : ℕ) (z : ℝ) : ℝ :=
  (hermiteHePoly k).eval z

theorem hermiteHe_zero (z : ℝ) : hermiteHe 0 z = 1 := by
  simp [hermiteHe, hermiteHePoly]

theorem hermiteHe_one (z : ℝ) : hermiteHe 1 z = z := by
  simp [hermiteHe, hermiteHePoly]

theorem hermiteHe_succ_succ (k : ℕ) (z : ℝ) :
    hermiteHe (k + 2) z = z * hermiteHe (k + 1) z - ((k + 1 : ℕ) : ℝ) * hermiteHe k z := by
  simp [hermiteHe, hermiteHePoly]

/-- Derivative identity `(He_{k+1})' = (k + 1) * He_k`. -/
theorem hermiteHePoly_deriv :
    ∀ k : ℕ, Polynomial.derivative (hermiteHePoly (k + 1)) =
      Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteHePoly k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      simp [hermiteHePoly]
    | 1 =>
      have h2 : hermiteHePoly (1 + 1) = Polynomial.X * Polynomial.X - Polynomial.C ((1 : ℕ) : ℝ) * 1 := rfl
      have h1 : hermiteHePoly 1 = Polynomial.X := rfl
      rw [h2, h1, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.derivative_C_mul, Polynomial.derivative_one, mul_zero, sub_zero]
      have hC2 : Polynomial.C ((1 + 1 : ℕ) : ℝ) = (2 : Polynomial ℝ) := by simp [map_ofNat]
      rw [hC2]
      ring
    | m + 2 =>
      change Polynomial.derivative
          (Polynomial.X * hermiteHePoly (m + 2) -
            Polynomial.C ((m + 2 : ℕ) : ℝ) * hermiteHePoly (m + 1)) =
        Polynomial.C ((m + 3 : ℕ) : ℝ) * hermiteHePoly (m + 2)
      rw [map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.derivative_C_mul, ih (m + 1) (by omega), ih m (by omega)]
      have hrec : hermiteHePoly (m + 2) =
          Polynomial.X * hermiteHePoly (m + 1) -
            Polynomial.C ((m + 1 : ℕ) : ℝ) * hermiteHePoly m := rfl
      rw [hrec]
      have hC1 : Polynomial.C ((m + 1 : ℕ) : ℝ) = (m : Polynomial ℝ) + 1 := by
        push_cast; simp [map_add, map_natCast]
      have hC2 : Polynomial.C ((m + 2 : ℕ) : ℝ) = (m : Polynomial ℝ) + 2 := by
        push_cast; simp [map_add, map_natCast, map_ofNat]
      have hC3 : Polynomial.C ((m + 3 : ℕ) : ℝ) = (m : Polynomial ℝ) + 3 := by
        push_cast; simp [map_add, map_natCast, map_ofNat]
      rw [hC1, hC2, hC3]
      ring

/-- Rodrigues / Gaussian derivative identity `(He_k(z) φ(z))' = -He_{k+1}(z) φ(z)`. -/
theorem hasDerivAt_hermiteHe_mul_stdGaussianPDF (k : ℕ) (z : ℝ) :
    HasDerivAt (fun x : ℝ => hermiteHe k x * stdGaussianPDF x)
      (-hermiteHe (k + 1) z * stdGaussianPDF z) z := by
  have hpoly : HasDerivAt (fun x : ℝ => hermiteHe k x)
      ((Polynomial.derivative (hermiteHePoly k)).eval z) z :=
    (hermiteHePoly k).hasDerivAt z
  have hprod := hpoly.mul (hasDerivAt_stdGaussianPDF z)
  convert hprod using 1
  cases k with
  | zero =>
    simp [hermiteHe, hermiteHePoly]
  | succ m =>
    rw [hermiteHePoly_deriv m, Polynomial.eval_mul, Polynomial.eval_C]
    have hrec := hermiteHe_succ_succ m z
    change -hermiteHe (m + 2) z * stdGaussianPDF z =
      ((m + 1 : ℕ) : ℝ) * hermiteHe m z * stdGaussianPDF z +
        hermiteHe (m + 1) z * (-z * stdGaussianPDF z)
    rw [hrec]; ring

/-- Gaussian integration by parts against `He_{k+1}` for any polynomial `P`:
`∫ P(z) He_{k+1}(z) φ(z) dz = ∫ P'(z) He_k(z) φ(z) dz`. -/
theorem integral_poly_mul_hermiteHe_succ (P : Polynomial ℝ) (k : ℕ) :
    ∫ z : ℝ, P.eval z * hermiteHe (k + 1) z * stdGaussianPDF z =
      ∫ z : ℝ, (Polynomial.derivative P).eval z * hermiteHe k z * stdGaussianPDF z := by
  have hderiv : ∀ z : ℝ, HasDerivAt
      (fun x : ℝ => P.eval x * (hermiteHe k x * stdGaussianPDF x))
      ((Polynomial.derivative P).eval z * hermiteHe k z * stdGaussianPDF z -
        P.eval z * hermiteHe (k + 1) z * stdGaussianPDF z) z := by
    intro z
    have h := (P.hasDerivAt z).mul (hasDerivAt_hermiteHe_mul_stdGaussianPDF k z)
    convert h using 1
    ring
  have hint1 : Integrable (fun z : ℝ => (Polynomial.derivative P).eval z * hermiteHe k z * stdGaussianPDF z) volume := by
    simpa [hermiteHe, Polynomial.eval_mul] using
      integrable_poly_mul_stdGaussianPDF (Polynomial.derivative P * hermiteHePoly k)
  have hint2 : Integrable (fun z : ℝ => P.eval z * hermiteHe (k + 1) z * stdGaussianPDF z) volume := by
    simpa [hermiteHe, Polynomial.eval_mul] using
      integrable_poly_mul_stdGaussianPDF (P * hermiteHePoly (k + 1))
  have htend_top : Tendsto (fun z : ℝ => P.eval z * (hermiteHe k z * stdGaussianPDF z)) atTop (𝓝 0) := by
    simpa [hermiteHe, Polynomial.eval_mul, mul_assoc] using
      tendsto_poly_mul_stdGaussianPDF_atTop (P * hermiteHePoly k)
  have htend_bot : Tendsto (fun z : ℝ => P.eval z * (hermiteHe k z * stdGaussianPDF z)) atBot (𝓝 0) := by
    simpa [hermiteHe, Polynomial.eval_mul, mul_assoc] using
      tendsto_poly_mul_stdGaussianPDF_atBot (P * hermiteHePoly k)
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2) htend_bot htend_top
  rw [sub_self, integral_sub hint1 hint2] at hzero
  linarith

/-- Orthogonality of probabilists' Hermite polynomials under the standard Gaussian measure:
`∫ He_j(z) He_k(z) φ(z) dz = k! * δ_{jk}`. -/
theorem integral_hermiteHe_mul_hermiteHe (j k : ℕ) :
    ∫ z : ℝ, hermiteHe j z * hermiteHe k z * stdGaussianPDF z =
      if j = k then (Nat.factorial k : ℝ) else 0 := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp [hermiteHe_zero, integral_stdGaussianPDF]
    | succ m =>
      have h := integral_poly_mul_hermiteHe_succ 1 m
      simp [hermiteHe_zero] at h ⊢
      exact h
  | succ j ih =>
    cases k with
    | zero =>
      have h := integral_poly_mul_hermiteHe_succ 1 j
      simp [hermiteHe_zero] at h ⊢
      simpa [mul_comm] using h
    | succ m =>
      have h := integral_poly_mul_hermiteHe_succ (hermiteHePoly (j + 1)) m
      rw [hermiteHePoly_deriv j] at h
      change ∫ z : ℝ, (hermiteHePoly (j + 1)).eval z * hermiteHe (m + 1) z * stdGaussianPDF z = _
      have heq : (fun z : ℝ => (Polynomial.C ((j + 1 : ℕ) : ℝ) * hermiteHePoly j).eval z *
          hermiteHe m z * stdGaussianPDF z) =
          fun z : ℝ => ((j + 1 : ℕ) : ℝ) * (hermiteHe j z * hermiteHe m z * stdGaussianPDF z) := by
        funext z
        simp only [hermiteHe, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      rw [h, heq, integral_const_mul, ih m]
      by_cases hjm : j = m
      · subst hjm
        simp [Nat.factorial_succ]
      · simp [hjm]

/-- Exponential moment of probabilists' Hermite polynomials:
`∫ He_k(z) exp(a z - a² / 2) φ(z) dz = a^k`. -/
theorem integral_hermiteHe_mul_exp (a : ℝ) (k : ℕ) :
    ∫ z : ℝ, hermiteHe k z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z = a ^ k := by
  have hshift : ∀ z : ℝ, Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z = stdGaussianPDF (z - a) := by
    intro z
    unfold stdGaussianPDF
    rw [← mul_assoc, mul_comm (Real.exp _) ((Real.sqrt _)⁻¹), mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint_shift : ∀ m : ℕ,
      Integrable (fun z : ℝ => hermiteHe m z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) volume := by
    intro m
    have hfun : (fun z : ℝ => hermiteHe m z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) =
        fun z : ℝ => (hermiteHePoly m).eval z * stdGaussianPDF (z - a) := by
      funext z; rw [mul_assoc, hshift z]; rfl
    rw [hfun]
    have hcomp : Integrable (fun u : ℝ => ((hermiteHePoly m).comp (Polynomial.X + Polynomial.C a)).eval u *
        stdGaussianPDF u) volume :=
      integrable_poly_mul_stdGaussianPDF _
    have htr := hcomp.comp_sub_right a
    refine htr.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [Polynomial.eval_comp, sub_add_cancel]
  induction k with
  | zero =>
    have hfun : (fun z : ℝ => hermiteHe 0 z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) =
        fun z : ℝ => stdGaussianPDF (z - a) := by
      funext z; rw [hermiteHe_zero, one_mul, hshift z]
    rw [hfun, integral_sub_right_eq_self, integral_stdGaussianPDF, pow_zero]
  | succ m ih =>
    have hderiv : ∀ z : ℝ, HasDerivAt
        (fun x : ℝ => Real.exp (a * x - a ^ 2 / 2) * (hermiteHe m x * stdGaussianPDF x))
        (a * (hermiteHe m z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) -
          hermiteHe (m + 1) z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) z := by
      intro z
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (a * x - a ^ 2 / 2))
          (Real.exp (a * z - a ^ 2 / 2) * a) z := by
        have hlin : HasDerivAt (fun x : ℝ => a * x - a ^ 2 / 2) a z := by
          simpa using ((hasDerivAt_id z).const_mul a).sub_const (a ^ 2 / 2)
        exact hlin.exp
      have h := hexp.mul (hasDerivAt_hermiteHe_mul_stdGaussianPDF m z)
      convert h using 1
      ring
    have htend_top : Tendsto
        (fun z : ℝ => Real.exp (a * z - a ^ 2 / 2) * (hermiteHe m z * stdGaussianPDF z)) atTop (𝓝 0) := by
      have h1 := (tendsto_poly_mul_stdGaussianPDF_atTop
        ((hermiteHePoly m).comp (Polynomial.X + Polynomial.C a))).comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -a)))
      refine h1.congr fun z => ?_
      simp only [Function.comp_def, id_eq, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, hermiteHe]
      rw [← sub_eq_add_neg, sub_add_cancel, ← hshift z]; ring
    have htend_bot : Tendsto
        (fun z : ℝ => Real.exp (a * z - a ^ 2 / 2) * (hermiteHe m z * stdGaussianPDF z)) atBot (𝓝 0) := by
      have h1 := (tendsto_poly_mul_stdGaussianPDF_atBot
        ((hermiteHePoly m).comp (Polynomial.X + Polynomial.C a))).comp
        (tendsto_id.atBot_add (tendsto_const_nhds (x := -a)))
      refine h1.congr fun z => ?_
      simp only [Function.comp_def, id_eq, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, hermiteHe]
      rw [← sub_eq_add_neg, sub_add_cancel, ← hshift z]; ring
    have hzero := integral_of_hasDerivAt_of_tendsto hderiv
      (((hint_shift m).const_mul a).sub (hint_shift (m + 1))) htend_bot htend_top
    rw [sub_self] at hzero
    have hsub_int : ∫ z : ℝ, (a * (hermiteHe m z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) -
        hermiteHe (m + 1) z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) =
        a * (∫ z : ℝ, hermiteHe m z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) -
        ∫ z : ℝ, hermiteHe (m + 1) z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z := by
      rw [integral_sub ((hint_shift m).const_mul a) (hint_shift (m + 1)), integral_const_mul]
    rw [hsub_int, ih] at hzero
    have heq : a * a ^ m = ∫ z : ℝ, hermiteHe (m + 1) z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z :=
      sub_eq_zero.mp hzero
    rw [pow_succ' a m]
    exact heq.symm

/-- `K`-mode Hermite partial sum approximating `exp(a z - a² / 2)`. -/
@[expose] noncomputable def hermitePartialSum (a : ℝ) (K : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (a ^ k / (Nat.factorial k : ℝ)) * hermiteHe k z

/-- Exact `L²(φ)` error of the `K`-mode Hermite partial sum:
`∫ (exp(a z - a² / 2) - H_K(z))² φ(z) dz = exp(a²) - ∑_{k < K} (a²)^k / k!`. -/
theorem integral_exp_sub_hermitePartialSum_sq (a : ℝ) (K : ℕ) :
    ∫ z : ℝ, (Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z) ^ 2 * stdGaussianPDF z =
      Real.exp (a ^ 2) - ∑ k ∈ Finset.range K, (a ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  have hshift2 : ∀ z : ℝ,
      (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * stdGaussianPDF z =
        Real.exp (a ^ 2) * stdGaussianPDF (z - 2 * a) := by
    intro z
    unfold stdGaussianPDF
    have hexp : (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * Real.exp (-z ^ 2 / 2) =
        Real.exp (a ^ 2) * Real.exp (-(z - 2 * a) ^ 2 / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    calc
      (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              ((Real.exp (a * z - a ^ 2 / 2)) ^ 2 * Real.exp (-z ^ 2 / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (a ^ 2) * Real.exp (-(z - 2 * a) ^ 2 / 2)) := by rw [hexp]
      _ = Real.exp (a ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z - 2 * a) ^ 2 / 2)) := by ring
  have hint_exp2 : Integrable (fun z : ℝ => (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * stdGaussianPDF z) volume := by
    have hfun : (fun z : ℝ => (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * stdGaussianPDF z) =
        fun z : ℝ => Real.exp (a ^ 2) * stdGaussianPDF (z - 2 * a) := funext hshift2
    rw [hfun]
    exact (integrable_stdGaussianPDF.comp_sub_right (2 * a)).const_mul _
  have hI_exp2 : ∫ z : ℝ, (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * stdGaussianPDF z = Real.exp (a ^ 2) := by
    have hfun : (fun z : ℝ => (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * stdGaussianPDF z) =
        fun z : ℝ => Real.exp (a ^ 2) * stdGaussianPDF (z - 2 * a) := funext hshift2
    rw [hfun, integral_const_mul, integral_sub_right_eq_self, integral_stdGaussianPDF, mul_one]
  -- Cross term
  have hint_cross_term : ∀ k : ℕ, Integrable (fun z : ℝ =>
      (a ^ k / (Nat.factorial k : ℝ)) *
        (hermiteHe k z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z)) volume := by
    intro k
    have hfun : (fun z : ℝ => hermiteHe k z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) =
        fun z : ℝ => (hermiteHePoly k).eval z * stdGaussianPDF (z - a) := by
      funext z
      unfold stdGaussianPDF
      rw [mul_assoc, ← mul_assoc (Real.exp _), mul_comm (Real.exp _) ((Real.sqrt _)⁻¹),
        mul_assoc, ← Real.exp_add]
      congr 3; ring
    have hint0 : Integrable (fun z : ℝ => hermiteHe k z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) volume := by
      rw [hfun]
      have hcomp := (integrable_poly_mul_stdGaussianPDF
        ((hermiteHePoly k).comp (Polynomial.X + Polynomial.C a))).comp_sub_right a
      refine hcomp.congr (Filter.Eventually.of_forall fun z => ?_)
      simp [Polynomial.eval_comp, sub_add_cancel]
    exact hint0.const_mul _
  have hint_cross : Integrable (fun z : ℝ =>
      Real.exp (a * z - a ^ 2 / 2) * hermitePartialSum a K z * stdGaussianPDF z) volume := by
    have hfun : (fun z : ℝ => Real.exp (a * z - a ^ 2 / 2) * hermitePartialSum a K z * stdGaussianPDF z) =
        fun z : ℝ => ∑ k ∈ Finset.range K,
          (a ^ k / (Nat.factorial k : ℝ)) *
            (hermiteHe k z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) := by
      funext z
      unfold hermitePartialSum
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfun]
    exact integrable_finset_sum_real _ fun k _ => hint_cross_term k
  have hI_cross : ∫ z : ℝ, Real.exp (a * z - a ^ 2 / 2) * hermitePartialSum a K z * stdGaussianPDF z =
      ∑ k ∈ Finset.range K, (a ^ 2) ^ k / (Nat.factorial k : ℝ) := by
    have hfun : (fun z : ℝ => Real.exp (a * z - a ^ 2 / 2) * hermitePartialSum a K z * stdGaussianPDF z) =
        fun z : ℝ => ∑ k ∈ Finset.range K,
          (a ^ k / (Nat.factorial k : ℝ)) *
            (hermiteHe k z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) := by
      funext z
      unfold hermitePartialSum
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfun, integral_finset_sum_real _ fun k _ => hint_cross_term k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_hermiteHe_mul_exp a k]
    rw [← pow_mul, mul_comm 2 k, pow_mul]
    ring
  -- Squared partial sum term
  have hpoly_H : ∃ P : Polynomial ℝ, ∀ z : ℝ, hermitePartialSum a K z = P.eval z := by
    refine ⟨∑ k ∈ Finset.range K, Polynomial.C (a ^ k / (Nat.factorial k : ℝ)) * hermiteHePoly k, fun z => ?_⟩
    unfold hermitePartialSum hermiteHe
    rw [eval_finset_sum_real]
    refine Finset.sum_congr rfl fun k _ => by simp
  obtain ⟨P, hP⟩ := hpoly_H
  have hint_H2 : Integrable (fun z : ℝ => (hermitePartialSum a K z) ^ 2 * stdGaussianPDF z) volume := by
    have hfun : (fun z : ℝ => (hermitePartialSum a K z) ^ 2 * stdGaussianPDF z) =
        fun z : ℝ => (P * P).eval z * stdGaussianPDF z := by
      funext z; rw [hP z, Polynomial.eval_mul, sq]
    rw [hfun]
    exact integrable_poly_mul_stdGaussianPDF (P * P)
  have hI_H2 : ∫ z : ℝ, (hermitePartialSum a K z) ^ 2 * stdGaussianPDF z =
      ∑ k ∈ Finset.range K, (a ^ 2) ^ k / (Nat.factorial k : ℝ) := by
    have hfun : (fun z : ℝ => (hermitePartialSum a K z) ^ 2 * stdGaussianPDF z) =
        fun z : ℝ => ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          ((a ^ j / (Nat.factorial j : ℝ)) * (a ^ k / (Nat.factorial k : ℝ))) *
            (hermiteHe j z * hermiteHe k z * stdGaussianPDF z) := by
      funext z
      unfold hermitePartialSum
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hint_jk : ∀ j k : ℕ, Integrable (fun z : ℝ =>
        ((a ^ j / (Nat.factorial j : ℝ)) * (a ^ k / (Nat.factorial k : ℝ))) *
          (hermiteHe j z * hermiteHe k z * stdGaussianPDF z)) volume := by
      intro j k
      have h0 : Integrable (fun z : ℝ => hermiteHe j z * hermiteHe k z * stdGaussianPDF z) volume := by
        simpa [hermiteHe, Polynomial.eval_mul] using
          integrable_poly_mul_stdGaussianPDF (hermiteHePoly j * hermiteHePoly k)
      exact h0.const_mul _
    rw [hfun, integral_finset_sum_real _ fun j _ => integrable_finset_sum_real _ fun k _ => hint_jk j k]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finset_sum_real _ fun k _ => hint_jk j k]
    have hinner : ∀ k ∈ Finset.range K,
        ∫ z : ℝ, ((a ^ j / (Nat.factorial j : ℝ)) * (a ^ k / (Nat.factorial k : ℝ))) *
          (hermiteHe j z * hermiteHe k z * stdGaussianPDF z) =
        if j = k then (a ^ 2) ^ j / (Nat.factorial j : ℝ) else 0 := by
      intro k _
      rw [integral_const_mul, integral_hermiteHe_mul_hermiteHe j k]
      by_cases hjk : j = k
      · subst hjk
        have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        simp only [↓reduceIte]
        rw [← pow_mul, mul_comm 2 j, pow_mul]
        field_simp [hfac]
      · simp [hjk]
    rw [Finset.sum_congr rfl hinner]
    simp [Finset.mem_range.mp hj]
  -- Expand `(exp - H_K)²`
  have hexpand : (fun z : ℝ => (Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z) ^ 2 * stdGaussianPDF z) =
      fun z : ℝ => ((Real.exp (a * z - a ^ 2 / 2)) ^ 2 * stdGaussianPDF z -
        2 * (Real.exp (a * z - a ^ 2 / 2) * hermitePartialSum a K z * stdGaussianPDF z)) +
        (hermitePartialSum a K z) ^ 2 * stdGaussianPDF z := by
    funext z; ring
  have h1 : Integrable (fun z : ℝ => (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * stdGaussianPDF z -
      2 * (Real.exp (a * z - a ^ 2 / 2) * hermitePartialSum a K z * stdGaussianPDF z)) volume :=
    hint_exp2.sub (hint_cross.const_mul 2)
  rw [hexpand, integral_add h1 hint_H2, integral_sub hint_exp2 (hint_cross.const_mul 2),
    integral_const_mul, hI_exp2, hI_cross, hI_H2]
  ring

/-- Exact `L¹(φ)` TV distance of `exp(σ z - σ² / 2)`:
`(1 / 2) * ∫ |exp(σ z - σ² / 2) - 1| φ(z) dz = erf (σ / (2 √2))`. -/
theorem stdGaussian_tv_exp {σ : ℝ} (hσ : 0 < σ) :
    (1 / 2 : ℝ) * ∫ z : ℝ, |Real.exp (σ * z - σ ^ 2 / 2) - 1| * stdGaussianPDF z =
      erf (σ / (2 * Real.sqrt 2)) := by
  have hshift : ∀ z : ℝ, Real.exp (σ * z - σ ^ 2 / 2) * stdGaussianPDF z = stdGaussianPDF (z - σ) := by
    intro z
    unfold stdGaussianPDF
    rw [← mul_assoc, mul_comm (Real.exp _) ((Real.sqrt _)⁻¹), mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint_exp : Integrable (fun z : ℝ => Real.exp (σ * z - σ ^ 2 / 2) * stdGaussianPDF z) volume := by
    have hfun : (fun z : ℝ => Real.exp (σ * z - σ ^ 2 / 2) * stdGaussianPDF z) =
        fun z : ℝ => stdGaussianPDF (z - σ) := funext hshift
    rw [hfun]
    exact integrable_stdGaussianPDF.comp_sub_right σ
  have hI_exp : ∫ z : ℝ, Real.exp (σ * z - σ ^ 2 / 2) * stdGaussianPDF z = 1 := by
    have hfun : (fun z : ℝ => Real.exp (σ * z - σ ^ 2 / 2) * stdGaussianPDF z) =
        fun z : ℝ => stdGaussianPDF (z - σ) := funext hshift
    rw [hfun, integral_sub_right_eq_self, integral_stdGaussianPDF]
  have hpt : ∀ z : ℝ, |Real.exp (σ * z - σ ^ 2 / 2) - 1| * stdGaussianPDF z =
      2 * (max (1 - Real.exp (σ * z - σ ^ 2 / 2)) 0 * stdGaussianPDF z) +
        (Real.exp (σ * z - σ ^ 2 / 2) * stdGaussianPDF z - stdGaussianPDF z) := by
    intro z
    rcases le_or_gt (Real.exp (σ * z - σ ^ 2 / 2)) 1 with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_pos (by linarith), max_eq_right (by linarith)]; ring
  have hint_max : Integrable (fun z : ℝ => max (1 - Real.exp (σ * z - σ ^ 2 / 2)) 0 * stdGaussianPDF z) volume := by
    refine integrable_stdGaussianPDF.mono'
      ((((continuous_const.sub (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const))).max
        continuous_const).mul continuous_stdGaussianPDF).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), abs_of_pos (stdGaussianPDF_pos z)]
    have h1 : max (1 - Real.exp (σ * z - σ ^ 2 / 2)) 0 ≤ 1 :=
      max_le (by linarith [Real.exp_pos (σ * z - σ ^ 2 / 2)]) zero_le_one
    simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (stdGaussianPDF_pos z).le
  have hsub_int : Integrable (fun z : ℝ => Real.exp (σ * z - σ ^ 2 / 2) * stdGaussianPDF z - stdGaussianPDF z) volume :=
    hint_exp.sub integrable_stdGaussianPDF
  rw [show (fun z : ℝ => |Real.exp (σ * z - σ ^ 2 / 2) - 1| * stdGaussianPDF z) =
      fun z : ℝ => 2 * (max (1 - Real.exp (σ * z - σ ^ 2 / 2)) 0 * stdGaussianPDF z) +
        (Real.exp (σ * z - σ ^ 2 / 2) * stdGaussianPDF z - stdGaussianPDF z) from funext hpt]
  rw [integral_add (hint_max.const_mul 2) hsub_int,
    integral_const_mul, integral_sub hint_exp integrable_stdGaussianPDF,
    hI_exp, integral_stdGaussianPDF, sub_self, add_zero,
    stdGaussian_expect_max_one_sub_exp hσ]
  ring

/-- Convergence of the `K`-mode Hermite TV integral to `erf (a / (2 √2))` as `K → ∞`. -/
theorem tendsto_hermitePartialSum_tv {a : ℝ} (ha : 0 < a) :
    Tendsto (fun K : ℕ => (1 / 2 : ℝ) * ∫ z : ℝ, |hermitePartialSum a K z - 1| * stdGaussianPDF z)
      atTop (𝓝 (erf (a / (2 * Real.sqrt 2)))) := by
  rw [← stdGaussian_tv_exp ha]
  have hsum := NormedSpace.expSeries_div_hasSum_exp (a ^ 2)
  rw [← Real.exp_eq_exp_ℝ] at hsum
  have htend_l2 : Tendsto
      (fun K : ℕ => Real.exp (a ^ 2) - ∑ k ∈ Finset.range K, (a ^ 2) ^ k / (Nat.factorial k : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (a ^ 2) ^ k / (Nat.factorial k : ℝ))
        atTop (𝓝 (Real.exp (a ^ 2))) := hsum.tendsto_sum_nat
    have h2 := (tendsto_const_nhds (x := Real.exp (a ^ 2))).sub h1
    rwa [sub_self] at h2
  have htend_sqrt : Tendsto
      (fun K : ℕ => (1 / 2 : ℝ) * Real.sqrt
        (Real.exp (a ^ 2) - ∑ k ∈ Finset.range K, (a ^ 2) ^ k / (Nat.factorial k : ℝ)))
      atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp htend_l2).const_mul (1 / 2 : ℝ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (htend_sqrt.eventually (Iio_mem_nhds hε))
  refine ⟨K0, fun K hK => ?_⟩
  rw [Real.dist_eq]
  have hshift : ∀ z : ℝ, Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z = stdGaussianPDF (z - a) := by
    intro z
    unfold stdGaussianPDF
    rw [← mul_assoc, mul_comm (Real.exp _) ((Real.sqrt _)⁻¹), mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint_exp : Integrable (fun z : ℝ => Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) volume := by
    have hfun : (fun z : ℝ => Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) =
        fun z : ℝ => stdGaussianPDF (z - a) := funext hshift
    rw [hfun]; exact integrable_stdGaussianPDF.comp_sub_right a
  have hint_H : Integrable (fun z : ℝ => |hermitePartialSum a K z - 1| * stdGaussianPDF z) volume := by
    have hpoly_H : ∃ P : Polynomial ℝ, ∀ z : ℝ, hermitePartialSum a K z - 1 = P.eval z := by
      refine ⟨(∑ k ∈ Finset.range K, Polynomial.C (a ^ k / (Nat.factorial k : ℝ)) * hermiteHePoly k) - 1, fun z => ?_⟩
      unfold hermitePartialSum hermiteHe
      rw [Polynomial.eval_sub, eval_finset_sum_real, Polynomial.eval_one]
      congr 1; refine Finset.sum_congr rfl fun k _ => by simp
    obtain ⟨P, hP⟩ := hpoly_H
    have hfun : (fun z : ℝ => |hermitePartialSum a K z - 1| * stdGaussianPDF z) =
        fun z : ℝ => |P.eval z * stdGaussianPDF z| := by
      funext z; rw [hP z, abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
    rw [hfun]
    exact (integrable_poly_mul_stdGaussianPDF P).abs
  have hint_E : Integrable (fun z : ℝ => |Real.exp (a * z - a ^ 2 / 2) - 1| * stdGaussianPDF z) volume := by
    have hfun : (fun z : ℝ => |Real.exp (a * z - a ^ 2 / 2) - 1| * stdGaussianPDF z) =
        fun z : ℝ => |Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z - stdGaussianPDF z| := by
      funext z
      rw [show Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z - stdGaussianPDF z =
          (Real.exp (a * z - a ^ 2 / 2) - 1) * stdGaussianPDF z by ring,
        abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
    rw [hfun]
    exact (hint_exp.sub integrable_stdGaussianPDF).abs
  have hint_diff : Integrable (fun z : ℝ =>
      |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z) volume := by
    have hpoly_H : ∃ P : Polynomial ℝ, ∀ z : ℝ, hermitePartialSum a K z = P.eval z := by
      refine ⟨∑ k ∈ Finset.range K, Polynomial.C (a ^ k / (Nat.factorial k : ℝ)) * hermiteHePoly k, fun z => ?_⟩
      unfold hermitePartialSum hermiteHe
      rw [eval_finset_sum_real]
      refine Finset.sum_congr rfl fun k _ => by simp
    obtain ⟨P, hP⟩ := hpoly_H
    have hfun : (fun z : ℝ => |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z) =
        fun z : ℝ => |Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z - P.eval z * stdGaussianPDF z| := by
      funext z; rw [hP z, ← sub_mul, abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
    rw [hfun]
    exact (hint_exp.sub (integrable_poly_mul_stdGaussianPDF P)).abs
  -- Bound `|∫ |H_K - 1| φ - ∫ |E - 1| φ| ≤ ∫ |E - H_K| φ`
  have habs_le : |((1 / 2 : ℝ) * ∫ z : ℝ, |hermitePartialSum a K z - 1| * stdGaussianPDF z) -
      ((1 / 2 : ℝ) * ∫ z : ℝ, |Real.exp (a * z - a ^ 2 / 2) - 1| * stdGaussianPDF z)| ≤
      (1 / 2 : ℝ) * ∫ z : ℝ, |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← integral_sub hint_H hint_E]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc
      |∫ z : ℝ, (|hermitePartialSum a K z - 1| * stdGaussianPDF z -
          |Real.exp (a * z - a ^ 2 / 2) - 1| * stdGaussianPDF z)|
          ≤ ∫ z : ℝ, abs (|hermitePartialSum a K z - 1| * stdGaussianPDF z -
              |Real.exp (a * z - a ^ 2 / 2) - 1| * stdGaussianPDF z) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z := by
            refine integral_mono (hint_H.sub hint_E).abs hint_diff fun z => ?_
            dsimp only
            rw [← sub_mul, abs_mul, abs_of_pos (stdGaussianPDF_pos z)]
            refine mul_le_mul_of_nonneg_right ?_ (stdGaussianPDF_pos z).le
            have htri := abs_abs_sub_abs_le_abs_sub (hermitePartialSum a K z - 1) (Real.exp (a * z - a ^ 2 / 2) - 1)
            have hsub : (hermitePartialSum a K z - 1) - (Real.exp (a * z - a ^ 2 / 2) - 1) =
                -(Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z) := by ring
            rw [hsub, abs_neg] at htri
            exact htri
  -- Bound `∫ |E - H_K| φ ≤ √(∫ (E - H_K)² φ)` via `2 s |d| ≤ s² + d²`
  set I := ∫ z : ℝ, (Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z) ^ 2 * stdGaussianPDF z
  have hI_eq : I = Real.exp (a ^ 2) - ∑ k ∈ Finset.range K, (a ^ 2) ^ k / (Nat.factorial k : ℝ) :=
    integral_exp_sub_hermitePartialSum_sq a K
  have hI_nn : 0 ≤ I := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (stdGaussianPDF_pos z).le
  have hcs : ∫ z : ℝ, |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z ≤
      Real.sqrt I := by
    set s := Real.sqrt I
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg I
    have hs_sq : s ^ 2 = I := Real.sq_sqrt hI_nn
    have hint_sq : Integrable (fun z : ℝ =>
        (Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z) ^ 2 * stdGaussianPDF z) volume := by
      have hpoly_H : ∃ P : Polynomial ℝ, ∀ z : ℝ, hermitePartialSum a K z = P.eval z := by
        refine ⟨∑ k ∈ Finset.range K, Polynomial.C (a ^ k / (Nat.factorial k : ℝ)) * hermiteHePoly k, fun z => ?_⟩
        unfold hermitePartialSum hermiteHe
        rw [eval_finset_sum_real]
        refine Finset.sum_congr rfl fun k _ => by simp
      obtain ⟨P, hP⟩ := hpoly_H
      have hshift2 : (fun z : ℝ => (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * stdGaussianPDF z) =
          fun z : ℝ => Real.exp (a ^ 2) * stdGaussianPDF (z - 2 * a) := by
        funext z; unfold stdGaussianPDF
        have hexp : (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * Real.exp (-z ^ 2 / 2) =
            Real.exp (a ^ 2) * Real.exp (-(z - 2 * a) ^ 2 / 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; push_cast; ring
        calc
          (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2))
              = (Real.sqrt (2 * Real.pi))⁻¹ *
                  ((Real.exp (a * z - a ^ 2 / 2)) ^ 2 * Real.exp (-z ^ 2 / 2)) := by ring
          _ = (Real.sqrt (2 * Real.pi))⁻¹ *
                  (Real.exp (a ^ 2) * Real.exp (-(z - 2 * a) ^ 2 / 2)) := by rw [hexp]
          _ = Real.exp (a ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z - 2 * a) ^ 2 / 2)) := by ring
      have h1 : Integrable (fun z : ℝ => (Real.exp (a * z - a ^ 2 / 2)) ^ 2 * stdGaussianPDF z) volume := by
        rw [hshift2]; exact (integrable_stdGaussianPDF.comp_sub_right (2 * a)).const_mul _
      have h2 : Integrable (fun z : ℝ => P.eval z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) volume := by
        have hfun : (fun z : ℝ => P.eval z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z) =
            fun z : ℝ => P.eval z * stdGaussianPDF (z - a) := by
          funext z; rw [mul_assoc, hshift z]
        rw [hfun]
        have hcomp := (integrable_poly_mul_stdGaussianPDF
          (P.comp (Polynomial.X + Polynomial.C a))).comp_sub_right a
        refine hcomp.congr (Filter.Eventually.of_forall fun z => ?_)
        simp [Polynomial.eval_comp, sub_add_cancel]
      have h3 : Integrable (fun z : ℝ => (P * P).eval z * stdGaussianPDF z) volume :=
        integrable_poly_mul_stdGaussianPDF (P * P)
      have hexp : (fun z : ℝ => (Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z) ^ 2 * stdGaussianPDF z) =
          fun z : ℝ => ((Real.exp (a * z - a ^ 2 / 2)) ^ 2 * stdGaussianPDF z -
            2 * (P.eval z * Real.exp (a * z - a ^ 2 / 2) * stdGaussianPDF z)) +
            (P * P).eval z * stdGaussianPDF z := by
        funext z; rw [hP z, Polynomial.eval_mul]; ring
      rw [hexp]
      exact (h1.sub (h2.const_mul 2)).add h3
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hI0 : I = 0 := by rw [← hs_sq, ← hs0]; ring
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ∫ z : ℝ, |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z := by
        linarith
      set δ := (∫ z : ℝ, |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z) / 2
      have hδ : 0 < δ := half_pos hpos
      have hpt : ∀ z : ℝ, |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z ≤
          δ * stdGaussianPDF z +
            (Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z) ^ 2 * stdGaussianPDF z / (4 * δ) := by
        intro z
        set d := Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z
        have h0 : |d| ≤ δ + d ^ 2 / (4 * δ) := by
          have hsq : 0 ≤ (|d| - 2 * δ) ^ 2 := sq_nonneg _
          have hdiv : 4 * δ * (δ + d ^ 2 / (4 * δ) - |d|) = (|d| - 2 * δ) ^ 2 := by
            have hne : (4 * δ : ℝ) ≠ 0 := by linarith
            field_simp [hne]; rw [← sq_abs d]; ring
          nlinarith
        have hm := mul_le_mul_of_nonneg_right h0 (stdGaussianPDF_pos z).le
        have hdist : (δ + d ^ 2 / (4 * δ)) * stdGaussianPDF z =
            δ * stdGaussianPDF z + d ^ 2 * stdGaussianPDF z / (4 * δ) := by ring
        dsimp only [d] at hm hdist
        linarith
      have hint_rhs : Integrable (fun z : ℝ => δ * stdGaussianPDF z +
          (Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z) ^ 2 * stdGaussianPDF z / (4 * δ)) volume :=
        (integrable_stdGaussianPDF.const_mul δ).add (hint_sq.div_const (4 * δ))
      have hle := integral_mono hint_diff hint_rhs hpt
      rw [integral_add (integrable_stdGaussianPDF.const_mul δ) (hint_sq.div_const (4 * δ)),
        integral_const_mul, integral_stdGaussianPDF, mul_one, integral_div] at hle
      change ∫ z : ℝ, |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z ≤
        δ + I / (4 * δ) at hle
      rw [hI0, zero_div, add_zero] at hle
      dsimp only [δ] at hle
      linarith
    · have hpt : ∀ z : ℝ, |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z ≤
          (s / 2) * stdGaussianPDF z +
            (Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z) ^ 2 * stdGaussianPDF z / (2 * s) := by
        intro z
        set d := Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z
        have h0 : |d| ≤ s / 2 + d ^ 2 / (2 * s) := by
          have hsq : 0 ≤ (|d| - s) ^ 2 := sq_nonneg _
          have hdiv : 2 * s * (s / 2 + d ^ 2 / (2 * s) - |d|) = (|d| - s) ^ 2 := by
            have hne : (2 * s : ℝ) ≠ 0 := by linarith
            field_simp [hne]; rw [← sq_abs d]; ring
          nlinarith
        have hm := mul_le_mul_of_nonneg_right h0 (stdGaussianPDF_pos z).le
        have hdist : (s / 2 + d ^ 2 / (2 * s)) * stdGaussianPDF z =
            (s / 2) * stdGaussianPDF z + d ^ 2 * stdGaussianPDF z / (2 * s) := by ring
        dsimp only [d] at hm hdist
        linarith
      have hint_rhs : Integrable (fun z : ℝ => (s / 2) * stdGaussianPDF z +
          (Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z) ^ 2 * stdGaussianPDF z / (2 * s)) volume :=
        (integrable_stdGaussianPDF.const_mul (s / 2)).add (hint_sq.div_const (2 * s))
      have hle := integral_mono hint_diff hint_rhs hpt
      rw [integral_add (integrable_stdGaussianPDF.const_mul (s / 2)) (hint_sq.div_const (2 * s)),
        integral_const_mul, integral_stdGaussianPDF, mul_one, integral_div] at hle
      change ∫ z : ℝ, |Real.exp (a * z - a ^ 2 / 2) - hermitePartialSum a K z| * stdGaussianPDF z ≤
        s / 2 + I / (2 * s) at hle
      have heq : s / 2 + I / (2 * s) = s := by
        rw [← hs_sq]; field_simp [hs_pos.ne']; ring
      linarith
  have hlt := hK0 K hK
  rw [← hI_eq] at hlt
  linarith

/-! ### 2. Rescaled Zonal Harmonics Converge to Probabilists' Hermite Polynomials -/

/-- Rescaled zonal harmonic `(√n)^k * φ_{n,k}(z / √n)`. -/
@[expose] noncomputable def rescaledSpherePhi (n k : ℕ) (z : ℝ) : ℝ :=
  (Real.sqrt (n : ℝ)) ^ k * spherePhi n k (z / Real.sqrt (n : ℝ))

/-- Recurrence for `rescaledSpherePhi` when `n ≥ 3`:
`ψ_n(k + 2, z) = ((2k + n) / (k + n - 1)) * z * ψ_n(k + 1, z) - ((k + 1) * n / (k + n - 1)) * ψ_n(k, z)`. -/
theorem rescaledSpherePhi_rec {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (z : ℝ) :
    rescaledSpherePhi n (k + 2) z =
      ((2 * (k : ℝ) + (n : ℝ)) / ((k : ℝ) + (n : ℝ) - 1)) * z * rescaledSpherePhi n (k + 1) z -
      (((k : ℝ) + 1) * (n : ℝ) / ((k : ℝ) + (n : ℝ) - 1)) * rescaledSpherePhi n k z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hden_pos : (0 : ℝ) < (k : ℝ) + (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hrec := congr_arg (fun P => P.eval (z / Real.sqrt (n : ℝ))) (spherePhiPoly_rec hn k)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hrec
  have hcast1 : ((k + n - 1 : ℕ) : ℝ) = (k : ℝ) + (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hcast2 : ((2 * k + n : ℕ) : ℝ) = 2 * (k : ℝ) + (n : ℝ) := by push_cast; ring
  have hcast3 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2, hcast3] at hrec
  unfold rescaledSpherePhi spherePhi
  have hp1 : (Real.sqrt (n : ℝ)) ^ (k + 2) = (Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ)) ^ (k + 1) := by
    rw [pow_succ']
  have hp2 : (Real.sqrt (n : ℝ)) ^ (k + 2) = (Real.sqrt (n : ℝ)) ^ 2 * (Real.sqrt (n : ℝ)) ^ k := by
    rw [pow_add, mul_comm]
  have hphi_eq : (spherePhiPoly n (k + 2)).eval (z / Real.sqrt (n : ℝ)) =
      ((2 * (k : ℝ) + (n : ℝ)) * (z / Real.sqrt (n : ℝ)) * (spherePhiPoly n (k + 1)).eval (z / Real.sqrt (n : ℝ)) -
        ((k : ℝ) + 1) * (spherePhiPoly n k).eval (z / Real.sqrt (n : ℝ))) / ((k : ℝ) + (n : ℝ) - 1) := by
    rw [eq_div_iff hden_pos.ne', mul_comm]; exact hrec
  rw [hphi_eq]
  field_simp [hden_pos.ne', hsq_pos.ne']
  rw [pow_succ' (Real.sqrt (n : ℝ)) k]
  have hsq3 : (Real.sqrt (n : ℝ)) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [pow_succ, hsq_sq]
  ring_nf
  rw [hsq_sq, hsq3]
  ring

/-- Pointwise convergence of rescaled zonal harmonics to probabilists' Hermite polynomials:
`(√n)^k * φ_{n,k}(z / √n) → He_k(z)` as `n → ∞`. -/
theorem tendsto_rescaledSpherePhi (k : ℕ) (z : ℝ) :
    Tendsto (fun n : ℕ => rescaledSpherePhi n k z) atTop (𝓝 (hermiteHe k z)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      have h : ∀ n : ℕ, rescaledSpherePhi n 0 z = 1 := fun n => by
        simp [rescaledSpherePhi, spherePhi, spherePhiPoly]
      simp_rw [h, hermiteHe_zero]
      exact tendsto_const_nhds
    | 1 =>
      rw [hermiteHe_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      simp only [rescaledSpherePhi, pow_one, spherePhi, spherePhiPoly, Polynomial.eval_X]
      field_simp [hsq_ne]
    | m + 2 =>
      rw [hermiteHe_succ_succ m z]
      have h1 : Tendsto (fun n : ℕ => (2 * (m : ℝ) + (n : ℝ)) / ((m : ℝ) + (n : ℝ) - 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hnum : Tendsto (fun n : ℕ => 2 * (m : ℝ) * (n : ℝ)⁻¹ + 1) atTop (𝓝 1) := by
          simpa using (hinv.const_mul (2 * (m : ℝ))).add tendsto_const_nhds
        have hden : Tendsto (fun n : ℕ => ((m : ℝ) - 1) * (n : ℝ)⁻¹ + 1) atTop (𝓝 1) := by
          simpa using (hinv.const_mul ((m : ℝ) - 1)).add tendsto_const_nhds
        have hdiv : Tendsto (fun n : ℕ => (2 * (m : ℝ) * (n : ℝ)⁻¹ + 1) / (((m : ℝ) - 1) * (n : ℝ)⁻¹ + 1))
            atTop (𝓝 1) := by
          have h := hnum.div hden one_ne_zero
          rw [div_one] at h
          exact h
        refine hdiv.congr' ?_
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hden_ne : (m : ℝ) + (n : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith
        have hden_eq : ((m : ℝ) - 1) * (n : ℝ)⁻¹ + 1 = ((m : ℝ) + (n : ℝ) - 1) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
        rw [hden_eq]
        field_simp [hn_pos.ne', hden_ne]
      have h2 : Tendsto (fun n : ℕ => (((m : ℝ) + 1) * (n : ℝ)) / ((m : ℝ) + (n : ℝ) - 1))
          atTop (𝓝 ((m + 1 : ℕ) : ℝ)) := by
        have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hden : Tendsto (fun n : ℕ => ((m : ℝ) - 1) * (n : ℝ)⁻¹ + 1) atTop (𝓝 1) := by
          simpa using (hinv.const_mul ((m : ℝ) - 1)).add tendsto_const_nhds
        have hdiv : Tendsto (fun n : ℕ => ((m : ℝ) + 1) / (((m : ℝ) - 1) * (n : ℝ)⁻¹ + 1))
            atTop (𝓝 ((m + 1 : ℕ) : ℝ)) := by
          have h := (tendsto_const_nhds (x := (m : ℝ) + 1)).div hden one_ne_zero
          rw [div_one] at h
          convert h using 1
          push_cast; rfl
        refine hdiv.congr' ?_
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hden_ne : (m : ℝ) + (n : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith
        have hden_eq : ((m : ℝ) - 1) * (n : ℝ)⁻¹ + 1 = ((m : ℝ) + (n : ℝ) - 1) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
        rw [hden_eq]
        field_simp [hn_pos.ne', hden_ne]
      have hcomb := ((h1.mul (tendsto_const_nhds (x := z))).mul (ih (m + 1) (by omega))).sub
        (h2.mul (ih m (by omega)))
      rw [one_mul] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      exact (rescaledSpherePhi_rec hn m z).symm

/-- Uniform polynomial domination of rescaled zonal harmonics for all `n ≥ 3` and `z : ℝ`. -/
theorem exists_rescaledSpherePhi_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 3 ≤ n → ∀ z : ℝ,
      |rescaledSpherePhi n k z| ≤ C * (1 + |z| ^ k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      refine ⟨1, zero_le_one, fun n _ z => ?_⟩
      simp [rescaledSpherePhi, spherePhi, spherePhiPoly]
    | 1 =>
      refine ⟨1, zero_le_one, fun n hn z => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have heq : rescaledSpherePhi n 1 z = z := by
        simp only [rescaledSpherePhi, pow_one, spherePhi, spherePhiPoly, Polynomial.eval_X]
        field_simp [hsq_ne]
      rw [heq, pow_one, one_mul]
      linarith
    | m + 2 =>
      obtain ⟨C1, hC1, hb1⟩ := ih (m + 1) (by omega)
      obtain ⟨C0, hC0, hb0⟩ := ih m (by omega)
      refine ⟨6 * C1 + 6 * ((m : ℝ) + 1) * C0, by positivity, fun n hn z => ?_⟩
      rw [rescaledSpherePhi_rec hn m z]
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hden_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) - 1 := by linarith
      have hc1 : |(2 * (m : ℝ) + (n : ℝ)) / ((m : ℝ) + (n : ℝ) - 1)| ≤ 3 := by
        rw [abs_of_pos (div_pos (by linarith) hden_pos), div_le_iff₀ hden_pos]
        linarith
      have hc2 : |((m : ℝ) + 1) * (n : ℝ) / ((m : ℝ) + (n : ℝ) - 1)| ≤ 3 * ((m : ℝ) + 1) := by
        rw [abs_of_pos (div_pos (by positivity) hden_pos), div_le_iff₀ hden_pos]
        nlinarith
      have hz1 : |z| * (1 + |z| ^ (m + 1)) ≤ 2 * (1 + |z| ^ (m + 2)) := by
        have hza : 0 ≤ |z| := abs_nonneg z
        rcases le_or_gt |z| 1 with hz | hz
        · have hp : |z| ^ (m + 1) ≤ 1 := pow_le_one₀ hza hz
          have hp2 : 0 ≤ |z| ^ (m + 2) := pow_nonneg hza _
          nlinarith
        · have hp : |z| ≤ |z| ^ (m + 2) := by
            simpa [pow_one] using pow_le_pow_right₀ hz.le (show 1 ≤ m + 2 by omega)
          have hmul : |z| * |z| ^ (m + 1) = |z| ^ (m + 2) := by rw [← pow_succ']
          nlinarith
      have hz0 : 1 + |z| ^ m ≤ 2 * (1 + |z| ^ (m + 2)) := by
        have hza : 0 ≤ |z| := abs_nonneg z
        rcases le_or_gt |z| 1 with hz | hz
        · have hp : |z| ^ m ≤ 1 := pow_le_one₀ hza hz
          have hp2 : 0 ≤ |z| ^ (m + 2) := pow_nonneg hza _
          linarith
        · have hp : |z| ^ m ≤ |z| ^ (m + 2) := pow_le_pow_right₀ hz.le (by omega)
          have hp2 : 0 ≤ |z| ^ (m + 2) := pow_nonneg hza _
          linarith
      have hterm1 : |((2 * (m : ℝ) + (n : ℝ)) / ((m : ℝ) + (n : ℝ) - 1)) * z *
          rescaledSpherePhi n (m + 1) z| ≤ 6 * C1 * (1 + |z| ^ (m + 2)) := by
        rw [abs_mul, abs_mul]
        calc
          |(2 * (m : ℝ) + (n : ℝ)) / ((m : ℝ) + (n : ℝ) - 1)| * |z| * |rescaledSpherePhi n (m + 1) z|
              ≤ 3 * |z| * (C1 * (1 + |z| ^ (m + 1))) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)) (hb1 n hn z)
                  (abs_nonneg _) (by positivity)
          _ = 3 * C1 * (|z| * (1 + |z| ^ (m + 1))) := by ring
          _ ≤ 3 * C1 * (2 * (1 + |z| ^ (m + 2))) :=
                mul_le_mul_of_nonneg_left hz1 (by positivity)
          _ = 6 * C1 * (1 + |z| ^ (m + 2)) := by ring
      have hterm2 : |(((m : ℝ) + 1) * (n : ℝ) / ((m : ℝ) + (n : ℝ) - 1)) *
          rescaledSpherePhi n m z| ≤ 6 * ((m : ℝ) + 1) * C0 * (1 + |z| ^ (m + 2)) := by
        rw [abs_mul]
        calc
          |((m : ℝ) + 1) * (n : ℝ) / ((m : ℝ) + (n : ℝ) - 1)| * |rescaledSpherePhi n m z|
              ≤ (3 * ((m : ℝ) + 1)) * (C0 * (1 + |z| ^ m)) :=
                mul_le_mul hc2 (hb0 n hn z) (abs_nonneg _) (by positivity)
          _ = 3 * ((m : ℝ) + 1) * C0 * (1 + |z| ^ m) := by ring
          _ ≤ 3 * ((m : ℝ) + 1) * C0 * (2 * (1 + |z| ^ (m + 2))) :=
                mul_le_mul_of_nonneg_left hz0 (by positivity)
          _ = 6 * ((m : ℝ) + 1) * C0 * (1 + |z| ^ (m + 2)) := by ring
      calc
        |((2 * (m : ℝ) + (n : ℝ)) / ((m : ℝ) + (n : ℝ) - 1)) * z * rescaledSpherePhi n (m + 1) z -
            (((m : ℝ) + 1) * (n : ℝ) / ((m : ℝ) + (n : ℝ) - 1)) * rescaledSpherePhi n m z|
            ≤ |((2 * (m : ℝ) + (n : ℝ)) / ((m : ℝ) + (n : ℝ) - 1)) * z * rescaledSpherePhi n (m + 1) z| +
              |(((m : ℝ) + 1) * (n : ℝ) / ((m : ℝ) + (n : ℝ) - 1)) * rescaledSpherePhi n m z| :=
              abs_sub _ _
        _ ≤ 6 * C1 * (1 + |z| ^ (m + 2)) + 6 * ((m : ℝ) + 1) * C0 * (1 + |z| ^ (m + 2)) :=
              add_le_add hterm1 hterm2
        _ = (6 * C1 + 6 * ((m : ℝ) + 1) * C0) * (1 + |z| ^ (m + 2)) := by ring

/-! ### 3. Rescaled Eigenvalue Factor & 1D Gaussian DCT on `sphereRadialMeasure n` -/

/-- Rescaled coefficient convergence at the TV cutoff time `t_n = (log n + c) / (n - 1)`:
`d_{n,k} * exp(-λ_{n,k} * t_n / 2) / (√n)^k → exp(-k * c / 2) / k!`. -/
theorem tendsto_sphereMult_div_sqrt_pow_mul_exp (k : ℕ) (c : ℝ) :
    Tendsto
      (fun n : ℕ => sphereMult n k *
        Real.exp (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) / 2) /
        (Real.sqrt (n : ℝ)) ^ k)
      atTop (𝓝 (Real.exp (-(k : ℝ) * c / 2) / (Nat.factorial k : ℝ))) := by
  -- Use `tendsto_sphereMult_mul_exp k c` via `(d_{n,k} e^{-λ t_n / 2} / n^{k/2})² = (d_{n,k} / n^k) * (d_{n,k} e^{-λ t_n})`!
  -- Even simpler: direct square-root! Wait: `d_{n,k} / (√n)^k * e^{-λ t_n / 2}` is positive, and its square is
  -- `(d_{n,k} / n^k) * (d_{n,k} * e^{-λ t_n})`? Wait: `(d_{n,k} / n^k) → 1 / k!`, and `d_{n,k} e^{-λ t_n} → e^{-kc} / k!`,
  -- so the product → `e^{-kc} / (k!)²` = `(e^{-kc/2} / k!)²`!!
  have h1 : Tendsto
      (fun n : ℕ => sphereMult n k *
        Real.exp (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))))
      atTop (𝓝 (Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ))) :=
    tendsto_sphereMult_mul_exp k c
  -- Also `sphereMult n k / n^k → 1 / k!` (from `sphereMult_mul_factorial_eq`)
  have h2 : Tendsto (fun n : ℕ => sphereMult n k / (n : ℝ) ^ k)
      atTop (𝓝 (1 / (Nat.factorial k : ℝ))) := by
    cases k with
    | zero =>
      simp only [pow_zero, div_one, Nat.factorial_zero, Nat.cast_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      exact (sphereMult_zero hn).symm
    | succ r =>
      have hfac_pos : (0 : ℝ) < (Nat.factorial (r + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hprod : Tendsto
          (fun n : ℕ => (((2 * (r : ℝ) + (n : ℝ)) / (n : ℝ)) *
            ∏ i ∈ Finset.range r, (((n : ℝ) + (i : ℝ) - 1) / (n : ℝ))))
          atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hf0 : Tendsto (fun n : ℕ => (2 * (r : ℝ) + (n : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
          have h := (hinv.const_mul (2 * (r : ℝ))).add (tendsto_const_nhds (x := (1 : ℝ)))
          rw [mul_zero, zero_add] at h
          refine h.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn_ne]
        have hfp : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range r, (((n : ℝ) + (i : ℝ) - 1) / (n : ℝ)))
            atTop (𝓝 1) := by
          have hterm : ∀ i ∈ Finset.range r,
              Tendsto (fun n : ℕ => ((n : ℝ) + (i : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
            intro i _
            have h := (hinv.const_mul ((i : ℝ) - 1)).add (tendsto_const_nhds (x := (1 : ℝ)))
            rw [mul_zero, zero_add] at h
            refine h.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn_ne]; ring
          simpa using tendsto_finset_prod_real (Finset.range r) hterm
        simpa using hf0.mul hfp
      have hdiv := hprod.div_const (Nat.factorial (r + 1) : ℝ)
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have heq := sphereMult_mul_factorial_eq hn r
      have hprod_div : (∏ i ∈ Finset.range r, (((n : ℝ) + (i : ℝ) - 1) / (n : ℝ))) =
          (∏ i ∈ Finset.range r, ((n : ℝ) + (i : ℝ) - 1)) / (n : ℝ) ^ r := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      rw [hprod_div]
      have hnk : (n : ℝ) ^ (r + 1) = (n : ℝ) * (n : ℝ) ^ r := by rw [pow_succ']
      rw [hnk]
      have hfac_ne : (Nat.factorial (r + 1) : ℝ) ≠ 0 := hfac_pos.ne'
      have hnr_ne : (n : ℝ) ^ r ≠ 0 := pow_ne_zero r hn_pos.ne'
      field_simp [hn_pos.ne', hnr_ne, hfac_ne]
      have hcast : (2 * (r : ℝ) + (n : ℝ)) = ((2 * r + n : ℕ) : ℝ) := by push_cast; ring
      have hprod_cast : (∏ x ∈ Finset.range r, ((n : ℝ) + (x : ℝ) - 1)) =
          ∏ j ∈ Finset.range r, ((n - 1 + j : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      rw [hcast, hprod_cast, ← heq]
  have hmul : Tendsto
      (fun n : ℕ => (sphereMult n k / (n : ℝ) ^ k) *
        (sphereMult n k * Real.exp (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)))))
      atTop (𝓝 ((1 / (Nat.factorial k : ℝ)) * (Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ)))) :=
    h2.mul h1
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hmul
  have hval : Real.sqrt ((1 / (Nat.factorial k : ℝ)) * (Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ))) =
      Real.exp (-(k : ℝ) * c / 2) / (Nat.factorial k : ℝ) := by
    have hsq : (Real.exp (-(k : ℝ) * c / 2) / (Nat.factorial k : ℝ)) ^ 2 =
        (1 / (Nat.factorial k : ℝ)) * (Real.exp (-(k : ℝ) * c) / (Nat.factorial k : ℝ)) := by
      rw [div_pow, ← Real.exp_nat_mul]
      have : (2 : ℕ) * (-(k : ℝ) * c / 2) = -(k : ℝ) * c := by push_cast; ring
      rw [this]; ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [hval] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hnn : 0 ≤ sphereMult n k *
      Real.exp (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) / 2) /
      (Real.sqrt (n : ℝ)) ^ k :=
    div_nonneg (mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le) (pow_nonneg hsq_pos.le _)
  simp only [Function.comp_def]
  rw [← Real.sqrt_sq hnn]
  congr 1
  rw [div_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm k 2, pow_mul,
    Real.sq_sqrt hn_pos.le]
  have hexp_eq : (2 : ℕ) * (-sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) / 2) =
      -sphereEigenval n k * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) := by
    push_cast; ring
  rw [hexp_eq]
  ring

/-- Pointwise convergence of the rescaled radial weight `(1 - z²/n)^((n-3)/2) → exp(-z²/2)`. -/
private lemma tendsto_sphereWeight_rescaled (z : ℝ) :
    Tendsto (fun n : ℕ => Set.indicator (Set.Icc (-Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)))
        (fun x => sphereWeight n (x / Real.sqrt (n : ℝ))) z)
      atTop (𝓝 (Real.exp (-z ^ 2 / 2))) := by
  have harg : Tendsto (fun n : ℕ => (((n : ℝ) - 3) / 2) * Real.log (1 - z ^ 2 / (n : ℝ)))
      atTop (𝓝 (-z ^ 2 / 2)) := by
    by_cases hz : z = 0
    · subst hz
      simp
    · have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
      have hderiv : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
        simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
      have hslope : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
        have h := hderiv.tendsto_slope_zero
        simpa [slope_def_field, Real.log_one, sub_zero, zero_add, div_eq_inv_mul] using h
      have hseq : Tendsto (fun n : ℕ => -(z ^ 2) / (n : ℝ)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (-(z ^ 2))
          simpa [div_eq_mul_inv] using h
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          exact div_ne_zero (by linarith) hn_pos.ne'
      have hlog_div := hslope.comp hseq
      have hpref : Tendsto (fun n : ℕ => (((n : ℝ) - 3) / 2) * (-(z ^ 2) / (n : ℝ)))
          atTop (𝓝 (-z ^ 2 / 2)) := by
        have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun n : ℕ => (1 - 3 * (n : ℝ)⁻¹) * (-z ^ 2 / 2)) atTop (𝓝 (-z ^ 2 / 2)) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 3)).mul_const (-z ^ 2 / 2)
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_ne]
      have hprod := hpref.mul hlog_div
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hne : -(z ^ 2) / (n : ℝ) ≠ 0 := div_ne_zero (by linarith) hn_pos.ne'
      simp only [Function.comp_def]
      rw [show (1 : ℝ) + -(z ^ 2) / (n : ℝ) = 1 - z ^ 2 / (n : ℝ) by ring]
      field_simp [hne]
  have hexp := (Real.continuous_exp.tendsto _).comp harg
  refine hexp.congr' ?_
  have hbig : ∀ᶠ n : ℕ in atTop, z ^ 2 + 1 ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (z ^ 2 + 1)))
  filter_upwards [eventually_ge_atTop 3, hbig] with n hn hzn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hz_le_sq : |z| ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmem : z ∈ Set.Icc (-Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) := abs_le.mp hz_le_sq
  rw [Set.indicator_of_mem hmem]
  unfold sphereWeight
  have hdiv_sq : (z / Real.sqrt (n : ℝ)) ^ 2 = z ^ 2 / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
  rw [hdiv_sq]
  have hpos : 0 < 1 - z ^ 2 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]; linarith
  simp only [Function.comp_def]
  rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- Uniform Gaussian domination of the rescaled radial weight for `n ≥ 6`:
`1_{|z| ≤ √n} * (1 - z²/n)^((n-3)/2) ≤ exp(-z²/4)`. -/
private lemma sphereWeight_rescaled_le {n : ℕ} (hn : 6 ≤ n) (z : ℝ) :
    Set.indicator (Set.Icc (-Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)))
      (fun x => sphereWeight n (x / Real.sqrt (n : ℝ))) z ≤ Real.exp (-z ^ 2 / 4) := by
  by_cases hmem : z ∈ Set.Icc (-Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))
  · rw [Set.indicator_of_mem hmem]
    unfold sphereWeight
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hdiv_sq : (z / Real.sqrt (n : ℝ)) ^ 2 = z ^ 2 / (n : ℝ) := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]
    rw [hdiv_sq]
    have hle1 : z ^ 2 ≤ (n : ℝ) := by
      have habs : |z| ≤ Real.sqrt (n : ℝ) := abs_le.mpr hmem
      have h1 : |z| ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := sq_le_sq' (by linarith [abs_nonneg z, Real.sqrt_nonneg (n : ℝ)]) habs
      rwa [sq_abs, Real.sq_sqrt hn_pos.le] at h1
    have hbase_nn : 0 ≤ 1 - z ^ 2 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]; exact hle1
    have hexp_nn : (0 : ℝ) ≤ ((n : ℝ) - 3) / 2 := by
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 : 1 - z ^ 2 / (n : ℝ) ≤ Real.exp (-(z ^ 2 / (n : ℝ))) := by
      have := Real.add_one_le_exp (-(z ^ 2 / (n : ℝ)))
      linarith
    calc
      (1 - z ^ 2 / (n : ℝ)) ^ (((n : ℝ) - 3) / 2)
          ≤ (Real.exp (-(z ^ 2 / (n : ℝ)))) ^ (((n : ℝ) - 3) / 2) :=
            Real.rpow_le_rpow hbase_nn h1 hexp_nn
      _ = Real.exp (-(z ^ 2 / (n : ℝ)) * (((n : ℝ) - 3) / 2)) :=
            (Real.exp_mul _ _).symm
      _ ≤ Real.exp (-z ^ 2 / 4) := by
            apply Real.exp_le_exp.mpr
            have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hcoef : (1 / 4 : ℝ) ≤ ((n : ℝ) - 3) / (2 * (n : ℝ)) := by
              rw [div_le_div_iff₀ (by norm_num) (by linarith)]
              linarith
            have heq : -(z ^ 2 / (n : ℝ)) * (((n : ℝ) - 3) / 2) =
                -(z ^ 2 * (((n : ℝ) - 3) / (2 * (n : ℝ)))) := by ring
            rw [heq]
            nlinarith [sq_nonneg z]
  · rw [Set.indicator_of_notMem hmem]
    exact (Real.exp_pos _).le

/-- Integrability of `(1 + |z|^m) * exp(-z² / 4)` on `ℝ`. -/
private lemma integrable_one_add_abs_pow_mul_exp_neg_sq_div_four (m : ℕ) :
    Integrable (fun z : ℝ => (1 + |z| ^ m) * Real.exp (-z ^ 2 / 4)) volume := by
  have hscale : ∀ z : ℝ, Real.exp (-z ^ 2 / 4) =
      Real.sqrt (2 * Real.pi) * stdGaussianPDF (z / Real.sqrt 2) := by
    intro z
    unfold stdGaussianPDF
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : -(z / Real.sqrt 2) ^ 2 / 2 = -z ^ 2 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [h2, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  have h1 : Integrable (fun z : ℝ => stdGaussianPDF (z / Real.sqrt 2)) volume :=
    integrable_stdGaussianPDF.comp_div (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2 : Integrable (fun z : ℝ => |z| ^ m * stdGaussianPDF (z / Real.sqrt 2)) volume := by
    have hcomp := (integrable_abs_pow_mul_stdGaussianPDF m).comp_div
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hfun : (fun z : ℝ => |z| ^ m * stdGaussianPDF (z / Real.sqrt 2)) =
        fun z : ℝ => (Real.sqrt 2) ^ m * (|z / Real.sqrt 2| ^ m * stdGaussianPDF (z / Real.sqrt 2)) := by
      funext z
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)), div_pow]
      have hne : (Real.sqrt 2) ^ m ≠ 0 := pow_ne_zero m (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]
    rw [hfun]
    exact hcomp.const_mul _
  have hfun : (fun z : ℝ => (1 + |z| ^ m) * Real.exp (-z ^ 2 / 4)) =
      fun z : ℝ => Real.sqrt (2 * Real.pi) *
        (stdGaussianPDF (z / Real.sqrt 2) + |z| ^ m * stdGaussianPDF (z / Real.sqrt 2)) := by
    funext z; rw [hscale z]; ring
  rw [hfun]
  exact (h1.add h2).const_mul _

/-- 1D Gaussian Dominated Convergence Theorem for `sphereWeight`:
if `f n` are continuous, `f n z → g z` pointwise, and `|f n z| ≤ C * (1 + |z|^m)` uniformly for `n ≥ 6`, then
`√n * ∫ u in (-1)..1, f n (√n * u) * sphereWeight n u → ∫ z, g z * exp(-z² / 2)`. -/
theorem tendsto_sqrt_mul_integral_sphereWeight
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ} {m : ℕ}
    (hf_cont : ∀ n, Continuous (f n))
    (hf_tend : ∀ z : ℝ, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hC : 0 ≤ C)
    (hf_bound : ∀ n, 6 ≤ n → ∀ z : ℝ, |f n z| ≤ C * (1 + |z| ^ m)) :
    Tendsto
      (fun n : ℕ => Real.sqrt (n : ℝ) *
        ∫ u in Set.Icc (-1 : ℝ) 1, f n (Real.sqrt (n : ℝ) * u) * sphereWeight n u)
      atTop (𝓝 (∫ z : ℝ, g z * Real.exp (-z ^ 2 / 2))) := by
  -- Rewrite via `u = z / √n` as `∫ z, 1_{[-√n, √n]}(z) * f n z * sphereWeight n (z / √n)`
  have hrew : ∀ n : ℕ, 1 ≤ n →
      Real.sqrt (n : ℝ) *
        ∫ u in Set.Icc (-1 : ℝ) 1, f n (Real.sqrt (n : ℝ) * u) * sphereWeight n u =
      ∫ z : ℝ, f n z * Set.indicator (Set.Icc (-Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)))
        (fun x => sphereWeight n (x / Real.sqrt (n : ℝ))) z := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hcomp := Measure.integral_comp_mul_left
      (fun z : ℝ => f n z * Set.indicator (Set.Icc (-Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)))
        (fun x => sphereWeight n (x / Real.sqrt (n : ℝ))) z)
      (Real.sqrt (n : ℝ))
    simp only [abs_of_pos (inv_pos.mpr hsq_pos), smul_eq_mul] at hcomp
    have hLHS : (fun u : ℝ => f n (Real.sqrt (n : ℝ) * u) *
        Set.indicator (Set.Icc (-Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)))
          (fun x => sphereWeight n (x / Real.sqrt (n : ℝ))) (Real.sqrt (n : ℝ) * u)) =
        Set.indicator (Set.Icc (-1 : ℝ) 1) (fun u => f n (Real.sqrt (n : ℝ) * u) * sphereWeight n u) := by
      funext u
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · have hmem : Real.sqrt (n : ℝ) * u ∈ Set.Icc (-Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) := by
          constructor <;> nlinarith [hu.1, hu.2]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hu, mul_div_cancel_left₀ _ hsq_pos.ne']
      · have hnot : Real.sqrt (n : ℝ) * u ∉ Set.Icc (-Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) := by
          intro hmem
          apply hu
          constructor <;> nlinarith [hmem.1, hmem.2]
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hu, mul_zero]
    rw [hLHS, integral_indicator measurableSet_Icc] at hcomp
    have hmul := congr_arg (fun x => Real.sqrt (n : ℝ) * x) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul] at hmul
    exact hmul
  -- Apply DCT on `n ≥ 6`
  let F : ℕ → ℝ := fun n => ∫ z : ℝ, f n z *
    Set.indicator (Set.Icc (-Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)))
      (fun x => sphereWeight n (x / Real.sqrt (n : ℝ))) z
  have hdct : Tendsto (fun n : ℕ => F (n + 6))
      atTop (𝓝 (∫ z : ℝ, g z * Real.exp (-z ^ 2 / 2))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z : ℝ => C * ((1 + |z| ^ m) * Real.exp (-z ^ 2 / 4)))
      (fun n => ?_)
      ((integrable_one_add_abs_pow_mul_exp_neg_sq_div_four m).const_mul C)
      (fun n => Filter.Eventually.of_forall fun z => ?_)
      (Filter.Eventually.of_forall fun z => ?_)
    · have hmeas_w : AEStronglyMeasurable
          (Set.indicator (Set.Icc (-Real.sqrt ((n + 6 : ℕ) : ℝ)) (Real.sqrt ((n + 6 : ℕ) : ℝ)))
            (fun x => sphereWeight (n + 6) (x / Real.sqrt ((n + 6 : ℕ) : ℝ)))) volume := by
        have hcont_on : ContinuousOn
            (fun x : ℝ => sphereWeight (n + 6) (x / Real.sqrt ((n + 6 : ℕ) : ℝ)))
            (Set.Icc (-Real.sqrt ((n + 6 : ℕ) : ℝ)) (Real.sqrt ((n + 6 : ℕ) : ℝ))) := by
          refine (continuousOn_sphereWeight (by omega)).comp
            (continuous_id.div_const _).continuousOn fun x hx => ?_
          have hsq_pos : 0 < Real.sqrt ((n + 6 : ℕ) : ℝ) :=
            Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n + 6 by omega))
          constructor
          · rw [le_div_iff₀ hsq_pos]; linarith [hx.1]
          · rw [div_le_iff₀ hsq_pos]; linarith [hx.2]
        exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
          (hcont_on.aestronglyMeasurable measurableSet_Icc)
      exact (hf_cont (n + 6)).aestronglyMeasurable.mul hmeas_w
    · rw [Real.norm_eq_abs, abs_mul]
      have hw_nn : 0 ≤ Set.indicator (Set.Icc (-Real.sqrt ((n + 6 : ℕ) : ℝ)) (Real.sqrt ((n + 6 : ℕ) : ℝ)))
          (fun x => sphereWeight (n + 6) (x / Real.sqrt ((n + 6 : ℕ) : ℝ))) z := by
        by_cases hm : z ∈ Set.Icc (-Real.sqrt ((n + 6 : ℕ) : ℝ)) (Real.sqrt ((n + 6 : ℕ) : ℝ))
        · rw [Set.indicator_of_mem hm]
          have hsq_pos : 0 < Real.sqrt ((n + 6 : ℕ) : ℝ) :=
            Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n + 6 by omega))
          refine sphereWeight_nonneg ⟨?_, ?_⟩
          · rw [le_div_iff₀ hsq_pos]; linarith [hm.1]
          · rw [div_le_iff₀ hsq_pos]; linarith [hm.2]
        · rw [Set.indicator_of_notMem hm]
      rw [abs_of_nonneg hw_nn]
      have hb := hf_bound (n + 6) (by omega) z
      have hw := sphereWeight_rescaled_le (n := n + 6) (by omega) z
      have hmul := mul_le_mul hb hw hw_nn (by positivity)
      linarith
    · exact ((hf_tend z).comp (tendsto_add_atTop_nat 6)).mul
        ((tendsto_sphereWeight_rescaled z).comp (tendsto_add_atTop_nat 6))
  have hshift : Tendsto F atTop (𝓝 (∫ z : ℝ, g z * Real.exp (-z ^ 2 / 2))) :=
    (tendsto_add_atTop_iff_nat 6).mp hdct
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hrew n hn).symm

/-- Asymptotics of the sphere radial normalizing constant:
`√n * sphereNormConst n → √(2π)` as `n → ∞`. -/
theorem tendsto_sqrt_mul_sphereNormConst :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * sphereNormConst n) atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  have h := tendsto_sqrt_mul_integral_sphereWeight
    (f := fun _ _ => (1 : ℝ)) (g := fun _ => (1 : ℝ)) (C := 1) (m := 0)
    (fun _ => continuous_const) (fun _ => tendsto_const_nhds) zero_le_one
    (fun _ _ _ => by norm_num)
  have hgauss : ∫ z : ℝ, (1 : ℝ) * Real.exp (-z ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
    have h1 := integral_stdGaussianPDF
    unfold stdGaussianPDF at h1
    rw [integral_const_mul] at h1
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : ∫ z : ℝ, Real.exp (-z ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
      have hm := congr_arg (fun x => Real.sqrt (2 * Real.pi) * x) h1
      simp only [← mul_assoc, mul_inv_cancel₀ hpi, one_mul, mul_one] at hm
      exact hm
    simpa [one_mul] using h2
  rw [hgauss] at h
  refine h.congr fun n => ?_
  unfold sphereNormConst
  simp only [one_mul]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- 1D Gaussian DCT on `sphereRadialMeasure n`:
if `f n` are continuous, `f n z → g z` pointwise, and `|f n z| ≤ C * (1 + |z|^m)` uniformly for `n ≥ 6`, then
`∫ u : SphereCoord, f n (√n * u.1) ∂(sphereRadialMeasure n) → ∫ z, g z * stdGaussianPDF z`. -/
theorem tendsto_integral_sphereRadialMeasure_rescaled
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ} {m : ℕ}
    (hf_cont : ∀ n, Continuous (f n))
    (hf_tend : ∀ z : ℝ, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hC : 0 ≤ C)
    (hf_bound : ∀ n, 6 ≤ n → ∀ z : ℝ, |f n z| ≤ C * (1 + |z| ^ m)) :
    Tendsto
      (fun n : ℕ => ∫ u : SphereCoord, f n (Real.sqrt (n : ℝ) * u.1) ∂(sphereRadialMeasure n))
      atTop (𝓝 (∫ z : ℝ, g z * stdGaussianPDF z)) := by
  have hnum := tendsto_sqrt_mul_integral_sphereWeight hf_cont hf_tend hC hf_bound
  have hden := tendsto_sqrt_mul_sphereNormConst
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdiv : Tendsto
      (fun n : ℕ => (Real.sqrt (n : ℝ) *
        ∫ u in Set.Icc (-1 : ℝ) 1, f n (Real.sqrt (n : ℝ) * u) * sphereWeight n u) /
        (Real.sqrt (n : ℝ) * sphereNormConst n))
      atTop (𝓝 ((∫ z : ℝ, g z * Real.exp (-z ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) :=
    hnum.div hden hpi_ne
  have hlim : (∫ z : ℝ, g z * Real.exp (-z ^ 2 / 2)) / Real.sqrt (2 * Real.pi) =
      ∫ z : ℝ, g z * stdGaussianPDF z := by
    unfold stdGaussianPDF
    rw [div_eq_inv_mul, ← integral_const_mul]
    congr 1; funext z; ring
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [integral_sphereRadialMeasure hn (fun u => f n (Real.sqrt (n : ℝ) * u)),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))).ne'
  have hZ_ne : sphereNormConst n ≠ 0 := (sphereNormConst_pos hn).ne'
  field_simp [hsq_ne, hZ_ne]

/-! ### 4. Uniform `L²` Tail Bound for `sphereHeatKernel` -/

/-- `K`-mode partial sum of the spherical heat kernel. -/
@[expose] noncomputable def sphereHeatKernelPartial (n : ℕ) (t : ℝ) (K : ℕ) (u : SphereCoord) : ℝ :=
  ∑ k ∈ Finset.range K, sphereHeatKernelTerm n t u k

/-- Exact `L²` norm of the `k ≥ K` tail of `sphereHeatKernel n t`:
`∫ (p_t - P_{K,n})² dν_{n-1} = ∑' k, d_{n, k+K} * exp(-λ_{n, k+K} * t)`. -/
theorem integral_sphereHeatKernel_sub_partial_sq {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ∫ u : SphereCoord, (sphereHeatKernel n t u - sphereHeatKernelPartial n t K u) ^ 2
        ∂(sphereRadialMeasure n) =
      ∑' k : ℕ, sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t) := by
  have : IsProbabilityMeasure (sphereRadialMeasure n) := isProbabilityMeasure_sphereRadialMeasure hn
  -- Finite partial tail `S M u = ∑ k ∈ Finset.range M, sphereHeatKernelTerm n t u (k + K)`
  let S : ℕ → SphereCoord → ℝ := fun M u =>
    ∑ k ∈ Finset.range M, sphereHeatKernelTerm n t u (k + K)
  -- Uniform bound `B = ∑' k, d_{n,k} * exp(-λ_{n,k} t / 2)`
  have h1mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hs1 : Summable (sphereHeatKernelTerm n t ⟨1, h1mem⟩) :=
    summable_sphereHeatKernelTerm hn ht ⟨1, h1mem⟩
  set B := ∑' k : ℕ, sphereHeatKernelTerm n t ⟨1, h1mem⟩ k
  have hterm_nn : ∀ k : ℕ, 0 ≤ sphereHeatKernelTerm n t ⟨1, h1mem⟩ k := fun k => by
    unfold sphereHeatKernelTerm
    rw [spherePhi_one hn k, mul_one]
    exact mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le
  have hS_bound : ∀ M u, |S M u| ≤ B := by
    intro M u
    calc
      |S M u| ≤ ∑ k ∈ Finset.range M, |sphereHeatKernelTerm n t u (k + K)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range M, sphereHeatKernelTerm n t ⟨1, h1mem⟩ (k + K) := by
            refine Finset.sum_le_sum fun k _ => ?_
            unfold sphereHeatKernelTerm
            rw [abs_mul, abs_mul, abs_of_pos (sphereMult_pos hn), abs_of_pos (Real.exp_pos _),
              spherePhi_one hn (k + K), mul_one]
            calc
              sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t / 2) *
                  |spherePhi n (k + K) u.1|
                  ≤ sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t / 2) * 1 :=
                    mul_le_mul_of_nonneg_left (abs_spherePhi_le_one hn (k + K) u.2)
                      (mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le)
              _ = sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t / 2) := mul_one _
      _ ≤ ∑ k ∈ Finset.range (M + K), sphereHeatKernelTerm n t ⟨1, h1mem⟩ k := by
            have hshift : (∑ k ∈ Finset.range M, sphereHeatKernelTerm n t ⟨1, h1mem⟩ (k + K)) =
                ∑ j ∈ Finset.Ico K (M + K), sphereHeatKernelTerm n t ⟨1, h1mem⟩ j := by
              rw [Finset.sum_Ico_eq_sum_range]
              simp only [Nat.add_sub_cancel]
              refine Finset.sum_congr rfl fun k _ => by rw [add_comm]
            rw [hshift]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
              (fun j _ _ => hterm_nn j)
      _ ≤ B := hs1.sum_le_tsum (Finset.range (M + K)) (fun k _ => hterm_nn k)
  -- Exact `L²` norm of `S M` by orthogonality + `integral_spherePhi_sq`
  have hS_l2 : ∀ M : ℕ, ∫ u : SphereCoord, (S M u) ^ 2 ∂(sphereRadialMeasure n) =
      ∑ k ∈ Finset.range M, sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t) := by
    intro M
    have hcont_term : ∀ j k : ℕ, Integrable (fun u : SphereCoord =>
        (sphereMult n (j + K) * Real.exp (-sphereEigenval n (j + K) * t / 2)) *
        (sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t / 2)) *
        (spherePhi n (j + K) u.1 * spherePhi n (k + K) u.1)) (sphereRadialMeasure n) := by
      intro j k
      have hc : Continuous (fun u : SphereCoord =>
          (sphereMult n (j + K) * Real.exp (-sphereEigenval n (j + K) * t / 2)) *
          (sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t / 2)) *
          (spherePhi n (j + K) u.1 * spherePhi n (k + K) u.1)) := by
        refine continuous_const.mul
          (((polynomial_continuous (spherePhiPoly n (j + K))).comp continuous_subtype_val).mul
            ((polynomial_continuous (spherePhiPoly n (k + K))).comp continuous_subtype_val))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hexpand : (fun u : SphereCoord => (S M u) ^ 2) =
        fun u : SphereCoord => ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
          (sphereMult n (j + K) * Real.exp (-sphereEigenval n (j + K) * t / 2)) *
          (sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t / 2)) *
          (spherePhi n (j + K) u.1 * spherePhi n (k + K) u.1) := by
      funext u
      simp only [S, sphereHeatKernelTerm, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hexpand, integral_finset_sum_real _ fun j _ => integrable_finset_sum_real _ fun k _ => hcont_term j k]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finset_sum_real _ fun k _ => hcont_term j k]
    have hinner : ∀ k ∈ Finset.range M,
        ∫ u : SphereCoord,
          (sphereMult n (j + K) * Real.exp (-sphereEigenval n (j + K) * t / 2)) *
          (sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t / 2)) *
          (spherePhi n (j + K) u.1 * spherePhi n (k + K) u.1) ∂(sphereRadialMeasure n) =
        if j = k then sphereMult n (j + K) * Real.exp (-sphereEigenval n (j + K) * t) else 0 := by
      intro k _
      rw [integral_const_mul]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        have hsq_int : ∫ u : SphereCoord, spherePhi n (j + K) u.1 * spherePhi n (j + K) u.1
            ∂(sphereRadialMeasure n) = (sphereMult n (j + K))⁻¹ := by
          simpa [sq] using integral_spherePhi_sq hn (j + K)
        rw [hsq_int]
        have hd_ne : sphereMult n (j + K) ≠ 0 := (sphereMult_pos hn).ne'
        have hexp_eq : Real.exp (-sphereEigenval n (j + K) * t / 2) *
            Real.exp (-sphereEigenval n (j + K) * t / 2) =
            Real.exp (-sphereEigenval n (j + K) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          sphereMult n (j + K) * Real.exp (-sphereEigenval n (j + K) * t / 2) *
              (sphereMult n (j + K) * Real.exp (-sphereEigenval n (j + K) * t / 2)) *
              (sphereMult n (j + K))⁻¹
              = (sphereMult n (j + K) * (sphereMult n (j + K))⁻¹) * sphereMult n (j + K) *
                  (Real.exp (-sphereEigenval n (j + K) * t / 2) *
                    Real.exp (-sphereEigenval n (j + K) * t / 2)) := by ring
          _ = sphereMult n (j + K) * Real.exp (-sphereEigenval n (j + K) * t) := by
                rw [mul_inv_cancel₀ hd_ne, one_mul, hexp_eq]
      · simp only [hjk, ↓reduceIte]
        have hne : j + K ≠ k + K := by omega
        rw [integral_spherePhi_mul_eq_zero hn hne, mul_zero]
    rw [Finset.sum_congr rfl hinner]
    simp [Finset.mem_range.mp hj]
  -- Pointwise convergence `S M u → sphereHeatKernel n t u - sphereHeatKernelPartial n t K u`
  have hS_tend : ∀ u : SphereCoord,
      Tendsto (fun M : ℕ => (S M u) ^ 2) atTop
        (𝓝 ((sphereHeatKernel n t u - sphereHeatKernelPartial n t K u) ^ 2)) := by
    intro u
    have hsu := summable_sphereHeatKernelTerm hn ht u
    have htail : sphereHeatKernel n t u - sphereHeatKernelPartial n t K u =
        ∑' k : ℕ, sphereHeatKernelTerm n t u (k + K) := by
      unfold sphereHeatKernel sphereHeatKernelPartial
      have hsplit := hsu.sum_add_tsum_nat_add K
      linarith
    rw [htail]
    exact ((hsu.comp_injective (add_left_injective K)).hasSum.tendsto_sum_nat).pow 2
  -- DCT on `(S M u)²`
  have hdct : Tendsto (fun M : ℕ => ∫ u : SphereCoord, (S M u) ^ 2 ∂(sphereRadialMeasure n))
      atTop (𝓝 (∫ u : SphereCoord,
        (sphereHeatKernel n t u - sphereHeatKernelPartial n t K u) ^ 2 ∂(sphereRadialMeasure n))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun M => ?_) (integrable_const (B ^ 2))
      (fun M => Filter.Eventually.of_forall fun u => ?_)
      (Filter.Eventually.of_forall hS_tend)
    · have hc : Continuous (fun u : SphereCoord => (S M u) ^ 2) := by
        refine (continuous_finset_sum_real _ fun k _ => ?_).pow 2
        unfold sphereHeatKernelTerm
        exact continuous_const.mul
          ((polynomial_continuous (spherePhiPoly n (k + K))).comp continuous_subtype_val)
      exact hc.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hB_nn : 0 ≤ B := tsum_nonneg hterm_nn
      exact sq_le_sq' (by linarith [abs_le.mp (hS_bound M u)]) (abs_le.mp (hS_bound M u)).2
  -- Also the RHS partial sums converge to the `tsum`
  have hs_rhs : Summable (fun k : ℕ => sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t)) := by
    have hs2 := summable_sphereHeatKernelTerm hn (show 0 < 2 * t by linarith) ⟨1, h1mem⟩
    have hs2' := (summable_nat_add_iff K).mpr hs2
    refine hs2'.congr fun k => ?_
    unfold sphereHeatKernelTerm
    rw [spherePhi_one hn (k + K), mul_one]
    congr 2; ring
  have hrhs_tend : Tendsto
      (fun M : ℕ => ∑ k ∈ Finset.range M, sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t))
      atTop (𝓝 (∑' k : ℕ, sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t))) :=
    hs_rhs.hasSum.tendsto_sum_nat
  simp_rw [hS_l2] at hdct
  exact tendsto_nhds_unique hdct hrhs_tend

/-- `sphereHeatKernel n t` is integrable on `SphereCoord` with respect to `sphereRadialMeasure n`. -/
theorem integrable_sphereHeatKernel {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    Integrable (sphereHeatKernel n t) (sphereRadialMeasure n) := by
  have : IsProbabilityMeasure (sphereRadialMeasure n) := isProbabilityMeasure_sphereRadialMeasure hn
  have h1mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hs1 := summable_sphereHeatKernelTerm hn ht ⟨1, h1mem⟩
  set B := ∑' k : ℕ, sphereHeatKernelTerm n t ⟨1, h1mem⟩ k
  have hterm_nn : ∀ k : ℕ, 0 ≤ sphereHeatKernelTerm n t ⟨1, h1mem⟩ k := fun k => by
    unfold sphereHeatKernelTerm
    rw [spherePhi_one hn k, mul_one]
    exact mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le
  have hmeas : AEStronglyMeasurable (sphereHeatKernel n t) (sphereRadialMeasure n) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun M u => sphereHeatKernelPartial n t M u) (fun M => ?_) (Filter.Eventually.of_forall fun u => ?_)
    · exact (continuous_finset_sum_real _ fun k _ =>
        continuous_const.mul ((polynomial_continuous (spherePhiPoly n k)).comp continuous_subtype_val)).aestronglyMeasurable
    · exact (summable_sphereHeatKernelTerm hn ht u).hasSum.tendsto_sum_nat
  refine (integrable_const B).mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  unfold sphereHeatKernel
  calc
    |∑' k, sphereHeatKernelTerm n t u k|
        = ‖∑' k, sphereHeatKernelTerm n t u k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖sphereHeatKernelTerm n t u k‖ :=
          norm_tsum_le_tsum_norm (summable_sphereHeatKernelTerm hn ht u).norm
    _ ≤ B := by
          refine (summable_sphereHeatKernelTerm hn ht u).norm.tsum_le_tsum (fun k => ?_) hs1
          unfold sphereHeatKernelTerm
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sphereMult_pos hn),
            abs_of_pos (Real.exp_pos _), spherePhi_one hn k, mul_one]
          calc
            sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) * |spherePhi n k u.1|
                ≤ sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) * 1 :=
                  mul_le_mul_of_nonneg_left (abs_spherePhi_le_one hn k u.2)
                    (mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le)
            _ = sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) := mul_one _

/-- Uniform `L²` tail bound on `|sphereTV n t - tvDistance (sphereRadialMeasure n) P_{K,n}|`:
`|sphereTV n t - (1/2) ∫ |P_{K,n} - 1| dν_{n-1}| ≤ (1/2) √(∑' k, d_{n,k+K} e^{-λ_{n,k+K} t})`. -/
theorem abs_sphereTV_sub_partial_le {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (K : ℕ) :
    |sphereTV n t - tvDistance (sphereRadialMeasure n) (sphereHeatKernelPartial n t K)| ≤
      (1 / 2 : ℝ) * Real.sqrt
        (∑' k : ℕ, sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t)) := by
  have : IsProbabilityMeasure (sphereRadialMeasure n) := isProbabilityMeasure_sphereRadialMeasure hn
  have hint_p : Integrable (sphereHeatKernel n t) (sphereRadialMeasure n) :=
    integrable_sphereHeatKernel hn ht
  have hint_P : Integrable (sphereHeatKernelPartial n t K) (sphereRadialMeasure n) := by
    have hc : Continuous (sphereHeatKernelPartial n t K) :=
      continuous_finset_sum_real _ fun k _ =>
        continuous_const.mul ((polynomial_continuous (spherePhiPoly n k)).comp continuous_subtype_val)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_p1 : Integrable (fun u => |sphereHeatKernel n t u - 1|) (sphereRadialMeasure n) :=
    (hint_p.sub (integrable_const 1)).abs
  have hint_P1 : Integrable (fun u => |sphereHeatKernelPartial n t K u - 1|) (sphereRadialMeasure n) :=
    (hint_P.sub (integrable_const 1)).abs
  have hint_diff : Integrable (fun u => sphereHeatKernel n t u - sphereHeatKernelPartial n t K u)
      (sphereRadialMeasure n) := hint_p.sub hint_P
  -- `Integrable (fun u => (p u - P u)^2)` since `p - P` is bounded
  have hint_diff_sq : Integrable (fun u => (sphereHeatKernel n t u - sphereHeatKernelPartial n t K u) ^ 2)
      (sphereRadialMeasure n) := by
    have h1mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hs1 := summable_sphereHeatKernelTerm hn ht ⟨1, h1mem⟩
    set B := ∑' k : ℕ, sphereHeatKernelTerm n t ⟨1, h1mem⟩ k
    have hterm_nn : ∀ k : ℕ, 0 ≤ sphereHeatKernelTerm n t ⟨1, h1mem⟩ k := fun k => by
      unfold sphereHeatKernelTerm
      rw [spherePhi_one hn k, mul_one]
      exact mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le
    refine (integrable_const ((2 * B) ^ 2)).mono' (hint_diff.aestronglyMeasurable.pow 2)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hp_le : |sphereHeatKernel n t u| ≤ B := by
      unfold sphereHeatKernel
      calc
        |∑' k, sphereHeatKernelTerm n t u k|
            = ‖∑' k, sphereHeatKernelTerm n t u k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k, ‖sphereHeatKernelTerm n t u k‖ :=
              norm_tsum_le_tsum_norm (summable_sphereHeatKernelTerm hn ht u).norm
        _ ≤ B := by
              refine (summable_sphereHeatKernelTerm hn ht u).norm.tsum_le_tsum (fun k => ?_) hs1
              unfold sphereHeatKernelTerm
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sphereMult_pos hn),
                abs_of_pos (Real.exp_pos _), spherePhi_one hn k, mul_one]
              calc
                sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) * |spherePhi n k u.1|
                    ≤ sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) * 1 :=
                      mul_le_mul_of_nonneg_left (abs_spherePhi_le_one hn k u.2)
                        (mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le)
                _ = sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) := mul_one _
    have hP_le : |sphereHeatKernelPartial n t K u| ≤ B := by
      calc
        |sphereHeatKernelPartial n t K u|
            ≤ ∑ k ∈ Finset.range K, |sphereHeatKernelTerm n t u k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, sphereHeatKernelTerm n t ⟨1, h1mem⟩ k := by
              refine Finset.sum_le_sum fun k _ => ?_
              unfold sphereHeatKernelTerm
              rw [abs_mul, abs_mul, abs_of_pos (sphereMult_pos hn),
                abs_of_pos (Real.exp_pos _), spherePhi_one hn k, mul_one]
              calc
                sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) * |spherePhi n k u.1|
                    ≤ sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) * 1 :=
                      mul_le_mul_of_nonneg_left (abs_spherePhi_le_one hn k u.2)
                        (mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le)
                _ = sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) := mul_one _
        _ ≤ B := hs1.sum_le_tsum (Finset.range K) (fun k _ => hterm_nn k)
    have hsub_le : |sphereHeatKernel n t u - sphereHeatKernelPartial n t K u| ≤ 2 * B := by
      have := abs_sub (sphereHeatKernel n t u) (sphereHeatKernelPartial n t K u)
      linarith
    exact sq_le_sq' (by linarith [abs_le.mp hsub_le]) (abs_le.mp hsub_le).2
  unfold sphereTV tvDistance
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← integral_sub hint_p1 hint_P1]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    |∫ u, (|sphereHeatKernel n t u - 1| - |sphereHeatKernelPartial n t K u - 1|) ∂(sphereRadialMeasure n)|
        ≤ ∫ u, abs (|sphereHeatKernel n t u - 1| - |sphereHeatKernelPartial n t K u - 1|) ∂(sphereRadialMeasure n) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ u, |sphereHeatKernel n t u - sphereHeatKernelPartial n t K u| ∂(sphereRadialMeasure n) := by
          refine integral_mono (hint_p1.sub hint_P1).abs hint_diff.abs fun u => ?_
          have htri := abs_abs_sub_abs_le_abs_sub
            (sphereHeatKernel n t u - 1) (sphereHeatKernelPartial n t K u - 1)
          have hsub : (sphereHeatKernel n t u - 1) - (sphereHeatKernelPartial n t K u - 1) =
              sphereHeatKernel n t u - sphereHeatKernelPartial n t K u := by ring
          rwa [hsub] at htri
    _ ≤ Real.sqrt (∫ u, (sphereHeatKernel n t u - sphereHeatKernelPartial n t K u) ^ 2
          ∂(sphereRadialMeasure n)) :=
          integral_abs_le_sqrt_integral_sq hint_diff hint_diff_sq
    _ = Real.sqrt (∑' k : ℕ, sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t)) := by
          rw [integral_sphereHeatKernel_sub_partial_sq hn ht K]

/-! ### 5. Main Theorem: Exact Total Variation Cutoff Profile on `S^{n-1}` -/

/-- The TV cutoff profile on `S^{n-1}` is continuous. -/
theorem continuous_sphereTVProfile :
    Continuous (fun c => gaussianTVProfile (1 / (2 * Real.sqrt 2)) (c / 2)) :=
  (continuous_gaussianTVProfile _).comp (continuous_id.div_const 2)

/-- The spherical heat kernel integrates to `1` with respect to `sphereRadialMeasure n` for all
`n ≥ 3` and `t > 0`. -/
theorem integral_sphereHeatKernel_eq_one {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∫ u : SphereCoord, sphereHeatKernel n t u ∂(sphereRadialMeasure n) = 1 := by
  have : IsProbabilityMeasure (sphereRadialMeasure n) := isProbabilityMeasure_sphereRadialMeasure hn
  have h1mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hs1 := summable_sphereHeatKernelTerm hn ht ⟨1, h1mem⟩
  set B := ∑' k : ℕ, sphereHeatKernelTerm n t ⟨1, h1mem⟩ k
  have hterm_nn : ∀ k : ℕ, 0 ≤ sphereHeatKernelTerm n t ⟨1, h1mem⟩ k := fun k => by
    unfold sphereHeatKernelTerm
    rw [spherePhi_one hn k, mul_one]
    exact mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le
  have hpart_int : ∀ M : ℕ, ∫ u : SphereCoord, sphereHeatKernelPartial n t (M + 1) u
      ∂(sphereRadialMeasure n) = 1 := by
    intro M
    unfold sphereHeatKernelPartial
    have hint_k : ∀ k ∈ Finset.range (M + 1),
        Integrable (fun u : SphereCoord => sphereHeatKernelTerm n t u k) (sphereRadialMeasure n) := by
      intro k _
      have hc : Continuous (fun u : SphereCoord => sphereHeatKernelTerm n t u k) :=
        continuous_const.mul ((polynomial_continuous (spherePhiPoly n k)).comp continuous_subtype_val)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finset_sum_real _ hint_k, Finset.sum_range_succ']
    have h0 : ∫ u : SphereCoord, sphereHeatKernelTerm n t u 0 ∂(sphereRadialMeasure n) = 1 := by
      unfold sphereHeatKernelTerm sphereEigenval
      simp [sphereMult_zero hn, spherePhi, spherePhiPoly]
    have hrest : ∑ k ∈ Finset.range M,
        ∫ u : SphereCoord, sphereHeatKernelTerm n t u (k + 1) ∂(sphereRadialMeasure n) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold sphereHeatKernelTerm
      rw [integral_const_mul]
      have hphi0 : (fun u : SphereCoord => spherePhi n (k + 1) u.1) =
          fun u : SphereCoord => spherePhi n 0 u.1 * spherePhi n (k + 1) u.1 := by
        funext u; simp [spherePhi, spherePhiPoly]
      rw [hphi0, integral_spherePhi_mul_eq_zero hn (Nat.zero_ne_add_one k), mul_zero]
    rw [h0, hrest, zero_add]
  have hdct : Tendsto
      (fun M : ℕ => ∫ u : SphereCoord, sphereHeatKernelPartial n t (M + 1) u ∂(sphereRadialMeasure n))
      atTop (𝓝 (∫ u : SphereCoord, sphereHeatKernel n t u ∂(sphereRadialMeasure n))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun M => ?_) (integrable_const B)
      (fun M => Filter.Eventually.of_forall fun u => ?_)
      (Filter.Eventually.of_forall fun u => ?_)
    · exact (continuous_finset_sum_real _ fun k _ =>
        continuous_const.mul ((polynomial_continuous (spherePhiPoly n k)).comp continuous_subtype_val)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      calc
        |sphereHeatKernelPartial n t (M + 1) u|
            ≤ ∑ k ∈ Finset.range (M + 1), |sphereHeatKernelTerm n t u k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (M + 1), sphereHeatKernelTerm n t ⟨1, h1mem⟩ k := by
              refine Finset.sum_le_sum fun k _ => ?_
              unfold sphereHeatKernelTerm
              rw [abs_mul, abs_mul, abs_of_pos (sphereMult_pos hn), abs_of_pos (Real.exp_pos _),
                spherePhi_one hn k, mul_one]
              calc
                sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) * |spherePhi n k u.1|
                    ≤ sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) * 1 :=
                      mul_le_mul_of_nonneg_left (abs_spherePhi_le_one hn k u.2)
                        (mul_nonneg (sphereMult_pos hn).le (Real.exp_pos _).le)
                _ = sphereMult n k * Real.exp (-sphereEigenval n k * t / 2) := mul_one _
        _ ≤ B := hs1.sum_le_tsum (Finset.range (M + 1)) (fun k _ => hterm_nn k)
    · exact ((summable_sphereHeatKernelTerm hn ht u).hasSum.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)
  simp_rw [hpart_int] at hdct
  exact tendsto_nhds_unique hdct tendsto_const_nhds

/-- Exact `L²` window limit on `S^{n-1}` at the TV cutoff scale `t_n = (log n + c) / (n - 1)`:
`∫ (p_{t_n} - 1)² dν_{n-1} → exp(exp(-c)) - 1`. -/
theorem tendsto_sphereHeatKernel_l2 (c : ℝ) :
    Tendsto
      (fun n : ℕ => ∫ u : SphereCoord,
        (sphereHeatKernel n ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)) u - 1) ^ 2
          ∂(sphereRadialMeasure n))
      atTop (𝓝 (Real.exp (Real.exp (-c)) - 1)) := by
  set b : ℝ := Real.exp (-c)
  have hsum_b := NormedSpace.expSeries_div_hasSum_exp b
  rw [← Real.exp_eq_exp_ℝ] at hsum_b
  have hsum_tail : ∑' k : ℕ, b ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) = Real.exp b - 1 := by
    have h1 := hsum_b.summable.sum_add_tsum_nat_add 1
    rw [hsum_b.tsum_eq, Finset.sum_range_one] at h1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
    linarith
  rw [← hsum_tail, Metric.tendsto_atTop]
  intro ε hε
  have hs_tail : Summable (fun k : ℕ => b ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsum_b.summable
  have htail_zero : Tendsto
      (fun K : ℕ => ∑' k : ℕ, b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ))
      atTop (𝓝 0) := by
    have hsub : Tendsto
        (fun K : ℕ => (∑' k : ℕ, b ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) -
          ∑ k ∈ Finset.range K, b ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
        atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := ∑' k : ℕ, b ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))).sub
        hs_tail.hasSum.tendsto_sum_nat
      rwa [sub_self] at h
    refine hsub.congr fun K => ?_
    have h1 := hs_tail.sum_add_tsum_nat_add K
    have hcomm : (fun k : ℕ => b ^ (k + K + 1) / (Nat.factorial (k + K + 1) : ℝ)) =
        fun k : ℕ => b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ) := by
      funext k; rw [show k + K + 1 = k + 1 + K by omega]
    rw [hcomm] at h1
    linarith
  obtain ⟨K, hK⟩ := (htail_zero.eventually (Iio_mem_nhds (show 0 < ε / 3 by linarith))).exists
  -- Finite sum over `k ∈ range K` converges termwise
  have hfin : Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range K,
        sphereMult n (k + 1) * Real.exp (-sphereEigenval n (k + 1) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1))))
      atTop (𝓝 (∑ k ∈ Finset.range K, b ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))) := by
    refine tendsto_finset_sum_real _ fun k _ => ?_
    have h := tendsto_sphereMult_mul_exp (k + 1) c
    have hpow : Real.exp (-((k + 1 : ℕ) : ℝ) * c) = b ^ (k + 1) := by
      simp only [b, ← Real.exp_nat_mul]; congr 1; ring
    rwa [hpow] at h
  have hN_fin : ∀ᶠ n : ℕ in atTop,
      |(∑ k ∈ Finset.range K,
          sphereMult n (k + 1) * Real.exp (-sphereEigenval n (k + 1) * ((Real.log (n : ℝ) + c) / ((n : ℝ) - 1)))) -
        (∑ k ∈ Finset.range K, b ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))| < ε / 3 := by
    have h := hfin.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 3))
    filter_upwards [h] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  have hN_log : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) + c :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add
      (tendsto_const_nhds (x := c))).eventually (eventually_ge_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 3).and (hN_log.and hN_fin))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn3, hlc, hfin_close⟩ := hN n hn
  have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  set tn := (Real.log (n : ℝ) + c) / ((n : ℝ) - 1)
  have htn_pos : 0 < tn := div_pos (by linarith) (by linarith)
  have hP1 : ∀ u : SphereCoord, sphereHeatKernelPartial n tn 1 u = 1 := by
    intro u
    unfold sphereHeatKernelPartial sphereHeatKernelTerm sphereEigenval
    simp [sphereMult_zero hn3, spherePhi, spherePhiPoly]
  have hl2_eq : ∫ u : SphereCoord, (sphereHeatKernel n tn u - 1) ^ 2 ∂(sphereRadialMeasure n) =
      ∑' k : ℕ, sphereMult n (k + 1) * Real.exp (-sphereEigenval n (k + 1) * tn) := by
    have h := integral_sphereHeatKernel_sub_partial_sq hn3 htn_pos 1
    simpa [hP1] using h
  have hs_n : Summable (fun k : ℕ => sphereMult n (k + 1) * Real.exp (-sphereEigenval n (k + 1) * tn)) := by
    have h1mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hs2 := (summable_nat_add_iff 1).mpr
      (summable_sphereHeatKernelTerm hn3 (show 0 < 2 * tn by linarith) ⟨1, h1mem⟩)
    refine hs2.congr fun k => ?_
    unfold sphereHeatKernelTerm
    rw [spherePhi_one hn3 (k + 1), mul_one]
    congr 2; ring
  have hsplit_n := hs_n.sum_add_tsum_nat_add K
  have hsplit_b := hs_tail.sum_add_tsum_nat_add K
  have htail_n_le : ∑' k : ℕ, sphereMult n (k + K + 1) * Real.exp (-sphereEigenval n (k + K + 1) * tn) ≤
      ∑' k : ℕ, b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ) := by
    have hs_nK := (summable_nat_add_iff K).mpr hs_n
    have hs_bK : Summable (fun k : ℕ => b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ)) := by
      have h := (summable_nat_add_iff K).mpr hs_tail
      refine h.congr fun k => ?_
      rw [show k + K + 1 = k + 1 + K by omega]
    refine hs_nK.tsum_le_tsum (fun k => ?_) hs_bK
    have hdom := sphereMult_mul_exp_le_pow_div_factorial hn3 hlc (k + K + 1)
    have hpow : Real.exp (-((k + K + 1 : ℕ) : ℝ) * c) = b ^ (k + 1 + K) := by
      simp only [b, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hfac : Nat.factorial (k + K + 1) = Nat.factorial (k + 1 + K) := by congr 1; omega
    rwa [hpow, hfac] at hdom
  have htail_n_nn : 0 ≤ ∑' k : ℕ, sphereMult n (k + K + 1) * Real.exp (-sphereEigenval n (k + K + 1) * tn) :=
    tsum_nonneg fun k => mul_nonneg (sphereMult_pos hn3).le (Real.exp_pos _).le
  have htail_b_nn : 0 ≤ ∑' k : ℕ, b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ) :=
    tsum_nonneg fun k => div_nonneg (pow_nonneg (Real.exp_pos _).le _) (Nat.cast_nonneg _)
  have hcomm_b : ∑' k : ℕ, b ^ (k + K + 1) / (Nat.factorial (k + K + 1) : ℝ) =
      ∑' k : ℕ, b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ) := by
    congr 1; funext k; rw [show k + K + 1 = k + 1 + K by omega]
  rw [hcomm_b] at hsplit_b
  rw [Real.dist_eq, hl2_eq, ← hsplit_n, ← hsplit_b]
  have hdiff_eq : ((∑ k ∈ Finset.range K, sphereMult n (k + 1) * Real.exp (-sphereEigenval n (k + 1) * tn)) +
        ∑' k : ℕ, sphereMult n (k + K + 1) * Real.exp (-sphereEigenval n (k + K + 1) * tn)) -
      ((∑ k ∈ Finset.range K, b ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) +
        ∑' k : ℕ, b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ)) =
      ((∑ k ∈ Finset.range K, sphereMult n (k + 1) * Real.exp (-sphereEigenval n (k + 1) * tn)) -
        (∑ k ∈ Finset.range K, b ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))) +
      ((∑' k : ℕ, sphereMult n (k + K + 1) * Real.exp (-sphereEigenval n (k + K + 1) * tn)) -
        (∑' k : ℕ, b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ))) := by ring
  rw [hdiff_eq]
  have htri := abs_add_le
    ((∑ k ∈ Finset.range K, sphereMult n (k + 1) * Real.exp (-sphereEigenval n (k + 1) * tn)) -
      (∑ k ∈ Finset.range K, b ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)))
    ((∑' k : ℕ, sphereMult n (k + K + 1) * Real.exp (-sphereEigenval n (k + K + 1) * tn)) -
      (∑' k : ℕ, b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ)))
  have htail_abs : |∑' k : ℕ, sphereMult n (k + K + 1) * Real.exp (-sphereEigenval n (k + K + 1) * tn) -
      ∑' k : ℕ, b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ)| ≤
      ∑' k : ℕ, b ^ (k + 1 + K) / (Nat.factorial (k + 1 + K) : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- The TV cutoff profile on `S^{n-1}` is a valid cutoff profile (`IsCutoffProfile`). -/
theorem isCutoffProfile_sphereTVProfile :
    IsCutoffProfile (fun c => gaussianTVProfile (1 / (2 * Real.sqrt 2)) (c / 2)) := by
  have h := (isCutoffProfile_gaussianTV (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt 2))).comp_mul_pos
    (by positivity : (0 : ℝ) < 1 / 2)
  convert h using 1
  funext c; congr 1; ring

/-- **Phase 1b headline theorem (TV cutoff on `S^{n-1}`):**
Under Brownian motion (generator `(1/2) Δ_{S^{n-1}}`) on the unit sphere `S^{n-1}`, the total
variation distance exhibits the exact Gaussian cutoff profile
`erf (exp (-c / 2) / (2 √2)) = gaussianTVProfile (1 / (2 √2)) (c / 2)`
at cutoff time `t_n = log n / (n - 1)` and window `w_n = 1 / (n - 1)`. -/
theorem hasCutoffProfile_sphereTV :
    HasCutoffProfile sphereTV
      (fun n => Real.log (n : ℝ) / ((n : ℝ) - 1))
      (fun n => 1 / ((n : ℝ) - 1))
      (fun c => gaussianTVProfile (1 / (2 * Real.sqrt 2)) (c / 2)) := by
  intro c
  set a : ℝ := Real.exp (-c / 2)
  have ha_pos : 0 < a := Real.exp_pos _
  have hprof_eq : gaussianTVProfile (1 / (2 * Real.sqrt 2)) (c / 2) =
      erf (a / (2 * Real.sqrt 2)) := by
    unfold gaussianTVProfile
    congr 1
    simp only [a]
    rw [show -(c / 2) = -c / 2 by ring]
    ring
  dsimp only
  rw [hprof_eq, Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose `K` so both the uniform `L²` tail and the Hermite TV approximation error are `< ε / 3`
  have hsum_a2 := NormedSpace.expSeries_div_hasSum_exp (a ^ 2)
  rw [← Real.exp_eq_exp_ℝ] at hsum_a2
  have htail_a2 : Tendsto
      (fun K : ℕ => (1 / 2 : ℝ) * Real.sqrt
        (∑' k : ℕ, (a ^ 2) ^ (k + K) / (Nat.factorial (k + K) : ℝ)))
      atTop (𝓝 0) := by
    have hsub : Tendsto
        (fun K : ℕ => Real.exp (a ^ 2) - ∑ k ∈ Finset.range K, (a ^ 2) ^ k / (Nat.factorial k : ℝ))
        atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := Real.exp (a ^ 2))).sub hsum_a2.tendsto_sum_nat
      rwa [sub_self] at h
    have htsum_eq : ∀ K : ℕ,
        ∑' k : ℕ, (a ^ 2) ^ (k + K) / (Nat.factorial (k + K) : ℝ) =
          Real.exp (a ^ 2) - ∑ k ∈ Finset.range K, (a ^ 2) ^ k / (Nat.factorial k : ℝ) := by
      intro K
      have h1 := hsum_a2.summable.sum_add_tsum_nat_add K
      rw [hsum_a2.tsum_eq] at h1
      linarith
    simp_rw [htsum_eq]
    simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsub).const_mul (1 / 2 : ℝ)
  have hK1 : ∀ᶠ K : ℕ in atTop,
      (1 / 2 : ℝ) * Real.sqrt (∑' k : ℕ, (a ^ 2) ^ (k + K) / (Nat.factorial (k + K) : ℝ)) < ε / 3 :=
    htail_a2.eventually (Iio_mem_nhds (by linarith))
  have hK2 : ∀ᶠ K : ℕ in atTop,
      |((1 / 2 : ℝ) * ∫ z : ℝ, |hermitePartialSum a K z - 1| * stdGaussianPDF z) -
        erf (a / (2 * Real.sqrt 2))| < ε / 3 := by
    have h := (tendsto_hermitePartialSum_tv ha_pos).eventually
      (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 3))
    filter_upwards [h] with K hK
    simpa [Metric.mem_ball, Real.dist_eq] using hK
  obtain ⟨K, hK_tail, hK_herm⟩ := (hK1.and hK2).exists
  -- Step 2: For this fixed `K`, show `tvDistance (sphereRadialMeasure n) (P_{K,n}) → (1/2) ∫ |H_K - 1| φ`
  let t : ℕ → ℝ := fun n => Real.log (n : ℝ) / ((n : ℝ) - 1) + c * (1 / ((n : ℝ) - 1))
  have ht_eq : ∀ n : ℕ, t n = (Real.log (n : ℝ) + c) / ((n : ℝ) - 1) := by
    intro n; dsimp only [t]; ring
  let coeff : ℕ → ℕ → ℝ := fun n k =>
    sphereMult n k * Real.exp (-sphereEigenval n k * t n / 2) / (Real.sqrt (n : ℝ)) ^ k
  have hcoeff_tend : ∀ k : ℕ, Tendsto (fun n => coeff n k) atTop (𝓝 (a ^ k / (Nat.factorial k : ℝ))) := by
    intro k
    have h := tendsto_sphereMult_div_sqrt_pow_mul_exp k c
    have ha_pow : Real.exp (-(k : ℝ) * c / 2) = a ^ k := by
      simp only [a, ← Real.exp_nat_mul]; congr 1; ring
    rw [ha_pow] at h
    refine h.congr fun n => ?_
    dsimp only [coeff]
    rw [ht_eq n]
  -- Define `f n z = |∑_{k < K} coeff n k * rescaledSpherePhi n k z - 1|`
  let f : ℕ → ℝ → ℝ := fun n z =>
    |(∑ k ∈ Finset.range K, coeff n k * rescaledSpherePhi n k z) - 1|
  have hf_cont : ∀ n : ℕ, Continuous (f n) := by
    intro n
    refine ((continuous_finset_sum_real _ fun k _ => ?_).sub continuous_const).abs
    exact continuous_const.mul (continuous_const.mul
      ((polynomial_continuous (spherePhiPoly n k)).comp (continuous_id.div_const _)))
  have hf_tend : ∀ z : ℝ, Tendsto (fun n => f n z) atTop (𝓝 |hermitePartialSum a K z - 1|) := by
    intro z
    have hsum : Tendsto (fun n => ∑ k ∈ Finset.range K, coeff n k * rescaledSpherePhi n k z)
        atTop (𝓝 (hermitePartialSum a K z)) := by
      unfold hermitePartialSum
      exact tendsto_finset_sum_real _ fun k _ => (hcoeff_tend k).mul (tendsto_rescaledSpherePhi k z)
    exact (hsum.sub tendsto_const_nhds).abs
  -- Uniform polynomial bound on `f n z` for `n ≥ 6` (choose `N0` where all `coeff n k` are bounded!)
  -- Even simpler: `coeff n k` converges, so `∃ M_k, ∀ n, |coeff n k| ≤ M_k`!
  have hcoeff_bdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |coeff n k| ≤ M := by
    intro k
    have h := (hcoeff_tend k).norm
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds
      (show ‖a ^ k / (Nat.factorial k : ℝ)‖ < ‖a ^ k / (Nat.factorial k : ℝ)‖ + 1 by linarith)))
    let M0 := ∑ n ∈ Finset.range N, |coeff n k|
    refine ⟨max M0 (‖a ^ k / (Nat.factorial k : ℝ)‖ + 1), by positivity, fun n => ?_⟩
    by_cases hn : n < N
    · exact le_trans (Finset.single_le_sum (f := fun i => |coeff i k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn)) (le_max_left _ _)
    · have hle := (hN n (by omega)).le
      rw [Real.norm_eq_abs] at hle
      exact le_trans hle (le_max_right _ _)
  have hterm_bdd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 6 ≤ n → k < K → ∀ z : ℝ,
      |coeff n k * rescaledSpherePhi n k z| ≤ B * (1 + |z| ^ K) := by
    intro k
    obtain ⟨M, hM, hMb⟩ := hcoeff_bdd k
    obtain ⟨C, hC, hCb⟩ := exists_rescaledSpherePhi_bound k
    refine ⟨2 * M * C, by positivity, fun n hn hk z => ?_⟩
    rw [abs_mul]
    have hpow : 1 + |z| ^ k ≤ 2 * (1 + |z| ^ K) := by
      rcases le_or_gt |z| 1 with hz | hz
      · have h1 : |z| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hz
        have h2 : 0 ≤ |z| ^ K := pow_nonneg (abs_nonneg _) _
        linarith
      · have h1 : |z| ^ k ≤ |z| ^ K := pow_le_pow_right₀ hz.le (by omega)
        have h2 : 0 ≤ |z| ^ K := pow_nonneg (abs_nonneg _) _
        linarith
    calc
      |coeff n k| * |rescaledSpherePhi n k z|
          ≤ M * (C * (1 + |z| ^ k)) := mul_le_mul (hMb n) (hCb n (by omega) z) (abs_nonneg _) hM
      _ = M * C * (1 + |z| ^ k) := by ring
      _ ≤ M * C * (2 * (1 + |z| ^ K)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * M * C * (1 + |z| ^ K) := by ring
  choose B hB_nn hB_le using hterm_bdd
  have hf_bound : ∀ n : ℕ, 6 ≤ n → ∀ z : ℝ,
      |f n z| ≤ ((∑ k ∈ Finset.range K, B k) + 1) * (1 + |z| ^ K) := by
    intro n hn z
    dsimp only [f]
    rw [abs_abs]
    have hsum_le : |∑ k ∈ Finset.range K, coeff n k * rescaledSpherePhi n k z| ≤
        (∑ k ∈ Finset.range K, B k) * (1 + |z| ^ K) := by
      calc
        |∑ k ∈ Finset.range K, coeff n k * rescaledSpherePhi n k z|
            ≤ ∑ k ∈ Finset.range K, |coeff n k * rescaledSpherePhi n k z| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, B k * (1 + |z| ^ K) :=
              Finset.sum_le_sum fun k hk => hB_le k n hn (Finset.mem_range.mp hk) z
        _ = (∑ k ∈ Finset.range K, B k) * (1 + |z| ^ K) := by rw [Finset.sum_mul]
    have h1_le : (1 : ℝ) ≤ 1 + |z| ^ K := by linarith [pow_nonneg (abs_nonneg z) K]
    calc
      |(∑ k ∈ Finset.range K, coeff n k * rescaledSpherePhi n k z) - 1|
          ≤ |∑ k ∈ Finset.range K, coeff n k * rescaledSpherePhi n k z| + 1 := by
            simpa using abs_sub _ (1 : ℝ)
      _ ≤ (∑ k ∈ Finset.range K, B k) * (1 + |z| ^ K) + (1 + |z| ^ K) := add_le_add hsum_le h1_le
      _ = ((∑ k ∈ Finset.range K, B k) + 1) * (1 + |z| ^ K) := by ring
  have hpartial_tend : Tendsto
      (fun n : ℕ => tvDistance (sphereRadialMeasure n) (sphereHeatKernelPartial n (t n) K))
      atTop (𝓝 ((1 / 2 : ℝ) * ∫ z : ℝ, |hermitePartialSum a K z - 1| * stdGaussianPDF z)) := by
    have h := (tendsto_integral_sphereRadialMeasure_rescaled hf_cont hf_tend
      (add_nonneg (Finset.sum_nonneg fun k _ => hB_nn k) zero_le_one) hf_bound).const_mul (1 / 2 : ℝ)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    unfold tvDistance
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [f, coeff, rescaledSpherePhi, sphereHeatKernelPartial, sphereHeatKernelTerm]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow_ne : (Real.sqrt (n : ℝ)) ^ k ≠ 0 := pow_ne_zero k hsq_ne
    rw [mul_div_cancel_left₀ _ hsq_ne]
    field_simp [hpow_ne]
  -- Step 3: Assemble the 3-epsilon bound for all sufficiently large `n`
  have hN_partial : ∀ᶠ n : ℕ in atTop,
      |tvDistance (sphereRadialMeasure n) (sphereHeatKernelPartial n (t n) K) -
        (1 / 2 : ℝ) * ∫ z : ℝ, |hermitePartialSum a K z - 1| * stdGaussianPDF z| < ε / 3 := by
    have h := hpartial_tend.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 3))
    filter_upwards [h] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  have hN_log : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) + c :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add
      (tendsto_const_nhds (x := c))).eventually (eventually_ge_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 3).and (hN_log.and hN_partial))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn3, hlc, hpart_close⟩ := hN n hn
  have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have ht_pos : 0 < t n := by
    rw [ht_eq n]; exact div_pos (by linarith) (by linarith)
  -- Bound the tail at `(n, t n)` by `∑' k, (a²)^(k+K) / (k+K)!`
  have hs_tail_a2 : Summable (fun k : ℕ => (a ^ 2) ^ (k + K) / (Nat.factorial (k + K) : ℝ)) :=
    (summable_nat_add_iff K).mpr hsum_a2.summable
  have hs_tail_n : Summable (fun k : ℕ =>
      sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t n)) := by
    have h1mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hs2 := (summable_nat_add_iff K).mpr
      (summable_sphereHeatKernelTerm hn3 (show 0 < 2 * t n by linarith) ⟨1, h1mem⟩)
    refine hs2.congr fun k => ?_
    unfold sphereHeatKernelTerm
    rw [spherePhi_one hn3 (k + K), mul_one]
    congr 2; ring
  have htail_le : ∑' k : ℕ, sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t n) ≤
      ∑' k : ℕ, (a ^ 2) ^ (k + K) / (Nat.factorial (k + K) : ℝ) := by
    refine hs_tail_n.tsum_le_tsum (fun k => ?_) hs_tail_a2
    rw [ht_eq n]
    have hdom := sphereMult_mul_exp_le_pow_div_factorial hn3 hlc (k + K)
    have hpow_eq : Real.exp (-((k + K : ℕ) : ℝ) * c) = (a ^ 2) ^ (k + K) := by
      simp only [a, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rwa [hpow_eq] at hdom
  have htail_close :
      |sphereTV n (t n) - tvDistance (sphereRadialMeasure n) (sphereHeatKernelPartial n (t n) K)| < ε / 3 := by
    calc
      |sphereTV n (t n) - tvDistance (sphereRadialMeasure n) (sphereHeatKernelPartial n (t n) K)|
          ≤ (1 / 2 : ℝ) * Real.sqrt
              (∑' k : ℕ, sphereMult n (k + K) * Real.exp (-sphereEigenval n (k + K) * t n)) :=
            abs_sphereTV_sub_partial_le hn3 ht_pos K
      _ ≤ (1 / 2 : ℝ) * Real.sqrt
              (∑' k : ℕ, (a ^ 2) ^ (k + K) / (Nat.factorial (k + K) : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htail_le) (by norm_num)
      _ < ε / 3 := hK_tail
  rw [Real.dist_eq]
  have htri : |sphereTV n (t n) - erf (a / (2 * Real.sqrt 2))| ≤
      |sphereTV n (t n) - tvDistance (sphereRadialMeasure n) (sphereHeatKernelPartial n (t n) K)| +
      |tvDistance (sphereRadialMeasure n) (sphereHeatKernelPartial n (t n) K) -
        ((1 / 2 : ℝ) * ∫ z : ℝ, |hermitePartialSum a K z - 1| * stdGaussianPDF z)| +
      |((1 / 2 : ℝ) * ∫ z : ℝ, |hermitePartialSum a K z - 1| * stdGaussianPDF z) -
        erf (a / (2 * Real.sqrt 2))| := by
    have h1 := abs_sub_le (sphereTV n (t n))
      (tvDistance (sphereRadialMeasure n) (sphereHeatKernelPartial n (t n) K))
      (erf (a / (2 * Real.sqrt 2)))
    have h2 := abs_sub_le
      (tvDistance (sphereRadialMeasure n) (sphereHeatKernelPartial n (t n) K))
      ((1 / 2 : ℝ) * ∫ z : ℝ, |hermitePartialSum a K z - 1| * stdGaussianPDF z)
      (erf (a / (2 * Real.sqrt 2)))
    linarith
  linarith

end SymmetricSpaceCutoff
