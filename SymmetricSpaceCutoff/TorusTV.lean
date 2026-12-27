module

public import SymmetricSpaceCutoff.Torus
public import SymmetricSpaceCutoff.Lindeberg

/-!
# Exact Total Variation Cutoff Profile on the Flat Torus `𝕋ⁿ`

Completes **Phase 1a** of `ROADMAP.md` by proving the exact total variation cutoff profile for
Brownian motion on the `n`-dimensional flat torus `𝕋ⁿ = (ℝ / 2πℤ)ⁿ`:

- `hasCutoffProfile_torusTV`: at `t_n = log n` and `w_n = 1`,
  `torusTV n (log n + c) → erf ((1 / 2) * exp (-c / 2)) = gaussianTVProfile (1 / 2) (c / 2)`.
- `isCutoffProfile_torusTVProfile`: the limiting profile `c ↦ gaussianTVProfile (1 / 2) (c / 2)`
  satisfies `IsCutoffProfile` and is continuous.

The proof combines:
1. `tvDistance_eq_integral_negPart`, writing `d_TV = E[max (1 - exp (log p_t^{(n)})) 0]` where
   `y ↦ max (1 - exp y) 0` is bounded in `[0, 1]` and `1`-Lipschitz.
2. Second-order log-Taylor expansion + `L²` Law of Large Numbers on `n⁻¹ ∑ cos² θ_j → 1/2`,
   showing `E[|log p_{log n + c}^{(n)} - (σ S_n - σ² / 2)|] → 0` with `σ = √2 exp(-c / 2)`
   and `S_n = n⁻¹/² ∑ √2 cos θ_j`.
3. `lindeberg_tendsto_expect_lipschitz` + `stdGaussian_expect_max_one_sub_exp` from `Lindeberg.lean`.
-/

open Filter Topology MeasureTheory BigOperators

public section

namespace SymmetricSpaceCutoff

/-! ### 1. Elementary Analytic Lemmas -/

/-- The bounded `1`-Lipschitz function `g(y) = max (1 - exp y) 0`. -/
private noncomputable def negPartOneSubExp (y : ℝ) : ℝ :=
  max (1 - Real.exp y) 0

private lemma negPartOneSubExp_mem_Icc (y : ℝ) :
    negPartOneSubExp y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold negPartOneSubExp
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  linarith [Real.exp_pos y]

private lemma abs_negPartOneSubExp_le_one (y : ℝ) : |negPartOneSubExp y| ≤ 1 := by
  have h := negPartOneSubExp_mem_Icc y
  rw [abs_of_nonneg h.1]
  exact h.2

/-- `y ↦ max (1 - exp y) 0` is `1`-Lipschitz on `ℝ`. -/
private lemma abs_negPartOneSubExp_sub_le (y₁ y₂ : ℝ) :
    |negPartOneSubExp y₁ - negPartOneSubExp y₂| ≤ |y₁ - y₂| := by
  -- Note `max (1 - exp y) 0 = 1 - exp (min y 0)` and `exp` is `1`-Lipschitz on `(-∞, 0]`.
  have hrew : ∀ y : ℝ, negPartOneSubExp y = 1 - Real.exp (min y 0) := by
    intro y
    unfold negPartOneSubExp
    rcases le_or_gt y 0 with hy | hy
    · rw [min_eq_left hy, max_eq_left]
      have : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
      linarith
    · rw [min_eq_right hy.le, Real.exp_zero, sub_self, max_eq_right]
      have : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
      linarith
  rw [hrew y₁, hrew y₂]
  have hsub : (1 - Real.exp (min y₁ 0)) - (1 - Real.exp (min y₂ 0)) =
      Real.exp (min y₂ 0) - Real.exp (min y₁ 0) := by ring
  rw [hsub]
  -- `|exp a - exp b| ≤ |a - b|` for `a, b ≤ 0` via `exp x - 1 ≤ x`? Even simpler: FTC on `exp`!
  have hexp_lip : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 → |Real.exp a - Real.exp b| ≤ |a - b| := by
    intro a b ha hb
    have hftc : Real.exp a - Real.exp b = ∫ t in b..a, Real.exp t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_exp x)
        (Real.continuous_exp.intervalIntegrable b a)).symm
    rw [hftc]
    rcases le_or_gt b a with hba | hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      calc
        |∫ t in b..a, Real.exp t|
            ≤ ∫ t in b..a, |Real.exp t| := intervalIntegral.abs_integral_le_integral_abs hba
        _ ≤ ∫ _t in b..a, (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on hba
                (Real.continuous_exp.abs.intervalIntegrable b a)
                (continuous_const.intervalIntegrable b a) fun t ht => ?_
              rw [abs_of_pos (Real.exp_pos t)]
              exact Real.exp_le_one_iff.mpr (le_trans ht.2 ha)
        _ = a - b := by simp
    · rw [abs_of_neg (sub_neg.mpr hab), intervalIntegral.integral_symm a b, abs_neg]
      calc
        |∫ t in a..b, Real.exp t|
            ≤ ∫ t in a..b, |Real.exp t| := intervalIntegral.abs_integral_le_integral_abs hab.le
        _ ≤ ∫ _t in a..b, (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on hab.le
                (Real.continuous_exp.abs.intervalIntegrable a b)
                (continuous_const.intervalIntegrable a b) fun t ht => ?_
              rw [abs_of_pos (Real.exp_pos t)]
              exact Real.exp_le_one_iff.mpr (le_trans ht.2 hb)
        _ = -(a - b) := by simp
  have h1 := hexp_lip (min y₂ 0) (min y₁ 0) (min_le_right _ _) (min_le_right _ _)
  have hmin : |min y₂ 0 - min y₁ 0| ≤ |y₁ - y₂| := by
    rw [abs_le]
    rcases le_or_gt y₁ 0 with h1 | h1 <;> rcases le_or_gt y₂ 0 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; constructor <;> linarith [le_abs_self (y₁ - y₂), neg_le_abs (y₁ - y₂)]
    · rw [min_eq_left h1, min_eq_right h2.le]; constructor <;> linarith [le_abs_self (y₁ - y₂), neg_le_abs (y₁ - y₂)]
    · rw [min_eq_right h1.le, min_eq_left h2]; constructor <;> linarith [le_abs_self (y₁ - y₂), neg_le_abs (y₁ - y₂)]
    · rw [min_eq_right h1.le, min_eq_right h2.le, sub_self]; constructor <;> linarith [abs_nonneg (y₁ - y₂)]
  exact le_trans h1 hmin

/-- Second-order log Taylor bound: `|log (1 + u) - (u - u² / 2)| ≤ |u|³` for `|u| ≤ 1 / 2`. -/
private lemma abs_log_one_add_sub_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 := by
  -- Use FTC on `F(t) = log (1 + t) - (t - t² / 2)`, with `F'(t) = t² / (1 + t)` on `|t| ≤ 1/2`.
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun x : ℝ => Real.log (1 + x) - (x - x ^ 2 / 2)) (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 2 := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [Set.uIcc_of_le hu0] at ht
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2, ht.1, ht.2]
      · rw [Set.uIcc_of_ge hu0.le] at ht
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2, ht.1, ht.2]
    have hpos : 0 < 1 + t := by linarith [(abs_le.mp ht_abs).1]
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using h1.log hpos.ne'
    have hquad : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact (hasDerivAt_id t).sub hsq
    convert hlog.sub hquad using 1
    field_simp [hpos.ne']
    ring
  have hcont : ContinuousOn (fun t : ℝ => t ^ 2 / (1 + t)) (Set.uIcc 0 u) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have ht_lo : -1 / 2 ≤ t := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [Set.uIcc_of_le hu0] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_ge hu0.le] at ht; linarith [(abs_le.mp hu).1, ht.1]
    linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  simp only [add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at hftc
  rw [← hftc]
  -- Bound `|t² / (1 + t)| ≤ 2 * t²` on `|t| ≤ 1/2`, so `|∫₀ᵘ ...| ≤ (2 / 3) * |u|³ ≤ |u|³`
  have hderiv_cub : ∀ x ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ => 2 * t ^ 3 / 3) (2 * x ^ 2) x := by
    intro x _
    convert ((hasDerivAt_pow 3 x).const_mul 2).div_const 3 using 1; ring
  have hint_sq : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2) volume 0 u :=
    (by fun_prop : Continuous _).intervalIntegrable 0 u
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]
    calc
      |∫ t in (0 : ℝ)..u, t ^ 2 / (1 + t)|
          ≤ ∫ t in (0 : ℝ)..u, |t ^ 2 / (1 + t)| := intervalIntegral.abs_integral_le_integral_abs hu0
      _ ≤ ∫ t in (0 : ℝ)..u, 2 * t ^ 2 := by
            refine intervalIntegral.integral_mono_on hu0
              (hcont.abs.intervalIntegrable) hint_sq fun t ht => ?_
            have hpos : 0 < 1 + t := by linarith [ht.1]
            rw [abs_of_nonneg (div_nonneg (sq_nonneg t) hpos.le)]
            have h1 : t ^ 2 / (1 + t) ≤ t ^ 2 / (1 / 2) :=
              div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) (by linarith [ht.1])
            linarith
      _ = 2 * u ^ 3 / 3 := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_cub hint_sq]
            ring
      _ ≤ u ^ 3 := by nlinarith [pow_nonneg hu0 3]
  · rw [abs_of_neg hu0, intervalIntegral.integral_symm u 0, abs_neg]
    calc
      |∫ t in u..(0 : ℝ), t ^ 2 / (1 + t)|
          ≤ ∫ t in u..(0 : ℝ), |t ^ 2 / (1 + t)| := intervalIntegral.abs_integral_le_integral_abs hu0.le
      _ ≤ ∫ t in u..(0 : ℝ), 2 * t ^ 2 := by
            refine intervalIntegral.integral_mono_on hu0.le
              ((hcont.mono (by rw [Set.uIcc_comm])).abs.intervalIntegrable)
              ((by fun_prop : Continuous _).intervalIntegrable u 0) fun t ht => ?_
            have hlo : -1 / 2 ≤ t := by linarith [(abs_le.mp hu).1, ht.1]
            have hpos : 0 < 1 + t := by linarith
            rw [abs_of_nonneg (div_nonneg (sq_nonneg t) hpos.le)]
            have h1 : t ^ 2 / (1 + t) ≤ t ^ 2 / (1 / 2) :=
              div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) (by linarith)
            linarith
      _ = -(2 * u ^ 3 / 3) := by
            have hderiv_cub' : ∀ x ∈ Set.uIcc u (0 : ℝ),
                HasDerivAt (fun t : ℝ => 2 * t ^ 3 / 3) (2 * x ^ 2) x := fun x _ => by
              convert ((hasDerivAt_pow 3 x).const_mul 2).div_const 3 using 1; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_cub'
              ((by fun_prop : Continuous _).intervalIntegrable u 0)]
            ring
      _ ≤ (-u) ^ 3 := by nlinarith [pow_nonneg (by linarith : 0 ≤ -u) 3]

/-! ### 2. `L²` Law of Large Numbers for `n⁻¹ ∑ cos² θ_j → 1/2` -/

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hfa.add hfs

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Under `torusMeasure n`, `∫ |n⁻¹ ∑ (cos² θ_j - 1/2)| dμ_n ≤ 1 / √n` for `n ≥ 1`. -/
private lemma integral_abs_avg_cos_sq_sub_half_le (n : ℕ) (hn : 1 ≤ n) :
    ∫ θ : Fin n → ℝ, |(∑ j : Fin n, ((Real.cos (θ j)) ^ 2 - 1 / 2)) / (n : ℝ)| ∂(torusMeasure n) ≤
      1 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set Y : ℝ → ℝ := fun x => (Real.cos x) ^ 2 - 1 / 2
  have hY_cont : Continuous Y := by unfold Y; fun_prop
  have hY_bdd : ∀ x, |Y x| ≤ 1 := by
    intro x; unfold Y
    have h0 : 0 ≤ (Real.cos x) ^ 2 := sq_nonneg _
    have h1 : (Real.cos x) ^ 2 ≤ 1 := by nlinarith [Real.abs_cos_le_one x, abs_le.mp (Real.abs_cos_le_one x)]
    rw [abs_le]; constructor <;> linarith
  have hY_mean : ∫ x, Y x ∂circleMeasure = 0 := by
    unfold Y
    have hcos2 : Integrable (fun x => (Real.cos x) ^ 2) circleMeasure :=
      Integrable.of_bound (by fun_prop : Continuous (fun x => (Real.cos x) ^ 2)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [abs_le.mp (Real.abs_cos_le_one x)])
    rw [integral_sub hcos2 (integrable_const _), integral_cos_sq_circleMeasure,
      integral_const, probReal_univ, one_smul, sub_self]
  set S : (Fin n → ℝ) → ℝ := fun θ => (∑ j : Fin n, Y (θ j)) / (n : ℝ)
  have hS_cont : Continuous S := by
    unfold S
    fun_prop
  have hS_bdd : ∀ θ, |S θ| ≤ 1 := by
    intro θ; unfold S
    rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
    calc
      |∑ j : Fin n, Y (θ j)|
          ≤ ∑ j : Fin n, |Y (θ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hY_bdd (θ j)
      _ = (n : ℝ) := by simp
  have hS_int : Integrable (fun θ => |S θ|) (torusMeasure n) :=
    Integrable.of_bound hS_cont.abs.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs, abs_abs]; exact hS_bdd θ)
  have hS2_int : Integrable (fun θ => (S θ) ^ 2) (torusMeasure n) :=
    Integrable.of_bound (hS_cont.pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [abs_le.mp (hS_bdd θ)])
  -- Cauchy–Schwarz: `(∫ |S|)² ≤ ∫ S²`
  have hcs : (∫ θ, |S θ| ∂(torusMeasure n)) ^ 2 ≤ ∫ θ, (S θ) ^ 2 ∂(torusMeasure n) := by
    set m : ℝ := ∫ θ, |S θ| ∂(torusMeasure n)
    have hnn : 0 ≤ ∫ θ, (|S θ| - m) ^ 2 ∂(torusMeasure n) :=
      integral_nonneg fun θ => sq_nonneg _
    have hexp : ∀ θ, (|S θ| - m) ^ 2 = (S θ) ^ 2 - 2 * m * |S θ| + m ^ 2 := by
      intro θ; rw [sub_sq, sq_abs]; ring
    simp_rw [hexp] at hnn
    have hsub_int : Integrable (fun θ => (S θ) ^ 2 - 2 * m * |S θ|) (torusMeasure n) :=
      hS2_int.sub (hS_int.const_mul (2 * m))
    rw [integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hS2_int (hS_int.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    change 0 ≤ (∫ θ, (S θ) ^ 2 ∂(torusMeasure n)) - 2 * m * m + m ^ 2 at hnn
    linarith
  -- Compute `∫ S² = n⁻² * ∑_{j, k} ∫ Y(θ_j) Y(θ_k) ≤ 1 / n`
  have hl2_le : ∫ θ, (S θ) ^ 2 ∂(torusMeasure n) ≤ 1 / (n : ℝ) := by
    have hsq_expand : ∀ θ : Fin n → ℝ,
        (S θ) ^ 2 = ((n : ℝ) ^ 2)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, Y (θ j) * Y (θ k) := by
      intro θ; unfold S
      rw [div_pow, div_eq_inv_mul, sq (∑ j : Fin n, Y (θ j)), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hsq_expand]
    rw [integral_const_mul]
    have hint_jk : ∀ j k : Fin n, Integrable (fun θ : Fin n → ℝ => Y (θ j) * Y (θ k)) (torusMeasure n) := by
      intro j k
      exact Integrable.of_bound
        ((hY_cont.comp (continuous_apply j)).mul (hY_cont.comp (continuous_apply k))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |Y (θ j)| * |Y (θ k)| ≤ 1 * 1 := mul_le_mul (hY_bdd _) (hY_bdd _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1)
    rw [integral_finset_sum_real Finset.univ fun j _ =>
      integrable_finset_sum_real Finset.univ fun k _ => hint_jk j k]
    have hterm_le : ∀ j : Fin n,
        ∫ θ : Fin n → ℝ, (∑ k : Fin n, Y (θ j) * Y (θ k)) ∂(torusMeasure n) ≤ 1 := by
      intro j
      rw [integral_finset_sum_real Finset.univ fun k _ => hint_jk j k]
      have hcross : ∀ k : Fin n,
          ∫ θ : Fin n → ℝ, Y (θ j) * Y (θ k) ∂(torusMeasure n) =
            if j = k then ∫ x, (Y x) ^ 2 ∂circleMeasure else 0 := by
        intro k
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte]
          -- Single-coordinate marginal integral on `Measure.pi`
          have hprod_eq : (fun θ : Fin n → ℝ => Y (θ j) * Y (θ j)) =
              fun θ => ∏ i : Fin n, (if i = j then (Y (θ i)) ^ 2 else (1 : ℝ)) := by
            funext θ
            rw [Finset.prod_ite_eq' Finset.univ j (fun i => (Y (θ i)) ^ 2)]
            simp [sq]
          rw [hprod_eq]
          unfold torusMeasure
          rw [integral_fintype_prod_eq_prod (f := fun i x => if i = j then (Y x) ^ 2 else (1 : ℝ))]
          have hfac : ∀ i : Fin n,
              (∫ x, (if i = j then (Y x) ^ 2 else (1 : ℝ)) ∂circleMeasure) =
                if i = j then ∫ x, (Y x) ^ 2 ∂circleMeasure else 1 := by
            intro i; by_cases hij : i = j <;> simp [hij, integral_const, probReal_univ]
          simp_rw [hfac]
          rw [Finset.prod_ite_eq' Finset.univ j (fun _ => ∫ x, (Y x) ^ 2 ∂circleMeasure)]
          simp
        · simp only [hjk, ↓reduceIte]
          have hprod_eq : (fun θ : Fin n → ℝ => Y (θ j) * Y (θ k)) =
              fun θ => ∏ i : Fin n, (if i = j then Y (θ i) else if i = k then Y (θ i) else 1) := by
            funext θ
            have h1 : ∏ i : Fin n, (if i = j then Y (θ i) else if i = k then Y (θ i) else 1) =
                Y (θ j) * ∏ i ∈ Finset.univ.erase j, (if i = k then Y (θ i) else 1) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
              simp only [↓reduceIte]
              congr 1
              refine Finset.prod_congr rfl fun i hi => ?_
              have hij : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [hij]
            rw [h1]
            have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
            rw [Finset.prod_ite_eq' (Finset.univ.erase j) k (fun i => Y (θ i))]
            simp [hk_mem]
          rw [hprod_eq]
          unfold torusMeasure
          rw [integral_fintype_prod_eq_prod
            (f := fun i x => if i = j then Y x else if i = k then Y x else (1 : ℝ))]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hY_mean])
      simp_rw [hcross]
      rw [Finset.sum_ite_eq Finset.univ j (fun _ => ∫ x, (Y x) ^ 2 ∂circleMeasure)]
      simp only [Finset.mem_univ, ↓reduceIte]
      calc
        ∫ x, (Y x) ^ 2 ∂circleMeasure
            ≤ ∫ _x, (1 : ℝ) ∂circleMeasure := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
                (integrable_const 1) (Filter.Eventually.of_forall fun x => ?_)
              dsimp only
              nlinarith [abs_le.mp (hY_bdd x)]
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    calc
      ((n : ℝ) ^ 2)⁻¹ * ∑ j : Fin n, ∫ θ : Fin n → ℝ, (∑ k : Fin n, Y (θ j) * Y (θ k)) ∂(torusMeasure n)
          ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ _j : Fin n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm_le j) (by positivity)
      _ = 1 / (n : ℝ) := by simp; field_simp [hn_pos.ne']
  have hsq : (∫ θ, |S θ| ∂(torusMeasure n)) ^ 2 ≤ (1 / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
    exact le_trans hcs hl2_le
  have hnn : 0 ≤ ∫ θ, |S θ| ∂(torusMeasure n) := integral_nonneg fun θ => abs_nonneg _
  nlinarith [show 0 ≤ 1 / Real.sqrt (n : ℝ) by positivity]

/-! ### 3. Exact Total Variation Cutoff Profile on `𝕋ⁿ` -/

/-- The limiting TV cutoff profile `c ↦ erf ((1 / 2) * exp (-c / 2))` on `𝕋ⁿ` is a valid
continuous cutoff profile. -/
theorem isCutoffProfile_torusTVProfile :
    IsCutoffProfile (fun c => gaussianTVProfile (1 / 2) (c / 2)) := by
  have h := (isCutoffProfile_gaussianTV (by norm_num : (0 : ℝ) < 1 / 2)).comp_mul_pos
    (by norm_num : (0 : ℝ) < 1 / 2)
  have heq : (fun c : ℝ => gaussianTVProfile (1 / 2) ((1 / 2 : ℝ) * c)) =
      fun c => gaussianTVProfile (1 / 2) (c / 2) := funext fun c => by ring_nf
  rwa [heq] at h

theorem continuous_torusTVProfile :
    Continuous (fun c => gaussianTVProfile (1 / 2) (c / 2)) :=
  (continuous_gaussianTVProfile (1 / 2)).comp (continuous_id.div_const 2)

/-- **Exact Total Variation Cutoff Profile on the Flat Torus `𝕋ⁿ` (Phase 1a):**
For Brownian motion on `𝕋ⁿ` with generator `(1/2) Δ`, at cutoff time `t_n = log n` and window
`w_n = 1`,
`torusTV n (log n + c) → erf ((1 / 2) * exp (-c / 2))` for every `c ∈ ℝ`. -/
theorem hasCutoffProfile_torusTV :
    HasCutoffProfile torusTV (fun n => Real.log (n : ℝ)) (fun _ => 1)
      (fun c => gaussianTVProfile (1 / 2) (c / 2)) := by
  intro c
  simp only [mul_one]
  set σ : ℝ := Real.sqrt 2 * Real.exp (-c / 2)
  have hσ_pos : 0 < σ := mul_pos (Real.sqrt_pos.mpr two_pos) (Real.exp_pos _)
  have hσ_sq_half : σ ^ 2 / 2 = Real.exp (-c) := by
    simp only [σ, mul_pow, Real.sq_sqrt two_pos.le, ← Real.exp_nat_mul]
    have : (2 : ℕ) * (-c / 2) = -c := by push_cast; ring
    rw [this]; ring
  have hprofile_eq : gaussianTVProfile (1 / 2) (c / 2) =
      ∫ z : ℝ, negPartOneSubExp (σ * z - σ ^ 2 / 2) * stdGaussianPDF z := by
    unfold gaussianTVProfile negPartOneSubExp
    rw [stdGaussian_expect_max_one_sub_exp hσ_pos]
    congr 1
    simp only [σ]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hsqrt2_ne]
  rw [hprofile_eq]
  -- Define `X θ = √2 * cos θ` (mean 0, variance 1, bounded by √2) and `f z = negPartOneSubExp (σ z - σ² / 2)`
  set X : ℝ → ℝ := fun θ => Real.sqrt 2 * Real.cos θ
  set f : ℝ → ℝ := fun z => negPartOneSubExp (σ * z - σ ^ 2 / 2)
  have hX_meas : Measurable X := by unfold X; fun_prop
  have hX_bdd : ∀ θ, |X θ| ≤ Real.sqrt 2 := by
    intro θ; unfold X
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
    calc Real.sqrt 2 * |Real.cos θ| ≤ Real.sqrt 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := mul_one _
  have hX_mean : ∫ θ, X θ ∂circleMeasure = 0 := by
    unfold X
    rw [integral_const_mul]
    have h1 := integral_cos_nat_mul_circleMeasure (k := 1) one_pos
    simpa [Nat.cast_one, one_mul] using congrArg (Real.sqrt 2 * ·) h1
  have hX_var : ∫ θ, (X θ) ^ 2 ∂circleMeasure = 1 := by
    unfold X
    have : (fun θ => (Real.sqrt 2 * Real.cos θ) ^ 2) = fun θ => 2 * (Real.cos θ) ^ 2 :=
      funext fun θ => by rw [mul_pow, Real.sq_sqrt two_pos.le]
    rw [this, integral_const_mul, integral_cos_sq_circleMeasure]
    ring
  have hf_lip : ∀ x y, |f x - f y| ≤ σ * |x - y| := by
    intro x y; unfold f
    have h1 := abs_negPartOneSubExp_sub_le (σ * x - σ ^ 2 / 2) (σ * y - σ ^ 2 / 2)
    have h2 : (σ * x - σ ^ 2 / 2) - (σ * y - σ ^ 2 / 2) = σ * (x - y) := by ring
    rw [h2, abs_mul, abs_of_pos hσ_pos] at h1
    exact h1
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x => abs_negPartOneSubExp_le_one _
  have hclt : Tendsto
      (fun n : ℕ => ∫ θ : Fin n → ℝ,
        f ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)) ∂(torusMeasure n))
      atTop (𝓝 (∫ z : ℝ, f z * stdGaussianPDF z)) :=
    lindeberg_tendsto_expect_lipschitz (μ := circleMeasure) hX_meas (Real.sqrt_nonneg 2) hX_bdd
      hX_mean hX_var hσ_pos.le hf_lip zero_le_one hf_bdd
  -- Show `torusTV n (log n + c) - ∫ f(S_n) dμ_n → 0`
  suffices hdiff : Tendsto
      (fun n : ℕ => torusTV n (Real.log (n : ℝ) + c) -
        ∫ θ : Fin n → ℝ, f ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)) ∂(torusMeasure n))
      atTop (𝓝 0) by
    simpa [sub_add_cancel] using hdiff.add hclt
  -- Bound the difference by `O(1 / √n)` for sufficiently large `n`
  set A : ℝ := Real.exp (-c / 2)
  have hA_pos : 0 < A := Real.exp_pos _
  have hA2 : A ^ 2 = Real.exp (-c) := by
    simp only [A, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  -- Explicit `O(n⁻¹/²)` dominating sequence
  set K : ℝ := 2 * Real.exp (-c) + 4 * A ^ 4 + 48 * A ^ 3 + 32 * A ^ 5 + 32 * A ^ 8
  have hK_tend : Tendsto (fun n : ℕ => K / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hinv.const_mul K
  refine squeeze_zero_norm' ?_ hK_tend
  have ht_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ) + c) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have ht_large : ∀ᶠ n : ℕ in atTop, 2 * Real.log 6 < Real.log (n : ℝ) + c :=
    ht_atTop.eventually (eventually_gt_atTop (2 * Real.log 6))
  filter_upwards [ht_large, eventually_ge_atTop 1] with n htn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set t : ℝ := Real.log (n : ℝ) + c
  have hlog36 : 2 * Real.log 3 < t := by
    have h36 : Real.log 3 < Real.log 6 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have ht_pos : 0 < t := lt_trans (mul_pos two_pos (Real.log_pos (by norm_num))) hlog36
  have hexp_half_lt : Real.exp (-t / 2) < 1 / 6 := by
    have h1 := Real.exp_lt_exp.mpr (show -t / 2 < -Real.log 6 by linarith)
    rw [Real.exp_neg (Real.log 6), Real.exp_log (by norm_num : (0 : ℝ) < 6)] at h1
    simpa [one_div] using h1
  have hexp_half_eq : Real.exp (-t / 2) = A / Real.sqrt (n : ℝ) := by
    have harg : -t / 2 = -c / 2 + -(Real.log (n : ℝ) / 2) := by simp only [t]; ring
    have hsq : Real.exp (-(Real.log (n : ℝ) / 2)) = (Real.sqrt (n : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
      congr 2; ring
    rw [harg, Real.exp_add, hsq]
    simp only [A, div_eq_mul_inv]
  -- Rewrite `torusTV n t` as `∫ negPartOneSubExp (∑ log (p_t^{(1)} (θ j))) dμ_n`
  have hρ := isProbabilityDensity_torusHeatKernel n hlog36
  have htv_eq : torusTV n t =
      ∫ θ : Fin n → ℝ, negPartOneSubExp (∑ j : Fin n, Real.log (circleHeatKernel t (θ j)))
        ∂(torusMeasure n) := by
    unfold torusTV
    rw [tvDistance_eq_integral_negPart hρ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only
    unfold negPartOneSubExp torusHeatKernel
    have hpos_j : ∀ j : Fin n, 0 < circleHeatKernel t (θ j) :=
      fun j => circleHeatKernel_pos_of_gt hlog36 (θ j)
    have hprod_pos : 0 < ∏ j : Fin n, circleHeatKernel t (θ j) :=
      Finset.prod_pos fun j _ => hpos_j j
    rw [← Real.log_prod (fun j _ => (hpos_j j).ne'), Real.exp_log hprod_pos]
  rw [htv_eq, Real.norm_eq_abs]
  -- Integrability of both bounded continuous integrands
  have hint_L : Integrable
      (fun θ : Fin n → ℝ => negPartOneSubExp (∑ j : Fin n, Real.log (circleHeatKernel t (θ j))))
      (torusMeasure n) := by
    have hcont_L : Continuous
        (fun θ : Fin n → ℝ => negPartOneSubExp (∑ j : Fin n, Real.log (circleHeatKernel t (θ j)))) := by
      have h1 : Continuous negPartOneSubExp := by unfold negPartOneSubExp; fun_prop
      have h2 : ∀ j : Fin n, Continuous (fun θ : Fin n → ℝ => Real.log (circleHeatKernel t (θ j))) :=
        fun j => ((continuous_circleHeatKernel ht_pos).comp (continuous_apply j)).log
          fun θ => (circleHeatKernel_pos_of_gt hlog36 (θ j)).ne'
      exact h1.comp (by fun_prop)
    exact Integrable.of_bound hcont_L.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact abs_negPartOneSubExp_le_one _)
  have hint_R : Integrable
      (fun θ : Fin n → ℝ => f ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))) (torusMeasure n) := by
    have hcont_R : Continuous (fun θ : Fin n → ℝ => f ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))) := by
      unfold f negPartOneSubExp X; fun_prop
    exact Integrable.of_bound hcont_R.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hf_bdd _)
  rw [← integral_sub hint_L hint_R]
  -- Pointwise Lipschitz bound on the log-likelihood error
  have hpt_err : ∀ θ : Fin n → ℝ,
      |negPartOneSubExp (∑ j : Fin n, Real.log (circleHeatKernel t (θ j))) -
        f ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))| ≤
      2 * Real.exp (-c) * |(∑ j : Fin n, ((Real.cos (θ j)) ^ 2 - 1 / 2)) / (n : ℝ)| +
      (4 * A ^ 4 + 48 * A ^ 3 + 32 * A ^ 5 + 32 * A ^ 8) / Real.sqrt (n : ℝ) := by
    intro θ
    have hlip := abs_negPartOneSubExp_sub_le
      (∑ j : Fin n, Real.log (circleHeatKernel t (θ j)))
      (σ * ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)) - σ ^ 2 / 2)
    refine le_trans hlip ?_
    -- Rewrite `σ * S_n - σ² / 2` in terms of `cos (θ j)`
    have hlin_eq : σ * ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)) =
        ∑ j : Fin n, (2 * Real.exp (-t / 2) * Real.cos (θ j)) := by
      simp only [σ, X, Finset.mul_sum, Finset.sum_div, hexp_half_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      calc
        Real.sqrt 2 * Real.exp (-c / 2) * (Real.sqrt 2 * Real.cos (θ j) / Real.sqrt (n : ℝ))
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.exp (-c / 2) / Real.sqrt (n : ℝ)) * Real.cos (θ j) := by ring
        _ = 2 * (A / Real.sqrt (n : ℝ)) * Real.cos (θ j) := by rw [hsq2]
    have hquad_eq : ∑ j : Fin n, (2 * Real.exp (-t / 2) * Real.cos (θ j)) ^ 2 / 2 - σ ^ 2 / 2 =
        2 * Real.exp (-c) * ((∑ j : Fin n, ((Real.cos (θ j)) ^ 2 - 1 / 2)) / (n : ℝ)) := by
      have hterm : ∀ j : Fin n,
          (2 * Real.exp (-t / 2) * Real.cos (θ j)) ^ 2 / 2 =
            2 * Real.exp (-c) / (n : ℝ) * (Real.cos (θ j)) ^ 2 := by
        intro j
        rw [hexp_half_eq]
        have hsq : (A / Real.sqrt (n : ℝ)) ^ 2 = Real.exp (-c) / (n : ℝ) := by
          rw [div_pow, hA2, Real.sq_sqrt hn_pos.le]
        calc
          (2 * (A / Real.sqrt (n : ℝ)) * Real.cos (θ j)) ^ 2 / 2
              = 2 * (A / Real.sqrt (n : ℝ)) ^ 2 * (Real.cos (θ j)) ^ 2 := by ring
          _ = 2 * (Real.exp (-c) / (n : ℝ)) * (Real.cos (θ j)) ^ 2 := by rw [hsq]
          _ = 2 * Real.exp (-c) / (n : ℝ) * (Real.cos (θ j)) ^ 2 := by ring
      simp_rw [hterm, ← Finset.mul_sum, hσ_sq_half]
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    -- Per-coordinate error bound:
    -- `|log(1 + u_j) - (2 e^{-t/2} cos θ_j - (2 e^{-t/2} cos θ_j)² / 2)| ≤ ...`
    have hcoord_err : ∀ j : Fin n,
        |Real.log (circleHeatKernel t (θ j)) -
          (2 * Real.exp (-t / 2) * Real.cos (θ j) - (2 * Real.exp (-t / 2) * Real.cos (θ j)) ^ 2 / 2)| ≤
        4 * Real.exp (-2 * t) + 48 * (Real.exp (-t / 2)) ^ 3 +
          32 * (Real.exp (-t / 2)) ^ 5 + 32 * (Real.exp (-t / 2)) ^ 8 := by
      intro j
      set u : ℝ := circleHeatKernel t (θ j) - 1
      set v : ℝ := 2 * Real.exp (-t / 2) * Real.cos (θ j)
      set r : ℝ := u - v
      have hu_eq : circleHeatKernel t (θ j) = 1 + u := by simp [u]
      have hu_le : |u| ≤ 1 / 2 := by
        have h1 := abs_circleHeatKernel_sub_one_le ht_pos (θ j)
        have hden : (5 / 6 : ℝ) < 1 - Real.exp (-t / 2) := by linarith
        have h2 : 2 * Real.exp (-t / 2) / (1 - Real.exp (-t / 2)) < 2 * (1 / 6) / (5 / 6) := by
          have hnum : 2 * Real.exp (-t / 2) < 2 * (1 / 6) := by linarith
          calc
            2 * Real.exp (-t / 2) / (1 - Real.exp (-t / 2))
                ≤ 2 * Real.exp (-t / 2) / (5 / 6) :=
                  div_le_div_of_nonneg_left (by positivity) (by norm_num) hden.le
            _ < 2 * (1 / 6) / (5 / 6) :=
                  div_lt_div_of_pos_right hnum (by norm_num)
        linarith
      have hu_bound : |u| ≤ 3 * Real.exp (-t / 2) := by
        have h1 := abs_circleHeatKernel_sub_one_le ht_pos (θ j)
        have hden : (2 / 3 : ℝ) < 1 - Real.exp (-t / 2) := by linarith
        have h2 : 2 * Real.exp (-t / 2) / (1 - Real.exp (-t / 2)) ≤ 2 * Real.exp (-t / 2) / (2 / 3) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden.le
        linarith
      have hr_bound : |r| ≤ 4 * Real.exp (-2 * t) := by
        have h1 := abs_circleHeatKernel_sub_first_mode_le ht_pos (θ j)
        have hr_eq : r = circleHeatKernel t (θ j) - (1 + 2 * Real.exp (-t / 2) * Real.cos (θ j)) := by
          simp only [r, u, v]; ring
        rw [hr_eq]
        have hden : (1 / 2 : ℝ) < 1 - Real.exp (-t / 2) := by linarith
        have h2 : 2 * Real.exp (-2 * t) / (1 - Real.exp (-t / 2)) ≤ 2 * Real.exp (-2 * t) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden.le
        linarith
      have hv_bound : |v| ≤ 2 * Real.exp (-t / 2) := by
        simp only [v, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
        calc 2 * Real.exp (-t / 2) * |Real.cos (θ j)| ≤ 2 * Real.exp (-t / 2) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = 2 * Real.exp (-t / 2) := mul_one _
      have hexp2t : Real.exp (-2 * t) = (Real.exp (-t / 2)) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      -- Split `log(1 + u) - (v - v²/2) = (log(1 + u) - (u - u²/2)) + r - (2 v r + r²) / 2`
      rw [hu_eq]
      have hsplit : Real.log (1 + u) - (v - v ^ 2 / 2) =
          (Real.log (1 + u) - (u - u ^ 2 / 2)) + r - v * r - r ^ 2 / 2 := by
        have : u = v + r := by simp [r]
        rw [this]; ring
      have htri : |Real.log (1 + u) - (v - v ^ 2 / 2)| ≤
          |Real.log (1 + u) - (u - u ^ 2 / 2)| + |r| + |v| * |r| + |r| ^ 2 / 2 := by
        rw [hsplit]
        have h1 := abs_sub ((Real.log (1 + u) - (u - u ^ 2 / 2)) + r - v * r) (r ^ 2 / 2)
        have h2 := abs_sub ((Real.log (1 + u) - (u - u ^ 2 / 2)) + r) (v * r)
        have h3 := abs_add_le (Real.log (1 + u) - (u - u ^ 2 / 2)) r
        rw [abs_mul] at h2
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith
      have htay := abs_log_one_add_sub_quad_le hu_le
      have hu3 : |u| ^ 3 ≤ 27 * (Real.exp (-t / 2)) ^ 3 := by
        calc |u| ^ 3 ≤ (3 * Real.exp (-t / 2)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu_bound 3
          _ = 27 * (Real.exp (-t / 2)) ^ 3 := by ring
      have hvr : |v| * |r| ≤ 8 * (Real.exp (-t / 2)) ^ 5 := by
        have h1 : |v| * |r| ≤ (2 * Real.exp (-t / 2)) * (4 * Real.exp (-2 * t)) :=
          mul_le_mul hv_bound hr_bound (abs_nonneg _) (by positivity)
        rw [hexp2t] at h1; linarith
      have hr2 : |r| ^ 2 / 2 ≤ 8 * (Real.exp (-t / 2)) ^ 8 := by
        have h1 : |r| ^ 2 ≤ (4 * Real.exp (-2 * t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hr_bound 2
        rw [hexp2t] at h1; linarith
      have hpos3 : 0 ≤ (Real.exp (-t / 2)) ^ 3 := by positivity
      have hpos5 : 0 ≤ (Real.exp (-t / 2)) ^ 5 := by positivity
      have hpos8 : 0 ≤ (Real.exp (-t / 2)) ^ 8 := by positivity
      linarith
    -- Combine `hlin_eq`, `hquad_eq`, and `hcoord_err` across `Fin n`
    have hsum_split :
        (∑ j : Fin n, Real.log (circleHeatKernel t (θ j))) -
          (σ * ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ)) - σ ^ 2 / 2) =
        (∑ j : Fin n, (Real.log (circleHeatKernel t (θ j)) -
          (2 * Real.exp (-t / 2) * Real.cos (θ j) -
            (2 * Real.exp (-t / 2) * Real.cos (θ j)) ^ 2 / 2))) -
        2 * Real.exp (-c) * ((∑ j : Fin n, ((Real.cos (θ j)) ^ 2 - 1 / 2)) / (n : ℝ)) := by
      rw [hlin_eq, ← hquad_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsum_split]
    have htri := abs_sub
      (∑ j : Fin n, (Real.log (circleHeatKernel t (θ j)) -
        (2 * Real.exp (-t / 2) * Real.cos (θ j) -
          (2 * Real.exp (-t / 2) * Real.cos (θ j)) ^ 2 / 2)))
      (2 * Real.exp (-c) * ((∑ j : Fin n, ((Real.cos (θ j)) ^ 2 - 1 / 2)) / (n : ℝ)))
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp (-c))] at htri
    have hsum_le : |∑ j : Fin n, (Real.log (circleHeatKernel t (θ j)) -
        (2 * Real.exp (-t / 2) * Real.cos (θ j) -
          (2 * Real.exp (-t / 2) * Real.cos (θ j)) ^ 2 / 2))| ≤
        (n : ℝ) * (4 * Real.exp (-2 * t) + 48 * (Real.exp (-t / 2)) ^ 3 +
          32 * (Real.exp (-t / 2)) ^ 5 + 32 * (Real.exp (-t / 2)) ^ 8) := by
      calc
        |∑ j : Fin n, (Real.log (circleHeatKernel t (θ j)) -
            (2 * Real.exp (-t / 2) * Real.cos (θ j) -
              (2 * Real.exp (-t / 2) * Real.cos (θ j)) ^ 2 / 2))|
            ≤ ∑ j : Fin n, |Real.log (circleHeatKernel t (θ j)) -
                (2 * Real.exp (-t / 2) * Real.cos (θ j) -
                  (2 * Real.exp (-t / 2) * Real.cos (θ j)) ^ 2 / 2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, (4 * Real.exp (-2 * t) + 48 * (Real.exp (-t / 2)) ^ 3 +
              32 * (Real.exp (-t / 2)) ^ 5 + 32 * (Real.exp (-t / 2)) ^ 8) :=
            Finset.sum_le_sum fun j _ => hcoord_err j
        _ = (n : ℝ) * (4 * Real.exp (-2 * t) + 48 * (Real.exp (-t / 2)) ^ 3 +
              32 * (Real.exp (-t / 2)) ^ 5 + 32 * (Real.exp (-t / 2)) ^ 8) := by simp; ring
    -- Bound each `n * (A / √n)^k ≤ A^k / √n` for `k ≥ 3` (since `√n ≥ 1`)
    have hsqn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    have hpow_le : ∀ k : ℕ, 3 ≤ k →
        (n : ℝ) * (Real.exp (-t / 2)) ^ k ≤ A ^ k / Real.sqrt (n : ℝ) := by
      intro k hk
      rw [hexp_half_eq, div_pow]
      have hpow3 : (Real.sqrt (n : ℝ)) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [pow_succ, Real.sq_sqrt hn_pos.le]
      have hden_ge : (Real.sqrt (n : ℝ)) ^ 3 ≤ (Real.sqrt (n : ℝ)) ^ k :=
        pow_le_pow_right₀ hsqn_ge1 hk
      calc
        (n : ℝ) * (A ^ k / (Real.sqrt (n : ℝ)) ^ k)
            ≤ (n : ℝ) * (A ^ k / (Real.sqrt (n : ℝ)) ^ 3) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (pow_nonneg hA_pos.le k) (by positivity) hden_ge)
                hn_pos.le
        _ = A ^ k / Real.sqrt (n : ℝ) := by
              rw [hpow3]; field_simp [hn_pos.ne', hsqn_pos.ne']
    have hexp2t : Real.exp (-2 * t) = (Real.exp (-t / 2)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 := hpow_le 4 (by omega)
    have h3 := hpow_le 3 (by omega)
    have h5 := hpow_le 5 (by omega)
    have h8 := hpow_le 8 (by omega)
    rw [← hexp2t] at h4
    have hfinal : (n : ℝ) * (4 * Real.exp (-2 * t) + 48 * (Real.exp (-t / 2)) ^ 3 +
        32 * (Real.exp (-t / 2)) ^ 5 + 32 * (Real.exp (-t / 2)) ^ 8) ≤
        (4 * A ^ 4 + 48 * A ^ 3 + 32 * A ^ 5 + 32 * A ^ 8) / Real.sqrt (n : ℝ) := by
      have hexpand : (4 * A ^ 4 + 48 * A ^ 3 + 32 * A ^ 5 + 32 * A ^ 8) / Real.sqrt (n : ℝ) =
          4 * (A ^ 4 / Real.sqrt (n : ℝ)) + 48 * (A ^ 3 / Real.sqrt (n : ℝ)) +
          32 * (A ^ 5 / Real.sqrt (n : ℝ)) + 32 * (A ^ 8 / Real.sqrt (n : ℝ)) := by ring
      rw [hexpand]
      linarith
    linarith
  -- Integrate `hpt_err` and apply `integral_abs_avg_cos_sq_sub_half_le`
  have hint_lln : Integrable
      (fun θ : Fin n → ℝ =>
        2 * Real.exp (-c) * |(∑ j : Fin n, ((Real.cos (θ j)) ^ 2 - 1 / 2)) / (n : ℝ)|)
      (torusMeasure n) := by
    have hcont : Continuous
        (fun θ : Fin n → ℝ => |(∑ j : Fin n, ((Real.cos (θ j)) ^ 2 - 1 / 2)) / (n : ℝ)|) := by
      fun_prop
    refine (Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ => ?_)).const_mul _
    rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
    calc
      |∑ j : Fin n, ((Real.cos (θ j)) ^ 2 - 1 / 2)|
          ≤ ∑ j : Fin n, |(Real.cos (θ j)) ^ 2 - 1 / 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h0 : 0 ≤ (Real.cos (θ j)) ^ 2 := sq_nonneg _
            have h1 : (Real.cos (θ j)) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (Real.abs_cos_le_one (θ j))]
            rw [abs_le]; constructor <;> linarith
      _ = (n : ℝ) := by simp
  calc
    |∫ θ : Fin n → ℝ, (negPartOneSubExp (∑ j : Fin n, Real.log (circleHeatKernel t (θ j))) -
        f ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))) ∂(torusMeasure n)|
        ≤ ∫ θ : Fin n → ℝ, |negPartOneSubExp (∑ j : Fin n, Real.log (circleHeatKernel t (θ j))) -
            f ((∑ j : Fin n, X (θ j)) / Real.sqrt (n : ℝ))| ∂(torusMeasure n) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ θ : Fin n → ℝ,
          (2 * Real.exp (-c) * |(∑ j : Fin n, ((Real.cos (θ j)) ^ 2 - 1 / 2)) / (n : ℝ)| +
           (4 * A ^ 4 + 48 * A ^ 3 + 32 * A ^ 5 + 32 * A ^ 8) / Real.sqrt (n : ℝ))
          ∂(torusMeasure n) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => abs_nonneg _)
            (hint_lln.add (integrable_const _)) (Filter.Eventually.of_forall hpt_err)
    _ = 2 * Real.exp (-c) *
          (∫ θ : Fin n → ℝ, |(∑ j : Fin n, ((Real.cos (θ j)) ^ 2 - 1 / 2)) / (n : ℝ)|
            ∂(torusMeasure n)) +
          (4 * A ^ 4 + 48 * A ^ 3 + 32 * A ^ 5 + 32 * A ^ 8) / Real.sqrt (n : ℝ) := by
          rw [integral_add hint_lln (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
    _ ≤ 2 * Real.exp (-c) * (1 / Real.sqrt (n : ℝ)) +
          (4 * A ^ 4 + 48 * A ^ 3 + 32 * A ^ 5 + 32 * A ^ 8) / Real.sqrt (n : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left (integral_abs_avg_cos_sq_sub_half_le n hn1)
            (by positivity : 0 ≤ 2 * Real.exp (-c))]
    _ = K / Real.sqrt (n : ℝ) := by simp only [K]; ring

end SymmetricSpaceCutoff
