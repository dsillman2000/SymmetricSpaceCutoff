module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Cutoff Profiles

Abstract definitions for continuous-time cutoff scaling triplets and limiting cutoff profiles
(Definitions 1.2–1.3 of Teyssier, `arXiv:2509.23069`, EJP 31 (2026), `10.1214/26-EJP1541`),
together with basic stability lemmas:

- perturbation stability (`HasCutoffProfile.of_tendsto_sub`),
- sandwich lemma (`HasCutoffProfile.of_sandwich`),
- invariance under `o(w_n)` time shifts and `(1 + o(1))` window rescalings for monotone mixing
  curves when the limiting profile is continuous (`HasCutoffProfile.congr_scaling`).
-/

open Filter Topology

public section

namespace SymmetricSpaceCutoff

/-- A function `p : ℝ → ℝ` is a valid cutoff profile if it takes values in `[0, 1]`, is weakly
decreasing, and satisfies `lim_{c → -∞} p(c) = 1` and `lim_{c → +∞} p(c) = 0`. -/
structure IsCutoffProfile (p : ℝ → ℝ) : Prop where
  mem_Icc : ∀ c : ℝ, p c ∈ Set.Icc 0 1
  antitone : Antitone p
  tendsto_atBot : Tendsto p atBot (𝓝 1)
  tendsto_atTop : Tendsto p atTop (𝓝 0)

/-- A continuous-time cutoff scaling triplet `((t_n), (w_n), p)` (Definition 1.2 of
`arXiv:2509.23069`): positive cutoff times and windows with `√t_n ≪ w_n ≪ t_n` and a continuous
cutoff profile `p`. -/
structure ScalingTriplet (t w : ℕ → ℝ) (p : ℝ → ℝ) : Prop where
  t_pos : ∀ n, 0 < t n
  w_pos : ∀ n, 0 < w n
  sqrt_t_ll_w : Tendsto (fun n => Real.sqrt (t n) / w n) atTop (𝓝 0)
  w_ll_t : Tendsto (fun n => w n / t n) atTop (𝓝 0)
  profile : IsCutoffProfile p
  continuous_profile : Continuous p

/-- A sequence of distance curves `d : ℕ → ℝ → ℝ` (e.g., total variation or separation distance
as a function of time `t`) exhibits the cutoff profile `p` at times `t` and windows `w` if
`d n (t n + c * w n) → p c` for every `c : ℝ`. -/
@[expose] def HasCutoffProfile (d : ℕ → ℝ → ℝ) (t w : ℕ → ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, Tendsto (fun n => d n (t n + c * w n)) atTop (𝓝 (p c))

/-- A mixing curve `d : ℝ → ℝ` takes values in `[0, 1]` and is weakly decreasing on `(0, ∞)`.
Using `(0, ∞)` (rather than `[0, ∞)`) ensures compatibility with continuous-time heat kernels
whose density is only defined for `t > 0` (at `t = 0`, the law is a Dirac mass). -/
@[expose] def IsMixingCurve (d : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → d t ∈ Set.Icc 0 1) ∧ AntitoneOn d (Set.Ioi 0)

/-- Perturbation stability: if `d` has cutoff profile `p` and `d' - d → 0` pointwise in the cutoff
window, then `d'` has the same cutoff profile `p`. -/
theorem HasCutoffProfile.of_tendsto_sub {d d' : ℕ → ℝ → ℝ} {t w : ℕ → ℝ} {p : ℝ → ℝ}
    (hd : HasCutoffProfile d t w p)
    (hdiff : ∀ c : ℝ, Tendsto (fun n => d' n (t n + c * w n) - d n (t n + c * w n)) atTop (𝓝 0)) :
    HasCutoffProfile d' t w p := by
  intro c
  have h := (hdiff c).add (hd c)
  simpa [sub_add_cancel] using h

/-- Sandwich lemma: if `d₁ ≤ d ≤ d₂` eventually in the cutoff window and both `d₁` and `d₂` have
cutoff profile `p`, then so does `d`. -/
theorem HasCutoffProfile.of_sandwich {d₁ d d₂ : ℕ → ℝ → ℝ} {t w : ℕ → ℝ} {p : ℝ → ℝ}
    (h₁ : HasCutoffProfile d₁ t w p) (h₂ : HasCutoffProfile d₂ t w p)
    (hle₁ : ∀ c : ℝ, ∀ᶠ n in atTop, d₁ n (t n + c * w n) ≤ d n (t n + c * w n))
    (hle₂ : ∀ c : ℝ, ∀ᶠ n in atTop, d n (t n + c * w n) ≤ d₂ n (t n + c * w n)) :
    HasCutoffProfile d t w p := by
  intro c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h₁ c) (h₂ c) (hle₁ c) (hle₂ c)

/-- Equivalent scaling choices: for a sequence of antitone mixing curves `d n` with `t n > 0`,
`w n > 0`, and `w n / t n → 0`, if `d` has a continuous cutoff profile `p` at `(t, w)`, then
shifting `t` by `o(w)` and rescaling `w` by `1 + o(1)` preserves the cutoff profile `p`. -/
theorem HasCutoffProfile.congr_scaling {d : ℕ → ℝ → ℝ} {t w t' w' : ℕ → ℝ} {p : ℝ → ℝ}
    (hd : HasCutoffProfile d t w p)
    (hmix : ∀ n, IsMixingCurve (d n))
    (ht_pos : ∀ n, 0 < t n)
    (hw_pos : ∀ n, 0 < w n)
    (hw_ll_t : Tendsto (fun n => w n / t n) atTop (𝓝 0))
    (hp_cont : Continuous p)
    (ht_shift : Tendsto (fun n => (t' n - t n) / w n) atTop (𝓝 0))
    (hw_ratio : Tendsto (fun n => w' n / w n) atTop (𝓝 1)) :
    HasCutoffProfile d t' w' p := by
  intro c
  have hcoord : Tendsto (fun n => (t' n - t n) / w n + c * (w' n / w n)) atTop (𝓝 c) := by
    have := ht_shift.add (hw_ratio.const_mul c)
    simpa using this
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hcont_c : ContinuousAt p c := hp_cont.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_c (ε / 2) (half_pos hε)
  have hlow_mem : dist (c - δ / 2) c < δ := by
    rw [Real.dist_eq]
    have : c - δ / 2 - c = -(δ / 2) := by ring
    rw [this, abs_neg, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hhigh_mem : dist (c + δ / 2) c < δ := by
    rw [Real.dist_eq]
    have : c + δ / 2 - c = δ / 2 := by ring
    rw [this, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hp_low : p (c - δ / 2) < p c + ε / 2 := by
    have := hδ hlow_mem
    rw [Real.dist_eq] at this
    linarith [abs_lt.mp this]
  have hp_high : p c - ε / 2 < p (c + δ / 2) := by
    have := hδ hhigh_mem
    rw [Real.dist_eq] at this
    linarith [abs_lt.mp this]
  have h_arg_pos : ∀ᶠ n in atTop, 0 < t n + (c - δ / 2) * w n := by
    have hlim : Tendsto (fun n => 1 + (c - δ / 2) * (w n / t n)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hw_ll_t.const_mul (c - δ / 2))
    filter_upwards [hlim.eventually (Ioi_mem_nhds zero_lt_one)] with n hn
    have hmul : 0 < t n * (1 + (c - δ / 2) * (w n / t n)) := mul_pos (ht_pos n) hn
    have heq : t n * (1 + (c - δ / 2) * (w n / t n)) = t n + (c - δ / 2) * w n := by
      have hne : t n ≠ 0 := (ht_pos n).ne'
      field_simp [hne]
    linarith
  have h_arg_mid : ∀ᶠ n in atTop,
      c - δ / 2 ≤ (t' n - t n) / w n + c * (w' n / w n) ∧
      (t' n - t n) / w n + c * (w' n / w n) ≤ c + δ / 2 := by
    have h1 : ∀ᶠ n in atTop, c - δ / 2 < (t' n - t n) / w n + c * (w' n / w n) :=
      hcoord.eventually (Ioi_mem_nhds (by linarith))
    have h2 : ∀ᶠ n in atTop, (t' n - t n) / w n + c * (w' n / w n) < c + δ / 2 :=
      hcoord.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨hn1.le, hn2.le⟩
  have h_d_high : ∀ᶠ n in atTop, d n (t n + (c + δ / 2) * w n) > p (c + δ / 2) - ε / 2 :=
    (hd (c + δ / 2)).eventually (Ioi_mem_nhds (by linarith))
  have h_d_low : ∀ᶠ n in atTop, d n (t n + (c - δ / 2) * w n) < p (c - δ / 2) + ε / 2 :=
    (hd (c - δ / 2)).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h_arg_pos.and (h_arg_mid.and (h_d_high.and h_d_low)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hpos, ⟨hlo, hhi⟩, hd_hi, hd_lo⟩ := hN n hn
  have hwn : 0 < w n := hw_pos n
  have hstep1 : t n + (c - δ / 2) * w n ≤ t' n + c * w' n := by
    have hmul := mul_le_mul_of_nonneg_right hlo hwn.le
    have hne : w n ≠ 0 := hwn.ne'
    have heq : ((t' n - t n) / w n + c * (w' n / w n)) * w n = (t' n - t n) + c * w' n := by
      field_simp [hne]
    linarith
  have hstep2 : t' n + c * w' n ≤ t n + (c + δ / 2) * w n := by
    have hmul := mul_le_mul_of_nonneg_right hhi hwn.le
    have hne : w n ≠ 0 := hwn.ne'
    have heq : ((t' n - t n) / w n + c * (w' n / w n)) * w n = (t' n - t n) + c * w' n := by
      field_simp [hne]
    linarith
  have hanti := (hmix n).2
  have hle_up : d n (t' n + c * w' n) ≤ d n (t n + (c - δ / 2) * w n) :=
    hanti hpos (lt_of_lt_of_le hpos hstep1) hstep1
  have hle_dn : d n (t n + (c + δ / 2) * w n) ≤ d n (t' n + c * w' n) :=
    hanti (lt_of_lt_of_le hpos hstep1) (lt_of_lt_of_le hpos (le_trans hstep1 hstep2)) hstep2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end SymmetricSpaceCutoff
