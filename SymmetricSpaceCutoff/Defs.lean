module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Cutoff Profiles

Minimal abstract definitions for continuous-time cutoff scaling triplets and limiting cutoff
profiles (Definitions 1.2–1.3 of Teyssier, `arXiv:2509.23069`). These decouple the analytic
definition of a cutoff profile from any specific compact symmetric space or heat-kernel model.
-/

open Filter Topology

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
def HasCutoffProfile (d : ℕ → ℝ → ℝ) (t w : ℕ → ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, Tendsto (fun n => d n (t n + c * w n)) atTop (𝓝 (p c))

/-- Total variation distance on a density `ρ : α → ℝ` relative to a probability measure `μ`
(here represented abstractly via `∫ |ρ - 1| dμ / 2` in downstream analytic modules).
Placeholder predicate stating that a curve is bounded in `[0, 1]` and weakly decreasing. -/
def IsMixingCurve (d : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → d t ∈ Set.Icc 0 1) ∧ AntitoneOn d (Set.Ici 0)

end SymmetricSpaceCutoff
