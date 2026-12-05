/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

public import Erdos696.AnalyticHelpers
public import SiegelWalfiszAdapter

@[expose] public section

open Real MeasureTheory Filter
open scoped BigOperators Topology

namespace Target696

/-- A reciprocal-prime SW estimate sufficient for composite residue total variation.
It uses a fixed log-cube counting error, and assumes no exponential SW axiom. -/
theorem sw_reciprocal_log_square (A : ℝ) (hA : 0 < A) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧
      ∀ X Y : ℝ, X₀ ≤ X → X ≤ Y →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log X)^A →
          ∀ a : ℕ, Nat.Coprime a q →
            |(∑ p ∈ Finset.filter
                (fun p => p.Prime ∧ p % q = a % q ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ Y)
                (Finset.Iic ⌊Y⌋₊), (1 : ℝ) / (p : ℝ))
                - (1 / (q.totient : ℝ)) * ∫ t in X..Y, 1 / (t * Real.log t)|
              ≤ C / (Real.log X)^2 := by
  obtain ⟨C, X₀, hC, hX₀, hSW⟩ := siegel_walfisz_log_power A 3 hA (by norm_num)
  refine ⟨3*C, X₀, by positivity, hX₀, ?_⟩
  intro X Y hX hXY q hq hqX a ha
  have hX3 : 3 ≤ X := hX₀.trans hX
  have hXp : 0 < X := by linarith
  have hYp : 0 < Y := hXp.trans_le hXY
  have hLX1 : 1 ≤ Real.log X :=
    ((Real.lt_log_iff_exp_lt hXp).mpr (Real.exp_one_lt_three.trans_le hX3)).le
  have hLX : 0 < Real.log X := by linarith
  let E : ℝ → ℝ := fun t => (Erdos696.piMod t q a : ℝ) -
    Erdos696.li t / (q.totient : ℝ)
  have herror (t : ℝ) (ht : X ≤ t) : |E t| ≤ C*t/(Real.log t)^3 := by
    have htp : 0 < t := hXp.trans_le ht
    have hlog : Real.log X ≤ Real.log t := Real.log_le_log hXp ht
    have hqT : (q : ℝ) ≤ (Real.log t)^A :=
      hqX.trans (Real.rpow_le_rpow hLX.le hlog hA.le)
    have hh := hSW t (hX.trans ht) q hq hqT a ha
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast] at hh
    simpa only [E, piMod, li, Erdos696.piMod, Erdos696.li] using hh
  have hboundary (t : ℝ) (ht : X ≤ t) : |(1/t)*E t| ≤ C / (Real.log X)^2 := by
    have htp : 0 < t := hXp.trans_le ht
    have hlog : Real.log X ≤ Real.log t := Real.log_le_log hXp ht
    have hlogp : 0 < Real.log t := hLX.trans_le hlog
    have hlogSq : (Real.log X)^2 ≤ (Real.log t)^3 := by
      have hs : (Real.log X)^2 ≤ (Real.log t)^2 :=
        pow_le_pow_left₀ hLX.le hlog 2
      have hLt1 : 1 ≤ Real.log t := hLX1.trans hlog
      have hp : 0 ≤ (Real.log t)^2 * (Real.log t - 1) := by positivity
      nlinarith
    rw [abs_mul, abs_of_pos (one_div_pos.mpr htp)]
    calc
      (1/t)*|E t| ≤ (1/t)*(C*t/(Real.log t)^3) :=
        mul_le_mul_of_nonneg_left (herror t ht) (by positivity)
      _ = C/(Real.log t)^3 := by field_simp
      _ ≤ C/(Real.log X)^2 := div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hLX) hlogSq
  have hgcont : ContinuousOn (fun t : ℝ => (C/Real.log X)*(t⁻¹/(Real.log t)^2)) (Set.uIcc X Y) := by
    have htn (t : ℝ) (ht : t ∈ Set.uIcc X Y) : t ≠ 0 := by
      rw [Set.uIcc_of_le hXY] at ht
      exact ne_of_gt (hXp.trans_le ht.1)
    have hln (t : ℝ) (ht : t ∈ Set.uIcc X Y) : Real.log t ≠ 0 := by
      rw [Set.uIcc_of_le hXY] at ht
      exact ne_of_gt (Real.log_pos (by linarith [ht.1]))
    apply continuousOn_const.mul
    apply (continuousOn_id.inv₀ htn).div
    · apply (Real.continuousOn_log.mono ?_).pow
      intro t ht
      simpa using htn t ht
    · intro t ht
      exact pow_ne_zero 2 (hln t ht)
  have hint : |∫ t in X..Y, E t / t^2| ≤ C / (Real.log X)^2 := by
    have hb : ‖∫ t in X..Y, E t/t^2‖ ≤ ∫ t in X..Y, (C/Real.log X)*(t⁻¹/(Real.log t)^2) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hXY _ hgcont.intervalIntegrable
      filter_upwards [] with t ht
      have htp : 0 < t := hXp.trans ht.1
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
      calc
        |E t| / t^2 ≤ (C*t/(Real.log t)^3) / t^2 :=
          div_le_div_of_nonneg_right (herror t ht.1.le) (sq_nonneg t)
        _ = (C/Real.log t)*(t⁻¹/(Real.log t)^2) := by field_simp
        _ ≤ (C/Real.log X)*(t⁻¹/(Real.log t)^2) := by
          have hlog : Real.log X ≤ Real.log t := Real.log_le_log hXp ht.1.le
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hC.le hLX hlog) (by positivity)
    rw [intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq (by linarith) (by linarith)] at hb
    rw [Real.norm_eq_abs] at hb
    have hylog : 0 < Real.log Y := Real.log_pos (by linarith)
    calc
      |∫ t in X..Y, E t/t^2| ≤ (C/Real.log X)*((Real.log X)⁻¹-(Real.log Y)⁻¹) := hb
      _ ≤ (C/Real.log X)*(Real.log X)⁻¹ := by
        exact mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr hylog]) (by positivity)
      _ = C/(Real.log X)^2 := by field_simp
  rw [Erdos696.sw_reciprocal_decomposition q a hX3 hXY]
  change |(1/Y)*E Y - (1/X)*E X + ∫ t in X..Y, E t/t^2| ≤ 3*C/(Real.log X)^2
  have hsub : |(1/Y)*E Y - (1/X)*E X| ≤ |(1/Y)*E Y| + |(1/X)*E X| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((1/Y)*E Y) (-((1/X)*E X))
  have htri := (abs_add_le ((1/Y)*E Y - (1/X)*E X) (∫ t in X..Y, E t/t^2)).trans
    (add_le_add hsub le_rfl)
  calc
    _ ≤ |(1/Y)*E Y| + |(1/X)*E X| + |∫ t in X..Y, E t/t^2| := htri
    _ ≤ C/(Real.log X)^2 + C/(Real.log X)^2 + C/(Real.log X)^2 :=
      add_le_add (add_le_add (hboundary Y hXY) (hboundary X le_rfl)) hint
    _ = _ := by ring

#print axioms Erdos696.sw_reciprocal_decomposition
#print axioms sw_reciprocal_log_square

end Target696

