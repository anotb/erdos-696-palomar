/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

/- Adapted from davidturturean/erdos-696, Apache-2.0,
commit 4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3.
The original prime_successor_mass statement is unchanged. The analytic proof
uses a reciprocal log-power estimate from OAI instead of exponential SW. -/
public import ReciprocalSW

@[expose] public section

namespace Target696
open Real MeasureTheory Filter
open scoped BigOperators Topology

private lemma integral_one_div_mul_log_of_one_lt {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (t * Real.log t)) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  have hgt1 : ∀ x ∈ Set.uIcc a b, 1 < x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact lt_of_lt_of_le ha hx.1
  have hpos : ∀ x ∈ Set.uIcc a b, 0 < x := by
    intro x hx
    linarith [hgt1 x hx]
  have hlogpos : ∀ x ∈ Set.uIcc a b, 0 < Real.log x := by
    intro x hx
    exact Real.log_pos (hgt1 x hx)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt (hpos x hx)
    have hlogne : Real.log x ≠ 0 := ne_of_gt (hlogpos x hx)
    have h := (Real.hasDerivAt_log hlogne).comp x (Real.hasDerivAt_log hxne)
    simpa [Function.comp, one_div, mul_comm, mul_left_comm, mul_assoc] using! h
  have hcont_log : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc a b) := by
    exact continuousOn_id.log (fun t ht => (hpos t ht).ne')
  have hcont_prod : ContinuousOn (fun t : ℝ => t * Real.log t) (Set.uIcc a b) := by
    exact continuousOn_id.mul hcont_log
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.uIcc a b) := by
    exact continuousOn_const.div hcont_prod
      (fun t ht => mul_ne_zero (hpos t ht).ne' (ne_of_gt (hlogpos t ht)))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

private lemma integral_exp_exp_one_div_mul_log {y η : ℝ} (hy : 0 ≤ y) (hη : 1 ≤ η) :
    (∫ t in Real.exp (Real.exp y)..Real.exp (Real.exp (η * y)),
        1 / (t * Real.log t)) =
      (η - 1) * y := by
  have ha : 1 < Real.exp (Real.exp y) := Real.one_lt_exp_iff.mpr (Real.exp_pos y)
  have hy_le : y ≤ η * y := by nlinarith [hy, hη]
  have hab : Real.exp (Real.exp y) ≤ Real.exp (Real.exp (η * y)) := by
    exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hy_le)
  rw [integral_one_div_mul_log_of_one_lt ha hab]
  simp [sub_mul]

lemma prime_successor_mass :
    ∀ B : ℝ, 2 ≤ B →
      ∃ y₀ : ℝ, 0 < y₀ ∧
        ∀ y : ℝ, y₀ ≤ y →
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ y →
            ∀ η : ℝ, B ≤ η →
              (∑ q ∈ Finset.filter
                  (fun q => q.Prime ∧ q % p = 1 ∧
                    Real.exp (Real.exp y) < (q : ℝ) ∧
                    (q : ℝ) ≤ Real.exp (Real.exp (η * y)))
                  (Finset.Iic ⌊Real.exp (Real.exp (η * y))⌋₊),
                (1 : ℝ) / (q : ℝ)) ≥ (1/2 : ℝ) * (η - 1) * y / (p : ℝ) := by
  intro B hB
  obtain ⟨C, X₀, hC, hX₀, hSW⟩ := sw_reciprocal_log 1 (by norm_num)
  have hlim : Filter.Tendsto (fun y : ℝ => C / Real.exp y)
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop
  have hsmall : ∀ᶠ y : ℝ in Filter.atTop, C / Real.exp y ≤ (1/2 : ℝ) :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).mono
      (fun _ h => h.le)
  have hlarge : ∀ᶠ y : ℝ in Filter.atTop, X₀ ≤ Real.exp (Real.exp y) :=
    (Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop).eventually_ge_atTop X₀
  obtain ⟨Yerr, hYerr⟩ := Filter.eventually_atTop.mp (hsmall.and hlarge)
  refine ⟨max 1 Yerr, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left 1 Yerr)
  intro y hy p hp hp_le_y η hη
  let X : ℝ := Real.exp (Real.exp y)
  let Y : ℝ := Real.exp (Real.exp (η * y))
  let S : ℝ :=
    ∑ q ∈ Finset.filter
      (fun q => q.Prime ∧ q % p = 1 ∧ X < (q : ℝ) ∧ (q : ℝ) ≤ Y)
      (Finset.Iic ⌊Y⌋₊), (1 : ℝ) / (q : ℝ)
  let M : ℝ := (1 / (p.totient : ℝ)) * ∫ t in X..Y, 1 / (t * Real.log t)
  let E : ℝ := C / Real.log X
  have hy_ge_one : 1 ≤ y := le_trans (le_max_left 1 Yerr) hy
  have hy_nonneg : 0 ≤ y := by linarith
  have hη_ge_two : 2 ≤ η := le_trans hB hη
  have hη_ge_one : 1 ≤ η := by linarith
  have hX_ge_three : 3 ≤ X := by
    have htwo_le_expy : (2 : ℝ) ≤ Real.exp y := by
      exact le_trans (le_of_lt Real.exp_one_gt_two) (Real.exp_le_exp.mpr hy_ge_one)
    have hthree_le_exp_two : (3 : ℝ) ≤ Real.exp 2 := by
      nlinarith [Real.add_one_le_exp (2 : ℝ)]
    exact le_trans hthree_le_exp_two (Real.exp_le_exp.mpr htwo_le_expy)
  have hy_le_eta_y : y ≤ η * y := by nlinarith [hy_nonneg, hη_ge_one]
  have hX_le_Y : X ≤ Y := by
    exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hy_le_eta_y)
  have hp_one : 1 ≤ p := hp.one_le
  have hp_one_lt : 1 < p := hp.one_lt
  have hp_pos_real : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_mod_bound : (p : ℝ) ≤ (Real.log X) ^ (1 : ℝ) := by
    have hy_le_expy : y ≤ Real.exp y := by
      have := Real.add_one_le_exp y
      linarith
    calc
      (p : ℝ) ≤ y := hp_le_y
      _ ≤ Real.exp y := hy_le_expy
      _ = (Real.log X) ^ (1 : ℝ) := by simp [X]
  have hsw := hSW X Y (hYerr y ((le_max_right 1 Yerr).trans hy)).2 hX_le_Y p hp_one hp_mod_bound 1 (by simp)
  have hsw' : |S - M| ≤ E := by
    simpa [S, M, E, X, Y, Nat.mod_eq_of_lt hp_one_lt] using hsw
  have hS_lower : M - E ≤ S := by
    have hle := (abs_le.1 hsw').1
    linarith
  have hsmall : E ≤ (1 / 2 : ℝ) := by
    have hy_Yerr : Yerr ≤ y := le_trans (le_max_right 1 Yerr) hy
    simpa [E, X] using (hYerr y hy_Yerr).1
  have hI : (∫ t in X..Y, 1 / (t * Real.log t)) = (η - 1) * y := by
    simpa [X, Y] using integral_exp_exp_one_div_mul_log hy_nonneg hη_ge_one
  have hA_nonneg : 0 ≤ (η - 1) * y := by nlinarith [hη_ge_one, hy_nonneg]
  have hp_sub_pos_real : 0 < ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hp_one_lt
  have hp_sub_le_real : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.sub_le p 1
  have hM_ge : (η - 1) * y / (p : ℝ) ≤ M := by
    calc
      (η - 1) * y / (p : ℝ) ≤ (η - 1) * y / ((p - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hA_nonneg hp_sub_pos_real hp_sub_le_real
      _ = (1 / (p.totient : ℝ)) * ∫ t in X..Y, 1 / (t * Real.log t) := by
        rw [hI, Nat.totient_prime hp]
        ring
      _ = M := rfl
  have hR_ge_one : 1 ≤ (η - 1) * y / (p : ℝ) := by
    have hηm1 : 1 ≤ η - 1 := by linarith
    have hydiv : 1 ≤ y / (p : ℝ) := (one_le_div₀ hp_pos_real).2 hp_le_y
    have hηm1_nonneg : 0 ≤ η - 1 := by linarith
    have hmul : (1 : ℝ) * 1 ≤ (η - 1) * (y / (p : ℝ)) :=
      mul_le_mul hηm1 hydiv (by norm_num) hηm1_nonneg
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
  have htarget_le : (1 / 2 : ℝ) * ((η - 1) * y / (p : ℝ)) ≤ M - E := by
    have htmp : (1 / 2 : ℝ) * ((η - 1) * y / (p : ℝ)) ≤
        (η - 1) * y / (p : ℝ) - 1 / 2 := by
      nlinarith [hR_ge_one]
    nlinarith [hM_ge, hsmall]
  have hfinal : (1 / 2 : ℝ) * ((η - 1) * y / (p : ℝ)) ≤ S :=
    le_trans htarget_le hS_lower
  simpa [S, X, Y, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hfinal


#print axioms prime_successor_mass
end Target696

