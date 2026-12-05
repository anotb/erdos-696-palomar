/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

public import Erdos696.Main
public import DefinitionBridge
public import DensityOneTransport

@[expose] public section

/- Full density limit with the exact pinned FormalConjectures definitions.
The upstream theorem is David Turturean's known result at 4fa1bf2c.
This formal route uses the OAI uniform Landau-Siegel-zero exclusion theorem
through the proved log-power SW adapter. No stronger SW error is assumed. -/
namespace Erdos696

theorem almostAll_h_positive : almostAll (fun n => (hChain n : ℝ) > 0) := by
  obtain ⟨N, hN⟩ := eventually_logStar_ge 1
  have hlarge : almostAll (fun n => (1 : ℝ) ≤ (logStar n : ℝ)) := by
    apply almostAll_of_forall_ge N
    intro n hn
    exact_mod_cast hN n hn
  apply almostAll_mono (almostAll_and (lower_bound_h (1/4) (by norm_num)) hlarge)
  intro n hn
  nlinarith [hn.1, hn.2]

/-- For every positive epsilon, the FC ratio is within epsilon of two on a
set of natural density one, and its denominator is strictly positive there. -/
theorem erdos_696_full_limit :
    ∀ ε : ℝ, 0 < ε →
      {n : ℕ | (h n : ℝ) > 0 ∧ |(H n : ℝ) / (h n : ℝ) - 2| < ε}.HasDensity 1 := by
  intro ε hε
  have hr := (turturean_erdos_696 (ε/2) (by positivity)).2.2
  have hn : almostAll (fun n => 2 ≤ n) := almostAll_of_forall_ge 2 (fun _ h => h)
  apply hasDensity_one_of_almostAll
  apply almostAll_mono (almostAll_and hn (almostAll_and almostAll_h_positive hr))
  intro n hh
  obtain ⟨hn2, hp, hb⟩ := hh
  rw [hChain_eq_h (by omega : 0 < n)] at hp
  have hb' := hb hn2
  rw [hChain_eq_h (by omega : 0 < n), HChain_eq_H hn2] at hb'
  exact ⟨hp, lt_of_le_of_lt hb' (by linarith)⟩

/-- Both normal orders, with the same FC chain definitions and density. -/
theorem erdos_696_normal_orders :
    ∀ ε : ℝ, 0 < ε →
      {n : ℕ | |(h n : ℝ) - (logStar n : ℝ) / 2| ≤ ε * (logStar n : ℝ) ∧
        |(H n : ℝ) - (logStar n : ℝ)| ≤ ε * (logStar n : ℝ)}.HasDensity 1 := by
  intro ε hε
  obtain ⟨hh, hH, _⟩ := turturean_erdos_696 ε hε
  have hn : almostAll (fun n => 2 ≤ n) := almostAll_of_forall_ge 2 (fun _ h => h)
  apply hasDensity_one_of_almostAll
  apply almostAll_mono (almostAll_and hn (almostAll_and hh hH))
  intro n hh
  obtain ⟨hn2, hh, hH⟩ := hh
  rw [hChain_eq_h (by omega : 0 < n)] at hh
  rw [HChain_eq_H hn2] at hH
  exact ⟨hh, hH⟩

#print axioms turturean_erdos_696
#print axioms erdos_696_full_limit
#print axioms erdos_696_normal_orders
#print axioms upper_bound_h
#print axioms lower_bound_H
#print axioms composite_successor_uniform_d_conditional

end Erdos696
