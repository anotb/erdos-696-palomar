/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

public import Erdos696.LowerBoundLittleH
public import DefinitionBridge
public import DensityTransport

@[expose] public section

/- Exact FormalConjectures 696 statement, commit
7db2ea3b91bfbd0ab620215163e6c488bbb916d5.

Proof adaptation: use only Turturean's upper bound for H and lower bound for h.
The lower bound's prime-successor argument now uses OAI log-power SW, with the
real-zero input disclosed in SiegelWalfiszAdapter. Mertens is classical.
The FC definitions are retained, and equality to upstream is proved for n>=2. -/
namespace Erdos696

theorem erdos_696 :
    ¬ ∀ M : ℝ,
      {n : ℕ | (h n : ℝ) > 0 ∧ (H n : ℝ) / (h n : ℝ) > M}.HasDensity 1 := by
  intro hconv
  have hupper : almostAll (fun n =>
      (HChain n : ℝ) ≤ 2 * (logStar n : ℝ)) := by
    convert! upper_bound_H 1 (by norm_num : (0 : ℝ) < 1) using 1; norm_num
  have hlower : almostAll (fun n =>
      (1/4 : ℝ) * (logStar n : ℝ) ≤ (hChain n : ℝ)) := by
    convert! lower_bound_h (1/4) (by norm_num : (0 : ℝ) < 1/4) using 1; norm_num
  have hlarge : almostAll (fun n => 2 ≤ n) := almostAll_of_forall_ge 2 (fun _ hn => hn)
  have hgood := almostAll_and hlarge (almostAll_and hupper hlower)
  apply (not_hasDensity_one_of_almostAll_disjoint hgood ?_) (hconv 8)
  intro n hn hQ
  rcases hn with ⟨hn2, hH, hh⟩
  have hn0 : 0 < n := by omega
  rw [HChain_eq_H hn2] at hH
  rw [hChain_eq_h hn0] at hh
  have hratio : (H n : ℝ) / (h n : ℝ) ≤ 8 := by
    apply (div_le_iff₀ hQ.1).mpr
    nlinarith
  exact (not_lt_of_ge hratio) hQ.2

#check erdos_696
#print axioms erdos_696
#print axioms upper_bound_H
#print axioms lower_bound_h
#print axioms hChain_eq_h
#print axioms HChain_eq_H

end Erdos696


