/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

public import PrimeCountingAdapter
public import OAI.NumberTheory.Jacobsthal.Estimates.SiegelWalfisz

@[expose] public section

namespace Target696

/-- Verbatim logarithmic-integral convention in Turturean's source. -/
noncomputable def li (t : ℝ) : ℝ := ∫ u in (2 : ℝ)..t, 1 / Real.log u

/-- The available OAI theorem, with counting, residue and integral conventions
adapted exactly. This is deliberately NOT called a proof of the stronger
exponential-square-root-log axiom. -/
theorem siegel_walfisz_log_power (A M : ℝ) (hA : 0 < A) (hM : 0 < M) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log X)^A →
        ∀ a : ℕ, Nat.Coprime a q →
          |(piMod X q a : ℝ) - li X / (q.totient : ℝ)| ≤
            C * X / (Real.log X)^M := by
  obtain ⟨C, X₀, hC, hX₀, h⟩ :=
    OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.siegel_walfisz A M hA hM
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro X hX q hq hbound a ha
  have hXpos : 0 ≤ X := by linarith
  rw [piMod_eq_interval X q a hXpos]
  exact h X hX q (a : ℤ) hq ha.isCoprime hbound

#print axioms siegel_walfisz_log_power
#print OAI.Erdos970.WeightedTorusJets.dirichlet_real_zero_bound
#print axioms OAI.Erdos970.WeightedTorusJets.dirichlet_real_zero_bound

end Target696


