/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

public import PrimeNumberTheoremAnd.Erdos970.MertensClassical

@[expose] public section

open scoped BigOperators

namespace Target696

/-- Exact type of Turturean's `mertens`, proved from the classical library. -/
theorem mertens :
    ∃ M : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, 2 ≤ t →
        |(∑ p ∈ Finset.filter Nat.Prime (Finset.Iic ⌊t⌋₊),
              (1 : ℝ) / (p : ℝ)) - Real.log (Real.log t) - M| ≤
          C / Real.log t := by
  let K : ℝ := Real.log 4 + 6 + Erdos970.Mertens.E₁
  refine ⟨Erdos970.Mertens.M, |K| + 1, by positivity, ?_⟩
  intro t ht
  have hsets : Finset.filter Nat.Prime (Finset.Iic ⌊t⌋₊) =
      Finset.filter Nat.Prime (Finset.Ioc 0 ⌊t⌋₊) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp, hprime⟩
      exact ⟨⟨hprime.pos, hp⟩, hprime⟩
    · rintro ⟨⟨_, hp⟩, hprime⟩
      exact ⟨hp, hprime⟩
  rw [hsets]
  exact (Erdos970.Mertens.E₂p.abs_le ht).trans
    (div_le_div_of_nonneg_right (by dsimp [K]; linarith [le_abs_self K])
      (Real.log_nonneg (by linarith)))

#print axioms mertens

end Target696

