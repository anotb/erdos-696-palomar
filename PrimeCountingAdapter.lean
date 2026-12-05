/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

public import OAI.NumberTheory.Jacobsthal.Primes.IntervalPrimesDefinition

@[expose] public section

namespace Target696

/-- Verbatim definition from Turturean's AnalyticInputs. -/
noncomputable def piMod (t : ℝ) (q a : ℕ) : ℕ :=
  Nat.card {p : ℕ | p ≤ ⌊t⌋₊ ∧ p.Prime ∧ p % q = a % q}

theorem piMod_eq_interval (t : ℝ) (q a : ℕ) (ht : 0 ≤ t) :
    piMod t q a = (OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.intervalPrimes 0 t q (a : ℤ)).card := by
  classical
  have heq : {p : ℕ | p ≤ ⌊t⌋₊ ∧ p.Prime ∧ p % q = a % q} =
      ↑(OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.intervalPrimes 0 t q (a : ℤ)) := by
    ext p
    simp only [Set.mem_setOf_eq, Finset.mem_coe,
      OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.mem_intervalPrimes, zero_add, Int.natCast_modEq_iff]
    constructor
    · rintro ⟨hp, hprime, hmod⟩
      exact ⟨hprime, by exact_mod_cast hprime.pos,
        (Nat.le_floor_iff ht).mp hp, hmod⟩
    · rintro ⟨hprime, _, hp, hmod⟩
      exact ⟨(Nat.le_floor_iff ht).mpr hp, hprime, hmod⟩
  unfold piMod
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]


#print axioms piMod_eq_interval
end Target696

