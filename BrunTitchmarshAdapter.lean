/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

public import PrimeCountingAdapter
public import OAI.NumberTheory.Jacobsthal.Sieve.PrimeFibreBrunBound

@[expose] public section

open scoped BigOperators

namespace Target696
open OAI.Erdos970.ErdosPrimeInputs

/-- A progression has at most `t/q + 1` positive elements at most `t`. -/
theorem interval_card_le (t : ℝ) (q a : ℕ) (ht : 0 ≤ t) (hq : 0 < q) :
    ((BrunTitchmarshUpper.intervalPrimes 0 t q (a : ℤ)).card : ℝ) ≤ t / q + 1 := by
  classical
  obtain ⟨N, b, index, hcount, hcoord⟩ :=
    RealProgressionCoordinates.exists_coordinates 0 t q (a : ℤ) hq ht
  let P := BrunTitchmarshUpper.intervalPrimes 0 t q (a : ℤ)
  let f : ℕ → ℕ := fun p => index (p : ℤ)
  have hdata : ∀ p ∈ P, f p < N ∧ AffinePrimeSieve.value b q (f p) = (p : ℤ) := by
    intro p hp
    obtain ⟨_, hlo, hhi, hmod⟩ :=
      (BrunTitchmarshUpper.mem_intervalPrimes 0 t q (a : ℤ) p).mp hp
    exact hcoord (p : ℤ) (by exact_mod_cast hlo) (by exact_mod_cast hhi) hmod
  have hinj : Set.InjOn f P := by
    intro p hp s hs heq
    have hz : (p : ℤ) = (s : ℤ) := (hdata p hp).2.symm.trans
      ((congrArg (AffinePrimeSieve.value b q) heq).trans (hdata s hs).2)
    exact_mod_cast hz
  have hsub : P.image f ⊆ Finset.range N := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hdata p hp).1
  have hc : P.card ≤ N := by
    calc
      P.card = (P.image f).card := (Finset.card_image_iff.mpr hinj).symm
      _ ≤ (Finset.range N).card := Finset.card_le_card hsub
      _ = N := Finset.card_range N
  have hcR : (P.card : ℝ) ≤ N := by exact_mod_cast hc
  linarith [(abs_le.mp hcount).2]

/-- Exact type of Turturean's Brun–Titchmarsh axiom, with its full range. -/
theorem brun_titchmarsh :
    ∃ CBT : ℝ, 0 < CBT ∧
      ∀ q : ℕ, 1 ≤ q →
        ∀ a : ℕ, Nat.Coprime a q →
          ∀ t : ℝ, (2 * q : ℝ) ≤ t →
            ((piMod t q a : ℝ)) ≤
              CBT * t / ((q.totient : ℝ) * Real.log (t / q)) := by
  obtain ⟨C, B, hC, hB, hupper⟩ := BrunTitchmarshUpper.brun_titchmarsh_upper
  have hlogB : 0 < Real.log B := Real.log_pos hB
  refine ⟨C + 2 * Real.log B, by positivity, ?_⟩
  intro q hq a _ha t ht
  have hqN : 0 < q := hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqN
  have htpos : 0 < t := by nlinarith
  have hratio : (2 : ℝ) ≤ t / q := (le_div_iff₀ hqR).mpr (by nlinarith)
  have hlog : 0 < Real.log (t / q) := Real.log_pos (by linarith)
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqN
  have hden : 0 < (q.totient : ℝ) * Real.log (t / q) := mul_pos hphi hlog
  rw [piMod_eq_interval t q a htpos.le]
  by_cases hb : B ≤ t / q
  · exact (hupper 0 t q (a : ℤ) hqN hb).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 2 * Real.log B) htpos.le)
        hden.le)
  · have hlogle : Real.log (t / q) ≤ Real.log B :=
      Real.log_le_log (by linarith) (le_of_not_ge hb)
    have hphile : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hcount := interval_card_le t q a htpos.le hqN
    have hsmall : ((BrunTitchmarshUpper.intervalPrimes 0 t q (a : ℤ)).card : ℝ) ≤
        2 * (t / q) := by linarith
    apply hsmall.trans
    apply (le_div_iff₀ hden).mpr
    calc
      2 * (t / q) * ((q.totient : ℝ) * Real.log (t / q)) ≤
          2 * (t / q) * ((q : ℝ) * Real.log B) := by gcongr
      _ = 2 * Real.log B * t := by field_simp
      _ ≤ (C + 2 * Real.log B) * t := by nlinarith

#print axioms piMod_eq_interval
#print axioms interval_card_le
#print axioms brun_titchmarsh

end Target696


