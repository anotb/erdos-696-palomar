/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

public import DensityTransport

@[expose] public section

open Filter
open scoped Topology

namespace Erdos696

/-- The upstream real-cutoff exceptional-count limit implies the exact FC
natural-cutoff density-one predicate. The endpoint change is bounded by inclusion. -/
theorem hasDensity_one_of_almostAll {P : ℕ → Prop} (hP : almostAll P) :
    {n : ℕ | P n}.HasDensity 1 := by
  classical
  have hbad : Tendsto
      (fun N : ℕ => (Nat.card {n : ℕ | n ≤ N ∧ ¬ P n} : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
    simpa only [almostAll, Function.comp_def, Nat.floor_natCast] using!
      hP.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let G : Set ℕ := {n : ℕ | P n}
  have hsmall : Tendsto
      (fun N : ℕ => (((Set.Iio N) \ G).ncard : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun N => by positivity) _ hbad
    intro N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    have hsub : Set.Iio N \ G ⊆ {n : ℕ | n ≤ N ∧ ¬ P n} := by
      intro n hn
      exact ⟨hn.1.le, hn.2⟩
    have hfinite : Set.Finite {n : ℕ | n ≤ N ∧ ¬ P n} :=
      (Set.finite_Iic N).subset (fun _ hn => hn.1)
    rw [Nat.card_coe_set_eq]
    exact_mod_cast Set.ncard_le_ncard hsub hfinite
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hsmall
  unfold Set.HasDensity Set.partialDensity
  simp only [Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  have hlim' : Tendsto
      (fun N : ℕ => 1 - (((Set.Iio N) \ G).ncard : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using hlim
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : ((G ∩ Set.Iio N).ncard : ℝ) + (((Set.Iio N) \ G).ncard : ℝ) = (N : ℝ) := by
    have hh := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iio N) G (Set.finite_Iio N)
    rw [Set.inter_comm, Set.ncard_Iio_nat] at hh
    exact_mod_cast hh
  change 1 - (((Set.Iio N) \ G).ncard : ℝ) / (N : ℝ) =
    ((G ∩ Set.Iio N).ncard : ℝ) / (N : ℝ)
  apply (eq_div_iff hNp.ne').mpr
  field_simp
  linarith

#print axioms hasDensity_one_of_almostAll

end Erdos696
