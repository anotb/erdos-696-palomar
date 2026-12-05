/- Copyright 2026 Rahil Banthia. Apache-2.0.
AI-assisted proof adaptation and public-module packaging.
Reused definitions and mathematical sources are credited in NOTICE. -/
module

public import Erdos696.Defs
public import Mathlib.Order.Interval.Set.Nat

@[expose] public section

open Filter
open scoped Topology

/- Verbatim definitions from FormalConjecturesForMathlib/Data/Set/Density.lean,
commit 7db2ea3b91bfbd0ab620215163e6c488bbb916d5, Apache-2.0.
Only these definitions are needed; this file does not substitute a different
density predicate for the FormalConjectures target. -/
namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos696

/-- Upstream almost-all, which counts failures on real `Iic` cutoffs,
excludes density one for any disjoint property measured by FC's natural `Iio`
cutoffs. The change of cutoff is justified by a direct finite-set inclusion. -/
theorem not_hasDensity_one_of_almostAll_disjoint {P Q : ℕ → Prop}
    (hP : almostAll P) (hdis : ∀ n, P n → ¬ Q n) :
    ¬ {n : ℕ | Q n}.HasDensity 1 := by
  intro hQ
  unfold almostAll at hP
  have hbad : Tendsto
      (fun N : ℕ => (Nat.card {n : ℕ | n ≤ N ∧ ¬ P n} : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.floor_natCast] using!
      hP.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold Set.HasDensity Set.partialDensity at hQ
  simp only [Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat] at hQ
  have hle : ∀ N : ℕ,
      (({n : ℕ | Q n} ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤
        (Nat.card {n : ℕ | n ≤ N ∧ ¬ P n} : ℝ) / (N : ℝ) := by
    intro N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    have hsub : {n : ℕ | Q n} ∩ Set.Iio N ⊆ {n : ℕ | n ≤ N ∧ ¬ P n} := by
      intro n hn
      exact ⟨hn.2.le, fun hp => hdis n hp hn.1⟩
    have hfinite : Set.Finite {n : ℕ | n ≤ N ∧ ¬ P n} :=
      (Set.finite_Iic N).subset (fun _ hn => hn.1)
    have hc := Set.ncard_le_ncard hsub hfinite
    rw [Nat.card_coe_set_eq]
    exact_mod_cast hc
  have hfalse : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto hQ hbad (Filter.Eventually.of_forall hle)
  norm_num at hfalse

#print axioms not_hasDensity_one_of_almostAll_disjoint

end Erdos696

