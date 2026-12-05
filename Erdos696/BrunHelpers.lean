/- Copyright 2026 David Turturean. Apache-2.0.
Adapted from davidturturean/erdos-696 at
4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3.
Modified by Rahil Banthia with AI assistance: Lean 4.35 port,
proved analytic-input adapters and consumer adaptations,
public-module packaging and attributed theorem rename.
See NOTICE and provenance/. -/
module

/- Partial-summation Brun helpers from Turturean 4fa1bf2c, Apache-2.0.
Uses the proved exact Brun-Titchmarsh adapter. -/
public import Erdos696.AnalyticHelpers
public import BrunTitchmarshAdapter

@[expose] public section
namespace Erdos696
open scoped BigOperators
open Real MeasureTheory
private noncomputable def apCoeff (p n : ℕ) : ℝ :=
  if n.Prime ∧ n % p = 1 % p then 1 else 0

private lemma apCoeff_sum_eq_piMod (t : ℝ) (p : ℕ) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, apCoeff p k) = (piMod t p 1 : ℝ) := by
  rw [piMod]
  simp only [apCoeff, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_num
  have hs : {n : ℕ | n ≤ ⌊t⌋₊ ∧ n.Prime ∧ n % p = 1 % p} =
      ↑({x ∈ Finset.Icc 0 ⌊t⌋₊ | Nat.Prime x ∧ x % p = 1 % p}) := by
    ext x; simp
  rw [hs, Set.ncard_coe_finset]

private lemma sum_filter_eq_Ioc_indicator {p N : ℕ} {Q : ℝ} (hQnonneg : 0 ≤ Q)
    (hp1 : 1 % p = 1) :
    (∑ q ∈ Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (N : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
        (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ))
      = ∑ q ∈ Finset.Ioc N ⌊Q⌋₊,
          ((1 : ℝ) / (q : ℝ)) * (if q.Prime ∧ q % p = 1 % p then (1 : ℝ) else 0) := by
  conv_rhs =>
    enter [2, q]
    rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext q
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
    constructor
    · rintro ⟨hqfloor, hprime, hmod, hNreal, _hqQ⟩
      have hNq : N < q := by exact_mod_cast hNreal
      have hmod' : q % p = 1 % p := by simpa [hp1] using hmod
      exact ⟨⟨hNq, hqfloor⟩, hprime, hmod'⟩
    · rintro ⟨⟨hNq, hqfloor⟩, hprime, hmod⟩
      have hmod' : q % p = 1 := by simpa [hp1] using hmod
      exact ⟨hqfloor, hprime, hmod', by exact_mod_cast hNq,
        (Nat.cast_le.mpr hqfloor).trans (Nat.floor_le hQnonneg)⟩
  · intro q hq
    rfl

private lemma low_AP_sum_le_inv {p : ℕ} (hp : p.Prime) :
    (∑ q ∈ Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (2 * p : ℝ))
        (Finset.Iic (2 * p)), (1 : ℝ) / (q : ℝ)) ≤ 1 / (p : ℝ) := by
  classical
  let s := Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (2 * p : ℝ))
        (Finset.Iic (2 * p))
  have hs_card : s.card ≤ 1 := by
    calc
      s.card = Nat.card s := (Nat.card_eq_finsetCard s).symm
      _ ≤ Nat.card Unit := by
        refine Nat.card_le_card_of_injective (fun _ : s => ()) ?_
        intro x y _
        ext
        have hxmem := x.2
        have hymem := y.2
        simp only [s, Finset.mem_filter, Finset.mem_Iic] at hxmem hymem
        have hxle2 : x.1 ≤ 2 * p := hxmem.1
        have hyle2 : y.1 ≤ 2 * p := hymem.1
        have hxmod : x.1 % p = 1 := hxmem.2.2.1
        have hymod : y.1 % p = 1 := hymem.2.2.1
        have hx_eq : x.1 = p + 1 := by
          have hq_eq : x.1 = p * (x.1 / p) + x.1 % p := (Nat.div_add_mod x.1 p).symm
          have hxle2' : x.1 ≤ p * 2 := by omega
          have hdivle : x.1 / p ≤ 2 := Nat.div_le_of_le_mul hxle2'
          have hxne1 : x.1 ≠ 1 := hxmem.2.1.ne_one
          interval_cases h : x.1 / p <;> simp [hxmod] at hq_eq <;> omega
        have hy_eq : y.1 = p + 1 := by
          have hq_eq : y.1 = p * (y.1 / p) + y.1 % p := (Nat.div_add_mod y.1 p).symm
          have hyle2' : y.1 ≤ p * 2 := by omega
          have hdivle : y.1 / p ≤ 2 := Nat.div_le_of_le_mul hyle2'
          have hyne1 : y.1 ≠ 1 := hymem.2.1.ne_one
          interval_cases h : y.1 / p <;> simp [hymod] at hq_eq <;> omega
        omega
      _ = 1 := by simp
  have hterm : ∀ q ∈ s, (1 : ℝ) / (q : ℝ) ≤ 1 / (p : ℝ) := by
    intro q hq
    have hqmem := hq
    simp only [s, Finset.mem_filter, Finset.mem_Iic] at hqmem
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hq_gt : (p : ℝ) < q := hqmem.2.2.2.1
    exact one_div_le_one_div_of_le hp_pos hq_gt.le
  calc
    (∑ q ∈ Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (2 * p : ℝ))
        (Finset.Iic (2 * p)), (1 : ℝ) / (q : ℝ)) = ∑ q ∈ s, (1 : ℝ) / (q : ℝ) := rfl
    _ ≤ s.card • (1 / (p : ℝ)) := Finset.sum_le_card_nsmul s (fun q => (1 : ℝ) / q) _ hterm
    _ ≤ 1 / (p : ℝ) := by
      rw [nsmul_eq_mul]
      have hinv_nonneg : 0 ≤ 1 / (p : ℝ) := by positivity
      have hcardreal : (s.card : ℝ) ≤ 1 := by exact_mod_cast hs_card
      nlinarith

private lemma abel_high_formula (p : ℕ) (Q : ℝ) (hp : p.Prime)
    (hQ : (((2 * p : ℕ) : ℝ)) ≤ Q) :
    ∑ k ∈ Finset.Ioc (2 * p) ⌊Q⌋₊, ((1 : ℝ) / (k : ℝ)) * apCoeff p k =
      ((1 : ℝ) / Q) * (∑ k ∈ Finset.Icc 0 ⌊Q⌋₊, apCoeff p k)
        - ((1 : ℝ) / (((2 * p : ℕ) : ℝ))) *
            (∑ k ∈ Finset.Icc 0 (2 * p), apCoeff p k)
        - ∫ t in Set.Ioc (((2 * p : ℕ) : ℝ)) Q,
            deriv (fun u : ℝ => (1 : ℝ) / u) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, apCoeff p k := by
  have ha_nonneg : (0 : ℝ) ≤ (((2 * p : ℕ) : ℝ)) := by positivity
  have h2p_pos : (0 : ℝ) < (((2 * p : ℕ) : ℝ)) := by
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) hp.pos)
  have hf_diff : ∀ t ∈ Set.Icc (((2 * p : ℕ) : ℝ)) Q,
      DifferentiableAt ℝ (fun u : ℝ => (1 : ℝ) / u) t := by
    intro t ht
    have htpos : 0 < t := h2p_pos.trans_le ht.1
    simpa [one_div] using!
      (differentiableAt_id : DifferentiableAt ℝ (fun u : ℝ => u) t).inv (ne_of_gt htpos)
  have hf_int : IntegrableOn (deriv (fun u : ℝ => (1 : ℝ) / u))
      (Set.Icc (((2 * p : ℕ) : ℝ)) Q) := by
    have hcont : ContinuousOn (fun u : ℝ => - (u ^ 2)⁻¹)
        (Set.Icc (((2 * p : ℕ) : ℝ)) Q) := by
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀
      · exact (continuousOn_id.pow 2)
      · intro u hu hzero
        have hu_pos : 0 < u := h2p_pos.trans_le hu.1
        exact (ne_of_gt hu_pos) (sq_eq_zero_iff.mp hzero)
    simpa [one_div, deriv_inv'] using hcont.integrableOn_Icc
  have hfloor2p : ⌊(2 * (p : ℝ))⌋₊ = 2 * p := by
    rw [show (2 * (p : ℝ)) = ((2 * p : ℕ) : ℝ) by norm_num]
    exact Nat.floor_natCast (2 * p)
  simpa [hfloor2p] using
    (sum_mul_eq_sub_sub_integral_mul (c := apCoeff p) (f := fun u : ℝ => (1 : ℝ) / u)
      ha_nonneg hQ hf_diff hf_int)

private lemma integral_inv_mul_log_div {p a b : ℝ} (hp : 0 < p) (ha : p < a)
    (hab : a ≤ b) :
    (∫ t in a..b, (t * Real.log (t / p))⁻¹) =
      Real.log (Real.log (b / p)) - Real.log (Real.log (a / p)) := by
  have hf_cont : ContinuousOn (fun u : ℝ => Real.log (Real.log (u / p))) (Set.Icc a b) := by
    apply ContinuousOn.log
    · apply ContinuousOn.log
      · exact continuousOn_id.div_const p
      · intro t ht
        have ht_pos : 0 < t := (lt_trans hp ha).trans_le ht.1
        exact div_ne_zero (ne_of_gt ht_pos) (ne_of_gt hp)
    · intro t ht
      have htp_gt1 : 1 < t / p := (one_lt_div hp).2 (ha.trans_le ht.1)
      exact ne_of_gt (Real.log_pos htp_gt1)
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u : ℝ => Real.log (Real.log (u / p))) ((t * Real.log (t / p))⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := (lt_trans hp ha).trans ht.1
    have htp_gt1 : 1 < t / p := (one_lt_div hp).2 (ha.trans ht.1)
    have hlog_ne : Real.log (t / p) ≠ 0 := ne_of_gt (Real.log_pos htp_gt1)
    have hp_ne : p ≠ 0 := ne_of_gt hp
    convert! ((Real.hasDerivAt_log hlog_ne).comp t
      (((Real.hasDerivAt_log (div_ne_zero (ne_of_gt ht_pos) hp_ne)).comp t
        ((hasDerivAt_id t).div_const p)))) using 1 <;>
      first | rfl | field_simp [hp_ne, hlog_ne]
  have hg_cont : ContinuousOn (fun t : ℝ => (t * Real.log (t / p))⁻¹) (Set.Icc a b) := by
    apply ContinuousOn.inv₀
    · exact continuousOn_id.mul ((Real.continuousOn_log.comp (continuousOn_id.div_const p))
        (by
          intro t ht
          exact div_ne_zero (ne_of_gt ((lt_trans hp ha).trans_le ht.1)) (ne_of_gt hp)))
    · intro t ht hzero
      have ht_pos : 0 < t := (lt_trans hp ha).trans_le ht.1
      have hlog_pos : 0 < Real.log (t / p) :=
        Real.log_pos ((one_lt_div hp).2 (ha.trans_le ht.1))
      exact mul_ne_zero (ne_of_gt ht_pos) (ne_of_gt hlog_pos) hzero
  have hg_cont_u : ContinuousOn (fun t : ℝ => (t * Real.log (t / p))⁻¹) (Set.uIcc a b) := by
    simpa [Set.uIcc_of_le hab] using hg_cont
  have hint : IntervalIntegrable (fun t : ℝ => (t * Real.log (t / p))⁻¹) volume a b :=
    hg_cont_u.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf_cont hderiv hint

private lemma high_sum_le_boundary_integral {p : ℕ} {Q : ℝ} (hp : p.Prime)
    (hQ : (((2 * p : ℕ) : ℝ)) ≤ Q) :
    (∑ q ∈ Finset.Ioc (2 * p) ⌊Q⌋₊, ((1 : ℝ) / (q : ℝ)) * apCoeff p q) ≤
      ((1 : ℝ) / Q) * (piMod Q p 1 : ℝ) +
        ∫ t in Set.Ioc (((2 * p : ℕ) : ℝ)) Q, (t ^ 2)⁻¹ * (piMod t p 1 : ℝ) := by
  have habel := abel_high_formula p Q hp hQ
  rw [apCoeff_sum_eq_piMod Q p] at habel
  have hA2_nonneg : 0 ≤ ((1 : ℝ) / (((2 * p : ℕ) : ℝ))) *
      (∑ k ∈ Finset.Icc 0 (2 * p), apCoeff p k) := by
    have hsum_nonneg : 0 ≤ (∑ k ∈ Finset.Icc 0 (2 * p), apCoeff p k) := by
      apply Finset.sum_nonneg
      intro k hk
      unfold apCoeff
      split_ifs <;> norm_num
    positivity
  have hint_eq :
      -∫ t in Set.Ioc (((2 * p : ℕ) : ℝ)) Q,
          deriv (fun u : ℝ => (1 : ℝ) / u) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, apCoeff p k
        = ∫ t in Set.Ioc (((2 * p : ℕ) : ℝ)) Q, (t ^ 2)⁻¹ * (piMod t p 1 : ℝ) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change -(deriv (fun u : ℝ => (1 : ℝ) / u) t *
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, apCoeff p k)) = (t ^ 2)⁻¹ * (piMod t p 1 : ℝ)
    rw [apCoeff_sum_eq_piMod t p]
    simp [one_div, deriv_inv']
  calc
    (∑ q ∈ Finset.Ioc (2 * p) ⌊Q⌋₊, ((1 : ℝ) / (q : ℝ)) * apCoeff p q)
        = ((1 : ℝ) / Q) * (piMod Q p 1 : ℝ) -
          ((1 : ℝ) / (((2 * p : ℕ) : ℝ))) *
            (∑ k ∈ Finset.Icc 0 (2 * p), apCoeff p k) -
          ∫ t in Set.Ioc (((2 * p : ℕ) : ℝ)) Q,
            deriv (fun u : ℝ => (1 : ℝ) / u) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, apCoeff p k := habel
    _ ≤ ((1 : ℝ) / Q) * (piMod Q p 1 : ℝ) -
          ∫ t in Set.Ioc (((2 * p : ℕ) : ℝ)) Q,
            deriv (fun u : ℝ => (1 : ℝ) / u) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, apCoeff p k := by
          linarith
    _ = ((1 : ℝ) / Q) * (piMod Q p 1 : ℝ) +
        ∫ t in Set.Ioc (((2 * p : ℕ) : ℝ)) Q, (t ^ 2)⁻¹ * (piMod t p 1 : ℝ) := by
          rw [sub_eq_add_neg, hint_eq]

private lemma tail_integral_le {CBT : ℝ} {p : ℕ} {Q : ℝ} (hCBT : 0 < CBT)
    (hp : p.Prime) (hQ : (((2 * p : ℕ) : ℝ)) ≤ Q)
    (hBT : ∀ t : ℝ, (((2 * p : ℕ) : ℝ)) ≤ t →
      (piMod t p 1 : ℝ) ≤ CBT * t / (((p - 1 : ℕ) : ℝ) * Real.log (t / p))) :
    (∫ t in Set.Ioc (((2 * p : ℕ) : ℝ)) Q, (t ^ 2)⁻¹ * (piMod t p 1 : ℝ)) ≤
      (CBT / ((p - 1 : ℕ) : ℝ)) *
        (Real.log (Real.log (Q / p)) - Real.log (Real.log ((((2 * p : ℕ) : ℝ) / p)))) := by
  let a : ℝ := (((2 * p : ℕ) : ℝ))
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ha_nonneg : 0 ≤ a := by positivity
  have ha_pos : 0 < a := by
    dsimp [a]
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) hp.pos)
  have ha_gt : (p : ℝ) < a := by
    dsimp [a]
    exact_mod_cast (by nlinarith [hp.pos] : p < 2 * p)
  have hpminus_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt)
  have hg_left_cont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc a Q) := by
    apply ContinuousOn.inv₀
    · exact continuousOn_id.pow 2
    · intro t ht hzero
      have ht_pos : 0 < t := ha_pos.trans_le ht.1
      exact (ne_of_gt ht_pos) (sq_eq_zero_iff.mp hzero)
  have hg_left_int_on : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc a Q) :=
    hg_left_cont.integrableOn_Icc
  have hleft_on : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ * (piMod t p 1 : ℝ)) (Set.Icc a Q) := by
    simpa [apCoeff_sum_eq_piMod] using
      (integrableOn_mul_sum_Icc (c := apCoeff p) (a := a) (b := Q) (m := 0)
        ha_nonneg hg_left_int_on)
  have hleft_int :
      IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ * (piMod t p 1 : ℝ)) volume a Q :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hQ).2 hleft_on
  have hkernel_cont : ContinuousOn (fun t : ℝ => (t * Real.log (t / p))⁻¹) (Set.Icc a Q) := by
    apply ContinuousOn.inv₀
    · exact continuousOn_id.mul ((Real.continuousOn_log.comp (continuousOn_id.div_const (p : ℝ)))
        (by
          intro t ht
          have ht_pos : 0 < t := ha_pos.trans_le ht.1
          exact div_ne_zero (ne_of_gt ht_pos) (ne_of_gt hp_pos)))
    · intro t ht hzero
      have ht_pos : 0 < t := ha_pos.trans_le ht.1
      have ht_div_ge_two : 2 ≤ t / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        dsimp [a] at ht
        norm_num at ht ⊢
        exact ht.1
      have hlog_pos : 0 < Real.log (t / p) :=
        Real.log_pos (lt_of_lt_of_le (by norm_num) ht_div_ge_two)
      exact mul_ne_zero (ne_of_gt ht_pos) (ne_of_gt hlog_pos) hzero
  have hright_on :
      IntegrableOn (fun t : ℝ => (CBT / ((p - 1 : ℕ) : ℝ)) * (t * Real.log (t / p))⁻¹)
        (Set.Icc a Q) :=
    (continuousOn_const.mul hkernel_cont).integrableOn_Icc
  have hright_int :
      IntervalIntegrable
        (fun t : ℝ => (CBT / ((p - 1 : ℕ) : ℝ)) * (t * Real.log (t / p))⁻¹) volume a Q :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hQ).2 hright_on
  rw [← intervalIntegral.integral_of_le hQ]
  have hmono : (∫ t in a..Q, (t ^ 2)⁻¹ * (piMod t p 1 : ℝ)) ≤
      ∫ t in a..Q, (CBT / ((p - 1 : ℕ) : ℝ)) * (t * Real.log (t / p))⁻¹ := by
    apply intervalIntegral.integral_mono_on hQ hleft_int hright_int
    intro t ht
    have ht_ge_a : a ≤ t := ht.1
    have ht_pos : 0 < t := ha_pos.trans_le ht_ge_a
    have hpi := hBT t ht_ge_a
    have ht_div_ge_two : 2 ≤ t / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      dsimp [a] at ht_ge_a
      norm_num at ht_ge_a ⊢
      exact ht_ge_a
    have hlog_pos : 0 < Real.log (t / p) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) ht_div_ge_two)
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    calc
      (t ^ 2)⁻¹ * (piMod t p 1 : ℝ) ≤
          (t ^ 2)⁻¹ * (CBT * t / (((p - 1 : ℕ) : ℝ) * Real.log (t / p))) := by
        exact mul_le_mul_of_nonneg_left hpi (inv_nonneg.mpr ht2_pos.le)
      _ = (CBT / ((p - 1 : ℕ) : ℝ)) * (t * Real.log (t / p))⁻¹ := by
        field_simp [ne_of_gt ht_pos, ne_of_gt hpminus_pos, ne_of_gt hlog_pos]
  refine hmono.trans_eq ?_
  calc
    (∫ t in a..Q, (CBT / ((p - 1 : ℕ) : ℝ)) * (t * Real.log (t / p))⁻¹)
      = (CBT / ((p - 1 : ℕ) : ℝ)) *
        (Real.log (Real.log (Q / p)) - Real.log (Real.log (a / p))) := by
          rw [intervalIntegral.integral_const_mul]
          rw [integral_inv_mul_log_div hp_pos ha_gt hQ]
    _ = (CBT / ((p - 1 : ℕ) : ℝ)) *
        (Real.log (Real.log (Q / p)) - Real.log (Real.log ((((2 * p : ℕ) : ℝ) / p)))) := by
          rfl

private lemma high_AP_sum_le_explicit {CBT : ℝ} {p : ℕ} {Q : ℝ} (hCBT : 0 < CBT)
    (hp : p.Prime) (hQ : (((2 * p : ℕ) : ℝ)) ≤ Q)
    (hBT : ∀ t : ℝ, (((2 * p : ℕ) : ℝ)) ≤ t →
      (piMod t p 1 : ℝ) ≤ CBT * t / (((p - 1 : ℕ) : ℝ) * Real.log (t / p))) :
    (∑ q ∈ Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (((2 * p : ℕ) : ℝ)) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
        (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ)) ≤
      CBT / (((p - 1 : ℕ) : ℝ) * Real.log (Q / p)) +
        (CBT / ((p - 1 : ℕ) : ℝ)) *
          (Real.log (Real.log (Q / p)) -
            Real.log (Real.log ((((2 * p : ℕ) : ℝ) / p)))) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h2p_pos : (0 : ℝ) < (((2 * p : ℕ) : ℝ)) := by
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) hp.pos)
  have hQ_pos : 0 < Q := h2p_pos.trans_le hQ
  have hQnonneg : 0 ≤ Q := hQ_pos.le
  have hp1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
  have hBTQ := hBT Q hQ
  have hboundary :
      ((1 : ℝ) / Q) * (piMod Q p 1 : ℝ) ≤
        CBT / (((p - 1 : ℕ) : ℝ) * Real.log (Q / p)) := by
    have hpminus_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt)
    have hQdiv_ge_two : (2 : ℝ) ≤ Q / p := by
      rw [le_div_iff₀ hp_pos]
      norm_num at hQ ⊢
      exact hQ
    have hlog_pos : 0 < Real.log (Q / p) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) hQdiv_ge_two)
    calc
      ((1 : ℝ) / Q) * (piMod Q p 1 : ℝ) ≤
          (1 / Q) * (CBT * Q / (((p - 1 : ℕ) : ℝ) * Real.log (Q / p))) := by
        exact mul_le_mul_of_nonneg_left hBTQ (by positivity)
      _ = CBT / (((p - 1 : ℕ) : ℝ) * Real.log (Q / p)) := by
        field_simp [ne_of_gt hQ_pos]
  have hint := tail_integral_le hCBT hp hQ hBT
  calc
    (∑ q ∈ Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (((2 * p : ℕ) : ℝ)) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
        (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ))
        = ∑ q ∈ Finset.Ioc (2 * p) ⌊Q⌋₊,
          ((1 : ℝ) / (q : ℝ)) * (if q.Prime ∧ q % p = 1 % p then (1 : ℝ) else 0) := by
          simpa using sum_filter_eq_Ioc_indicator (p := p) (N := 2 * p) (Q := Q) hQnonneg hp1
    _ = ∑ q ∈ Finset.Ioc (2 * p) ⌊Q⌋₊, ((1 : ℝ) / (q : ℝ)) * apCoeff p q := by
          rfl
    _ ≤ ((1 : ℝ) / Q) * (piMod Q p 1 : ℝ) +
        ∫ t in Set.Ioc (((2 * p : ℕ) : ℝ)) Q, (t ^ 2)⁻¹ * (piMod t p 1 : ℝ) :=
          high_sum_le_boundary_integral hp hQ
    _ ≤ CBT / (((p - 1 : ℕ) : ℝ) * Real.log (Q / p)) +
        (CBT / ((p - 1 : ℕ) : ℝ)) *
          (Real.log (Real.log (Q / p)) -
            Real.log (Real.log ((((2 * p : ℕ) : ℝ) / p)))) := by
          nlinarith

private lemma total_AP_sum_le_low_add_high {p : ℕ} {Q : ℝ} :
    (∑ q ∈ Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
        (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ)) ≤
      (∑ q ∈ Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (2 * p : ℝ))
        (Finset.Iic (2 * p)), (1 : ℝ) / (q : ℝ)) +
      (∑ q ∈ Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (((2 * p : ℕ) : ℝ)) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
        (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ)) := by
  classical
  let s := Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
        (Finset.Iic ⌊Q⌋₊)
  let slow := Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (2 * p : ℝ))
        (Finset.Iic (2 * p))
  let shigh := Finset.filter
        (fun q => q.Prime ∧ q % p = 1 ∧ (((2 * p : ℕ) : ℝ)) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
        (Finset.Iic ⌊Q⌋₊)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := s) (p := fun q => q ≤ 2 * p)
    (f := fun q => (1 : ℝ) / (q : ℝ))
  rw [← hsplit]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [s, Finset.mem_filter, Finset.mem_Iic] at hq ⊢
      exact ⟨hq.2, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.1,
        by exact_mod_cast hq.2⟩
    · intro q hq _hnot
      positivity
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [s, Finset.mem_filter, Finset.mem_Iic] at hq ⊢
      have hlt : 2 * p < q := Nat.lt_of_not_ge hq.2
      exact ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, by exact_mod_cast hlt, hq.1.2.2.2.2⟩
    · intro q hq _hnot
      positivity

private lemma explicit_tail_bound {CBT : ℝ} {p : ℕ} (hCBT : 0 < CBT) (hp : p.Prime) :
    let A : ℝ := (p : ℝ) / (Real.log p) ^ 2
    let Q : ℝ := Real.exp (Real.exp A)
    let D : ℝ := |Real.log (Real.log 2)|
    (((2 * p : ℕ) : ℝ)) ≤ Q →
      CBT / (((p - 1 : ℕ) : ℝ) * Real.log (Q / p)) +
        (CBT / ((p - 1 : ℕ) : ℝ)) *
          (Real.log (Real.log (Q / p)) -
            Real.log (Real.log ((((2 * p : ℕ) : ℝ) / p)))) ≤
      (2 * CBT / Real.log 2 + 2 * CBT * D) * (1 / (p : ℝ)) +
        2 * CBT * (1 / (Real.log p) ^ 2) := by
  intro A Q D hQ
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlog2_pos hlogp_ge
  have hlogpsq_pos : 0 < (Real.log (p : ℝ)) ^ 2 := sq_pos_of_pos hlogp_pos
  have hpminus_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt)
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hQdiv_ge_two : (2 : ℝ) ≤ Q / p := by
    rw [le_div_iff₀ hp_pos]
    norm_num at hQ ⊢
    exact hQ
  have hlogQp_ge_log2 : Real.log 2 ≤ Real.log (Q / p) := by
    exact Real.log_le_log (by norm_num) hQdiv_ge_two
  have hterm1 : CBT / (((p - 1 : ℕ) : ℝ) * Real.log (Q / p)) ≤
      (2 * CBT / Real.log 2) * (1 / (p : ℝ)) := by
    have hLpos : 0 < Real.log (Q / p) := lt_of_lt_of_le hlog2_pos hlogQp_ge_log2
    have hp_le_nat : p ≤ 2 * (p - 1) := by
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hp_le : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp_le_nat
    field_simp [ne_of_gt hp_pos, ne_of_gt hpminus_pos, ne_of_gt hlog2_pos, ne_of_gt hLpos]
    nlinarith [hCBT.le, hp_le, hlogQp_ge_log2]
  have hQdiv_pos : 0 < Q / p := lt_of_lt_of_le (by norm_num) hQdiv_ge_two
  have hp_ge_one : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hQdiv_le_Q : Q / (p : ℝ) ≤ Q := by
    rw [div_le_iff₀ hp_pos]
    nlinarith [mul_le_mul_of_nonneg_left hp_ge_one hQ_pos.le]
  have hlog_le : Real.log (Q / p) ≤ Real.log Q := Real.log_le_log hQdiv_pos hQdiv_le_Q
  have hlogQ : Real.log Q = Real.exp A := by simp [Q]
  have hloglog_le_A : Real.log (Real.log (Q / p)) ≤ A := by
    calc
      Real.log (Real.log (Q / p)) ≤ Real.log (Real.log Q) := by
        exact Real.log_le_log (lt_of_lt_of_le hlog2_pos hlogQp_ge_log2) hlog_le
      _ = A := by simp [hlogQ]
  have h2p_div : (((2 * p : ℕ) : ℝ) / (p : ℝ)) = 2 := by
    rw [show (((2 * p : ℕ) : ℝ)) = 2 * (p : ℝ) by norm_num]
    field_simp [ne_of_gt hp_pos]
  have hB_le : Real.log (Real.log (Q / p)) -
      Real.log (Real.log ((((2 * p : ℕ) : ℝ) / p))) ≤ A + D := by
    rw [h2p_div]
    dsimp [D]
    have hneg_le_abs : -Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := by
      exact neg_le_abs _
    nlinarith
  have hcoef_nonneg : 0 ≤ CBT / ((p - 1 : ℕ) : ℝ) := div_nonneg hCBT.le hpminus_pos.le
  have hcoef_le : CBT / ((p - 1 : ℕ) : ℝ) ≤ 2 * CBT / (p : ℝ) := by
    have hp_le_nat : p ≤ 2 * (p - 1) := by
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hp_le : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp_le_nat
    field_simp [ne_of_gt hp_pos, ne_of_gt hpminus_pos]
    nlinarith [hCBT.le, hp_le]
  have hAD_nonneg : 0 ≤ A + D := by
    have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
    dsimp [D]
    positivity
  have hterm2 : (CBT / ((p - 1 : ℕ) : ℝ)) *
        (Real.log (Real.log (Q / p)) -
          Real.log (Real.log ((((2 * p : ℕ) : ℝ) / p)))) ≤
      2 * CBT * (1 / (Real.log p) ^ 2) + (2 * CBT * D) * (1 / (p : ℝ)) := by
    calc
      (CBT / ((p - 1 : ℕ) : ℝ)) *
          (Real.log (Real.log (Q / p)) -
            Real.log (Real.log ((((2 * p : ℕ) : ℝ) / p))))
          ≤ (CBT / ((p - 1 : ℕ) : ℝ)) * (A + D) := by
            exact mul_le_mul_of_nonneg_left hB_le hcoef_nonneg
      _ ≤ (2 * CBT / (p : ℝ)) * (A + D) := by
            exact mul_le_mul_of_nonneg_right hcoef_le hAD_nonneg
      _ = 2 * CBT * (1 / (Real.log p) ^ 2) + (2 * CBT * D) * (1 / (p : ℝ)) := by
            dsimp [A]
            field_simp [ne_of_gt hp_pos, ne_of_gt hlogpsq_pos]
  nlinarith [hterm1, hterm2]

private lemma scale_one_div_log {K : ℝ} {p : ℕ} (hK : 0 ≤ K) (hp : p.Prime) :
    K * (1 / (p : ℝ) + 1 / (Real.log p) ^ 2) ≤
      (K / Real.log 2 + K) * (Real.log p / (p : ℝ) + 1 / (Real.log p) ^ 2) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlog2_pos hlogp_ge
  have hinvlogsq_nonneg : 0 ≤ 1 / (Real.log (p : ℝ)) ^ 2 := by positivity
  have hlogp_div_nonneg : 0 ≤ Real.log (p : ℝ) / (p : ℝ) :=
    div_nonneg hlogp_pos.le hp_pos.le
  have hKdiv_nonneg : 0 ≤ K / Real.log 2 := div_nonneg hK hlog2_pos.le
  have hloginv_coeff : K * (1 / (p : ℝ)) ≤
      (K / Real.log 2) * (Real.log p / (p : ℝ)) := by
    field_simp [ne_of_gt hp_pos, ne_of_gt hlog2_pos]
    nlinarith [mul_le_mul_of_nonneg_left hlogp_ge hK]
  calc
    K * (1 / (p : ℝ) + 1 / (Real.log p) ^ 2)
        = K * (1 / (p : ℝ)) + K * (1 / (Real.log p) ^ 2) := by ring
    _ ≤ (K / Real.log 2) * (Real.log p / (p : ℝ)) + K * (1 / (Real.log p) ^ 2) := by
      exact add_le_add hloginv_coeff le_rfl
    _ ≤ (K / Real.log 2 + K) * (Real.log p / (p : ℝ) + 1 / (Real.log p) ^ 2) := by
      have h_extra1 : 0 ≤ (K / Real.log 2) * (1 / (Real.log p) ^ 2) :=
        mul_nonneg hKdiv_nonneg hinvlogsq_nonneg
      have h_extra2 : 0 ≤ K * (Real.log p / (p : ℝ)) := mul_nonneg hK hlogp_div_nonneg
      nlinarith [h_extra1, h_extra2]

/-- **Paper §4 eq:Sp-bound — exact paper statement.**

For every prime `p ≥ 2`, the bad-prime-pair reciprocal sum
`S(p) := ∑_{p < q ≤ Q(p), q ≡ 1 mod p, q prime} 1/q` satisfies
`S(p) ≤ C · (log p / p + 1/(log p)^2)` for some absolute `C > 0`,
where `Q(p) := exp(exp(p / (log p)^2))`.

Proof: split into ranges `p < q ≤ p²` (trivial bound, paper eq:bad-h-low)
and `p² < q ≤ Q(p)` (Brun–Titchmarsh + partial summation, paper eq:BT-final). -/
theorem bt_reciprocal_AP_tail :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ, p.Prime → 2 ≤ p →
        (∑ q ∈ Finset.filter
            (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧
              (q : ℝ) ≤ Real.exp (Real.exp ((p : ℝ) / (Real.log p) ^ 2)))
            (Finset.Iic ⌊Real.exp (Real.exp ((p : ℝ) / (Real.log p) ^ 2))⌋₊),
          (1 : ℝ) / (q : ℝ)) ≤
            C * (Real.log p / (p : ℝ) + 1 / (Real.log p) ^ 2) := by
  classical
  rcases Target696.brun_titchmarsh with ⟨CBT, hCBT, hBTall⟩
  let D : ℝ := |Real.log (Real.log 2)|
  let K : ℝ := 1 + (2 * CBT / Real.log 2 + 2 * CBT * D) + 2 * CBT
  refine ⟨K / Real.log 2 + K, ?_, ?_⟩
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK_pos : 0 < K := by
      dsimp [K, D]
      positivity
    positivity
  · intro p hp _hp2
    let A : ℝ := (p : ℝ) / (Real.log p) ^ 2
    let Q : ℝ := Real.exp (Real.exp A)
    change
      (∑ q ∈ Finset.filter
          (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
          (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ)) ≤
        (K / Real.log 2 + K) * (Real.log p / (p : ℝ) + 1 / (Real.log p) ^ 2)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast hp.one_lt)
    have hlogterm_nonneg : 0 ≤ 1 / (Real.log (p : ℝ)) ^ 2 := by positivity
    have hinvp_nonneg : 0 ≤ 1 / (p : ℝ) := by positivity
    have hK_nonneg : 0 ≤ K := by
      dsimp [K, D]
      positivity
    have hBTp : ∀ t : ℝ, (((2 * p : ℕ) : ℝ)) ≤ t →
        (piMod t p 1 : ℝ) ≤ CBT * t / (((p - 1 : ℕ) : ℝ) * Real.log (t / p)) := by
      intro t ht
      have ht' : (2 * (p : ℝ)) ≤ t := by
        norm_num at ht ⊢
        exact ht
      simpa [Nat.totient_prime hp, Target696.piMod, piMod] using hBTall p hp.one_le 1 (by simp) t ht'
    have htotal := total_AP_sum_le_low_add_high (p := p) (Q := Q)
    have hlow := low_AP_sum_le_inv hp
    have hscaled : K * (1 / (p : ℝ) + 1 / (Real.log p) ^ 2) ≤
        (K / Real.log 2 + K) * (Real.log p / (p : ℝ) + 1 / (Real.log p) ^ 2) :=
      scale_one_div_log hK_nonneg hp
    by_cases hQ : (((2 * p : ℕ) : ℝ)) ≤ Q
    · have hhigh_exp := high_AP_sum_le_explicit hCBT hp hQ hBTp
      have htail := explicit_tail_bound hCBT hp hQ
      have hhigh_bound :
          (∑ q ∈ Finset.filter
            (fun q => q.Prime ∧ q % p = 1 ∧ (((2 * p : ℕ) : ℝ)) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
            (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ)) ≤
            (2 * CBT / Real.log 2 + 2 * CBT * D) * (1 / (p : ℝ)) +
              2 * CBT * (1 / (Real.log p) ^ 2) :=
        hhigh_exp.trans htail
      have hsumK :
          (∑ q ∈ Finset.filter
            (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
            (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ)) ≤
            K * (1 / (p : ℝ) + 1 / (Real.log p) ^ 2) := by
        let B : ℝ := 2 * CBT / Real.log 2 + 2 * CBT * D
        have hpre :
            (∑ q ∈ Finset.filter
              (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
              (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ)) ≤
              (1 + B) * (1 / (p : ℝ)) + 2 * CBT * (1 / (Real.log p) ^ 2) := by
          dsimp [B] at *
          nlinarith [htotal, hlow, hhigh_bound]
        have hB_nonneg : 0 ≤ B := by
          dsimp [B, D]
          positivity
        have htarget :
            (1 + B) * (1 / (p : ℝ)) + 2 * CBT * (1 / (Real.log p) ^ 2) ≤
              K * (1 / (p : ℝ) + 1 / (Real.log p) ^ 2) := by
          have h_extra1 : 0 ≤ (2 * CBT) * (1 / (p : ℝ)) := by positivity
          have h_extra2 : 0 ≤ (1 + B) * (1 / (Real.log p) ^ 2) := by positivity
          dsimp [K, B]
          nlinarith [h_extra1, h_extra2]
        exact hpre.trans htarget
      exact hsumK.trans hscaled
    · have hQlt : Q < (((2 * p : ℕ) : ℝ)) := lt_of_not_ge hQ
      have hQ_pos : 0 < Q := by dsimp [Q]; positivity
      have hhigh_zero :
          (∑ q ∈ Finset.filter
            (fun q => q.Prime ∧ q % p = 1 ∧ (((2 * p : ℕ) : ℝ)) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
            (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_Iic] at hq
        have hq_le_Q : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hq.1).trans (Nat.floor_le hQ_pos.le)
        have hlt : (((2 * p : ℕ) : ℝ)) < (q : ℝ) := hq.2.2.2.1
        exact False.elim (by nlinarith)
      have hsumK :
          (∑ q ∈ Finset.filter
            (fun q => q.Prime ∧ q % p = 1 ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ Q)
            (Finset.Iic ⌊Q⌋₊), (1 : ℝ) / (q : ℝ)) ≤
            K * (1 / (p : ℝ) + 1 / (Real.log p) ^ 2) := by
        have hK_ge_one : 1 ≤ K := by
          have hnonneg : 0 ≤ (2 * CBT / Real.log 2 + 2 * CBT * D) + 2 * CBT := by
            dsimp [D]
            positivity
          dsimp [K, D]
          nlinarith
        rw [hhigh_zero] at htotal
        nlinarith
      exact hsumK.trans hscaled

end Erdos696
