/- Copyright 2026 David Turturean. Apache-2.0.
Adapted from davidturturean/erdos-696 at
4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3.
Modified by Rahil Banthia with AI assistance: Lean 4.35 port,
proved analytic-input adapters and consumer adaptations,
public-module packaging and attributed theorem rename.
See NOTICE and provenance/. -/
module

/- Axiom-free helpers extracted from David Turturean's Erdos696.AnalyticInputs,
commit 4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3 (Apache-2.0), after the
candidate-v1 Lean4.35 port. Definitions and retained proof bodies are unchanged.
Historical axioms and their unused estimate consumers are kept in evidence only. -/

public import Erdos696.Defs
public import Mathlib
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace Erdos696

open scoped BigOperators
open Real
open MeasureTheory

/-- The prime-counting function in arithmetic progressions:
`piMod t q a = #{p ≤ t : p prime, p ≡ a (mod q)}`. -/
noncomputable def piMod (t : ℝ) (q a : ℕ) : ℕ :=
  Nat.card {p : ℕ | p ≤ ⌊t⌋₊ ∧ p.Prime ∧ p % q = a % q}

/-- The logarithmic integral `Li(t) = ∫₂^t dt / log t`.  We adopt the
standard convention `Li(t) := ∫_{2}^{t} 1 / log u du`. -/
noncomputable def li (t : ℝ) : ℝ :=
  ∫ u in (2 : ℝ)..t, 1 / Real.log u

/--
**Chebyshev bound on `θ(x)`** (Lemma 2.4 in the paper; Hardy–Wright,
Thm. 414).

There is an absolute constant `C_θ > 0` such that, for all `t ≥ 2`,
`∑_{p ≤ t, p prime} log p ≤ C_θ · t`.

Proven from `Mathlib.NumberTheory.Chebyshev.theta_le_log4_mul_x`, which
provides `θ x ≤ log 4 · x` for all `x ≥ 0`.  We take `C_θ := log 4`. -/
theorem chebyshev_theta :
    ∃ Cθ : ℝ, 0 < Cθ ∧
      ∀ t : ℝ, 2 ≤ t →
        (∑ p ∈ Finset.filter Nat.Prime (Finset.Iic ⌊t⌋₊),
            Real.log (p : ℝ)) ≤ Cθ * t := by
  refine ⟨Real.log 4, Real.log_pos (by norm_num), ?_⟩
  intro t ht
  have h := Chebyshev.theta_le_log4_mul_x (by linarith : (0:ℝ) ≤ t)
  have hbridge :
      (∑ p ∈ Finset.filter Nat.Prime (Finset.Iic ⌊t⌋₊), Real.log (p : ℝ)) =
      Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc]
    congr 1
  rw [hbridge]
  exact h

/-! ### CRT transfer (Lemma 2.7) -/

/-- The product `M = ∏_{p ≤ P, p prime} p`, used in `crt_transfer`. -/
def primorial (P : ℕ) : ℕ :=
  (Finset.filter Nat.Prime (Finset.Iic P)).prod (fun p => p)

/--
**CRT transfer principle** (Lemma 2.7 in the paper; elementary CRT density transfer).

If an event `E` depends only on the residue `n mod M` (where `M = primorial P`),
then the density of `n ≤ x` for which `E(n)` holds equals the periodic average
`A/M` (where `A = #{r ∈ [0, M) : E r}`) up to additive error `M/x`.

**Proof outline:**
- Set `M := primorial P ≥ 2`.
- Set `A := #{r ∈ [0, M) : E r}`, `p_prod := A/M ∈ [0, 1]`.
- For `x ≥ 1`, let `X := ⌊x⌋ ≥ 1`.  Decompose `X = qM + s` where `0 ≤ s < M`.
- By periodicity, `count(X) = q·A + count(s)` where `count(s) := #{n ∈ [0, s] : E n}`.
- `count(s) ≤ s + 1 ≤ M`.
- `count(X) - X·p_prod = count(s) - s·A/M ∈ [-(M-1), M]`.
- For `x ∈ [X, X+1)`: `count(X) - x·p_prod ∈ (-(M-1) - 1, M] = (-M, M]`.
- So `|count(X) - x·p_prod| ≤ M`, dividing by `x` gives the claim.
-/
theorem crt_transfer :
    ∀ (P : ℕ), 2 ≤ P →
    ∀ (E : ℕ → Prop) [DecidablePred E],
      (∀ n n' : ℕ, n % primorial P = n' % primorial P → (E n ↔ E n')) →
    ∃ p_prod : ℝ,
      ∀ x : ℝ, 1 ≤ x →
        |((Nat.card {n : ℕ | n ≤ ⌊x⌋₊ ∧ E n} : ℝ)) / x - p_prod| ≤
          (primorial P : ℝ) / x := by
  intro P hP E _ hperiodic
  classical
  set M : ℕ := primorial P with hM_def
  have hM_pos : 0 < M := by
    rw [hM_def]
    apply Finset.prod_pos
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hp.2.pos
  have hM_ge_1 : 1 ≤ M := hM_pos
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  -- A := count of E over [0, M) (the periodic average count).
  set A : ℕ := ((Finset.range M).filter E).card with hA_def
  have hA_le_M : A ≤ M := by
    rw [hA_def]
    exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_range])
  have hA_real_le_M : (A : ℝ) ≤ (M : ℝ) := by exact_mod_cast hA_le_M
  have hA_real_nonneg : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.zero_le _
  -- p_prod := A / M, the long-run density.
  refine ⟨(A : ℝ) / (M : ℝ), ?_⟩
  intro x hx
  set X : ℕ := ⌊x⌋₊ with hX_def
  have hX_real_le : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hX_real_lt : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
  have hX_ge_1 : 1 ≤ X := by
    rw [hX_def]
    exact Nat.one_le_iff_ne_zero.mpr fun h => by
      have := Nat.lt_floor_add_one x
      simp [h] at this
      linarith
  have hX_real_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_ge_1
  have hX_real_ge_1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_1
  have hx_pos : 0 < x := by linarith
  -- Convert Nat.card {n ≤ X ∧ E n} to a Finset count.
  have h_card_eq :
      (Nat.card {n : ℕ | n ≤ X ∧ E n} : ℝ) =
        (((Finset.Iic X).filter E).card : ℝ) := by
    have hset : {n : ℕ | n ≤ X ∧ E n} = ↑((Finset.Iic X).filter E) := by
      ext n
      simp [Finset.mem_Iic]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  set count_X : ℕ := ((Finset.Iic X).filter E).card with hcount_X_def
  rw [h_card_eq]
  show |(count_X : ℝ) / x - (A : ℝ) / (M : ℝ)| ≤ (M : ℝ) / x
  -- Divmod decomposition: X = qM + s.
  set q : ℕ := X / M with hq_def
  set s : ℕ := X % M with hs_def
  have hX_eq : X = q * M + s := by
    rw [hq_def, hs_def, Nat.mul_comm]; exact (Nat.div_add_mod X M).symm
  have hs_lt : s < M := Nat.mod_lt _ hM_pos
  have hs_le_M_minus_1 : s ≤ M - 1 := Nat.le_sub_one_of_lt hs_lt
  -- count_partial(s) := #{n ∈ [0, s] : E n}.
  set cs : ℕ := ((Finset.Iic s).filter E).card with hcs_def
  have hcs_le : cs ≤ s + 1 := by
    rw [hcs_def]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Iic]
  have hcs_le_M : cs ≤ M := by linarith
  have hcs_real_nonneg : (0 : ℝ) ≤ (cs : ℝ) := by exact_mod_cast Nat.zero_le _
  have hcs_real_le_M : (cs : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcs_le_M
  -- Key periodicity claim: count_X = q·A + cs.
  have h_count_decomp : count_X = q * A + cs := by
    -- Partition Finset.Iic X into [0, M-1], [M, 2M-1], ..., [(q-1)M, qM-1], [qM, qM+s].
    -- Each [jM, (j+1)M-1] has E-count = A by periodicity.  Last has count cs.
    rw [hcount_X_def]
    -- Use Finset.Iic X = ⋃ (j ∈ range (q+1)), [jM, jM+s] ∩ Iic X.  Ugh, complicated.
    -- Cleaner: induction on q.  Or use Finset.range (X+1).
    -- Let's bijection: split [0, X] = [0, qM-1] ⊔ [qM, qM+s].
    -- |[0, qM-1] ∩ E| via periodicity = q · A.
    -- |[qM, qM+s] ∩ E| via shift by qM = |[0, s] ∩ E| = cs.
    -- Use Finset.disjoint_filter and Finset.card_union_eq.
    have h_split : ((Finset.Iic X).filter E) =
        ((Finset.Iio (q * M)).filter E) ∪ ((Finset.Icc (q * M) X).filter E) := by
      apply Finset.ext
      intro n
      simp [Finset.mem_filter, Finset.mem_union, Finset.mem_Iio, Finset.mem_Icc,
            Finset.mem_Iic]
      constructor
      · rintro ⟨hn_le_X, hEn⟩
        by_cases h : n < q * M
        · left; exact ⟨h, hEn⟩
        · right; exact ⟨⟨Nat.le_of_not_lt h, hn_le_X⟩, hEn⟩
      · rintro (⟨hn_lt, hEn⟩ | ⟨⟨_, hn_le_X⟩, hEn⟩)
        · refine ⟨?_, hEn⟩
          have : n < q * M + s := lt_of_lt_of_le hn_lt (Nat.le_add_right _ _)
          linarith [hX_eq]
        · exact ⟨hn_le_X, hEn⟩
    have h_disjoint : Disjoint ((Finset.Iio (q * M)).filter E)
        ((Finset.Icc (q * M) X).filter E) := by
      apply Finset.disjoint_left.mpr
      intro n hn1 hn2
      simp [Finset.mem_filter, Finset.mem_Iio] at hn1
      simp [Finset.mem_filter, Finset.mem_Icc] at hn2
      omega
    rw [h_split]
    rw [Finset.card_union_of_disjoint h_disjoint]
    -- Now count in [0, qM-1] = q · A and count in [qM, X] = cs.
    -- **h_lower (induction on q):** ((Finset.Iio (q*M)).filter E).card = q * A.
    have h_lower : ∀ q' : ℕ, ((Finset.Iio (q' * M)).filter E).card = q' * A := by
      intro q'
      induction q' with
      | zero =>
        simp
      | succ q'' ih =>
        have h_split2 : Finset.Iio ((q'' + 1) * M) =
            Finset.Iio (q'' * M) ∪ Finset.Ico (q'' * M) ((q'' + 1) * M) := by
          have h_succ : (q'' + 1) * M = q'' * M + M := by ring
          ext n
          simp [Finset.mem_Iio, Finset.mem_Ico, Finset.mem_union, h_succ]
          omega
        have h_disj2 : Disjoint ((Finset.Iio (q'' * M)).filter E)
            ((Finset.Ico (q'' * M) ((q'' + 1) * M)).filter E) := by
          apply Finset.disjoint_left.mpr
          intro n hn1 hn2
          simp [Finset.mem_filter, Finset.mem_Iio] at hn1
          simp [Finset.mem_filter, Finset.mem_Ico] at hn2
          omega
        rw [h_split2, Finset.filter_union, Finset.card_union_of_disjoint h_disj2, ih]
        -- Need: ((Finset.Ico (q''*M) ((q''+1)*M)).filter E).card = A.
        -- Bijection r ↦ q''*M + r maps [0, M) to [q''*M, (q''+1)*M).
        have h_chunk : ((Finset.Ico (q'' * M) ((q'' + 1) * M)).filter E).card = A := by
          have h_succ' : (q'' + 1) * M = q'' * M + M := by ring
          have h_image : Finset.Ico (q'' * M) ((q'' + 1) * M) =
              (Finset.range M).image (fun r => q'' * M + r) := by
            ext n
            simp [Finset.mem_Ico, Finset.mem_image, Finset.mem_range, h_succ']
            constructor
            · intro ⟨hge, hlt⟩
              refine ⟨n - q'' * M, ?_, ?_⟩ <;> omega
            · intro ⟨r, hr, hr_eq⟩
              omega
          rw [h_image, Finset.filter_image]
          rw [Finset.card_image_of_injOn (fun a _ b _ hab => by omega)]
          rw [hA_def]
          congr 1
          apply Finset.filter_congr
          intro n hn
          rw [Finset.mem_range] at hn
          exact hperiodic (q'' * M + n) n
            (by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hn])
        rw [h_chunk]
        ring
    -- **h_upper (shift bijection):** ((Finset.Icc (q*M) X).filter E).card = cs.
    have h_upper : ((Finset.Icc (q * M) X).filter E).card = cs := by
      -- Icc (q*M) X has elements [q*M, q*M + s] (since X = q*M + s).
      -- Bijection r ↦ q*M + r maps [0, s] to [q*M, q*M+s].
      have h_image : Finset.Icc (q * M) X = (Finset.Iic s).image (fun r => q * M + r) := by
        ext n
        simp [Finset.mem_Icc, Finset.mem_image, Finset.mem_Iic]
        constructor
        · intro ⟨hge, hle⟩
          refine ⟨n - q * M, ?_, ?_⟩ <;>
          · have hX : X = q * M + s := hX_eq
            omega
        · intro ⟨r, hr, hr_eq⟩
          have hX : X = q * M + s := hX_eq
          omega
      rw [h_image, Finset.filter_image]
      rw [Finset.card_image_of_injOn (fun a _ b _ hab => by omega)]
      rw [hcs_def]
      congr 1
      apply Finset.filter_congr
      intro n hn
      rw [Finset.mem_Iic] at hn
      have hn_lt_M : n < M := lt_of_le_of_lt hn hs_lt
      exact hperiodic (q * M + n) n
        (by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hn_lt_M])
    rw [h_lower q, h_upper]
  -- Now bound: |count_X - x·p_prod| ≤ M.
  have h_count_X_real : (count_X : ℝ) = (q : ℝ) * (A : ℝ) + (cs : ℝ) := by
    rw [h_count_decomp]; push_cast; ring
  have hX_eq_real : (X : ℝ) = (q : ℝ) * (M : ℝ) + (s : ℝ) := by
    exact_mod_cast hX_eq
  have hs_real_lt : (s : ℝ) < (M : ℝ) := by exact_mod_cast hs_lt
  have hs_real_nonneg : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.zero_le _
  -- |count_X - X · p_prod| = |cs - s · A/M| ≤ M.
  have h_diff_X : (count_X : ℝ) - (X : ℝ) * ((A : ℝ) / (M : ℝ)) =
      (cs : ℝ) - (s : ℝ) * ((A : ℝ) / (M : ℝ)) := by
    rw [h_count_X_real, hX_eq_real]
    field_simp
    ring
  have h_bound_aX : |(cs : ℝ) - (s : ℝ) * ((A : ℝ) / (M : ℝ))| ≤ (M : ℝ) := by
    rw [abs_le]
    constructor
    · -- -M ≤ cs - s·A/M.  cs ≥ 0, s·A/M ≤ s ≤ M-1 < M, so cs - s·A/M ≥ -s·A/M ≥ -(M-1) ≥ -M.
      have h1 : (s : ℝ) * ((A : ℝ) / (M : ℝ)) ≤ (s : ℝ) :=
        mul_le_of_le_one_right hs_real_nonneg
          (div_le_one_of_le₀ hA_real_le_M hM_real_pos.le)
      linarith
    · -- cs - s·A/M ≤ cs ≤ M.
      have h1 : 0 ≤ (s : ℝ) * ((A : ℝ) / (M : ℝ)) :=
        mul_nonneg hs_real_nonneg (div_nonneg hA_real_nonneg hM_real_pos.le)
      linarith
  -- Now |count_X - x·p_prod| ≤ M + p_prod ≤ M + 1.  Need ≤ M.  Use refined bound.
  -- count_X - x·p_prod = (count_X - X·p_prod) - (x - X)·p_prod
  -- = a(X) - (x-X)·p_prod  where a(X) := count_X - X·p_prod ∈ [-(M-1), M].
  -- Worst: a(X) = M, (x-X) = 0 (x = X): bound M.
  -- Worst: a(X) = -(M-1), (x-X) = 1: bound M-1 + 1 = M.
  -- So |count_X - x·p_prod| ≤ M.
  have h_diff_x : (count_X : ℝ) - x * ((A : ℝ) / (M : ℝ)) =
      ((count_X : ℝ) - (X : ℝ) * ((A : ℝ) / (M : ℝ))) -
        (x - (X : ℝ)) * ((A : ℝ) / (M : ℝ)) := by ring
  -- Bound count_X - x·p_prod ∈ (-M, M].
  have h_p_prod_le_one : (A : ℝ) / (M : ℝ) ≤ 1 :=
    div_le_one_of_le₀ hA_real_le_M hM_real_pos.le
  have h_p_prod_nonneg : 0 ≤ (A : ℝ) / (M : ℝ) :=
    div_nonneg hA_real_nonneg hM_real_pos.le
  have h_xX_nonneg : 0 ≤ x - (X : ℝ) := by linarith
  have h_xX_lt_one : x - (X : ℝ) < 1 := by linarith
  -- Refined bound: |count_X - x·p_prod| ≤ M.
  -- a(X) - (x-X)·p_prod where a(X) ∈ [-(M-1), M] (strict on left), (x-X)·p_prod ∈ [0, 1).
  -- So count_X - x·p_prod ∈ (-(M-1) - 1, M] = (-M, M].
  have h_aX_lower : -(M : ℝ) + 1 ≤ (count_X : ℝ) - (X : ℝ) * ((A : ℝ) / (M : ℝ)) := by
    rw [h_diff_X]
    -- cs - s·A/M ≥ 0 - (M-1)·1 = -(M-1) = -M + 1.
    have h1 : (s : ℝ) * ((A : ℝ) / (M : ℝ)) ≤ (M : ℝ) - 1 := by
      have hs_le : (s : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hs_le_M_minus_1
      calc (s : ℝ) * ((A : ℝ) / (M : ℝ))
          ≤ (s : ℝ) * 1 := mul_le_mul_of_nonneg_left h_p_prod_le_one hs_real_nonneg
        _ = (s : ℝ) := mul_one _
        _ ≤ (M : ℝ) - 1 := hs_le
    linarith
  have h_aX_upper : (count_X : ℝ) - (X : ℝ) * ((A : ℝ) / (M : ℝ)) ≤ (M : ℝ) := by
    rw [h_diff_X]; exact (abs_le.mp h_bound_aX).2
  -- |count_X - x·p_prod| ≤ M:
  have h_diff_x_bound : |(count_X : ℝ) - x * ((A : ℝ) / (M : ℝ))| ≤ (M : ℝ) := by
    rw [h_diff_x, abs_le]
    refine ⟨?_, ?_⟩
    · -- count_X - x·p_prod = a(X) - (x-X)·p_prod ≥ (-M+1) - 1·1 = -M.
      have h_xXp_le : (x - (X : ℝ)) * ((A : ℝ) / (M : ℝ)) ≤ 1 := by
        calc (x - (X : ℝ)) * ((A : ℝ) / (M : ℝ))
            ≤ 1 * 1 := mul_le_mul (le_of_lt h_xX_lt_one) h_p_prod_le_one
              h_p_prod_nonneg (by norm_num)
          _ = 1 := mul_one _
      linarith
    · -- count_X - x·p_prod = a(X) - (x-X)·p_prod ≤ M - 0 = M.
      have h_xXp_nonneg : 0 ≤ (x - (X : ℝ)) * ((A : ℝ) / (M : ℝ)) :=
        mul_nonneg h_xX_nonneg h_p_prod_nonneg
      linarith
  -- Divide by x: |count_X/x - p_prod| ≤ M/x.
  rw [show |(count_X : ℝ) / x - (A : ℝ) / (M : ℝ)| =
        |((count_X : ℝ) - x * ((A : ℝ) / (M : ℝ))) / x| from by
    congr 1
    field_simp]
  rw [abs_div, abs_of_pos hx_pos]
  exact div_le_div_of_nonneg_right h_diff_x_bound hx_pos.le

/-! ### Derived helpers: AP-reciprocal-prime sums (paper §2, §4 partial-summation bridges)

These axiom-free helpers are used with separately proved analytic estimates
via partial summation (Abel's summation formula).  Paper §2 eq:SW-reciprocal
and paper §4 eq:Sp-bound.  They are NOT new axioms. -/

private noncomputable def apCoeffMod (q a n : ℕ) : ℝ :=
  if n.Prime ∧ n % q = a % q then 1 else 0

private lemma apCoeffMod_sum_eq_piMod (t : ℝ) (q a : ℕ) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, apCoeffMod q a k) = (piMod t q a : ℝ) := by
  rw [piMod]
  simp only [apCoeffMod, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_num
  have hs : {p : ℕ | p ≤ ⌊t⌋₊ ∧ p.Prime ∧ p % q = a % q} =
      ↑({x ∈ Finset.Icc 0 ⌊t⌋₊ | Nat.Prime x ∧ x % q = a % q}) := by
    ext x; simp
  rw [hs, Set.ncard_coe_finset]

private lemma sum_filter_eq_Ioc_indicator_real {q a : ℕ} {X Y : ℝ}
    (hXnonneg : 0 ≤ X) (hYnonneg : 0 ≤ Y) :
    (∑ p ∈ Finset.filter
        (fun p => p.Prime ∧ p % q = a % q ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ Y)
        (Finset.Iic ⌊Y⌋₊), (1 : ℝ) / (p : ℝ))
      = ∑ p ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊,
          ((1 : ℝ) / (p : ℝ)) * (if p.Prime ∧ p % q = a % q then (1 : ℝ) else 0) := by
  conv_rhs =>
    enter [2, p]
    rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp_floorY, hpprime, hpmod, hXp, _hpY⟩
      exact ⟨⟨(Nat.floor_lt hXnonneg).2 hXp, hp_floorY⟩, hpprime, hpmod⟩
    · rintro ⟨⟨hfloorX, hp_floorY⟩, hpprime, hpmod⟩
      exact ⟨hp_floorY, hpprime, hpmod,
        (Nat.floor_lt hXnonneg).1 hfloorX,
        (Nat.cast_le.mpr hp_floorY).trans (Nat.floor_le hYnonneg)⟩
  · intro p hp
    rfl

private lemma abel_AP_formula (q a : ℕ) {X Y : ℝ} (hX_pos : 0 < X) (hXY : X ≤ Y) :
    ∑ k ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊, ((1 : ℝ) / (k : ℝ)) * apCoeffMod q a k =
      ((1 : ℝ) / Y) * (piMod Y q a : ℝ)
        - ((1 : ℝ) / X) * (piMod X q a : ℝ)
        - ∫ t in Set.Ioc X Y,
            deriv (fun u : ℝ => (1 : ℝ) / u) t * (piMod t q a : ℝ) := by
  have hX_nonneg : (0 : ℝ) ≤ X := hX_pos.le
  have hf_diff : ∀ t ∈ Set.Icc X Y,
      DifferentiableAt ℝ (fun u : ℝ => (1 : ℝ) / u) t := by
    intro t ht
    have htpos : 0 < t := hX_pos.trans_le ht.1
    simpa [one_div] using!
      (differentiableAt_id : DifferentiableAt ℝ (fun u : ℝ => u) t).inv (ne_of_gt htpos)
  have hf_int : IntegrableOn (deriv (fun u : ℝ => (1 : ℝ) / u)) (Set.Icc X Y) := by
    have hcont : ContinuousOn (fun u : ℝ => - (u ^ 2)⁻¹) (Set.Icc X Y) := by
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀
      · exact (continuousOn_id.pow 2)
      · intro u hu hzero
        have hu_pos : 0 < u := hX_pos.trans_le hu.1
        exact (ne_of_gt hu_pos) (sq_eq_zero_iff.mp hzero)
    simpa [one_div, deriv_inv'] using hcont.integrableOn_Icc
  simpa [apCoeffMod_sum_eq_piMod] using
    (sum_mul_eq_sub_sub_integral_mul (c := apCoeffMod q a)
      (f := fun u : ℝ => (1 : ℝ) / u) hX_nonneg hXY hf_diff hf_int)

private lemma abel_AP_formula_interval (q a : ℕ) {X Y : ℝ} (hX_pos : 0 < X)
    (hXY : X ≤ Y) :
    ∑ k ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊, ((1 : ℝ) / (k : ℝ)) * apCoeffMod q a k =
      ((1 : ℝ) / Y) * (piMod Y q a : ℝ)
        - ((1 : ℝ) / X) * (piMod X q a : ℝ)
        + ∫ t in X..Y, (piMod t q a : ℝ) / t ^ 2 := by
  have habel := abel_AP_formula q a hX_pos hXY
  have hint_eq :
      -∫ t in Set.Ioc X Y,
          deriv (fun u : ℝ => (1 : ℝ) / u) t * (piMod t q a : ℝ)
        = ∫ t in X..Y, (piMod t q a : ℝ) / t ^ 2 := by
    rw [← intervalIntegral.integral_of_le hXY, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht_pos : 0 < t := by
      have ht' : t ∈ Set.Icc X Y := by
        simpa [Set.uIcc_of_le hXY] using ht
      exact hX_pos.trans_le ht'.1
    simp [deriv_inv', div_eq_mul_inv, mul_comm]
  linarith

private lemma invLog_continuousOn {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun u : ℝ => (Real.log u)⁻¹) (Set.Icc a b) := by
  have hlog_cont : ContinuousOn (fun u : ℝ => Real.log u) (Set.Icc a b) := by
    exact Real.continuousOn_log.comp continuousOn_id (by
      intro u hu
      exact ne_of_gt ((lt_trans (by norm_num) ha).trans_le hu.1))
  exact hlog_cont.inv₀ (by
    intro u hu hzero
    have hlog_pos : 0 < Real.log u := Real.log_pos (ha.trans_le hu.1)
    exact (ne_of_gt hlog_pos) hzero)

private lemma invLog_continuousAt {t : ℝ} (ht : 1 < t) :
    ContinuousAt (fun u : ℝ => (Real.log u)⁻¹) t := by
  exact (Real.continuousAt_log (ne_of_gt (lt_trans (by norm_num) ht))).inv₀
    (ne_of_gt (Real.log_pos ht))

private lemma li_hasDerivAt {t : ℝ} (ht : 2 < t) :
    HasDerivAt li ((Real.log t)⁻¹) t := by
  unfold li
  have hcont_Icc : ContinuousOn (fun u : ℝ => (Real.log u)⁻¹) (Set.Icc (2 : ℝ) t) :=
    invLog_continuousOn (by norm_num)
  have hint : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume (2 : ℝ) t := by
    have hcont_u : ContinuousOn (fun u : ℝ => (Real.log u)⁻¹) (Set.uIcc (2 : ℝ) t) := by
      simpa [Set.uIcc_of_le ht.le] using hcont_Icc
    exact hcont_u.intervalIntegrable
  have ht1 : t ∈ Set.Ioi (1 : ℝ) := lt_trans (by norm_num) ht
  have hsm : StronglyMeasurableAtFilter (fun u : ℝ => (Real.log u)⁻¹) (nhds t) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx => invLog_continuousAt hx) t ht1
  have hct : ContinuousAt (fun u : ℝ => (Real.log u)⁻¹) t := invLog_continuousAt ht1
  simpa [one_div] using intervalIntegral.integral_hasDerivAt_right hint hsm hct

private lemma li_continuousOn {X Y : ℝ} (hX : 3 ≤ X) :
    ContinuousOn li (Set.Icc X Y) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  exact (li_hasDerivAt (by linarith [ht.1])).continuousAt

private lemma li_div_continuousOn {X Y : ℝ} (hX : 3 ≤ X) :
    ContinuousOn (fun t : ℝ => li t / t) (Set.Icc X Y) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  have ht2 : 2 < t := by linarith [ht.1]
  have ht0 : t ≠ 0 := by positivity
  exact ((li_hasDerivAt ht2).div (hasDerivAt_id t) ht0).continuousAt

private lemma one_div_mul_log_continuousOn {X Y : ℝ} (hX : 3 ≤ X) :
    ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.Icc X Y) := by
  have hlog_cont : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc X Y) := by
    exact Real.continuousOn_log.comp continuousOn_id (by
      intro t ht
      exact ne_of_gt (by linarith [hX, ht.1]))
  have hden : ∀ t ∈ Set.Icc X Y, t * Real.log t ≠ 0 := by
    intro t ht hzero
    exact mul_ne_zero (ne_of_gt (by linarith [hX, ht.1]))
      (ne_of_gt (Real.log_pos (by linarith [hX, ht.1]))) hzero
  exact continuousOn_const.div (continuousOn_id.mul hlog_cont) hden

private lemma li_div_sq_continuousOn {X Y : ℝ} (hX : 3 ≤ X) :
    ContinuousOn (fun t : ℝ => li t / t ^ 2) (Set.Icc X Y) := by
  have hli : ContinuousOn li (Set.Icc X Y) := li_continuousOn hX
  have hden2 : ∀ t ∈ Set.Icc X Y, t ^ 2 ≠ 0 := by
    intro t ht hzero
    exact (ne_of_gt (by linarith [hX, ht.1])) (sq_eq_zero_iff.mp hzero)
  exact hli.div (continuousOn_id.pow 2) hden2

private lemma main_kernel_continuousOn {X Y : ℝ} (hX : 3 ≤ X) :
    ContinuousOn (fun t : ℝ => 1 / (t * Real.log t) - li t / t ^ 2) (Set.Icc X Y) := by
  exact (one_div_mul_log_continuousOn hX).sub (li_div_sq_continuousOn hX)

private lemma li_div_hasDerivAt {t : ℝ} (ht : 2 < t) :
    HasDerivAt (fun u : ℝ => li u / u)
      (1 / (t * Real.log t) - li t / t ^ 2) t := by
  have ht0 : t ≠ 0 := by positivity
  have hlog_ne : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  convert! (li_hasDerivAt ht).div (hasDerivAt_id t) ht0 using 1 <;>
    field_simp [ht0, hlog_ne] <;> simp only [id_eq] <;> ring

private lemma intervalIntegrable_of_continuousOn_Icc {f : ℝ → ℝ} {X Y : ℝ}
    (hXY : X ≤ Y) (hf : ContinuousOn f (Set.Icc X Y)) :
    IntervalIntegrable f volume X Y := by
  have hfu : ContinuousOn f (Set.uIcc X Y) := by
    simpa [Set.uIcc_of_le hXY] using hf
  exact hfu.intervalIntegrable

private lemma li_partial_summation_main {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    (li Y / Y - li X / X) + ∫ t in X..Y, li t / t ^ 2 =
      ∫ t in X..Y, 1 / (t * Real.log t) := by
  have hFcont : ContinuousOn (fun t : ℝ => li t / t) (Set.Icc X Y) :=
    li_div_continuousOn hX
  have hderiv : ∀ t ∈ Set.Ioo X Y,
      HasDerivAt (fun u : ℝ => li u / u) (1 / (t * Real.log t) - li t / t ^ 2) t := by
    intro t ht
    exact li_div_hasDerivAt (by linarith [hX, ht.1])
  have hkcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t) - li t / t ^ 2)
      (Set.Icc X Y) := main_kernel_continuousOn hX
  have hkint : IntervalIntegrable
      (fun t : ℝ => 1 / (t * Real.log t) - li t / t ^ 2) volume X Y :=
    intervalIntegrable_of_continuousOn_Icc hXY hkcont
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hXY hFcont hderiv hkint
  have h1int : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) volume X Y :=
    intervalIntegrable_of_continuousOn_Icc hXY (one_div_mul_log_continuousOn hX)
  have h2int : IntervalIntegrable (fun t : ℝ => li t / t ^ 2) volume X Y :=
    intervalIntegrable_of_continuousOn_Icc hXY (li_div_sq_continuousOn hX)
  have h_int_sub : (∫ t in X..Y, (1 / (t * Real.log t) - li t / t ^ 2)) =
      (∫ t in X..Y, 1 / (t * Real.log t)) - ∫ t in X..Y, li t / t ^ 2 := by
    rw [intervalIntegral.integral_sub h1int h2int]
  rw [h_int_sub] at hFTC
  linarith

private lemma piMod_div_sq_integrableOn_Icc (q a : ℕ) {X Y : ℝ} (hX_pos : 0 < X) :
    IntegrableOn (fun t : ℝ => (piMod t q a : ℝ) / t ^ 2) (Set.Icc X Y) := by
  have hX_nonneg : 0 ≤ X := hX_pos.le
  have hg_cont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc X Y) := by
    apply ContinuousOn.inv₀
    · exact continuousOn_id.pow 2
    · intro t ht hzero
      have ht_pos : 0 < t := hX_pos.trans_le ht.1
      exact (ne_of_gt ht_pos) (sq_eq_zero_iff.mp hzero)
  have hg_int_on : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc X Y) :=
    hg_cont.integrableOn_Icc
  have hmul := integrableOn_mul_sum_Icc (c := apCoeffMod q a) (a := X) (b := Y) (m := 0)
    hX_nonneg hg_int_on
  convert hmul using 1
  ext t
  rw [apCoeffMod_sum_eq_piMod]
  simp [div_eq_mul_inv, mul_comm]

lemma piMod_div_sq_intervalIntegrable (q a : ℕ) {X Y : ℝ} (hX_pos : 0 < X)
    (hXY : X ≤ Y) :
    IntervalIntegrable (fun t : ℝ => (piMod t q a : ℝ) / t ^ 2) volume X Y :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hXY).2
    (piMod_div_sq_integrableOn_Icc q a hX_pos)


lemma sw_reciprocal_decomposition (q a : ℕ) {X Y : ℝ} (hX3 : 3 ≤ X)
    (hXY : X ≤ Y) :
    (∑ p ∈ Finset.filter
        (fun p => p.Prime ∧ p % q = a % q ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ Y)
        (Finset.Iic ⌊Y⌋₊), (1 : ℝ) / (p : ℝ))
      - (1 / (q.totient : ℝ)) * ∫ t in X..Y, 1 / (t * Real.log t)
      =
        (1 / Y) * ((piMod Y q a : ℝ) - li Y / (q.totient : ℝ))
          - (1 / X) * ((piMod X q a : ℝ) - li X / (q.totient : ℝ))
          + ∫ t in X..Y,
              ((piMod t q a : ℝ) - li t / (q.totient : ℝ)) / t ^ 2 := by
  have hX_pos : 0 < X := by linarith
  have hX_nonneg : 0 ≤ X := hX_pos.le
  have hY_nonneg : 0 ≤ Y := hX_nonneg.trans hXY
  have hsum_indicator := sum_filter_eq_Ioc_indicator_real (q := q) (a := a)
    (X := X) (Y := Y) hX_nonneg hY_nonneg
  have hsum :
      (∑ p ∈ Finset.filter
          (fun p => p.Prime ∧ p % q = a % q ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ Y)
          (Finset.Iic ⌊Y⌋₊), (1 : ℝ) / (p : ℝ))
        = ∑ p ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊,
            ((1 : ℝ) / (p : ℝ)) * apCoeffMod q a p := by
    simpa [apCoeffMod] using hsum_indicator
  have habel := abel_AP_formula_interval q a hX_pos hXY
  have hmain := li_partial_summation_main hX3 hXY
  have hpi_int : IntervalIntegrable (fun t : ℝ => (piMod t q a : ℝ) / t ^ 2)
      volume X Y := piMod_div_sq_intervalIntegrable q a hX_pos hXY
  have hli_int : IntervalIntegrable (fun t : ℝ => li t / t ^ 2) volume X Y :=
    intervalIntegrable_of_continuousOn_Icc hXY (li_div_sq_continuousOn hX3)
  have herror_int :
      (∫ t in X..Y, ((piMod t q a : ℝ) - li t / (q.totient : ℝ)) / t ^ 2)
        = (∫ t in X..Y, (piMod t q a : ℝ) / t ^ 2)
          - (1 / (q.totient : ℝ)) * ∫ t in X..Y, li t / t ^ 2 := by
    calc
      (∫ t in X..Y, ((piMod t q a : ℝ) - li t / (q.totient : ℝ)) / t ^ 2)
          = ∫ t in X..Y,
              (piMod t q a : ℝ) / t ^ 2 - (1 / (q.totient : ℝ)) * (li t / t ^ 2) := by
            apply intervalIntegral.integral_congr
            intro t _ht
            ring_nf
      _ = (∫ t in X..Y, (piMod t q a : ℝ) / t ^ 2)
          - ∫ t in X..Y, (1 / (q.totient : ℝ)) * (li t / t ^ 2) := by
            rw [intervalIntegral.integral_sub hpi_int (hli_int.const_mul _)]
      _ = (∫ t in X..Y, (piMod t q a : ℝ) / t ^ 2)
          - (1 / (q.totient : ℝ)) * ∫ t in X..Y, li t / t ^ 2 := by
            rw [intervalIntegral.integral_const_mul]
  rw [hsum, habel, ← hmain, herror_int]
  ring_nf

end Erdos696


