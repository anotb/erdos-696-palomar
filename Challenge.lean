/- Apache-2.0. Definitions and statements credited to Formal
Conjectures and David Turturean; FC density formulations and
packaging by Rahil Banthia with AI assistance. -/
module

/- Independent comparator challenge, with no solution imports.
The five FC definitions are verbatim extracts at 7db2ea3b91bfbd0ab620215163e6c488bbb916d5.
The upstream definitions and three-part turturean_erdos_696 statement are verbatim extracts
from Turturean 4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3 (Apache-2.0).
The full-limit and normal-order statements are this package's FC density formulations. The final negation retains the exact FC statement at the same pin.
Proof holes below are intentional challenge placeholders, never proof inputs. -/
public import Mathlib

@[expose] public section
open Filter
open scoped Topology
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
def ValidChain (n : ℕ) (P : ℕ → Prop) (s : List ℕ) : Prop :=
  s.IsChain (fun a b => a < b ∧ b ≡ 1 [MOD a]) ∧ ∀ d ∈ s, d ∣ n ∧ P d

open Classical in
/--
$h(n)$ is the largest $\ell$ such that there is a sequence of primes $p_1<\cdots < p_\ell$
all dividing $n$ with $p_{i+1}\equiv 1\pmod{p_i}$.
-/
noncomputable def h (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∃ s : List ℕ, s.length = k ∧ ValidChain n Nat.Prime s) n

open Classical in
/--
$H(n)$ is the largest $u$ such that there is a sequence of integers $d_1<\cdots < d_u$
all dividing $n$ with $d_{i+1}\equiv 1\pmod{d_i}$.
-/
noncomputable def H (n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun k => ∃ s : List ℕ, s.length = k ∧ ValidChain n (fun _ => True) s) n



open scoped BigOperators
open Real

/-! ### Prime and divisor chains -/

/-- A list of natural numbers `p₁, …, pₗ` is a *prime chain dividing `n`*
if all entries are primes that divide `n`, the list is strictly
increasing, and consecutive entries satisfy `p_{i+1} ≡ 1 (mod p_i)`.

This is the predicate underlying `hChain n` in §1 of the paper. -/
def IsPrimeChain (n : ℕ) (ps : List ℕ) : Prop :=
  (∀ p ∈ ps, p.Prime ∧ p ∣ n) ∧
  ps.Pairwise (· < ·) ∧
  (∀ i : Fin ps.length, ∀ hi : i.val + 1 < ps.length,
      ps.get ⟨i.val + 1, hi⟩ % ps.get i = 1)

/-- A list of natural numbers `d₁, …, dᵤ` is a *divisor chain of `n`* if
every entry divides `n`, the list is strictly increasing, every entry is
at least 1, and consecutive entries satisfy `d_{i+1} ≡ 1 (mod d_i)`.

This is the predicate underlying `HChain n` in §1 of the paper.

We use `Nat.ModEq` (which checks `e % d = 1 % d`) rather than the raw
`e % d = 1`.  These agree when `d ≥ 2` (so the prime-chain definition
is unaffected), but for `d = 1` the paper's vacuous-modulo-1 convention
requires the `ModEq` form: `e ≡ 1 [MOD 1]` is true (everything is congruent
mod 1), while `e % 1 = 1` is false (since `e % 1 = 0`).  Paper §7 (line 1891)
constructs lower-bound chains starting with `d_1 = 1`. -/
def IsDivisorChain (n : ℕ) (ds : List ℕ) : Prop :=
  (∀ d ∈ ds, 1 ≤ d ∧ d ∣ n) ∧
  ds.Pairwise (· < ·) ∧
  (∀ i : Fin ds.length, ∀ hi : i.val + 1 < ds.length,
      Nat.ModEq (ds.get i) (ds.get ⟨i.val + 1, hi⟩) 1)

/-- `h(n)` of the paper: the largest length of a prime chain dividing `n`,
with `hChain 1 = 0` by convention. -/
noncomputable def hChain (n : ℕ) : ℕ :=
  sSup {ℓ | ∃ ps : List ℕ, IsPrimeChain n ps ∧ ps.length = ℓ}

/-- `H(n)` of the paper: the largest length of a divisor chain of `n`,
with `HChain 1 = 0` by paper convention (paper line 88).

Without the `n = 1` special case the singleton chain `[1]` would give
`sSup … = 1`, so we hard-code the paper convention. -/
noncomputable def HChain (n : ℕ) : ℕ :=
  if n = 1 then 0
  else sSup {u | ∃ ds : List ℕ, IsDivisorChain n ds ∧ ds.length = u}

/-! ### Iterated logarithms and the tower -/

/-- The `k`-fold natural logarithm `log^{(k)}(x)`. -/
noncomputable def iteratedLog : ℕ → ℝ → ℝ
  | 0,     x => x
  | k+1,   x => Real.log (iteratedLog k x)

/-- `log_* x = min{k ≥ 0 : log^{(k)} x ≤ e}`.

Defined classically.  We use `Classical.propDecidable` to get a
`Decidable` instance for the existence statement, then use `Nat.find`
to extract the minimum.  If no such `k` exists (e.g. for `x = 0`) we
fall back to `0` for definability; since the iterated logarithm
eventually drops below `e` for any `x ≥ 1`, this fallback is irrelevant
for the regime of interest. -/
noncomputable def logStar (x : ℝ) : ℕ := by
  classical
  exact
    if h : ∃ k : ℕ, iteratedLog k x ≤ Real.exp 1 then Nat.find h else 0

/-- The tower `T_m` of base-`e` exponentials: `T₀ = e`, `T_{m+1} = exp T_m`.
Mirrors equation (2.3) of the paper. -/
noncomputable def tower : ℕ → ℝ
  | 0   => Real.exp 1
  | m+1 => Real.exp (tower m)

/-- The auxiliary scale `U_m := T_m^3` of equation (2.5). -/
noncomputable def Um (m : ℕ) : ℝ := (tower m) ^ 3

/-! ### Almost-all (density-one) predicate -/

/-- A property `P` holds *for almost all `n`* (equivalently, with density one)
if `#{n ≤ x : ¬P(n)} = o(x)` as `x → ∞`.

This is equation (2.2) of the paper.  We express it as a `Filter.Tendsto`
statement in the `Filter.atTop` sense on real `x`. -/
def almostAll (P : ℕ → Prop) : Prop :=
  Filter.Tendsto
    (fun x : ℝ => ((Nat.card {n : ℕ | n ≤ ⌊x⌋₊ ∧ ¬ P n} : ℕ) : ℝ) / x)
    Filter.atTop (nhds 0)


theorem turturean_erdos_696 :
    ∀ ε : ℝ, 0 < ε →
      almostAll (fun n =>
        |(hChain n : ℝ) - (logStar n : ℝ) / 2| ≤ ε * (logStar n : ℝ)) ∧
      almostAll (fun n =>
        |(HChain n : ℝ) - (logStar n : ℝ)| ≤ ε * (logStar n : ℝ)) ∧
      almostAll (fun n =>
        n ≥ 2 →
          |(HChain n : ℝ) / (hChain n : ℝ) - 2| ≤ ε) := by
  sorry

theorem erdos_696_full_limit :
    ∀ ε : ℝ, 0 < ε →
      {n : ℕ | (h n : ℝ) > 0 ∧ |(H n : ℝ) / (h n : ℝ) - 2| < ε}.HasDensity 1 := by
  sorry

theorem erdos_696_normal_orders :
    ∀ ε : ℝ, 0 < ε →
      {n : ℕ | |(h n : ℝ) - (logStar n : ℝ) / 2| ≤ ε * (logStar n : ℝ) ∧
        |(H n : ℝ) - (logStar n : ℝ)| ≤ ε * (logStar n : ℝ)}.HasDensity 1 := by
  sorry

theorem erdos_696 :
    ¬ ∀ M : ℝ,
      {n : ℕ | (h n : ℝ) > 0 ∧ (H n : ℝ) / (h n : ℝ) > M}.HasDensity 1 := by
  sorry

end Erdos696
