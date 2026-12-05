# Analytic dependencies and verification scope

This document records the technical dependencies of the full Erdős 696 proof.
The mathematics being formalized is David Turturean's known result, at
`davidturturean/erdos-696@4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3`.
No new mathematical disproof is claimed.

## Uniform real-zero bound

The formal proof uses
`OAI.Erdos970.WeightedTorusJets.dirichlet_real_zero_bound` from the pinned
OpenAI dependency closure. Its complete statement is:

```lean
∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
  ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
    (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ,
      (0 < β ∧ β < 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0) →
        c ≤ (1 - β) * Real.log (q : ℝ)
```

Source: [`DirichletRealZeroBound.lean`](deps/OAI/NumberTheory/Jacobsthal/Siegel/DirichletRealZeroBound.lean).
One positive constant works uniformly for all moduli `q ≥ 3`, all primitive
nonprincipal real-valued Dirichlet characters, and every real zero `0 < β < 1`
of the corresponding L-function. This is the uniform Landau-Siegel-zero
exclusion claim. It is a used proved theorem in the exported proof closure,
not a custom axiom or an unused import. Its proof terms are included in the
kernel replay. Literature acceptance of this claim is outside the scope of
those mechanical checks.

Turturean's mathematical argument needs classical Siegel-Walfisz. This formal
implementation uses the stronger uniform zero-exclusion theorem to obtain
the required estimates. That dependency has not been removed. No GRH
hypothesis is added. The complete proof permits only `propext`,
`Classical.choice` and `Quot.sound`.

## Estimates used by the successor proofs

[`SiegelWalfiszAdapter.lean`](SiegelWalfiszAdapter.lean) supplies the available
log-power counting estimate. The implementation does not assume the source
exponential-error Siegel-Walfisz input.

[`ReciprocalSW2.lean`](ReciprocalSW2.lean) applies partial summation to the
log-cube counting error to obtain a reciprocal log-square error. In the
composite successor argument, a block has `log X ≥ y`, and moduli satisfy
`d ≤ y`. This gives a uniform per-residue error bounded by a constant times
`1/y²`. Summing over at most `d ≤ y` coprime residues gives a constant times
`1/y`, hence the required `1/sqrt(y)` L1 bound for sufficiently large `y`.
The original consumer statements are retained.

The exp-sqrt decay lemmas retained in
[`CompositeSuccessor.lean`](Erdos696/CompositeSuccessor.lean) are used to bound
elementary `exp(-y)` correction terms. They do not supply an exponential
Siegel-Walfisz estimate. Mertens and Brun-Titchmarsh are supplied by proved
adapters, with the original analytic input types preserved.

## Exact external meaning

[`provenance/definition-fidelity.md`](provenance/definition-fidelity.md) records
the twelve fixed definition bodies and four theorem statements. In particular:

- The five FC definitions are literal extracts from commit
  `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`.
- The seven required upstream definitions, including `logStar`, are literal
  extracts from Turturean's pinned source.
- The full ratio theorem uses strict positive epsilon bounds and includes
  `h(n) > 0` on each density-one approximation set.
- The simultaneous normal-order theorem uses the same FC `h`, `H` and density,
  and the source's exact `logStar` convention.
- The original three-part source theorem is renamed
  `Erdos696.turturean_erdos_696`. Its mathematical statement and proof are
  unchanged. The exact FC negation retains `Erdos696.erdos_696`.
- FC `H(1)=1` and source `HChain(1)=0` are reconciled by the proved bridge for
  `n ≥ 2` and density transport, without modifying either definition.

Comparator uses `definition_names: []`. Definitions listed in that field
would be value holes; the empty list instead enforces transitive full-body
equality. Twelve independently compiled body mutations test this protection.

## Mechanical evidence boundary

Local project compilation uses two threads and a hash-checked dependency
cache. The Windows Lean, NanoDa and con-ron invocations are unsandboxed.
They do not establish a hosted Linux cold source build. The committed full
Palomar workflow uses pipeline `c24b5f1d249c7ada417b13c4875b126a40b693eb` and
`palomar-standard-v1`; its source build and sandbox checks provide separate
evidence. Registry submission, registration, independent package review and
human expert review are not implied by a local mechanical pass.

The complete 841-file dependency source and license port is supplied under
`deps/`. Source pins, file hashes, compatibility patches, the theorem rename,
and documentation-only corrections are recorded under `provenance/`.
