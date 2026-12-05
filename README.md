# Erdős 696: the Formal Conjectures disproof

This Lean project proves `Erdos696.erdos_696`, the negation recorded by
[Formal Conjectures at commit 7db2ea3b](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/696.lean):

```lean
¬ ∀ M : ℝ,
  {n : ℕ | (h n : ℝ) > 0 ∧ (H n : ℝ) / (h n : ℝ) > M}.HasDensity 1
```

Here `h n` is the maximum length of an increasing prime chain dividing `n`,
and `H n` allows arbitrary divisors; each next entry is congruent to 1 modulo
the previous entry. `HasDensity` uses the natural cutoffs `n < N`.
The theorem says that the ratio does not tend to infinity in density in this
precise sense. This project does not prove that the ratio tends to 2.

The mathematical argument is David Turturean's
[known disproof](https://github.com/davidturturean/erdos-696/tree/4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3).
The contribution here is a formal proof of the exact external statement with
the necessary analytic inputs discharged, explicit definition and density
bridges, and reproducible source packaging. Author and maintainer: Rahil
Banthia ([anotb](https://github.com/anotb)). This is an AI-assisted development;
the construction and agent review are described in `formalization.yaml`.

The proof combines Turturean's almost-everywhere bounds
`HChain n ≤ 2 * logStar n` and `logStar n / 4 ≤ hChain n`.
After transferring the chain definitions, these give `H n / h n ≤ 8`
where `h n > 0` on the relevant density-one set. Taking `M = 8` contradicts
the asserted divergence. `DefinitionBridge.lean` proves the equivalences rather
than replacing the external definitions; it also records the exceptional
convention `H 1 = 1`, whereas `HChain 1 = 0`. `DensityTransport.lean` justifies
the passage from real non-strict cutoffs to natural strict cutoffs.

The formal analytic route uses OpenAI's
`OAI.Erdos970.WeightedTorusJets.dirichlet_real_zero_bound`, a theorem asserting
uniform exclusion of Landau–Siegel zeros. This is a used proof dependency,
not an unused import. It supplies the log-power Siegel–Walfisz estimate used
by the reproved prime-successor argument. Turturean's underlying mathematical
argument needs only classical Siegel–Walfisz; the stronger formal dependency
has not been removed here. No GRH hypothesis or custom axiom is added.
Mertens' estimate comes from the vendored classical development. The separate
Brun–Titchmarsh adapter is buildable but is outside the final theorem's import
chain.

With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```text
python scripts/check_sources.py
python scripts/check_fidelity.py
lake exe cache get
lake build
```

`lean-toolchain` selects Lean 4.35.0-rc2. Both committed Lake manifests pin
Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` and its dependency closure.
Do not update the pins to reproduce this result. The 841 additional Lean
sources are included under `deps/`; no private repository or personal path is
required. The package limits each Lean invocation to two threads.

`Challenge.lean` is independent of the proof and imports only Mathlib. Its one
deliberate `sorry` describes the theorem to be checked. `Solution.lean` imports
the completed proof and never imports Challenge. `comparator.json` compares
the theorem and, transitively, all five definitions: `Set.partialDensity`,
`Set.HasDensity`, `Erdos696.ValidChain`, `Erdos696.h`, and `Erdos696.H`.
Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.
`definition_names` is deliberately empty: listing a definition there marks
its value as a hole, whereas this project requires equality of each body.
`provenance/definition-fidelity.md` explains the source-pinned comparison and
the explicit five-definition audit.

For a local sandboxed Comparator check on supported Linux, run
`lake comparator --config comparator.json`. The authoritative predictive
Palomar check is the manually dispatched `Palomar full preflight` Actions
workflow, pinned to
[PalomarSubmission c24b5f1d](https://github.com/PalomarRegistry/PalomarSubmission/tree/c24b5f1d249c7ada417b13c4875b126a40b693eb),
with `mode: full` and `execution_profile: palomar-standard-v1`. It installs
and controls the independent kernels itself. A local build or Comparator
check is not a hosted Palomar pass. A workflow pass is not registry submission
or registration; this source snapshot claims neither.

The project is Apache-2.0. `NOTICE`, `attribution/`, and `deps/attribution/`
preserve source credit and license texts. In particular, the seven
`StrongPNT/Erdos970` files are additions from OpenAI's Apache-2.0 patch;
no license is asserted for the unlicensed upstream StrongPNT repository.
`provenance/` maps the packaged sources to the frozen proof and records
source hashes, pins, and compatibility changes.
