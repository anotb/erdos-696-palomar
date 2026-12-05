# Definition fidelity

The advertised theorem is exactly the negation in Formal Conjectures problem
696 at `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`. The independent Challenge
reproduces the statement and the following definitions from that revision:

| Declaration | Meaning | Solution source |
| --- | --- | --- |
| `Set.partialDensity` | Cardinality ratio for `S ∩ A` below a strict cutoff in a locally finite order | `DensityTransport.lean` |
| `Set.HasDensity` | Convergence of those ratios to the specified real number along `atTop` | `DensityTransport.lean` |
| `Erdos696.ValidChain` | Strictly increasing adjacent congruences, with every entry dividing `n` and satisfying `P` | `DefinitionBridge.lean` |
| `Erdos696.h` | `Nat.findGreatest`, bounded by `n`, of the length of a valid prime chain | `DefinitionBridge.lean` |
| `Erdos696.H` | The same bounded maximum with the always-true predicate | `DefinitionBridge.lean` |

`required-definitions.json` records the exact reference declarations, their
source URLs and hashes, and their locations in this project. The local
`scripts/check_fidelity.py` checks these five bodies in both Challenge and
Solution source, plus the exact theorem statement and the packaged source
hashes. This source check supplements the elaborated-term comparison.

The public Comparator configuration deliberately has `definition_names: []`.
In [Lean 4.35.0-rc2's Comparator source](https://github.com/leanprover/lean4/blob/11acb17ec6b07a8f9e9173e6845197929540936b/src/lake/Lake/Check/Compare.lean),
`definitionHoleMatches` checks a listed definition's name, universe parameters,
type and safety but omits its value. `Compare.loop` also skips value comparison
for explicitly listed definition targets. The field is for definition holes,
not a list of fixed mathematical definitions to audit. Palomar's current schema
accepts a nonempty list, but that would weaken this project's fidelity check.

With an empty list, the theorem's type reaches `HasDensity`, `h`, and `H`.
Their values reach `partialDensity` and `ValidChain`. Comparator checks the
full `ConstantInfo` of each ordinary dependency for equality, then
[`runForUsedConsts`](https://github.com/leanprover/lean4/blob/11acb17ec6b07a8f9e9173e6845197929540936b/src/lake/Lake/Check/Util.lean)
follows both its type and its value. Thus all five bodies are protected without
declaring any as holes. `comparator-contract.json` pins and hashes the
authoritative implementation inspected for this conclusion.

The preparation validation uses five separate negative controls: replace only
`partialDensity` by `0`, only `HasDensity` by `True`, only `ValidChain` by
`True`, only `h` by `0`, or only `H` by `0` in the independent Challenge.
Each altered Challenge must compile and then fail strict Comparator comparison.
Elaboration can also change a consumer's value, so the first reported mismatch
can be that consumer rather than the directly edited definition. These controls
distinguish body fidelity from mere
type compatibility. They are private verification artifacts, not submitted
proof sources or additional mathematical claims.

Lean and the independent kernels check the complete solution export, including
the used OAI analytic proof terms. The definition comparison and kernel replay
serve different purposes. Neither is a claim that a hosted Palomar preflight,
editorial review or registration has already succeeded.
