# Exact definition and statement fidelity

The independent Challenge imports only Mathlib. All twelve declarations below
are literal LF-normalized extracts from pinned sources, reproduced in the
Challenge and solution. `required-definitions.json` contains their full text,
source URLs, declaration hashes, source-file hashes and solution locations.

| Source | Fixed declarations |
| --- | --- |
| Formal Conjectures `7db2ea3b91bfbd0ab620215163e6c488bbb916d5` | `Set.partialDensity`, `Set.HasDensity`, `Erdos696.ValidChain`, `Erdos696.h`, `Erdos696.H` |
| Turturean `4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3` | `Erdos696.IsPrimeChain`, `IsDivisorChain`, `hChain`, `HChain`, `iteratedLog`, `logStar`, `almostAll` |

Four theorem statements are compared: the full FC epsilon-density limit with
positive denominator, simultaneous FC normal orders, the exact FC negation,
and the original source three-part theorem. The latter alone has a renamed
identifier, `Erdos696.turturean_erdos_696`, to avoid collision with the FC
negation. Its mathematical statement and proof are unchanged. The two full
FC density formulations are this adaptation's external statements of the
known mathematics, not claims that those statements occur in FC upstream.

The public configuration sets `definition_names: []`. In the pinned
[Comparator implementation](https://github.com/leanprover/lean4/blob/11acb17ec6b07a8f9e9173e6845197929540936b/src/lake/Lake/Check/Compare.lean),
listed definitions are holes whose values need not match. An empty list makes
ordinary dependencies subject to full `ConstantInfo` equality; traversal through
both types and values reaches all twelve bodies. `comparator-contract.json`
records the implementation pin and source hashes.

The private verification harness creates twelve independent negative controls.
Each replaces only one required definition body: proposition-valued definitions
become `True`, numerical definitions become `0`, and `iteratedLog` becomes the
constant-zero function. Each Challenge must still compile and export, then
strict comparison must reject it. Elaboration can change a consumer's value,
so the first reported mismatch may be a consumer of the altered definition.
Control filenames use numbered tags to avoid Windows case collisions between
`h` and `H`, and between `hChain` and `HChain`.

`scripts/check_fidelity.py` checks literal source extracts, all four statements,
the 25 local source mappings, the 841 dependency hashes, pins and strict config.
Full exported-proof replay with Lean and independent kernels additionally
checks the solution proof terms, including the used OAI uniform zero-exclusion
theorem. These are separate evidence from hosted Palomar preflight and review.
