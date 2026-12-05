# Vendored proof dependencies

This directory contains the same 841 Lean source modules used by the frozen
696-clean verification package: 804 OAI, 25 PrimeNumberTheoremAnd, 7 StrongPNT
patch additions, and 5 AbsorptionCutoff modules. It retains the frozen closure
as supplied, including modules that this narrower target does not import.
`../provenance/dependencies.json` gives every packaged source's LF-normalized
SHA-256. `provenance.json` gives each source's pre-port hash and source revision;
its target list describes the original closure, not the advertised theorem.

The Lean 4.35 port inserts `module`, public imports, and exposed public sections.
The exact subsequent compatibility patch is
`../provenance/dependency-compat.patch`. It updates visibility for helpers,
two tactic functions, renamed Mathlib lemmas, parser-sensitive singleton sets,
proof steps rejected by the newer elaborator, and one heartbeat budget.
No mathematical theorem statement or definition body was changed in that port.

OpenAI's pinned patches were already applied to the three upstream dependency
repositories before this port. Their URLs and exact base commits are recorded
in the provenance files. In particular, all seven StrongPNT files included
here are new OpenAI patch files, covered by OpenAI's Apache-2.0 license.
The upstream StrongPNT repository does not supply a license. No other upstream
StrongPNT file is distributed here. The source lineage credits from the
upstream README are preserved in `attribution/StrongPNT/NOTICE`.

These sources build as a contained Lake path dependency. They need only the
public pinned Mathlib dependency and Lean toolchain; no prebuilt binaries are
distributed.
