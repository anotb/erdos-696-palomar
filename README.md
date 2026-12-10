# Prime chains and divisor chains: Erdős problem 696

Erdős asked whether chains of divisors become arbitrarily longer than chains of prime divisors for almost all integers $n$. In both chains, every entry divides $n$, and each entry is congruent to $1$ modulo its predecessor.

This project gives a complete Lean 4 proof answering that question in the negative: allowing arbitrary divisors makes the longest chain asymptotically twice as long. Writing $h(n)$ and $H(n)$ for the two lengths, we prove

$$h(n)\sim \tfrac12\log^* n,\qquad H(n)\sim\log^* n,\qquad H(n)/h(n)\to 2$$

in natural density. Here $\log^* n$ counts repeated natural logarithms down to $e$.

## Contribution

We complete the analytic estimates needed for [David Turturean's chain argument](https://github.com/davidturturean/erdos-696/tree/4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3) and prove the full result with the exact definitions in Formal Conjectures. The main work is:

- Rebuilding the prime- and composite-successor estimates by partial summation from a weaker logarithmic error bound.
- Replacing three analytic axioms with proofs of the required Mertens, Brun–Titchmarsh and Siegel–Walfisz estimates.
- Reconciling the chain conventions and transporting density-one sets to establish both normal orders, the ratio limit and the exact negation of [Erdős's conjecture](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/696.lean).

Turturean's chain argument and original three-part theorem are retained alongside the completed proofs.

## Read the proof

- [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000053&version=1): the verified source, all four theorem statements, review and preservation record.
- Formal Conjectures: [`erdos_696`](https://github.com/google-deepmind/formal-conjectures/blob/685c22802e52ea374bf767145c102950cd629fd1/FormalConjectures/ErdosProblems/696.lean#L79-L81), linking the formal proof to the Palomar entry and citing [the completed proof and report](https://github.com/google-deepmind/formal-conjectures/blob/685c22802e52ea374bf767145c102950cd629fd1/FormalConjectures/ErdosProblems/696.lean#L27-L28).
- [Research report (PDF)](https://github.com/anotb/erdos-696-palomar/releases/download/v0.1.0/erdos696-note.pdf): the analytic reconstruction, definition bridges and verification. [Sources and checksums](https://github.com/anotb/erdos-696-palomar/releases/tag/v0.1.0).
- [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean): all four theorem statements, exact definitions, and the proof entry point.
- [FullLimit.lean](FullLimit.lean) and [MainDisproof.lean](MainDisproof.lean): the ratio limit, both normal orders, and the exact Formal Conjectures negation.
- [ReciprocalSW2.lean](ReciprocalSW2.lean): the partial-summation reciprocal estimates behind the analytic reconstruction.
- [Erdos696/Main.lean](Erdos696/Main.lean): Turturean's underlying chain argument.
- [Analytic dependencies](ANALYTIC-DEPENDENCIES.md): the analytic library inputs, including OpenAI's uniform real-zero bound.
- [Definition fidelity](provenance/definition-fidelity.md) and [project metadata](formalization.yaml): statement correspondence, authorship, and tool use.

## Build

Install [elan](https://github.com/leanprover/elan), then run from the repository root:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The repository pins its Lean and library versions. Both the [hosted Palomar preflight](https://github.com/anotb/erdos-696-palomar/actions/runs/47499878789) (at commit `d6618a8`) and local export passed Lean, NanoDa, and con-ron with no warnings; strict comparison also rejected twelve deliberately altered definitions.

Rahil Banthia, with Codex, Claude and Gemini assistance. [Apache-2.0](LICENSE); upstream credit and licenses are preserved in [NOTICE](NOTICE).
