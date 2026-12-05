# Prime chains and divisor chains: Erdős problem 696

Erdős asked how much longer a chain of divisors can be than a chain of prime divisors. In both chains, every entry divides the same integer $n$, and each entry is congruent to $1$ modulo its predecessor.

This project gives a complete Lean proof that allowing arbitrary divisors makes the longest chain asymptotically twice as long. Writing $h(n)$ and $H(n)$ for the two lengths, the result is

$$h(n)\sim \tfrac12\log^* n,\qquad H(n)\sim\log^* n,\qquad H(n)/h(n)\to2$$

in natural density. Here $\log^* n$ counts repeated natural logarithms down to $e$.

## Contribution

The development completes the analytic inputs in [David Turturean's proof](https://github.com/davidturturean/erdos-696/tree/4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3). The main work is:

- Rebuilding the prime- and composite-successor estimates from a weaker logarithmic error bound, using partial summation.
- Replacing three analytic axioms with compiled proofs of the required Mertens, Brun–Titchmarsh and Siegel–Walfisz estimates.
- Proving the full normal orders and ratio theorem with the exact chain and density definitions in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/696.lean).

Turturean's chain argument and original theorem are retained alongside these completed proofs.

## Reading the proof

- [FullLimit.lean](FullLimit.lean): the ratio theorem and both normal orders.
- [Erdos696/Main.lean](Erdos696/Main.lean): the underlying chain argument.
- [ReciprocalSW2.lean](ReciprocalSW2.lean): the reciprocal estimates used in the analytic reconstruction.
- [Analytic dependencies](ANALYTIC-DEPENDENCIES.md): the library inputs, including OpenAI's uniform real-zero bound.
- [Definition fidelity](provenance/definition-fidelity.md): the precise correspondence with the external statements.

## Build

Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The repository pins its Lean and library versions. The complete local proof export passed Lean, NanoDa and con-ron; strict comparison also rejected twelve deliberately altered definitions.

Maintained by Rahil Banthia, with Codex, Claude and Gemini assistance. [Apache-2.0](LICENSE); upstream credit and licenses are preserved in [NOTICE](NOTICE).
