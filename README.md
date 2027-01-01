# Coherence caps for tied ReLU reconstruction — v3 Lean adaptation

Mathematical source: [published v3](https://doi.org/10.5281/zenodo.25299726).
The original published source is [fixed at 7872cf88](https://github.com/nuodeng33/open-math-lean-studies/tree/7872cf88ca8bad9e78f7903d1fd2900c98c44d65/NeuralNetworkResearch/release/lean-2026-12-17/mais-o4-v3).

This adaptation describes the selected mathematical claims in [SCOPE.md](SCOPE.md), with
17 selected theorem declarations and four implementation definitions in
`comparator.json`. It uses Lean 4.37.1 and the locked Mathlib commit.
The standalone Challenge imports canonical Mathlib; the Solution imports
its own proof closure, not the Challenge.

Local strict source replay and stock compareAt/checkAxioms passed on all
original 17 theorem and four definition targets. All 17 selected Solution axiom
reports contain only propext, Classical.choice and Quot.sound. The full independent
empty-kernel replay also passed, as did the canonical Challenge module comparison.
The [scope guide](SCOPE.md) gives the hypotheses, quantifiers and implementation
guarantees for the [21 targets](comparator.json).

Apache-2.0 applies to this standalone adaptation's code only.
The linked article and external dependencies retain their own licenses.
