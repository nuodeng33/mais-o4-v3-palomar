# Coherence caps for tied ReLU reconstruction — v3 Lean adaptation

Mathematical source: [published v3](https://doi.org/10.5281/zenodo.25299726).
The original published source is [fixed at 7872cf88](https://github.com/nuodeng33/open-math-lean-studies/tree/7872cf88ca8bad9e78f7903d1fd2900c98c44d65/NeuralNetworkResearch/release/lean-2026-12-17/mais-o4-v3).

This adaptation preserves the published mathematical scope in `SCOPE.md`, with
17 selected theorem declarations and four implementation definitions in
`comparator.json`. It uses Lean 4.37.1 and the locked Mathlib commit.
The standalone Challenge imports canonical Mathlib; the Solution imports
its own proof closure, not the Challenge.

Local source replay and the two exports were completed. All 17 selected
Solution axiom reports contain only propext, Classical.choice and Quot.sound.
This is **not an official Palomar mechanical preflight or Comparator pass**.
See the precise scope in `SCOPE.md` and the exact target list in
`comparator.json`.

Apache-2.0 applies to this standalone adaptation's code only.
The linked article and external dependencies retain their own licenses.
