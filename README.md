# Buckley's conjecture for OEIS A354672

Lean 4 / Mathlib proof that, for squarefree D > 0, a solution (x, y) of the Pell equation
x^2 - D*y^2 = 1 is preceded by a smaller solution with 1 < x' < x exactly when x = T_m(k) for
some m >= 2, k >= 2 (T_m the Chebyshev polynomial of the first kind). This is the
characterization of [A354672](https://oeis.org/A354672) conjectured by Jennifer Buckley.

- `Challenge.lean`: the statement.
- `Solution.lean`: the proof of the same statement, using `Buckley/Proof.lean`.
- `comparator.json`, `formalization.yaml`: Palomar registry metadata.

Build: `lake build` (Lean 4.35.0, Mathlib v4.35.0). Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Licence: Apache-2.0.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/palomar-buckley-a354672/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.
