module

public import Buckley

public section

/-!
# Proof of Buckley's conjecture for OEIS A354672
-/

/-- **Buckley's conjecture for OEIS A354672.** Let `D > 0` be squarefree and let `(x, y)` be an
integer solution of the Pell equation `x^2 - D*y^2 = 1`. Then there is a solution `(x', y')` of
the same equation with `1 < x' < x` if and only if `x = T_m(k)` for some integers `m ≥ 2` and
`k ≥ 2`, where `T_m` is the Chebyshev polynomial of the first kind.

A354672 lists the `x ≥ 2` that are not the least solution `X > 1` of `X^2 - D*Y^2 = 1`, where
`D` is the squarefree part of `x^2 - 1`; for such `x` the hypotheses hold with that `D`. -/
theorem OeisA354672.buckley (D x y : ℤ) (hD : 0 < D) (hsq : Squarefree D)
    (hxy : x * x = D * y * y + 1) :
    (∃ x' y' : ℤ, 1 < x' ∧ x' < x ∧ x' * x' = D * y' * y' + 1) ↔
      ∃ (m : ℕ) (k : ℤ), 2 ≤ m ∧ 2 ≤ k ∧ x = (Polynomial.Chebyshev.T ℤ (m : ℤ)).eval k := by
  rw [A354672.buckley D x y hD hsq hxy]
  constructor
  · rintro ⟨m, k, hm, hk, hx⟩
    exact ⟨m, k, hm, hk, by rw [hx, A354672.T_eq_chebyshev]⟩
  · rintro ⟨m, k, hm, hk, hx⟩
    exact ⟨m, k, hm, hk, by rw [hx, A354672.T_eq_chebyshev]⟩
