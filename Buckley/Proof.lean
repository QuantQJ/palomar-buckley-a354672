module

public import Mathlib

/-!
OEIS A354672: numbers x that are not the least solution X > 1 of the Pell equation
X^2 - D*Y^2 = 1, where D is the squarefree part of x^2 - 1.

Theorem (conjectured by Jennifer Buckley): these are exactly the numbers T_m(k) with m, k ≥ 2,
where T_m is the Chebyshev polynomial of the first kind.

`T k n` is defined by the three-term recurrence; `T_eq_chebyshev` identifies it with Mathlib's
Chebyshev polynomial evaluated at `k`. "D is the squarefree part of x^2 - 1" is stated as:
`D` is squarefree, `0 < D` and `x*x = D*y*y + 1` for some `y`.

Main results: `forward`, `converse`, `buckley`.
-/
@[expose] public section

namespace A354672

/-- Chebyshev polynomial of the first kind at an integer, by the three-term recurrence. -/
def T (k : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => k
  | (n + 2) => 2 * k * T k (n + 1) - T k n

theorem T_eq_chebyshev (k : ℤ) (n : ℕ) :
    T k n = (Polynomial.Chebyshev.T ℤ (n : ℤ)).eval k := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n ih0 ih1 =>
    rw [T, ih0, ih1]
    have h := Polynomial.Chebyshev.T_add_two ℤ (n : ℤ)
    have e : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e, e1, h]
    simp

/-- Powers of `k + s*sqrt D`, as pairs. -/
def Q (D k s : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | (n + 1) => ((Q D k s n).1 * k + D * (Q D k s n).2 * s, (Q D k s n).1 * s + (Q D k s n).2 * k)

theorem Q_rec {D k s : ℤ} (h : k * k = D * s * s + 1) (n : ℕ) :
    (Q D k s (n + 2)).1 = 2 * k * (Q D k s (n + 1)).1 - (Q D k s n).1 := by
  simp only [Q]
  linear_combination (-(Q D k s n).1) * h

theorem Q_fst {D k s : ℤ} (h : k * k = D * s * s + 1) (n : ℕ) : (Q D k s n).1 = T k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Q, T]
  | one => simp [Q, T]
  | more n ih0 ih1 => rw [Q_rec h, T, ih0, ih1]

theorem Q_norm {D k s : ℤ} (h : k * k = D * s * s + 1) (n : ℕ) :
    (Q D k s n).1 * (Q D k s n).1 = D * (Q D k s n).2 * (Q D k s n).2 + 1 := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    simp only [Q]
    linear_combination (k * k - D * s * s) * ih + h

/-- Every solution with x ≥ 1, y ≥ 0 is a power of the least solution (k, s). -/
theorem descent {D k s : ℤ} (hD : 0 < D) (hk : 2 ≤ k) (hs : 0 < s)
    (h : k * k = D * s * s + 1)
    (hmin : ∀ x y : ℤ, 1 < x → x * x = D * y * y + 1 → k ≤ x) :
    ∀ (N : ℕ) (x y : ℤ), x.toNat = N → 1 ≤ x → 0 ≤ y → x * x = D * y * y + 1 →
      ∃ n, Q D k s n = (x, y) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x y hN hx hy hxy
    rcases eq_or_lt_of_le hx with hx1 | hx1
    · -- x = 1
      subst hx1
      have h0 : D * (y * y) = 0 := by linarith
      have hy0 : y = 0 := by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · omega
        · exact mul_self_eq_zero.mp h1
      exact ⟨0, by simp [Q, hy0]⟩
    · have hkx : k ≤ x := hmin x y hx1 hxy
      have hDs : 0 < D * s := mul_pos hD hs
      have hy0 : 0 < y := by
        rcases eq_or_lt_of_le hy with h1 | h1
        · subst h1
          have : x * x = 1 := by simpa using hxy
          nlinarith
        · exact h1
      -- y ≥ s
      have hys : s ≤ y := by
        by_contra hcon
        push Not at hcon
        have h1 : y * y < s * s := mul_self_lt_mul_self hy hcon
        have h2 : k * k ≤ x * x := mul_self_le_mul_self (by omega) hkx
        have h3 : D * (y * y) < D * (s * s) := mul_lt_mul_of_pos_left h1 hD
        nlinarith
      have hyy : s * s ≤ y * y := mul_self_le_mul_self hs.le hys
      -- y*k ≥ x*s
      have e1 : (y * k) * (y * k) = D * (y * s) * (y * s) + y * y := by
        linear_combination (y * y) * h
      have e2 : (x * s) * (x * s) = D * (y * s) * (y * s) + s * s := by
        linear_combination (s * s) * hxy
      have hy1 : x * s ≤ y * k := by
        by_contra hcon
        push Not at hcon
        have h1 : (y * k) * (y * k) < (x * s) * (x * s) :=
          mul_self_lt_mul_self (by positivity) hcon
        linarith
      -- x*k > D*y*s
      have e3 : (D * y * s) * (D * y * s) = (x * x - 1) * (k * k - 1) := by
        linear_combination (-(k * k - 1)) * hxy + (-(D * y * y)) * h
      have hxx : 4 ≤ x * x := by nlinarith
      have hkk : 4 ≤ k * k := by nlinarith
      have hDys : 0 ≤ D * y * s := by positivity
      have hx1p : D * y * s < x * k := by
        by_contra hcon
        push Not at hcon
        have h1 : (x * k) * (x * k) ≤ (D * y * s) * (D * y * s) :=
          mul_self_le_mul_self (by positivity) hcon
        nlinarith
      -- x*k - D*y*s < x
      have hx1lt : x * k - D * y * s < x := by
        by_contra hcon
        push Not at hcon
        have h0 : D * y * s ≤ x * (k - 1) := by linarith
        have h1 : (D * y * s) * (D * y * s) ≤ (x * (k - 1)) * (x * (k - 1)) :=
          mul_self_le_mul_self hDys h0
        have h2 : ((x * x - 1) * (k + 1)) * (k - 1) ≤ (x * x * (k - 1)) * (k - 1) := by
          nlinarith
        have h3 : (x * x - 1) * (k + 1) ≤ x * x * (k - 1) :=
          le_of_mul_le_mul_right h2 (by omega)
        nlinarith
      set x1 := x * k - D * y * s with hx1def
      set y1 := y * k - x * s with hy1def
      have hnorm : x1 * x1 = D * y1 * y1 + 1 := by
        rw [hx1def, hy1def]
        linear_combination (k * k - D * s * s) * hxy + h
      have hx1pos : 1 ≤ x1 := by omega
      have hy1nn : 0 ≤ y1 := by omega
      obtain ⟨n, hn⟩ := ih x1.toNat (by omega) x1 y1 rfl hx1pos hy1nn hnorm
      refine ⟨n + 1, ?_⟩
      simp only [Q, hn]
      ext
      · simp only [hx1def, hy1def]
        linear_combination x * h
      · simp only [hx1def, hy1def]
        linear_combination y * h

/-- If `x` is not the least solution, then `x = T_m(k)` with `m, k ≥ 2`. -/
theorem forward (D x y x' y' : ℤ) (hD : 0 < D) (hxy : x * x = D * y * y + 1)
    (hxy' : x' * x' = D * y' * y' + 1) (h1 : 1 < x') (hlt : x' < x) :
    ∃ (m : ℕ) (k : ℤ), 2 ≤ m ∧ 2 ≤ k ∧ x = T k m := by
  classical
  -- least solution
  have hex : ∃ n : ℕ, 1 < n ∧ ∃ y : ℤ, (n : ℤ) * n = D * y * y + 1 := by
    refine ⟨x'.toNat, by omega, y', ?_⟩
    have : ((x'.toNat : ℕ) : ℤ) = x' := Int.toNat_of_nonneg (by omega)
    rw [this]; exact hxy'
  obtain ⟨hk1, s0, hks0⟩ := Nat.find_spec hex
  set k0 := Nat.find hex with hk0
  have hmin : ∀ a b : ℤ, 1 < a → a * a = D * b * b + 1 → (k0 : ℤ) ≤ a := by
    intro a b ha hab
    have : k0 ≤ a.toNat := Nat.find_min' hex
      ⟨by omega, b, by rw [Int.toNat_of_nonneg (by omega)]; exact hab⟩
    omega
  have hk2 : (2 : ℤ) ≤ k0 := by exact_mod_cast hk1
  have hs0 : s0 ≠ 0 := by
    rintro rfl
    have : (k0 : ℤ) * k0 = 1 := by simpa using hks0
    nlinarith
  have hsabs : 0 < |s0| := abs_pos.mpr hs0
  have hks : (k0 : ℤ) * k0 = D * |s0| * |s0| + 1 := by
    have : |s0| * |s0| = s0 * s0 := abs_mul_abs_self s0
    rw [mul_assoc, this, ← mul_assoc]; exact hks0
  have hxyabs : x * x = D * |y| * |y| + 1 := by
    have : |y| * |y| = y * y := abs_mul_abs_self y
    rw [mul_assoc, this, ← mul_assoc]; exact hxy
  obtain ⟨n, hn⟩ := descent hD hk2 hsabs hks hmin x.toNat x |y| rfl (by omega) (abs_nonneg y) hxyabs
  have hT : x = T k0 n := by
    have := Q_fst hks n
    rw [hn] at this
    exact this
  have hkx' : (k0 : ℤ) ≤ x' := hmin x' y' h1 hxy'
  refine ⟨n, k0, ?_, hk2, hT⟩
  rcases n with _ | _ | n
  · simp [T] at hT; omega
  · simp [T] at hT; omega
  · omega

/-- The pair sequence for `D = k^2 - 1`, `s = 1`: `(T_n(k), U_{n-1}(k))`. -/
theorem pos_aux {k : ℤ} (hk : 2 ≤ k) (n : ℕ) :
    1 ≤ (Q (k * k - 1) k 1 n).1 ∧ 0 ≤ (Q (k * k - 1) k 1 n).2 ∧
      (Q (k * k - 1) k 1 n).1 < (Q (k * k - 1) k 1 (n + 1)).1 ∧
      0 < (Q (k * k - 1) k 1 (n + 1)).2 := by
  induction n with
  | zero => simp [Q]; omega
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hN : 0 ≤ k * k - 1 := by nlinarith
    refine ⟨by omega, h4.le, ?_, ?_⟩
    · have e : (Q (k * k - 1) k 1 (n + 1 + 1)).1 =
          (Q (k * k - 1) k 1 (n + 1)).1 * k + (k * k - 1) * (Q (k * k - 1) k 1 (n + 1)).2 * 1 := rfl
      rw [e]
      have : 0 ≤ (k * k - 1) * (Q (k * k - 1) k 1 (n + 1)).2 := mul_nonneg hN h4.le
      nlinarith
    · have e : (Q (k * k - 1) k 1 (n + 1 + 1)).2 =
          (Q (k * k - 1) k 1 (n + 1)).1 * 1 + (Q (k * k - 1) k 1 (n + 1)).2 * k := rfl
      rw [e]
      nlinarith

theorem T_lt_succ {k : ℤ} (hk : 2 ≤ k) (n : ℕ) : T k n < T k (n + 1) := by
  have h : k * k = (k * k - 1) * 1 * 1 + 1 := by ring
  rw [← Q_fst h, ← Q_fst h]
  exact (pos_aux hk n).2.2.1

theorem k_lt_T {k : ℤ} (hk : 2 ≤ k) (m : ℕ) (hm : 2 ≤ m) : k < T k m := by
  induction m, hm using Nat.le_induction with
  | base => have := T_lt_succ hk 1; simpa [T] using this
  | succ m _ ih => exact lt_trans ih (T_lt_succ hk m)

/-- If `D` is squarefree and `V^2 ∣ D * y^2`, then `V ∣ y`. -/
theorem dvd_of_sq_dvd_squarefree_mul_sq {D V y : ℤ} (hD : Squarefree D) (hV : V ≠ 0)
    (h : V * V ∣ D * (y * y)) : V ∣ y := by
  have hg : 0 < Int.gcd V y := Int.gcd_pos_of_ne_zero_left y hV
  obtain ⟨a, b, hab, hVa, hyb⟩ := Int.exists_gcd_one hg
  set g : ℤ := (Int.gcd V y : ℤ) with hgdef
  have hg0 : g ≠ 0 := by positivity
  have h2 : (a * a) * (g * g) ∣ (D * (b * b)) * (g * g) := by
    have e1 : V * V = (a * a) * (g * g) := by rw [hVa]; ring
    have e2 : D * (y * y) = (D * (b * b)) * (g * g) := by rw [hyb]; ring
    rw [← e1, ← e2]; exact h
  have h3 : a * a ∣ D * (b * b) :=
    (mul_dvd_mul_iff_right (mul_ne_zero hg0 hg0)).mp h2
  have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hab
  have hcop2 : IsCoprime (a * a) (b * b) := (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
  have h4 : a * a ∣ D := hcop2.dvd_of_dvd_mul_right h3
  have hu : IsUnit a := hD a h4
  rw [hVa, hyb]
  exact mul_dvd_mul (hu.dvd) (dvd_refl _)

/-- If `x = T_m(k)` with `m, k ≥ 2`, then `x` is not the least solution. -/
theorem converse (D x y : ℤ) (m : ℕ) (k : ℤ) (_hD : 0 < D) (hsq : Squarefree D)
    (hxy : x * x = D * y * y + 1) (hm : 2 ≤ m) (hk : 2 ≤ k) (hx : x = T k m) :
    ∃ x' y' : ℤ, 1 < x' ∧ x' < x ∧ x' * x' = D * y' * y' + 1 := by
  have h : k * k = (k * k - 1) * 1 * 1 + 1 := by ring
  set V := (Q (k * k - 1) k 1 m).2 with hVdef
  have hVpos : 0 < V := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact (pos_aux hk j).2.2.2
  have hnorm : x * x = (k * k - 1) * V * V + 1 := by
    have := Q_norm h m
    rw [Q_fst h m, ← hx] at this
    exact this
  have heq : D * (y * y) = (k * k - 1) * (V * V) := by linarith
  have hdvd : V ∣ y := dvd_of_sq_dvd_squarefree_mul_sq hsq hVpos.ne' ⟨k * k - 1, by rw [heq]; ring⟩
  obtain ⟨s, rfl⟩ := hdvd
  have hN : k * k - 1 = D * (s * s) := by
    have e : (D * (s * s)) * (V * V) = (k * k - 1) * (V * V) := by rw [← heq]; ring
    exact (mul_right_cancel₀ (mul_ne_zero hVpos.ne' hVpos.ne') e).symm
  refine ⟨k, s, by omega, ?_, by linarith⟩
  rw [hx]; exact k_lt_T hk m hm

/-- Buckley's conjecture for A354672. -/
theorem buckley (D x y : ℤ) (hD : 0 < D) (hsq : Squarefree D) (hxy : x * x = D * y * y + 1) :
    (∃ x' y' : ℤ, 1 < x' ∧ x' < x ∧ x' * x' = D * y' * y' + 1) ↔
      (∃ (m : ℕ) (k : ℤ), 2 ≤ m ∧ 2 ≤ k ∧ x = T k m) := by
  constructor
  · rintro ⟨x', y', h1, hlt, hxy'⟩
    exact forward D x y x' y' hD hxy hxy' h1 hlt
  · rintro ⟨m, k, hm, hk, hx⟩
    exact converse D x y m k hD hsq hxy hm hk hx

end A354672
