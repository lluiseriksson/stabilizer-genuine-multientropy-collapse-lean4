/-!
# Minimal Six-Qubit Refutation and Same-Prime Affine-Collapse Impossibility

Pure-`Init` Lean 4.36.0 formalization of Theorems 3(b) and 4:
- Exact integer-scaled `6 x 6` partition-entropy matrix `matM64 = 64 * M` for the six named
  qubit graph states `(Bell5, GHZ3, GHZ5, P5, C5, P6)` at `(p = 2, q = 5, n = 4)`.
- Exact vanishing of the corrected Gaussian collapse residual on all five 5-qubit states
  and exact strict violation `Delta(P_6) = +1/32` (`2048 * Delta = 64 != 0`).
- Constructive exact integer dual-vector proof establishing **affine** (including arbitrary
  constant offset `c0`) collapse impossibility over `Q` at THREE same-prime benchmarks:
  1. `(p = 2, q = 5, n = 4)`: `no_universal_affine_collapse_q5_n4_p2` via `w = (0, -10, 3, -5, 2, 5)`
  2. `(p = 3, q = 4, n = 3)`: `no_universal_affine_collapse_q4_n3_p3` via `w = (0, -1, 7, -4)` on
     unit-weight qutrit graph states `(Bell4, GHZ4, C4, Psi4)`
  3. `(p = 2, q = 6, n = 4)`: `no_universal_affine_collapse_q6_n4_p2` via `w = (20, -10, -28, 10, -5, 10)`
     annihilating ALL EIGHT `<= 4`-party entropy sums on six qubit graph states
     `(GHZ4_6, C4_6, GHZ5_6, GHZ6, C6, Phi6)`.
-/

namespace StabilizerGM

-- =============================================================================
-- 1. Qubit (p = 2, q = 5, n = 4): Minimal Six-Qubit Refutation & Impossibility
-- =============================================================================

/-- Exact `64 * (S5, P2111, P311, P221, P41, P32)` rows for the six named qubit graph states
    `(0: Bell5, 1: GHZ3, 2: GHZ5, 3: P5, 4: C5, 5: P6)` at `(p = 2, q = 5, n = 4)`. -/
def matM64 (row col : Fin 6) : Int :=
  match row.val, col.val with
  | 0, 0 => 64   | 0, 1 => 576  | 0, 2 => 448  | 0, 3 => 768  | 0, 4 => 128 | 0, 5 => 384
  | 1, 0 => 80   | 1, 1 => 752  | 1, 2 => 624  | 1, 3 => 1056 | 1, 4 => 192 | 1, 5 => 576
  | 2, 0 => 85   | 2, 1 => 840  | 2, 2 => 800  | 2, 3 => 1200 | 2, 4 => 320 | 2, 5 => 640
  | 3, 0 => 157  | 3, 1 => 1464 | 3, 2 => 1184 | 3, 3 => 2032 | 3, 4 => 320 | 3, 5 => 1152
  | 4, 0 => 165  | 4, 1 => 1560 | 4, 2 => 1280 | 4, 3 => 2160 | 4, 4 => 320 | 4, 5 => 1280
  | 5, 0 => 202  | 5, 1 => 1840 | 5, 2 => 1440 | 5, 3 => 2560 | 5, 4 => 384 | 5, 5 => 1408
  | _, _ => 0

/-- Cleared-denominator Gaussian collapse residual `2048 * Delta_Gauss` for row `r`:
    `2048 * (S5 - (1/4) P2111 + (1/8) P311 + (1/16) P221 - (3/32) P41 - (1/32) P32)`. -/
def gaussResidual2048 (r : Fin 6) : Int :=
  32 * matM64 r 0 - 8 * matM64 r 1 + 4 * matM64 r 2 +
  2 * matM64 r 3 - 3 * matM64 r 4 - matM64 r 5

/-- All five 5-qubit named states `(Bell5, GHZ3, GHZ5, P5, C5)` have zero Gaussian collapse residual. -/
theorem five_qubit_named_states_zero_residual :
    gaussResidual2048 0 = 0 ∧
    gaussResidual2048 1 = 0 ∧
    gaussResidual2048 2 = 0 ∧
    gaussResidual2048 3 = 0 ∧
    gaussResidual2048 4 = 0 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Minimal 6-qubit linear cluster state `P_6` strictly violates Gaussian collapse:
    `2048 * Delta_Gauss(P_6) = 64`, i.e., `Delta_Gauss(P_6) = +1/32 > 0`. -/
theorem p6_strict_collapse_violation :
    gaussResidual2048 5 = 64 ∧ gaussResidual2048 5 ≠ 0 := by
  exact ⟨by decide, by decide⟩

/-- Explicit integer dual vector `w = (0, -10, 3, -5, 2, 5)` over the six qubit graph states. -/
def dualW (r : Fin 6) : Int :=
  match r.val with
  | 0 => 0
  | 1 => -10
  | 2 => 3
  | 3 => -5
  | 4 => 2
  | 5 => 5
  | _ => 0

/-- Column dot product `sum_{r=0}^5 w_r * matM64[r, c]`. -/
def dualDotCol (c : Fin 6) : Int :=
  dualW 0 * matM64 0 c + dualW 1 * matM64 1 c + dualW 2 * matM64 2 c +
  dualW 3 * matM64 3 c + dualW 4 * matM64 4 c + dualW 5 * matM64 5 c

/-- The dual vector `w = (0, -10, 3, -5, 2, 5)` annihilates ALL five lower-party columns
    `(P2111, P311, P221, P41, P32)` while evaluating to `+10` on `64 * S_4^(5)` (i.e. `+5/32 != 0`). -/
theorem dual_vector_annihilates_lower_parties :
    dualDotCol 0 = 10 ∧
    dualDotCol 1 = 0 ∧
    dualDotCol 2 = 0 ∧
    dualDotCol 3 = 0 ∧
    dualDotCol 4 = 0 ∧
    dualDotCol 5 = 0 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Affine-Collapse Impossibility Theorem at `(p = 2, q = 5, n = 4)`:**
    For ANY denominator `D > 0` and ANY integer coefficients `c0, c1, c2, c3, c4, c5 : Int`
    (representing arbitrary rational affine combinations `c0/D + sum_k (c_k/D) P_k`),
    it is IMPOSSIBLE for the relation to hold simultaneously on the product state `|0>^{\otimes 5}`
    (zero entropy row, giving `hProd`) and the qubit graph states `(GHZ3, GHZ5, P5, C5, P6)`. -/
theorem no_universal_affine_collapse_q5_n4_p2 (D c0 c1 c2 c3 c4 c5 : Int) (hD : 0 < D)
    (hProd : D * 0 = c0)
    (hAff : ∀ r : Fin 6,
      D * matM64 r 0 =
        c0 + c1 * matM64 r 1 + c2 * matM64 r 2 + c3 * matM64 r 3 + c4 * matM64 r 4 + c5 * matM64 r 5) :
    False := by
  have hc0 : c0 = 0 := by omega
  have h1 := hAff 1
  have h2 := hAff 2
  have h3 := hAff 3
  have h4 := hAff 4
  have h5 := hAff 5
  rw [hc0] at h1 h2 h3 h4 h5
  have hLHS :
      (-10) * (D * matM64 1 0) + 3 * (D * matM64 2 0) + (-5) * (D * matM64 3 0) +
      2 * (D * matM64 4 0) + 5 * (D * matM64 5 0) = D * 10 := by
    change (-10) * (D * 80) + 3 * (D * 85) + (-5) * (D * 157) +
      2 * (D * 165) + 5 * (D * 202) = D * 10
    omega
  have hComb :
      D * 10 =
        (-10) * (0 + c1 * matM64 1 1 + c2 * matM64 1 2 + c3 * matM64 1 3 + c4 * matM64 1 4 + c5 * matM64 1 5) +
        3 * (0 + c1 * matM64 2 1 + c2 * matM64 2 2 + c3 * matM64 2 3 + c4 * matM64 2 4 + c5 * matM64 2 5) +
        (-5) * (0 + c1 * matM64 3 1 + c2 * matM64 3 2 + c3 * matM64 3 3 + c4 * matM64 3 4 + c5 * matM64 3 5) +
        2 * (0 + c1 * matM64 4 1 + c2 * matM64 4 2 + c3 * matM64 4 3 + c4 * matM64 4 4 + c5 * matM64 4 5) +
        5 * (0 + c1 * matM64 5 1 + c2 * matM64 5 2 + c3 * matM64 5 3 + c4 * matM64 5 4 + c5 * matM64 5 5) := by
    rw [← hLHS, h1, h2, h3, h4, h5]
  have hRHS0 :
      (-10) * (0 + c1 * matM64 1 1 + c2 * matM64 1 2 + c3 * matM64 1 3 + c4 * matM64 1 4 + c5 * matM64 1 5) +
      3 * (0 + c1 * matM64 2 1 + c2 * matM64 2 2 + c3 * matM64 2 3 + c4 * matM64 2 4 + c5 * matM64 2 5) +
      (-5) * (0 + c1 * matM64 3 1 + c2 * matM64 3 2 + c3 * matM64 3 3 + c4 * matM64 3 4 + c5 * matM64 3 5) +
      2 * (0 + c1 * matM64 4 1 + c2 * matM64 4 2 + c3 * matM64 4 3 + c4 * matM64 4 4 + c5 * matM64 4 5) +
      5 * (0 + c1 * matM64 5 1 + c2 * matM64 5 2 + c3 * matM64 5 3 + c4 * matM64 5 4 + c5 * matM64 5 5) = 0 := by
    change
      (-10) * (0 + c1 * 752 + c2 * 624 + c3 * 1056 + c4 * 192 + c5 * 576) +
      3 * (0 + c1 * 840 + c2 * 800 + c3 * 1200 + c4 * 320 + c5 * 640) +
      (-5) * (0 + c1 * 1464 + c2 * 1184 + c3 * 2032 + c4 * 320 + c5 * 1152) +
      2 * (0 + c1 * 1560 + c2 * 1280 + c3 * 2160 + c4 * 320 + c5 * 1280) +
      5 * (0 + c1 * 1840 + c2 * 1440 + c3 * 2560 + c4 * 384 + c5 * 1408) = 0
    omega
  rw [hRHS0] at hComb
  omega

-- =============================================================================
-- 2. Qutrit (p = 3, q = 4, n = 3): Same-Prime Affine-Collapse Impossibility
-- =============================================================================

/-- Exact `9 * (S4, T211, U, V)` rows for the four unit-weight qutrit graph states
    `(0: Bell4, 1: GHZ4, 2: C4, 3: Psi4)` at `(p = 3, q = 4, n = 3)`. -/
def matM9Qutrit (row col : Fin 4) : Int :=
  match row.val, col.val with
  | 0, 0 => 9  | 0, 1 => 45  | 0, 2 => 18 | 0, 3 => 18
  | 1, 0 => 13 | 1, 1 => 72  | 1, 2 => 36 | 1, 3 => 27
  | 2, 0 => 19 | 2, 1 => 96  | 2, 2 => 36 | 2, 3 => 45
  | 3, 0 => 29 | 3, 1 => 150 | 3, 2 => 54 | 3, 3 => 72
  | _, _ => 0

/-- Dual vector `w = (0, -1, 7, -4)` annihilates `(T211, U, V)` and evaluates to `+4` on `9 * S_3^(4)`. -/
def dualDotQutrit (c : Fin 4) : Int :=
  (-1) * matM9Qutrit 1 c + 7 * matM9Qutrit 2 c + (-4) * matM9Qutrit 3 c

theorem qutrit_q4_n3_dual_annihilates :
    dualDotQutrit 0 = 4 ∧ dualDotQutrit 1 = 0 ∧ dualDotQutrit 2 = 0 ∧ dualDotQutrit 3 = 0 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- **Same-Prime Affine-Collapse Impossibility Theorem at `(p = 3, q = 4, n = 3)`:**
    No rational affine combination `c0/D + (c1/D) T211 + (c2/D) U + (c3/D) V` can reproduce
    `S_3^(4)` across pure qutrit stabilizer states (witnessed by `|0>^{\otimes 4}` and unit-weight
    qutrit graph states `GHZ4, C4, Psi4`). -/
theorem no_universal_affine_collapse_q4_n3_p3 (D c0 c1 c2 c3 : Int) (hD : 0 < D)
    (hProd : D * 0 = c0)
    (hAff : ∀ r : Fin 4,
      D * matM9Qutrit r 0 = c0 + c1 * matM9Qutrit r 1 + c2 * matM9Qutrit r 2 + c3 * matM9Qutrit r 3) :
    False := by
  have hc0 : c0 = 0 := by omega
  have h1 := hAff 1
  have h2 := hAff 2
  have h3 := hAff 3
  rw [hc0] at h1 h2 h3
  have hLHS :
      (-1) * (D * matM9Qutrit 1 0) + 7 * (D * matM9Qutrit 2 0) + (-4) * (D * matM9Qutrit 3 0) = D * 4 := by
    change (-1) * (D * 13) + 7 * (D * 19) + (-4) * (D * 29) = D * 4
    omega
  have hComb :
      D * 4 =
        (-1) * (0 + c1 * matM9Qutrit 1 1 + c2 * matM9Qutrit 1 2 + c3 * matM9Qutrit 1 3) +
        7 * (0 + c1 * matM9Qutrit 2 1 + c2 * matM9Qutrit 2 2 + c3 * matM9Qutrit 2 3) +
        (-4) * (0 + c1 * matM9Qutrit 3 1 + c2 * matM9Qutrit 3 2 + c3 * matM9Qutrit 3 3) := by
    rw [← hLHS, h1, h2, h3]
  have hRHS0 :
      (-1) * (0 + c1 * matM9Qutrit 1 1 + c2 * matM9Qutrit 1 2 + c3 * matM9Qutrit 1 3) +
      7 * (0 + c1 * matM9Qutrit 2 1 + c2 * matM9Qutrit 2 2 + c3 * matM9Qutrit 2 3) +
      (-4) * (0 + c1 * matM9Qutrit 3 1 + c2 * matM9Qutrit 3 2 + c3 * matM9Qutrit 3 3) = 0 := by
    change
      (-1) * (0 + c1 * 72 + c2 * 36 + c3 * 27) +
      7 * (0 + c1 * 96 + c2 * 36 + c3 * 45) +
      (-4) * (0 + c1 * 150 + c2 * 54 + c3 * 72) = 0
    omega
  rw [hRHS0] at hComb
  omega

-- =============================================================================
-- 3. Qubit (p = 2, q = 6, n = 4): Same-Prime Six-Party Affine Impossibility
-- =============================================================================

/-- Exact `1280 * (K6, P3111, P2211, P411, P321, P222, P51, P42, P33)` rows for the six qubit
    graph states `(0: GHZ4_6, 1: C4_6, 2: GHZ5_6, 3: GHZ6, 4: C6, 5: Phi6)` at `(p = 2, q = 6, n = 4)`,
    where `K6 := S_4^(6) - (1/5) S_4^(5)[2:1^4]` is the six-party genuine subtraction. -/
def matM1280Q6 (row : Fin 6) (col : Fin 9) : Int :=
  match row.val, col.val with
  | 0, 0 => -3264 | 0, 1 => 31040 | 0, 2 => 72000  | 0, 3 => 19840 | 0, 4 => 88320  | 0, 5 => 23040 | 0, 6 => 5120 | 0, 7 => 17920 | 0, 8 => 12800
  | 1, 0 => -4800 | 1, 1 => 42560 | 1, 2 => 105280 | 1, 3 => 23680 | 1, 4 => 121600 | 1, 5 => 33280 | 1, 6 => 5120 | 1, 7 => 23040 | 1, 8 => 17920
  | 2, 0 => -3360 | 2, 1 => 32800 | 2, 2 => 74400  | 2, 3 => 22400 | 2, 4 => 92800  | 2, 5 => 24000 | 2, 6 => 6400 | 2, 7 => 19200 | 2, 8 => 12800
  | 3, 0 => -3395 | 3, 1 => 33600 | 3, 2 => 75600  | 3, 3 => 24000 | 3, 4 => 96000  | 3, 5 => 24000 | 3, 6 => 7680 | 3, 7 => 19200 | 3, 8 => 12800
  | 4, 0 => -7950 | 4, 1 => 71040 | 4, 2 => 173280 | 4, 3 => 38400 | 4, 4 => 207360 | 4, 5 => 53120 | 4, 6 => 7680 | 4, 7 => 38400 | 4, 8 => 33280
  | 5, 0 => -8238 | 5, 1 => 74240 | 5, 2 => 180640 | 5, 3 => 41920 | 5, 4 => 212480 | 5, 5 => 56960 | 5, 6 => 8960 | 5, 7 => 40960 | 5, 8 => 32000
  | _, _ => 0

/-- Dual vector `w6 = (20, -10, -28, 10, -5, 10)` annihilating all 8 `<= 4`-party shapes at `(2,6,4)`. -/
def dualDotQ6 (c : Fin 9) : Int :=
  20 * matM1280Q6 0 c + (-10) * matM1280Q6 1 c + (-28) * matM1280Q6 2 c +
  10 * matM1280Q6 3 c + (-5) * matM1280Q6 4 c + 10 * matM1280Q6 5 c

theorem qubit_q6_n4_dual_annihilates_all_8_shapes :
    dualDotQ6 0 = 220 ∧
    dualDotQ6 1 = 0 ∧ dualDotQ6 2 = 0 ∧ dualDotQ6 3 = 0 ∧ dualDotQ6 4 = 0 ∧
    dualDotQ6 5 = 0 ∧ dualDotQ6 6 = 0 ∧ dualDotQ6 7 = 0 ∧ dualDotQ6 8 = 0 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Same-Prime Six-Party Affine-Collapse Impossibility Theorem at `(p = 2, q = 6, n = 4)`:**
    No rational affine combination of the eight `<= 4`-party multi-entropy shape sums
    `(P3111, P2211, P411, P321, P222, P51, P42, P33)` can reproduce `K6 = S_4^(6) - (1/5) S_4^(5)[2:1^4]`
    across pure qubit stabilizer states. -/
theorem no_universal_affine_collapse_q6_n4_p2 (D c0 c1 c2 c3 c4 c5 c6 c7 c8 : Int) (hD : 0 < D)
    (hProd : D * 0 = c0)
    (hAff : ∀ r : Fin 6,
      D * matM1280Q6 r 0 =
        c0 + c1 * matM1280Q6 r 1 + c2 * matM1280Q6 r 2 + c3 * matM1280Q6 r 3 +
        c4 * matM1280Q6 r 4 + c5 * matM1280Q6 r 5 + c6 * matM1280Q6 r 6 +
        c7 * matM1280Q6 r 7 + c8 * matM1280Q6 r 8) :
    False := by
  have hc0 : c0 = 0 := by omega
  have h0 := hAff 0
  have h1 := hAff 1
  have h2 := hAff 2
  have h3 := hAff 3
  have h4 := hAff 4
  have h5 := hAff 5
  rw [hc0] at h0 h1 h2 h3 h4 h5
  have hLHS :
      20 * (D * matM1280Q6 0 0) + (-10) * (D * matM1280Q6 1 0) + (-28) * (D * matM1280Q6 2 0) +
      10 * (D * matM1280Q6 3 0) + (-5) * (D * matM1280Q6 4 0) + 10 * (D * matM1280Q6 5 0) = D * 220 := by
    change 20 * (D * (-3264)) + (-10) * (D * (-4800)) + (-28) * (D * (-3360)) +
      10 * (D * (-3395)) + (-5) * (D * (-7950)) + 10 * (D * (-8238)) = D * 220
    omega
  have hComb :
      D * 220 =
        20 * (0 + c1 * matM1280Q6 0 1 + c2 * matM1280Q6 0 2 + c3 * matM1280Q6 0 3 +
              c4 * matM1280Q6 0 4 + c5 * matM1280Q6 0 5 + c6 * matM1280Q6 0 6 +
              c7 * matM1280Q6 0 7 + c8 * matM1280Q6 0 8) +
        (-10) * (0 + c1 * matM1280Q6 1 1 + c2 * matM1280Q6 1 2 + c3 * matM1280Q6 1 3 +
                 c4 * matM1280Q6 1 4 + c5 * matM1280Q6 1 5 + c6 * matM1280Q6 1 6 +
                 c7 * matM1280Q6 1 7 + c8 * matM1280Q6 1 8) +
        (-28) * (0 + c1 * matM1280Q6 2 1 + c2 * matM1280Q6 2 2 + c3 * matM1280Q6 2 3 +
                 c4 * matM1280Q6 2 4 + c5 * matM1280Q6 2 5 + c6 * matM1280Q6 2 6 +
                 c7 * matM1280Q6 2 7 + c8 * matM1280Q6 2 8) +
        10 * (0 + c1 * matM1280Q6 3 1 + c2 * matM1280Q6 3 2 + c3 * matM1280Q6 3 3 +
              c4 * matM1280Q6 3 4 + c5 * matM1280Q6 3 5 + c6 * matM1280Q6 3 6 +
              c7 * matM1280Q6 3 7 + c8 * matM1280Q6 3 8) +
        (-5) * (0 + c1 * matM1280Q6 4 1 + c2 * matM1280Q6 4 2 + c3 * matM1280Q6 4 3 +
                c4 * matM1280Q6 4 4 + c5 * matM1280Q6 4 5 + c6 * matM1280Q6 4 6 +
                c7 * matM1280Q6 4 7 + c8 * matM1280Q6 4 8) +
        10 * (0 + c1 * matM1280Q6 5 1 + c2 * matM1280Q6 5 2 + c3 * matM1280Q6 5 3 +
              c4 * matM1280Q6 5 4 + c5 * matM1280Q6 5 5 + c6 * matM1280Q6 5 6 +
              c7 * matM1280Q6 5 7 + c8 * matM1280Q6 5 8) := by
    rw [← hLHS, h0, h1, h2, h3, h4, h5]
  have hRHS0 :
      20 * (0 + c1 * matM1280Q6 0 1 + c2 * matM1280Q6 0 2 + c3 * matM1280Q6 0 3 +
            c4 * matM1280Q6 0 4 + c5 * matM1280Q6 0 5 + c6 * matM1280Q6 0 6 +
            c7 * matM1280Q6 0 7 + c8 * matM1280Q6 0 8) +
      (-10) * (0 + c1 * matM1280Q6 1 1 + c2 * matM1280Q6 1 2 + c3 * matM1280Q6 1 3 +
               c4 * matM1280Q6 1 4 + c5 * matM1280Q6 1 5 + c6 * matM1280Q6 1 6 +
               c7 * matM1280Q6 1 7 + c8 * matM1280Q6 1 8) +
      (-28) * (0 + c1 * matM1280Q6 2 1 + c2 * matM1280Q6 2 2 + c3 * matM1280Q6 2 3 +
               c4 * matM1280Q6 2 4 + c5 * matM1280Q6 2 5 + c6 * matM1280Q6 2 6 +
               c7 * matM1280Q6 2 7 + c8 * matM1280Q6 2 8) +
      10 * (0 + c1 * matM1280Q6 3 1 + c2 * matM1280Q6 3 2 + c3 * matM1280Q6 3 3 +
            c4 * matM1280Q6 3 4 + c5 * matM1280Q6 3 5 + c6 * matM1280Q6 3 6 +
            c7 * matM1280Q6 3 7 + c8 * matM1280Q6 3 8) +
      (-5) * (0 + c1 * matM1280Q6 4 1 + c2 * matM1280Q6 4 2 + c3 * matM1280Q6 4 3 +
              c4 * matM1280Q6 4 4 + c5 * matM1280Q6 4 5 + c6 * matM1280Q6 4 6 +
              c7 * matM1280Q6 4 7 + c8 * matM1280Q6 4 8) +
      10 * (0 + c1 * matM1280Q6 5 1 + c2 * matM1280Q6 5 2 + c3 * matM1280Q6 5 3 +
            c4 * matM1280Q6 5 4 + c5 * matM1280Q6 5 5 + c6 * matM1280Q6 5 6 +
            c7 * matM1280Q6 5 7 + c8 * matM1280Q6 5 8) = 0 := by
    change
      20 * (0 + c1 * 31040 + c2 * 72000 + c3 * 19840 + c4 * 88320 + c5 * 23040 + c6 * 5120 + c7 * 17920 + c8 * 12800) +
      (-10) * (0 + c1 * 42560 + c2 * 105280 + c3 * 23680 + c4 * 121600 + c5 * 33280 + c6 * 5120 + c7 * 23040 + c8 * 17920) +
      (-28) * (0 + c1 * 32800 + c2 * 74400 + c3 * 22400 + c4 * 92800 + c5 * 24000 + c6 * 6400 + c7 * 19200 + c8 * 12800) +
      10 * (0 + c1 * 33600 + c2 * 75600 + c3 * 24000 + c4 * 96000 + c5 * 24000 + c6 * 7680 + c7 * 19200 + c8 * 12800) +
      (-5) * (0 + c1 * 71040 + c2 * 173280 + c3 * 38400 + c4 * 207360 + c5 * 53120 + c6 * 7680 + c7 * 38400 + c8 * 33280) +
      10 * (0 + c1 * 74240 + c2 * 180640 + c3 * 41920 + c4 * 212480 + c5 * 56960 + c6 * 8960 + c7 * 40960 + c8 * 32000) = 0
    omega
  rw [hRHS0] at hComb
  omega

end StabilizerGM
