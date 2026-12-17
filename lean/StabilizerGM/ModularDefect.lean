/-!
# Algebraic Dimension Bookkeeping and `Z_n^2` Modular Kernel Witnesses for `Psi_4`

Pure-`Init` Lean 4.36.0 companion verification of the algebraic bookkeeping in Theorem 3(a):
- Exact polynomial dimension-counting identities in `n : Int` matching the leaf-elimination
  and reduced-operator (`D := 1 - tau_2^{-1} tau_3`) rank counts for `Psi_4`:
    - Semisimple (`p ∤ n`): `2(n^3 - n^2) + 2(n^2 - n) + n(n-1)^2 = 3 n^3 - 2 n^2 - n`
    - Modular    (`p | n`): `2(n^3 - n^2) + 2(n^2 - n) + (n-1)(n^2 - 2n + 2) = (3 n^3 - 2 n^2 - n) - (n - 1)(n - 2)`
- Vanishing of `(n - 1)(n - 2)` at `n = 2` and strict positivity for all `n >= 3`.
- Direct finite verification on `Z_3^2` (over `F_3`) and `Z_4^2` (over `F_2`) of explicit
  `r_1`-independent functions `x_3^(0)(r_2, r_3)` whose image `alpha = D x_3^(0)` lies in `W`
  (zero `r_2`-sums and zero diagonal sums) and is genuinely `r_3`-dependent (`alpha(0,0) != alpha(0,1)`).
-/

namespace StabilizerGM

/-- Reduced-operator semisimple rank `n * (n - 1)^2` on `U_2 x U_3`. -/
def redRankSemi (n : Int) : Int := n * (n - 1) * (n - 1)

/-- Reduced-operator modular rank `(n - 1) * (n^2 - 2n + 2)` on `U_2 x U_3`. -/
def redRankMod (n : Int) : Int := (n - 1) * (n * n - 2 * n + 2)

/-- Exact modular rank drop `(n - 1) * (n - 2)`. -/
def modularDrop (n : Int) : Int := (n - 1) * (n - 2)

/-- Exact algebraic difference between semisimple and modular reduced-operator ranks:
    `n(n - 1)^2 - (n - 1)(n^2 - 2n + 2) = (n - 1)(n - 2)`. -/
theorem reduced_rank_modular_drop (n : Int) :
    redRankSemi n - redRankMod n = modularDrop n := by
  unfold redRankSemi redRankMod modularDrop
  have h1 : n * (n - 1) * (n - 1) = (n - 1) * (n * (n - 1)) := by
    rw [Int.mul_comm (n * (n - 1)) (n - 1)]
  rw [h1, ← Int.mul_sub]
  have h2 : n * (n - 1) - (n * n - 2 * n + 2) = n - 2 := by
    rw [Int.mul_sub, Int.mul_one]
    omega
  rw [h2]

private theorem redRankSemi_expand (n : Int) :
    redRankSemi n = n * n * n - 2 * (n * n) + n := by
  unfold redRankSemi
  rw [Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_one, Int.sub_mul]
  omega

/-- Total half-rank identity for `Psi_4` in the semisimple regime (`p ∤ n`):
    leaf contributions `2(n^3 - n^2) + 2(n^2 - n)` plus reduced rank `n(n-1)^2`
    equals `3n^3 - 2n^2 - n`. -/
theorem psi4_semisimple_half_rank (n : Int) :
    2 * (n * n * n - n * n) + 2 * (n * n - n) + redRankSemi n =
      3 * (n * n * n) - 2 * (n * n) - n := by
  rw [redRankSemi_expand n]
  omega

/-- Total half-rank identity for `Psi_4` in the modular regime (`p | n`):
    equals `(3n^3 - 2n^2 - n) - (n - 1)(n - 2)`. -/
theorem psi4_modular_half_rank (n : Int) :
    2 * (n * n * n - n * n) + 2 * (n * n - n) + redRankMod n =
      (3 * (n * n * n) - 2 * (n * n) - n) - modularDrop n := by
  have h1 := psi4_semisimple_half_rank n
  have h2 := reduced_rank_modular_drop n
  omega

/-- Dimension-counting identity for the semisimple kernel `K_3 = U_3 ∩ L^{-1}(U_2^⊥)`:
    `dim U_3 - (dim(ker L ∩ U_3) + (n - 1)) = n(n - 1)^2`. -/
theorem kernel_dim_semisimple (n : Int) :
    (n * n * n - n * n + n) - ((n * n - n + 1) + (n - 1)) = redRankSemi n := by
  rw [redRankSemi_expand n]
  omega

/-- Dimension-counting identity for the modular kernel `K_3` when `p | n`:
    all `(n - 1)^2` dimensions of `W` survive, so
    `dim U_3 - (dim(ker L ∩ U_3) + (n - 1)^2) = (n - 1)(n^2 - 2n + 2)`. -/
theorem kernel_dim_modular (n : Int) :
    (n * n * n - n * n + n) - ((n * n - n + 1) + (n - 1) * (n - 1)) = redRankMod n := by
  have h1 : (n - 1) * (n - 1) = (n - 1) + modularDrop n := by
    unfold modularDrop
    have hsum : 1 + (n - 2) = n - 1 := by omega
    calc (n - 1) * (n - 1) = (n - 1) * (1 + (n - 2)) := by rw [hsum]
      _ = (n - 1) * 1 + (n - 1) * (n - 2) := Int.mul_add _ _ _
      _ = (n - 1) + (n - 1) * (n - 2) := by rw [Int.mul_one]
  have h2 := kernel_dim_semisimple n
  have h3 := reduced_rank_modular_drop n
  omega

/-- The modular rank defect vanishes identically at `n = 2` (matching Coxeter Theorem 1). -/
theorem modular_drop_zero_at_n2 : modularDrop 2 = 0 := rfl

/-- The modular rank defect is strictly positive for every `n >= 3`. -/
theorem modular_drop_pos_for_n_ge_3 (n : Int) (hn : 3 ≤ n) : 0 < modularDrop n := by
  unfold modularDrop
  have h1 : 0 < n - 1 := by omega
  have h2 : 0 < n - 2 := by omega
  exact Int.mul_pos h1 h2

-- =============================================================================
-- Direct Constructive Modular Kernel Witness on Z_3^2 over F_3
-- =============================================================================

/-- Explicit `r_1`-independent function `x3^(0)(r2, r3)` on `Z_3^2` over `F_3`:
    nonzero only at `(0,0) -> 1` and `(1,0) -> 2`, giving `r_3`-dependent `D x3^(0) ∈ W`. -/
def witX3Mod3 (r2 r3 : Nat) : Nat :=
  match r2 % 3, r3 % 3 with
  | 0, 0 => 1
  | 1, 0 => 2
  | _, _ => 0

/-- Cyclic diagonal difference `(D x)(r2, r3) = x(r2, r3) - x(r2 - 1, r3 + 1) mod 3`. -/
def applyDMod3 (r2 r3 : Nat) : Nat :=
  (witX3Mod3 r2 r3 + 3 - witX3Mod3 ((r2 + 2) % 3) ((r3 + 1) % 3)) % 3

/-- Witness `alpha_3 = D(witX3Mod3)` lies in `U_2^⊥` (zero `r_2`-sum for every `r_3 ∈ Z_3`). -/
theorem witMod3_zero_r2_sum :
    ∀ r3 : Fin 3, (applyDMod3 0 r3.val + applyDMod3 1 r3.val + applyDMod3 2 r3.val) % 3 = 0 := by
  decide

/-- Witness `alpha_3 = D(witX3Mod3)` has zero diagonal sum for every diagonal `r2 + r3 ≡ s (mod 3)`. -/
theorem witMod3_zero_diag_sum :
    ∀ s : Fin 3,
      (applyDMod3 0 s.val + applyDMod3 1 ((s.val + 2) % 3) + applyDMod3 2 ((s.val + 1) % 3)) % 3 = 0 := by
  decide

/-- Witness `alpha_3 = D(witX3Mod3) ∈ W` is genuinely `r_3`-dependent (`alpha_3(0,0) ≠ alpha_3(0,1)`),
    exhibiting a non-empty complement `W \ W_indep` on `Z_3^2` over `F_3`. -/
theorem witMod3_r3_dependent : applyDMod3 0 0 ≠ applyDMod3 0 1 := by
  decide

-- =============================================================================
-- Direct Constructive Modular Kernel Witness on Z_4^2 over F_2
-- =============================================================================

/-- Explicit `r_1`-independent function `x3^(0)(r2, r3)` on `Z_4^2` over `F_2`:
    equals `1` at `(0, 0)` and `(1, 0)`, `0` elsewhere. -/
def witX3Mod2 (r2 r3 : Nat) : Nat :=
  match r2 % 4, r3 % 4 with
  | 0, 0 => 1
  | 1, 0 => 1
  | _, _ => 0

/-- Cyclic diagonal difference `(D x)(r2, r3) = x(r2, r3) + x(r2 - 1, r3 + 1) mod 2`. -/
def applyDMod2 (r2 r3 : Nat) : Nat :=
  (witX3Mod2 r2 r3 + witX3Mod2 ((r2 + 3) % 4) ((r3 + 1) % 4)) % 2

/-- Witness `alpha_4 = D(witX3Mod2)` lies in `U_2^⊥` over `F_2` (zero `r_2`-sum for every `r_3 ∈ Z_4`). -/
theorem witMod2_zero_r2_sum :
    ∀ r3 : Fin 4,
      (applyDMod2 0 r3.val + applyDMod2 1 r3.val + applyDMod2 2 r3.val + applyDMod2 3 r3.val) % 2 = 0 := by
  decide

/-- Witness `alpha_4 = D(witX3Mod2)` has zero diagonal sum for every diagonal `r2 + r3 ≡ s (mod 4)`. -/
theorem witMod2_zero_diag_sum :
    ∀ s : Fin 4,
      (applyDMod2 0 s.val + applyDMod2 1 ((s.val + 3) % 4) +
       applyDMod2 2 ((s.val + 2) % 4) + applyDMod2 3 ((s.val + 1) % 4)) % 2 = 0 := by
  decide

/-- Witness `alpha_4 = D(witX3Mod2) ∈ W` is genuinely `r_3`-dependent (`alpha_4(0,0) ≠ alpha_4(0,1)`),
    exhibiting a non-empty complement `W \ W_indep` on `Z_4^2` over `F_2`. -/
theorem witMod2_r3_dependent : applyDMod2 0 0 ≠ applyDMod2 0 1 := by
  decide

end StabilizerGM
