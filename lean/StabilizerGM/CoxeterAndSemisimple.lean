/-!
# Constructive Pigeonhole Equal-Phase Collapse & Sector-Weight Identities

Pure-`Init` Lean 4.36.0 proofs (zero `Classical.choice`) for:
- Constructive finite pigeonhole principle (`pigeonhole_equal_phase`): any phase assignment
  `f : Fin q -> Fin n` with `n < q` has two distinct parties `i < j` with `f i = f j`.
- Odd-order group averaging modulo 2 (Theorem 2 kernel-vanishing core for `p = 2`, odd `n`).
- Exact integer sector-weight cancellation identities for `q = 4, n = 3`, `q = 5, n = 4`
  (establishing the corrected `+3/32 S[4:1] + 1/32 S[3:2]` coefficients), `q = 5, n = 3`,
  and the algebraic factorization `n*(n-2) + (5-2*n)*(n-2) = (n-2)*(5-n)` used for `Phi_6`
  at `(q = 6, n = 4)` (and the Mobius-derived `c_{2211} = -1/25` cancellation at `(q = 6, n = 5)`).
-/

namespace StabilizerGM

/-- Auxiliary helper: delete one value `v` from `Fin (n + 1)` by shifting elements above `v` down. -/
private def shrinkFin {n : Nat} (v x : Fin (n + 1)) (h : x ≠ v) : Fin n :=
  if hlt : x.val < v.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ v.val := fun heq => h (Fin.ext heq)
      omega⟩

private theorem shrinkFin_inj {n : Nat} (v x y : Fin (n + 1)) (hx : x ≠ v) (hy : y ≠ v)
    (heq : shrinkFin v x hx = shrinkFin v y hy) : x = y := by
  unfold shrinkFin at heq
  have hnx : x.val ≠ v.val := fun h => hx (Fin.ext h)
  have hny : y.val ≠ v.val := fun h => hy (Fin.ext h)
  by_cases h1 : x.val < v.val
  · by_cases h2 : y.val < v.val
    · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      exact Fin.ext heq
    · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      omega
  · by_cases h2 : y.val < v.val
    · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      omega
    · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      exact Fin.ext (by omega)

private def findMatch {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) :
    (k : Nat) → (hk : k ≤ n + 1) →
    Option { j : Fin (n + 2) // 0 < j.val ∧ f ⟨0, by omega⟩ = f j }
  | 0, _ => none
  | k + 1, hk =>
    let j : Fin (n + 2) := ⟨k + 1, by omega⟩
    if h : f ⟨0, by omega⟩ = f j then
      some ⟨j, ⟨Nat.zero_lt_succ k, h⟩⟩
    else
      findMatch f k (by omega)

private theorem findMatch_none {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1), findMatch f k hk = none →
      ∀ (j : Fin (n + 2)), 0 < j.val → j.val ≤ k → f j ≠ f ⟨0, by omega⟩
  | 0, _, _, j, hj0, hjk => by omega
  | k + 1, hk, hfm, j, hj0, hjk => by
    unfold findMatch at hfm
    by_cases heq : f ⟨0, by omega⟩ = f ⟨k + 1, by omega⟩
    · simp only [heq, ↓reduceDIte] at hfm
      cases hfm
    · simp only [heq, ↓reduceDIte] at hfm
      by_cases hjk1 : j.val = k + 1
      · have hj : j = ⟨k + 1, by omega⟩ := Fin.ext hjk1
        rw [hj]
        exact fun hsym => heq hsym.symm
      · exact findMatch_none f k (by omega) hfm j hj0 (by omega)

/-- Constructive finite pigeonhole principle for replica phases (zero `Classical.choice`):
    every phase assignment `f : Fin (n + 1) -> Fin n` has two distinct parties with equal phase. -/
theorem pigeonhole_succ : ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => nomatch f ⟨0, by omega⟩
  | n + 1, f => by
    cases hres : findMatch f (n + 1) (Nat.le_refl _) with
    | some pair =>
      exact ⟨⟨0, by omega⟩, pair.val, ⟨pair.property.1, pair.property.2⟩⟩
    | none =>
      have hneq : ∀ (i : Fin (n + 1)), f ⟨i.val + 1, by omega⟩ ≠ f ⟨0, by omega⟩ := by
        intro i
        have hi := i.isLt
        exact findMatch_none f (n + 1) (Nat.le_refl _) hres ⟨i.val + 1, by omega⟩
          (Nat.zero_lt_succ i.val) (Nat.succ_le_of_lt hi)
      let g : Fin (n + 1) → Fin n := fun i =>
        shrinkFin (f ⟨0, by omega⟩) (f ⟨i.val + 1, by omega⟩) (hneq i)
      obtain ⟨i, j, hlt, hg⟩ := pigeonhole_succ n g
      have hf : f ⟨i.val + 1, by omega⟩ = f ⟨j.val + 1, by omega⟩ :=
        shrinkFin_inj (f ⟨0, by omega⟩) _ _ (hneq i) (hneq j) hg
      have hiLt := i.isLt
      have hjLt := j.isLt
      exact ⟨⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩, ⟨Nat.succ_lt_succ hlt, hf⟩⟩

/-- General equal-phase pigeonhole theorem (Theorem 2(b) core):
    for any `n < q` and any character phase assignment `w : Fin q -> Fin n`,
    at least two distinct parties `i < j` share the exact same replica phase `w i = w j`. -/
theorem pigeonhole_equal_phase {q n : Nat} (hlt : n < q) (w : Fin q → Fin n) :
    ∃ i j : Fin q, i.val < j.val ∧ w i = w j := by
  let w' : Fin (n + 1) → Fin n := fun k => w ⟨k.val, by omega⟩
  obtain ⟨i, j, hij, hweq⟩ := pigeonhole_succ n w'
  exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ⟨hij, hweq⟩⟩

/-- Odd-order group averaging modulo 2 (Theorem 2(a) kernel-vanishing core):
    if `m` is odd (`m % 2 = 1`) and `a ∈ {0, 1}`, then `(m * a) % 2 = a`. -/
theorem odd_group_order_mod2 (m a : Nat) (hodd : m % 2 = 1) (ha : a < 2) :
    (m * a) % 2 = a := by
  have hmul : (m * a) % 2 = ((m % 2) * (a % 2)) % 2 := Nat.mul_mod m a 2
  rw [hmul, hodd]
  omega

/-- Exact sector-weight cancellation at `q = 5, n = 4` (corrected Eq. (37) of 2612.15680):
    expressing `384 * K = -2 B[3:1:1] - B[2:2:1] - 5 B[4:1] - 3 B[3:2]` in terms of
    `S[3:1:1], S[2:2:1], S[4:1], S[3:2]` using
      `24 S[3:1:1] = B[3:1:1] + 4 B[4:1] + B[3:2]`,
      `24 S[2:2:1] = B[2:2:1] + 3 B[4:1] + 3 B[3:2]`,
      `6 S[4:1] = B[4:1]`,  `6 S[3:2] = B[3:2]`
    gives exact integer coefficients `-48, -24, +36, +12` (i.e. `-1/8, -1/16, +3/32, +1/32`). -/
theorem corrected_eq37_sector_identity (B311 B221 B41 B32 : Int) :
    let S311_24 := B311 + 4 * B41 + B32
    let S221_24 := B221 + 3 * B41 + 3 * B32
    let S41_6   := B41
    let S32_6   := B32
    (-2) * B311 - B221 - 5 * B41 - 3 * B32 =
      (-2) * S311_24 - S221_24 + 6 * S41_6 + 2 * S32_6 := by
  dsimp only
  omega

/-- Exact `q = 4, n = 3` sector-weight cancellation identity:
    `36 * (S4 - (1/3) T211) = -2 B[3:1] - B[2:2] = -8 U - 4 V`
    giving `S4 - (1/3) T211 + (2/9) U + (1/9) V = 0`. -/
theorem q4_n3_sector_identity (B211 B31 B22 : Int) :
    let S4_36   := B211 + B31 + B22
    let T211_12 := B211 + 3 * B31 + 2 * B22
    let U_4     := B31
    let V_4     := B22
    S4_36 - T211_12 + 2 * U_4 + V_4 = 0 := by
  dsimp only
  omega

/-- Exact `q = 5, n = 3` sector-weight cancellation identity:
    `108 * (S5 - (1/4) P2111) = -15 (3 S311) - 6 (3 S221) + 12 S41 + 3 S32`
    giving `S5 - (1/4) P2111 + (5/36) P311 + (1/18) P221 - (1/9) P41 - (1/36) P32 = 0`. -/
theorem q5_n3_sector_identity (B311 B221 B41 B32 : Int) :
    let S5_27    := B311 + B221 + B41 + B32
    let P2111_9  := 3 * B311 + 2 * B221 + 6 * B41 + 4 * B32
    let P311_3   := B311 + 4 * B41 + B32
    let P221_3   := B221 + 3 * B41 + 3 * B32
    let P41_1    := B41
    let P32_1    := B32
    4 * S5_27 - 3 * P2111_9 + 5 * P311_3 + 2 * P221_3 - 12 * P41_1 - 3 * P32_1 = 0 := by
  dsimp only
  omega

/-- Algebraic factorization `n * (n - 2) + (5 - 2 * n) * (n - 2) = (n - 2) * (5 - n)` in `n : Int`.
    Evaluated at `n = 4` (where `Delta_Gauss^(6,4)` has coefficient `c_{2211} = -3/80 = (5 - 2*4)/(5*4^2)`),
    this gives `5 * 4^4 * Delta_Gauss^(6,4)(Phi_6) = 2`, i.e. `+1/640`; evaluated at `n = 5` (where
    Lemma 3 directly gives the Mobius coefficient `-1/25 = (5 - 2*5)/(5*5^2)` on `[2^2:1^2]` in
    `S_5^(6) - (1/5) S_5^(5)[2:1^4]`), this yields exact cancellation `0`. -/
theorem phi6_gaussian_anomaly_identity (n : Int) :
    n * (n - 2) + (5 - 2 * n) * (n - 2) = (n - 2) * (5 - n) := by
  have h1 : n * (n - 2) + (5 - 2 * n) * (n - 2) = (n + (5 - 2 * n)) * (n - 2) :=
    (Int.add_mul n (5 - 2 * n) (n - 2)).symm
  rw [h1, Int.mul_comm]
  have h2 : n + (5 - 2 * n) = 5 - n := by omega
  rw [h2]

end StabilizerGM
