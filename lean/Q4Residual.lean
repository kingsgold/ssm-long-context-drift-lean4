import Init

namespace Q4Residual

-- Exact Euclidean ties-to-even rounding of n / d for d > 0.
-- Always uses Int.ediv / Int.emod (NOT Int.tdiv / Int.tmod).
def rneE (n : Int) (d : Nat) : Int :=
  let q := Int.ediv n d
  let r := Int.emod n d
  if 2 * r < (d : Int) then q
  else if (d : Int) < 2 * r then q + 1
  else if Int.emod q 2 = 0 then q else q + 1

private theorem ediv_emod_spec (n : Int) (d : Nat) (hd : 0 < d) :
    n = Int.ediv n d * (d : Int) + Int.emod n d ∧
    0 ≤ Int.emod n d ∧
    Int.emod n d < (d : Int) := by
  have hd_ne : (d : Int) ≠ 0 := by omega
  have hd_pos : (0 : Int) < (d : Int) := by omega
  refine ⟨?_, Int.emod_nonneg n hd_ne, Int.emod_lt_of_pos n hd_pos⟩
  have h := Int.mul_ediv_add_emod n (d : Int)
  rw [Int.mul_comm] at h
  exact h.symm

private theorem emod2_cases (k : Int) : Int.emod k 2 = 0 ∨ Int.emod k 2 = 1 := by
  have h0 : 0 ≤ Int.emod k 2 := Int.emod_nonneg k (by decide)
  have h2 : Int.emod k 2 < 2 := Int.emod_lt_of_pos k (by decide)
  omega

private theorem emod2_add_one_of_ne_zero {k : Int} (h : Int.emod k 2 ≠ 0) :
    Int.emod (k + 1) 2 = 0 := by
  have h1 : Int.emod k 2 = 1 := by
    rcases emod2_cases k with h0 | h1
    · exact absurd h0 h
    · exact h1
  have hstep : Int.emod (k + 1) 2 = Int.emod (Int.emod k 2 + Int.emod 1 2) 2 :=
    Int.add_emod k 1 2
  rw [hstep, h1]
  decide

private theorem emod2_sub_one_ne_zero {k : Int} (h : Int.emod k 2 = 0) :
    Int.emod (k - 1) 2 ≠ 0 := by
  intro bad
  have : k = (k - 1) + 1 := by omega
  have hstep : Int.emod ((k - 1) + 1) 2 = Int.emod (Int.emod (k - 1) 2 + Int.emod 1 2) 2 :=
    Int.add_emod (k - 1) 1 2
  rw [← this, h, bad] at hstep
  have h1 : Int.emod (0 + Int.emod 1 2) 2 = 1 := by decide
  rw [h1] at hstep
  omega

private theorem emod2_neg_zero {k : Int} (h : Int.emod k 2 = 0) :
    Int.emod (-k) 2 = 0 := by
  obtain ⟨hdec, _, _⟩ := ediv_emod_spec k 2 (by decide)
  have hdec' : k = Int.ediv k 2 * 2 + 0 := by simpa [h] using hdec
  have : -k = (-Int.ediv k 2) * 2 := by
    rw [Int.neg_mul]; omega
  rw [this]
  exact Int.mul_emod_left (-Int.ediv k 2) 2

private theorem not_lt_implies_le_int {a b : Int} (h : ¬ (a < b)) : b ≤ a := by omega

theorem rneE_err_bound {n : Int} {d : Nat} (hd : 0 < d) :
    2 * Int.natAbs (n - rneE n d * (d : Int)) ≤ d := by
  obtain ⟨hdecomp, hr0, hrl⟩ := ediv_emod_spec n d hd
  unfold rneE
  dsimp only
  split
  · have hdiff : n - Int.ediv n d * (d : Int) = Int.emod n d := by omega
    rw [hdiff]; omega
  · split
    · have hdiff : n - (Int.ediv n d + 1) * (d : Int) = Int.emod n d - (d : Int) := by
        rw [Int.add_mul, Int.one_mul]; omega
      rw [hdiff]; omega
    · split
      · have hdiff : n - Int.ediv n d * (d : Int) = Int.emod n d := by omega
        rw [hdiff]; omega
      · have hdiff : n - (Int.ediv n d + 1) * (d : Int) = Int.emod n d - (d : Int) := by
          rw [Int.add_mul, Int.one_mul]; omega
        rw [hdiff]; omega

theorem rneE_tie_even {n : Int} {d : Nat} (_hd : 0 < d)
    (htie : 2 * Int.emod n d = (d : Int)) :
    Int.emod (rneE n d) 2 = 0 := by
  unfold rneE
  dsimp only
  have h1 : ¬ (2 * Int.emod n d < (d : Int)) := by omega
  have h2 : ¬ ((d : Int) < 2 * Int.emod n d) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  split
  · assumption
  · rename_i hodd
    exact emod2_add_one_of_ne_zero hodd

theorem rneE_mul_exact (k : Int) {d : Nat} (hd : 0 < d) :
    rneE (k * (d : Int)) d = k := by
  have hq : Int.ediv (k * (d : Int)) (d : Int) = k :=
    Int.mul_ediv_cancel k (by omega : (d : Int) ≠ 0)
  have hr : Int.emod (k * (d : Int)) (d : Int) = 0 :=
    Int.mul_emod_left k (d : Int)
  unfold rneE
  dsimp only
  rw [hq, hr]
  have hlt : 2 * (0 : Int) < (d : Int) := by omega
  rw [ite_eq_left hlt]

theorem rneE_unique_bounds {n q : Int} {d : Nat} (hd : 0 < d)
    (hle : 2 * (n - q * (d : Int)) ≤ (d : Int))
    (hge : -(d : Int) ≤ 2 * (n - q * (d : Int)))
    (hlo : 2 * (n - q * (d : Int)) = (d : Int) → Int.emod q 2 = 0)
    (hhi : 2 * (n - q * (d : Int)) = -(d : Int) → Int.emod q 2 = 0) :
    rneE n d = q := by
  obtain ⟨hdecomp, hr0, hrl⟩ := ediv_emod_spec n d hd
  have hd_pos : (0 : Int) < (d : Int) := by omega
  have hdiff_eq : (Int.ediv n d - q) * (d : Int) = (n - q * (d : Int)) - Int.emod n d := by
    rw [Int.sub_mul]; omega
  have hmul_lt : (Int.ediv n d - q) * (d : Int) < (d : Int) := by omega
  have hmul_gt : -2 * (d : Int) < (Int.ediv n d - q) * (d : Int) := by omega
  have hk_lt : Int.ediv n d - q < 1 := by
    refine Classical.byContradiction fun h => ?_
    have hge1 : 1 ≤ Int.ediv n d - q := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right hge1 (Int.le_of_lt hd_pos)
    rw [Int.one_mul] at h1
    omega
  have hk_gt : -2 < Int.ediv n d - q := by
    refine Classical.byContradiction fun h => ?_
    have hle2 : Int.ediv n d - q ≤ -2 := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right hle2 (Int.le_of_lt hd_pos)
    omega
  have hq_eq : Int.ediv n d = q ∨ Int.ediv n d = q - 1 := by omega
  unfold rneE
  dsimp only
  rcases hq_eq with heq | heq
  · rw [heq] at hdecomp ⊢
    have hdiff : n - q * (d : Int) = Int.emod n d := by omega
    rw [hdiff] at hle hge hlo hhi
    split
    · rfl
    · split
      · exfalso; omega
      · have htie : 2 * Int.emod n d = (d : Int) := by omega
        exact ite_eq_left (hlo htie)
  · rw [heq] at hdecomp ⊢
    have hsub : (q - 1) * (d : Int) = q * (d : Int) - (d : Int) := by
      rw [Int.sub_mul, Int.one_mul]
    have hdiff : n - q * (d : Int) = Int.emod n d - (d : Int) := by omega
    rw [hdiff] at hle hge hlo hhi
    split
    · exfalso; omega
    · split
      · omega
      · have htie : 2 * (Int.emod n d - (d : Int)) = -(d : Int) := by omega
        have heven : Int.emod q 2 = 0 := hhi htie
        have hodd : Int.emod (q - 1) 2 ≠ 0 := emod2_sub_one_ne_zero heven
        rw [ite_eq_right hodd]
        omega

private theorem rneE_tie_output_even {n : Int} {d : Nat} (hd : 0 < d)
    (htie : 2 * (n - rneE n d * (d : Int)) = (d : Int) ∨
            2 * (n - rneE n d * (d : Int)) = -(d : Int)) :
    Int.emod (rneE n d) 2 = 0 := by
  obtain ⟨hdecomp, hr0, hrl⟩ := ediv_emod_spec n d hd
  unfold rneE at htie ⊢
  dsimp only at htie ⊢
  split at htie
  · have hdiff : n - Int.ediv n d * (d : Int) = Int.emod n d := by omega
    rw [hdiff] at htie; exfalso; omega
  · split at htie
    · have hdiff : n - (Int.ediv n d + 1) * (d : Int) = Int.emod n d - (d : Int) := by
        rw [Int.add_mul, Int.one_mul]; omega
      rw [hdiff] at htie; exfalso; omega
    · split at htie
      · rename_i h1 h2 hev
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hev]
        exact hev
      · rename_i h1 h2 hodd
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hodd]
        exact emod2_add_one_of_ne_zero hodd

theorem rneE_neg (n : Int) {d : Nat} (hd : 0 < d) :
    rneE (-n) d = -rneE n d := by
  have herr : 2 * Int.natAbs (n - rneE n d * (d : Int)) ≤ d := rneE_err_bound hd
  have hneg_diff : -n - (-rneE n d) * (d : Int) = -(n - rneE n d * (d : Int)) := by
    rw [Int.neg_mul]; omega
  apply rneE_unique_bounds hd
  · rw [hneg_diff]; omega
  · rw [hneg_diff]; omega
  · intro ht
    rw [hneg_diff] at ht
    exact emod2_neg_zero (rneE_tie_output_even hd (Or.inr (by omega)))
  · intro ht
    rw [hneg_diff] at ht
    exact emod2_neg_zero (rneE_tie_output_even hd (Or.inl (by omega)))

theorem rneE_mono {a b : Int} {d : Nat} (hd : 0 < d) (hab : a ≤ b) :
    rneE a d ≤ rneE b d := by
  obtain ⟨da, ha0, hal⟩ := ediv_emod_spec a d hd
  obtain ⟨db, hb0, hbl⟩ := ediv_emod_spec b d hd
  have hqa_le_qb : Int.ediv a d ≤ Int.ediv b d := by
    refine Classical.byContradiction fun h => ?_
    have hgt : Int.ediv b d + 1 ≤ Int.ediv a d := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hgt (by omega : (0 : Int) ≤ d)
    rw [Int.add_mul, Int.one_mul] at hmul
    omega
  unfold rneE
  dsimp only
  by_cases heq : Int.ediv a d = Int.ediv b d
  · rw [heq] at da ⊢
    have hrem : Int.emod a d ≤ Int.emod b d := by omega
    split
    · split
      · omega
      · split <;> omega
    · split
      · split
        · omega
        · split <;> omega
      · split
        · split
          · omega
          · split <;> omega
        · split
          · omega
          · split <;> omega
  · have hlt : Int.ediv a d + 1 ≤ Int.ediv b d := by omega
    have hleft : (if 2 * Int.emod a d < (d : Int) then Int.ediv a d
                  else if (d : Int) < 2 * Int.emod a d then Int.ediv a d + 1
                  else if Int.emod (Int.ediv a d) 2 = 0 then Int.ediv a d else Int.ediv a d + 1)
                 ≤ Int.ediv a d + 1 := by
      split
      · omega
      · split
        · omega
        · split <;> omega
    have hright : Int.ediv b d ≤
                  (if 2 * Int.emod b d < (d : Int) then Int.ediv b d
                   else if (d : Int) < 2 * Int.emod b d then Int.ediv b d + 1
                   else if Int.emod (Int.ediv b d) 2 = 0 then Int.ediv b d else Int.ediv b d + 1) := by
      split
      · omega
      · split
        · omega
        · split <;> omega
    omega

-- 4-bit signed two's-complement nibble clip: [-8, 7].
def clip4 (r : Int) : Int :=
  max (-8) (min 7 r)

-- Interior cell: x = hi + (n / d) * s_loc, where s_loc = ulp(hi) / 16 and |n| <= 8 * d.
def q4Interior (n : Int) (d : Nat) : Int :=
  clip4 (rneE n d)

private theorem rneE_le_of_mul {n k : Int} {d : Nat} (hd : 0 < d) (h : n ≤ k * (d : Int)) :
    rneE n d ≤ k := by
  calc rneE n d ≤ rneE (k * (d : Int)) d := rneE_mono hd h
    _ = k := rneE_mul_exact k hd

private theorem le_rneE_of_mul {n k : Int} {d : Nat} (hd : 0 < d) (h : k * (d : Int) ≤ n) :
    k ≤ rneE n d := by
  calc k = rneE (k * (d : Int)) d := (rneE_mul_exact k hd).symm
    _ ≤ rneE n d := rneE_mono hd h

-- (1) Global sharp upper bound in interior cell: |n - q4Interior(n,d)*d| <= d (i.e. <= s_loc = U_loc/16).
theorem q4Interior_upper_bound {n : Int} {d : Nat} (hd : 0 < d)
    (hlo : -8 * (d : Int) ≤ n) (hhi : n ≤ 8 * (d : Int)) :
    Int.natAbs (n - q4Interior n d * (d : Int)) ≤ d := by
  have hrlo : -8 ≤ rneE n d := le_rneE_of_mul hd hlo
  have hrhi : rneE n d ≤ 8 := rneE_le_of_mul hd hhi
  unfold q4Interior clip4
  by_cases h7 : rneE n d ≤ 7
  · have hclip : max (-8) (min 7 (rneE n d)) = rneE n d := by omega
    rw [hclip]
    have hb := rneE_err_bound (n := n) hd
    omega
  · have hclip : max (-8) (min 7 (rneE n d)) = 7 := by omega
    rw [hclip]
    have h7eq : rneE n d = 8 := by omega
    have hb := rneE_err_bound (n := n) hd
    rw [h7eq] at hb
    omega

-- (2) Non-saturation tight bound: for 2*n <= 15*d, error is <= d/2 (i.e. <= U_loc/32).
-- Even at the exact tie 2*n = 15*d (7.5*s), ties-to-even gives 8 which clips to 7,
-- keeping the error equal to d/2 = U_loc/32!
theorem q4Interior_non_sat_bound {n : Int} {d : Nat} (hd : 0 < d)
    (hlo : -8 * (d : Int) ≤ n) (hhi : 2 * n ≤ 15 * (d : Int)) :
    2 * Int.natAbs (n - q4Interior n d * (d : Int)) ≤ d := by
  have hrlo : -8 ≤ rneE n d := le_rneE_of_mul hd hlo
  have hrhi : rneE n d ≤ 8 := rneE_le_of_mul hd (by omega)
  unfold q4Interior clip4
  by_cases h7 : rneE n d ≤ 7
  · have hclip : max (-8) (min 7 (rneE n d)) = rneE n d := by omega
    rw [hclip]
    exact rneE_err_bound hd
  · have h8 : rneE n d = 8 := by omega
    have hclip : max (-8) (min 7 (rneE n d)) = 7 := by omega
    rw [hclip]
    have hb := rneE_err_bound (n := n) hd
    rw [h8] at hb
    omega

-- (3) Negative residuals never saturate.
theorem q4Interior_neg_no_sat {n : Int} {d : Nat} (hd : 0 < d)
    (hlo : -8 * (d : Int) ≤ n) (hhi : n ≤ 0) :
    q4Interior n d = rneE n d := by
  have hrlo : -8 ≤ rneE n d := le_rneE_of_mul hd hlo
  have hrhi : rneE n d ≤ 0 := rneE_le_of_mul hd (by rw [Int.zero_mul]; exact hhi)
  unfold q4Interior clip4
  omega

-- (4) Positive saturation band: (7.5*d, 8*d] clips to 7 with residual in (d/2, d].
theorem q4Interior_sat_exact_band {n : Int} {d : Nat} (hd : 0 < d)
    (hlo : 15 * (d : Int) < 2 * n) (hhi : n ≤ 8 * (d : Int)) :
    q4Interior n d = 7 ∧ (d : Int) < 2 * (n - 7 * (d : Int)) ∧ n - 7 * (d : Int) ≤ (d : Int) := by
  have hrhi : rneE n d ≤ 8 := rneE_le_of_mul hd hhi
  have hrge8 : 8 ≤ rneE n d := by
    have hb := rneE_err_bound (n := n) hd
    refine Classical.byContradiction fun h => ?_
    have hle7 : rneE n d ≤ 7 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hle7 (by omega : (0 : Int) ≤ d)
    omega
  unfold q4Interior clip4
  have hclip : max (-8) (min 7 (rneE n d)) = 7 := by omega
  exact ⟨hclip, by omega, by omega⟩

-- (5) Exact interior lower bound: at n = 8*d, rneE = 8, q4Interior = 7, error = d = U_loc/16.
theorem q4Interior_pos_sat_lower_bound {d : Nat} (hd : 0 < d) :
    rneE (8 * (d : Int)) d = 8 ∧
    q4Interior (8 * (d : Int)) d = 7 ∧
    Int.natAbs (8 * (d : Int) - q4Interior (8 * (d : Int)) d * (d : Int)) = d := by
  have h1 : rneE (8 * (d : Int)) d = 8 := rneE_mul_exact 8 hd
  have h2 : q4Interior (8 * (d : Int)) d = 7 := by
    unfold q4Interior clip4; rw [h1]; omega
  refine ⟨h1, h2, ?_⟩
  rw [h2]; omega

-- Binade-crossing carry cell:
-- x in [2^e - U_below/2, 2^e) carries up to hi = 2^e.
-- Measured in units of s_below = U_below/16, residual is n/d with -8*d <= n <= 0.
-- After post-carry ULP re-evaluation, encoding step is s_hi = 2*s_below, so divisor is 2*d.
def q4CarryNibble (n : Int) (d : Nat) : Int :=
  clip4 (rneE n (2 * d))

def q4CarryVal (n : Int) (d : Nat) : Int :=
  2 * q4CarryNibble n d

-- (6) Binade carry never saturates; only nibbles {-4..0} are used.
theorem q4Carry_range_no_sat {n : Int} {d : Nat} (hd : 0 < d)
    (hlo : -8 * (d : Int) ≤ n) (hhi : n ≤ 0) :
    -4 ≤ rneE n (2 * d) ∧ rneE n (2 * d) ≤ 0 ∧ q4CarryNibble n d = rneE n (2 * d) := by
  have h2d : 0 < 2 * d := by omega
  have hcast : ((2 * d : Nat) : Int) = 2 * (d : Int) := by omega
  have hrlo : -4 ≤ rneE n (2 * d) :=
    le_rneE_of_mul h2d (by rw [hcast]; omega)
  have hrhi : rneE n (2 * d) ≤ 0 :=
    rneE_le_of_mul h2d (by rw [Int.zero_mul]; exact hhi)
  refine ⟨hrlo, hrhi, ?_⟩
  unfold q4CarryNibble clip4
  omega

-- (7) Binade carry upper bound: |n - q4CarryVal(n,d)*d| <= d (= U_below/16 = U_hi/32).
theorem q4Carry_upper_bound {n : Int} {d : Nat} (hd : 0 < d)
    (hlo : -8 * (d : Int) ≤ n) (hhi : n ≤ 0) :
    Int.natAbs (n - q4CarryVal n d * (d : Int)) ≤ d := by
  have h2d : 0 < 2 * d := by omega
  obtain ⟨_, _, heq⟩ := q4Carry_range_no_sat hd hlo hhi
  unfold q4CarryVal
  rw [heq]
  have hb := rneE_err_bound (n := n) h2d
  have hmul : 2 * rneE n (2 * d) * (d : Int) = rneE n (2 * d) * ((2 * d : Nat) : Int) := by
    have : ((2 * d : Nat) : Int) = 2 * (d : Int) := by omega
    rw [this, Int.mul_comm 2 (rneE n (2 * d)), Int.mul_assoc]
  rw [hmul]
  omega

-- (8) Binade carry exact lower bound: at n = -d (i.e. x = 2^e - U_below/16),
-- nibble rounds to even 0, error = d = U_below/16 = 2 * (U_below/32).
theorem q4Carry_lower_bound {d : Nat} (hd : 0 < d) :
    q4CarryNibble (-(d : Int)) d = 0 ∧
    Int.natAbs (-(d : Int) - q4CarryVal (-(d : Int)) d * (d : Int)) = d := by
  have h2d : 0 < 2 * d := by omega
  have hr : rneE (-(d : Int)) (2 * d) = 0 := by
    apply rneE_unique_bounds h2d
    · omega
    · omega
    · intro h; omega
    · intro _; decide
  have hn : q4CarryNibble (-(d : Int)) d = 0 := by
    unfold q4CarryNibble clip4; rw [hr]; omega
  refine ⟨hn, ?_⟩
  unfold q4CarryVal
  rw [hn]; omega

-- (9) Buggy encoder omitting post-carry ULP re-evaluation:
-- divides by s_below (divisor d) while decoder multiplies by s_hi = 2*s_below.
def q4CarryBuggyVal (n : Int) (d : Nat) : Int :=
  2 * clip4 (rneE n d)

theorem q4Carry_buggy_no_reeval {d : Nat} (hd : 0 < d) :
    q4CarryVal (-8 * (d : Int)) d = -8 ∧
    Int.natAbs (-8 * (d : Int) - q4CarryVal (-8 * (d : Int)) d * (d : Int)) = 0 ∧
    q4CarryBuggyVal (-8 * (d : Int)) d = -16 ∧
    Int.natAbs (-8 * (d : Int) - q4CarryBuggyVal (-8 * (d : Int)) d * (d : Int)) = 8 * d ∧
    q4CarryVal (-4 * (d : Int)) d = -4 ∧
    Int.natAbs (-4 * (d : Int) - q4CarryVal (-4 * (d : Int)) d * (d : Int)) = 0 ∧
    q4CarryBuggyVal (-4 * (d : Int)) d = -8 ∧
    Int.natAbs (-4 * (d : Int) - q4CarryBuggyVal (-4 * (d : Int)) d * (d : Int)) = 4 * d := by
  have h2d : 0 < 2 * d := by omega
  have hc8 : rneE (-8 * (d : Int)) (2 * d) = -4 := by
    have : -8 * (d : Int) = (-4) * ((2 * d : Nat) : Int) := by omega
    rw [this]; exact rneE_mul_exact (-4) h2d
  have hc4 : rneE (-4 * (d : Int)) (2 * d) = -2 := by
    have : -4 * (d : Int) = (-2) * ((2 * d : Nat) : Int) := by omega
    rw [this]; exact rneE_mul_exact (-2) h2d
  have hb8 : rneE (-8 * (d : Int)) d = -8 := rneE_mul_exact (-8) hd
  have hb4 : rneE (-4 * (d : Int)) d = -4 := rneE_mul_exact (-4) hd
  have hv8 : q4CarryVal (-8 * (d : Int)) d = -8 := by
    unfold q4CarryVal q4CarryNibble clip4; rw [hc8]; omega
  have hv4 : q4CarryVal (-4 * (d : Int)) d = -4 := by
    unfold q4CarryVal q4CarryNibble clip4; rw [hc4]; omega
  have hbv8 : q4CarryBuggyVal (-8 * (d : Int)) d = -16 := by
    unfold q4CarryBuggyVal clip4; rw [hb8]; omega
  have hbv4 : q4CarryBuggyVal (-4 * (d : Int)) d = -8 := by
    unfold q4CarryBuggyVal clip4; rw [hb4]; omega
  refine ⟨hv8, ?_, hbv8, ?_, hv4, ?_, hbv4, ?_⟩
  · rw [hv8]; omega
  · rw [hbv8]; omega
  · rw [hv4]; omega
  · rw [hbv4]; omega

-- (10) Strict separation vs packed (p+4)-bit RNE (P4, same 5 bytes per pair):
-- P4 achieves worst-case error <= d/2 everywhere, while Q4 attains error = d
-- in both the positive interior saturation tail and the binade-crossing carry cell.
theorem p4_strictly_halves_worst_case {d : Nat} (hd : 0 < d) :
    (∀ n : Int, 2 * Int.natAbs (n - rneE n d * (d : Int)) ≤ d) ∧
    Int.natAbs (8 * (d : Int) - q4Interior (8 * (d : Int)) d * (d : Int)) = d ∧
    Int.natAbs (-(d : Int) - q4CarryVal (-(d : Int)) d * (d : Int)) = d :=
  ⟨fun _ => rneE_err_bound hd,
   (q4Interior_pos_sat_lower_bound hd).2.2,
   (q4Carry_lower_bound hd).2⟩

end Q4Residual

#print axioms Q4Residual.q4Interior_upper_bound
#print axioms Q4Residual.q4Interior_non_sat_bound
#print axioms Q4Residual.q4Interior_neg_no_sat
#print axioms Q4Residual.q4Interior_sat_exact_band
#print axioms Q4Residual.q4Interior_pos_sat_lower_bound
#print axioms Q4Residual.q4Carry_range_no_sat
#print axioms Q4Residual.q4Carry_upper_bound
#print axioms Q4Residual.q4Carry_lower_bound
#print axioms Q4Residual.q4Carry_buggy_no_reeval
#print axioms Q4Residual.p4_strictly_halves_worst_case
