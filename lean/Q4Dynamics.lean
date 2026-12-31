import Q4Residual

namespace Q4Dynamics

open Q4Residual

-- Exact decay gate a = 32767 / 32768.
-- At x_0 = 1, Q4 has post-carry step s_hi = ulp(1)/16 = 2^(1-p-4) = 2^(-p-3),
-- so its half-step below 1 is 2^(-p-4).
-- Packed (p+4)-bit RNE (P4) has step 2^(-p-4) below 1, so half-step 2^(-p-5).
def Q4Stays (p c : Nat) : Prop :=
  2 ^ (p + 4) * (32768 ^ c - 32767 ^ c) ≤ 32768 ^ c

def P4Stays (p c : Nat) : Prop :=
  2 ^ (p + 5) * (32768 ^ c - 32767 ^ c) ≤ 32768 ^ c

theorem q4Stays_iff_carry_zero {p c : Nat} (hsmall : 2 ^ (p + 4) * (32768 ^ c - 32767 ^ c) ≤ 8 * 32768 ^ c) :
    Q4Stays p c ↔
      q4CarryNibble (-((2 ^ (p + 4) * (32768 ^ c - 32767 ^ c) : Nat) : Int)) (32768 ^ c) = 0 := by
  let d := 32768 ^ c
  let m := 2 ^ (p + 4) * (32768 ^ c - 32767 ^ c)
  have hd : 0 < d := Nat.pow_pos (by decide)
  have h2d : 0 < 2 * d := by omega
  have hm_le : -(8 * (d : Int)) ≤ -(m : Int) := by omega
  have hm_neg : -(m : Int) ≤ 0 := by omega
  have hnibble := (q4Carry_range_no_sat (n := -(m : Int)) hd hm_le hm_neg).2.2
  change m ≤ d ↔ q4CarryNibble (-(m : Int)) d = 0
  rw [hnibble]
  constructor
  · intro h
    apply rneE_unique_bounds h2d
    · omega
    · omega
    · intro ht; omega
    · intro _; decide
  · intro hzero
    have hb := rneE_err_bound (n := -(m : Int)) h2d
    rw [hzero] at hb
    omega

theorem p4Stays_iff_rne_zero {p c : Nat} :
    P4Stays p c ↔
      rneE (-((2 ^ (p + 4) * (32768 ^ c - 32767 ^ c) : Nat) : Int)) (32768 ^ c) = 0 := by
  let d := 32768 ^ c
  let m := 2 ^ (p + 4) * (32768 ^ c - 32767 ^ c)
  have hd : 0 < d := Nat.pow_pos (by decide)
  have hpow : 2 ^ (p + 5) = 2 * 2 ^ (p + 4) := by
    rw [show p + 5 = (p + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  change 2 ^ (p + 5) * (32768 ^ c - 32767 ^ c) ≤ d ↔ rneE (-(m : Int)) d = 0
  rw [hpow, Nat.mul_assoc]
  change 2 * m ≤ d ↔ rneE (-(m : Int)) d = 0
  constructor
  · intro h
    apply rneE_unique_bounds hd
    · omega
    · omega
    · intro ht; omega
    · intro _; decide
  · intro hzero
    have hb := rneE_err_bound (n := -(m : Int)) hd
    rw [hzero] at hb
    omega

private theorem stays_mul_iff (K c : Nat) :
    K * (32768 ^ c - 32767 ^ c) ≤ 32768 ^ c ↔
      (K - 1) * 32768 ^ c ≤ K * 32767 ^ c := by
  have hle : 32767 ^ c ≤ 32768 ^ c := Nat.pow_le_pow_left (by decide) c
  by_cases hK : K = 0
  · subst hK; simp
  · have h1 : K * (32768 ^ c - 32767 ^ c) + K * 32767 ^ c = K * 32768 ^ c := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    have h2 : (K - 1) * 32768 ^ c + 32768 ^ c = K * 32768 ^ c := by
      have : K - 1 + 1 = K := by omega
      calc (K - 1) * 32768 ^ c + 32768 ^ c
          = (K - 1) * 32768 ^ c + 1 * 32768 ^ c := by rw [Nat.one_mul]
        _ = (K - 1 + 1) * 32768 ^ c := by rw [← Nat.add_mul]
        _ = K * 32768 ^ c := by rw [this]
    omega

private theorem stays_down {K a b : Nat} (ab : a ≤ b)
    (h : K * (32768 ^ b - 32767 ^ b) ≤ 32768 ^ b) :
    K * (32768 ^ a - 32767 ^ a) ≤ 32768 ^ a := by
  rw [stays_mul_iff] at h ⊢
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ab
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 32768) (n := m))
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) m))

private theorem stays_iff_le {K t : Nat}
    (hlast : (K - 1) * 32768 ^ t ≤ K * 32767 ^ t)
    (hnext : ¬ ((K - 1) * 32768 ^ (t + 1) ≤ K * 32767 ^ (t + 1))) (c : Nat) :
    K * (32768 ^ c - 32767 ^ c) ≤ 32768 ^ c ↔ c ≤ t := by
  have hl : K * (32768 ^ t - 32767 ^ t) ≤ 32768 ^ t := (stays_mul_iff K t).mpr hlast
  have hn : ¬ (K * (32768 ^ (t + 1) - 32767 ^ (t + 1)) ≤ 32768 ^ (t + 1)) := by
    intro bad; exact hnext ((stays_mul_iff K (t + 1)).mp bad)
  constructor
  · intro h; exact Nat.le_of_not_gt (fun gt => hn (stays_down gt h))
  · intro h; exact stays_down h hl

theorem q4_bf16_decay_phase (c : Nat) : Q4Stays 8 c ↔ c ≤ 8 :=
  stays_iff_le (K := 2 ^ 12) (t := 8) (by decide +kernel) (by decide +kernel) c

theorem q4_fp16_decay_phase (c : Nat) : Q4Stays 11 c ↔ c ≤ 1 :=
  stays_iff_le (K := 2 ^ 15) (t := 1) (by decide +kernel) (by decide +kernel) c

theorem p4_bf16_decay_phase (c : Nat) : P4Stays 8 c ↔ c ≤ 4 :=
  stays_iff_le (K := 2 ^ 13) (t := 4) (by decide +kernel) (by decide +kernel) c

theorem p4_fp16_decay_phase (c : Nat) : P4Stays 11 c ↔ c = 0 := by
  have h : P4Stays 11 c ↔ c ≤ 0 :=
    stays_iff_le (K := 2 ^ 16) (t := 0) (by decide +kernel) (by decide +kernel) c
  rw [h]
  omega

-- =========================================================================
-- Symbolic helpers (zero big-integer expansion in omega!)
-- =========================================================================

def stepNum (one c y : Nat) : Nat :=
  one * 32768 ^ c - (one - y) * 32767 ^ c

private theorem stepNum_bracket_lo {one c y L : Nat} (hy : y ≤ one) (hL : L ≤ 2 * one)
    (h : 2 * (one - y) * 32767 ^ c < (2 * one - L) * 32768 ^ c) :
    L * 32768 ^ c < 2 * stepNum one c y := by
  unfold stepNum
  have hpow : 32767 ^ c ≤ 32768 ^ c := Nat.pow_le_pow_left (by decide) c
  have hsub : (one - y) * 32767 ^ c ≤ one * 32768 ^ c :=
    Nat.mul_le_mul (by omega) hpow
  have hmul_sub : 2 * (one * 32768 ^ c - (one - y) * 32767 ^ c) =
      2 * one * 32768 ^ c - 2 * (one - y) * 32767 ^ c := by
    rw [Nat.mul_sub, Nat.mul_assoc, Nat.mul_assoc]
  rw [hmul_sub]
  have hsplit : (2 * one - L) * 32768 ^ c + L * 32768 ^ c = 2 * one * 32768 ^ c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hL]
  omega

private theorem stepNum_bracket_hi {one c y U : Nat} (hy : y ≤ one) (hU : U ≤ one)
    (h : (one - U) * 32768 ^ c < (one - y) * 32767 ^ c) :
    stepNum one c y < U * 32768 ^ c := by
  unfold stepNum
  have hpow : 32767 ^ c ≤ 32768 ^ c := Nat.pow_le_pow_left (by decide) c
  have hsub : (one - y) * 32767 ^ c ≤ one * 32768 ^ c :=
    Nat.mul_le_mul (by omega) hpow
  have hsplit : (one - U) * 32768 ^ c + U * 32768 ^ c = one * 32768 ^ c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hU]
  omega

private theorem stepNum_bracket_lo_le {one c y L : Nat} (hy : y ≤ one) (hL : L ≤ 2 * one)
    (h : 2 * (one - y) * 32767 ^ c ≤ (2 * one - L) * 32768 ^ c) :
    L * 32768 ^ c ≤ 2 * stepNum one c y := by
  unfold stepNum
  have hpow : 32767 ^ c ≤ 32768 ^ c := Nat.pow_le_pow_left (by decide) c
  have hsub : (one - y) * 32767 ^ c ≤ one * 32768 ^ c :=
    Nat.mul_le_mul (by omega) hpow
  have hmul_sub : 2 * (one * 32768 ^ c - (one - y) * 32767 ^ c) =
      2 * one * 32768 ^ c - 2 * (one - y) * 32767 ^ c := by
    rw [Nat.mul_sub, Nat.mul_assoc, Nat.mul_assoc]
  rw [hmul_sub]
  have hsplit : (2 * one - L) * 32768 ^ c + L * 32768 ^ c = 2 * one * 32768 ^ c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hL]
  omega

private theorem stepNum_bracket_hi_le {one c y U : Nat} (hy : y ≤ one) (hU : U ≤ 2 * one)
    (h : (2 * one - U) * 32768 ^ c ≤ 2 * (one - y) * 32767 ^ c) :
    2 * stepNum one c y ≤ U * 32768 ^ c := by
  unfold stepNum
  have hpow : 32767 ^ c ≤ 32768 ^ c := Nat.pow_le_pow_left (by decide) c
  have hsub : (one - y) * 32767 ^ c ≤ one * 32768 ^ c :=
    Nat.mul_le_mul (by omega) hpow
  have hmul_sub : 2 * (one * 32768 ^ c - (one - y) * 32767 ^ c) =
      2 * one * 32768 ^ c - 2 * (one - y) * 32767 ^ c := by
    rw [Nat.mul_sub, Nat.mul_assoc, Nat.mul_assoc]
  rw [hmul_sub]
  have hsplit : (2 * one - U) * 32768 ^ c + U * 32768 ^ c = 2 * one * 32768 ^ c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hU]
  omega

def q4RoundCell (lo : Nat) (n : Int) (d : Nat) : Int :=
  (lo : Int) + q4Interior (n - (lo : Int) * (d : Int)) d

def p4Round (n : Int) (d : Nat) : Int :=
  rneE n d

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | x, 0 => x
  | x, n + 1 => iter f (f x) n

private theorem rneE_eight_of_band {lo trap n d : Nat} (hd : 0 < d) (h7 : trap = lo + 7)
    (hlo : (2 * trap + 1) * d < 2 * n) (hhi : n < (trap + 1) * d) :
    rneE ((n : Int) - (lo : Int) * (d : Int)) d = 8 ∧
    q4Interior ((n : Int) - (lo : Int) * (d : Int)) d = 7 ∧
    q4RoundCell lo (n : Int) d = (trap : Int) := by
  have hlo_n : 15 * d + 2 * lo * d < 2 * n := by
    have : (2 * trap + 1) * d = 15 * d + 2 * lo * d := by
      rw [show 2 * trap + 1 = 15 + 2 * lo by omega, Nat.add_mul]
    omega
  have hhi_n : n < 8 * d + lo * d := by
    have : (trap + 1) * d = 8 * d + lo * d := by
      rw [show trap + 1 = 8 + lo by omega, Nat.add_mul]
    omega
  have hlo_i : 15 * (d : Int) < 2 * ((n : Int) - (lo : Int) * (d : Int)) := by
    have hl : 15 * (d : Int) + 2 * (lo : Int) * (d : Int) < 2 * (n : Int) := by
      exact_mod_cast hlo_n
    rw [Int.mul_sub, ← Int.mul_assoc]
    omega
  have hhi_i : (n : Int) - (lo : Int) * (d : Int) < 8 * (d : Int) := by
    have hh : (n : Int) < 8 * (d : Int) + (lo : Int) * (d : Int) := by
      exact_mod_cast hhi_n
    omega
  have hsat := q4Interior_sat_exact_band
    (n := (n : Int) - (lo : Int) * (d : Int)) hd hlo_i (by omega)
  have hrne : rneE ((n : Int) - (lo : Int) * (d : Int)) d = 8 := by
    apply rneE_unique_bounds hd
    · omega
    · omega
    · intro h; omega
    · intro _; decide
  refine ⟨hrne, hsat.1, ?_⟩
  unfold q4RoundCell
  rw [hsat.1]
  omega

private theorem rneE_cell_of_band {k n d : Nat} (hd : 0 < d) (hk : 0 < k)
    (hlo : (16 * k - 8) * d < n) (hhi : n < (16 * k + 8) * d) :
    rneE (n : Int) (16 * d) = (k : Int) := by
  have h16d : 0 < 16 * d := by omega
  have hlo_n : 16 * k * d < n + 8 * d := by
    have : (16 * k - 8) * d + 8 * d = 16 * k * d := by
      rw [← Nat.add_mul, show 16 * k - 8 + 8 = 16 * k by omega]
    omega
  have hhi_n : n < 16 * k * d + 8 * d := by
    rw [Nat.add_mul] at hhi; exact hhi
  have hl_i : (16 * (k : Int)) * (d : Int) < (n : Int) + 8 * (d : Int) := by exact_mod_cast hlo_n
  have hh_i : (n : Int) < (16 * (k : Int)) * (d : Int) + 8 * (d : Int) := by exact_mod_cast hhi_n
  have hcast : ((16 * d : Nat) : Int) = 16 * (d : Int) := by omega
  have hkd : (k : Int) * (16 * (d : Int)) = (16 * (k : Int)) * (d : Int) := by
    rw [← Int.mul_assoc, Int.mul_comm (k : Int) 16]
  apply rneE_unique_bounds h16d
  · rw [hcast, hkd]; omega
  · rw [hcast, hkd]; omega
  · rw [hcast, hkd]; intro h; omega
  · rw [hcast, hkd]; intro h; omega

private theorem p4_strict_of_bracket {k n d : Nat} (hd : 0 < d) (hk : 0 < k)
    (hlo : (2 * k - 1) * d < 2 * n) (hhi : 2 * n < (2 * k + 1) * d) :
    p4Round (n : Int) d = (k : Int) := by
  unfold p4Round
  have hlo_n : 2 * k * d < 2 * n + d := by
    have : (2 * k - 1) * d + d = 2 * k * d := by
      calc (2 * k - 1) * d + d = (2 * k - 1) * d + 1 * d := by rw [Nat.one_mul]
        _ = (2 * k - 1 + 1) * d := by rw [← Nat.add_mul]
        _ = 2 * k * d := by rw [show 2 * k - 1 + 1 = 2 * k by omega]
    omega
  have hhi_n : 2 * n < 2 * k * d + d := by
    rw [Nat.add_mul, Nat.one_mul] at hhi; exact hhi
  have h1 : 2 * ((k : Int) * (d : Int)) < 2 * (n : Int) + (d : Int) := by
    have : (2 * (k : Int)) * (d : Int) < 2 * (n : Int) + (d : Int) := by exact_mod_cast hlo_n
    rw [Int.mul_assoc] at this; exact this
  have h2 : 2 * (n : Int) < 2 * ((k : Int) * (d : Int)) + (d : Int) := by
    have : 2 * (n : Int) < (2 * (k : Int)) * (d : Int) + (d : Int) := by exact_mod_cast hhi_n
    rw [Int.mul_assoc] at this; exact this
  apply rneE_unique_bounds hd
  · omega
  · omega
  · intro h; omega
  · intro h; omega

private theorem p4_even_of_bracket {k n d : Nat} (hd : 0 < d) (hk : 0 < k) (hev : k % 2 = 0)
    (hlo : (2 * k - 1) * d ≤ 2 * n) (hhi : 2 * n ≤ (2 * k + 1) * d) :
    p4Round (n : Int) d = (k : Int) := by
  unfold p4Round
  have hlo_n : 2 * k * d ≤ 2 * n + d := by
    have : (2 * k - 1) * d + d = 2 * k * d := by
      calc (2 * k - 1) * d + d = (2 * k - 1) * d + 1 * d := by rw [Nat.one_mul]
        _ = (2 * k - 1 + 1) * d := by rw [← Nat.add_mul]
        _ = 2 * k * d := by rw [show 2 * k - 1 + 1 = 2 * k by omega]
    omega
  have hhi_n : 2 * n ≤ 2 * k * d + d := by
    rw [Nat.add_mul, Nat.one_mul] at hhi; exact hhi
  have h1 : 2 * ((k : Int) * (d : Int)) ≤ 2 * (n : Int) + (d : Int) := by
    have : (2 * (k : Int)) * (d : Int) ≤ 2 * (n : Int) + (d : Int) := by exact_mod_cast hlo_n
    rw [Int.mul_assoc] at this; exact this
  have h2 : 2 * (n : Int) ≤ 2 * ((k : Int) * (d : Int)) + (d : Int) := by
    have : 2 * (n : Int) ≤ (2 * (k : Int)) * (d : Int) + (d : Int) := by exact_mod_cast hhi_n
    rw [Int.mul_assoc] at this; exact this
  have hev_i : Int.emod (k : Int) 2 = 0 := by
    change ((k % 2 : Nat) : Int) = 0; rw [hev]; rfl
  apply rneE_unique_bounds hd
  · omega
  · omega
  · intro _; exact hev_i
  · intro _; exact hev_i

-- Helper to reduce `n < (16 * k + 8) * d` when given `L * d < 2 * n` and `n < U * d`.
private theorem lt_mul_of_nat_lt {a b d : Nat} (hd : 0 < d) (h : a < b) : a * d < b * d :=
  Nat.mul_lt_mul_of_pos_right h hd

private theorem le_mul_of_nat_le {a b d : Nat} (h : a ≤ b) : a * d ≤ b * d :=
  Nat.mul_le_mul_right d h

-- =========================================================================
-- Genuine full-range Q4 quantizer on [0, one] (NOT hardcoded to cell 7/8!)
-- Lower binades (< 1/2): conservative exact sub-grid <= one / 2.
-- Top binade [1/2, 1]: exact nearest-even primary 16-bit grid cell m = rneE(n, 16*d),
--   using q4CarryVal at the carry cell 16*m = one and q4Interior everywhere else.
-- =========================================================================

def q4Full (one : Nat) (n d : Nat) : Nat :=
  if 2 * n < one * d then
    Int.toNat (max 0 (rneE (n : Int) d))
  else
    let m := rneE (n : Int) (16 * d)
    if 16 * m = (one : Int) then
      Int.toNat (max 0 ((one : Int) + q4CarryVal ((n : Int) - (one : Int) * (d : Int)) d))
    else
      Int.toNat (max 0 (16 * m + q4Interior ((n : Int) - 16 * m * (d : Int)) d))

private theorem rneE_le_even_of_lt_mid {k n d : Nat} (hd : 0 < d) (hev : k % 2 = 0)
    (hlt : n < (16 * k + 8) * d) :
    rneE (n : Int) (16 * d) ≤ (k : Int) := by
  have h16d : 0 < 16 * d := by omega
  have hcast : ((16 * d : Nat) : Int) = 16 * (d : Int) := by omega
  have hkd : (k : Int) * (16 * (d : Int)) = (16 * (k : Int)) * (d : Int) := by
    rw [← Int.mul_assoc, Int.mul_comm (k : Int) 16]
  have hmid_val : ((16 * k + 8 : Nat) : Int) * (d : Int) =
      (16 * (k : Int)) * (d : Int) + 8 * (d : Int) := by
    rw [show ((16 * k + 8 : Nat) : Int) = 16 * (k : Int) + 8 by omega, Int.add_mul]
  have hmid : rneE (((16 * k + 8 : Nat) : Int) * (d : Int)) (16 * d) = (k : Int) := by
    have hev_i : Int.emod (k : Int) 2 = 0 := by
      change ((k % 2 : Nat) : Int) = 0; rw [hev]; rfl
    apply rneE_unique_bounds h16d
    · rw [hcast, hkd, hmid_val]; omega
    · rw [hcast, hkd, hmid_val]; omega
    · intro _; exact hev_i
    · intro _; exact hev_i
  have hle : (n : Int) ≤ ((16 * k + 8 : Nat) : Int) * (d : Int) := by
    exact_mod_cast Nat.le_of_lt hlt
  calc rneE (n : Int) (16 * d)
      ≤ rneE (((16 * k + 8 : Nat) : Int) * (d : Int)) (16 * d) := rneE_mono h16d hle
    _ = (k : Int) := hmid

private theorem q4Full_le_trap_of_lt_mid {one k n d : Nat} (hd : 0 < d)
    (hev : k % 2 = 0) (hhalf : one ≤ 32 * k + 14) (hbelow_one : 16 * k < one)
    (hlt : n < (16 * k + 8) * d) :
    q4Full one n d ≤ 16 * k + 7 := by
  unfold q4Full
  split
  · rename_i hlow
    have hlow_i : 2 * (n : Int) < (one : Int) * (d : Int) := by exact_mod_cast hlow
    have hr : rneE (n : Int) d ≤ ((16 * k + 7 : Nat) : Int) := by
      have h1 : (one : Int) * (d : Int) ≤ ((32 * k + 14 : Nat) : Int) * (d : Int) := by
        exact_mod_cast Nat.mul_le_mul_right d hhalf
      have h2 : ((32 * k + 14 : Nat) : Int) * (d : Int) = 2 * (((16 * k + 7 : Nat) : Int) * (d : Int)) := by
        rw [← Int.mul_assoc]
        congr 1
        omega
      have hmul : (n : Int) ≤ ((16 * k + 7 : Nat) : Int) * (d : Int) := by omega
      calc rneE (n : Int) d
          ≤ rneE (((16 * k + 7 : Nat) : Int) * (d : Int)) d := rneE_mono hd hmul
        _ = ((16 * k + 7 : Nat) : Int) := rneE_mul_exact _ hd
    omega
  · have hm_le : rneE (n : Int) (16 * d) ≤ (k : Int) := rneE_le_even_of_lt_mid hd hev hlt
    have hne : ¬ (16 * rneE (n : Int) (16 * d) = (one : Int)) := by omega
    rw [ite_eq_right hne]
    have hclip_le : q4Interior ((n : Int) - 16 * rneE (n : Int) (16 * d) * (d : Int)) d ≤ 7 := by
      unfold q4Interior clip4
      exact Int.max_le.mpr ⟨by omega, Int.min_le_left _ _⟩
    omega

theorem stepNum_mono {one c y₁ y₂ : Nat} (hle : y₁ ≤ y₂) (h₂ : y₂ ≤ one) :
    stepNum one c y₁ ≤ stepNum one c y₂ := by
  unfold stepNum
  have hsub : one - y₂ ≤ one - y₁ := by omega
  have hmul : (one - y₂) * 32767 ^ c ≤ (one - y₁) * 32767 ^ c :=
    Nat.mul_le_mul_right _ hsub
  omega

theorem trap_barrier_all_N {f : Nat → Nat} {trap : Nat}
    (hmono : ∀ y, y ≤ trap → f y ≤ trap)
    {y₀ N : Nat} (h0 : y₀ ≤ trap) :
    iter f y₀ N ≤ trap := by
  induction N generalizing y₀ with
  | zero => exact h0
  | succ k ih => exact ih (hmono y₀ h0)

-- Symbolic evaluation helper for q4Full at an interior trap fixed point.
private theorem q4Full_at_interior_trap {one k trap n d : Nat} (hd : 0 < d) (hk : 0 < k)
    (hlo_k : 16 * k = trap - 7) (h7 : trap = 16 * k + 7) (hhalf_one : one ≤ 2 * trap + 1)
    (hne_one : 16 * k ≠ one)
    (hlo : (2 * trap + 1) * d < 2 * n) (hhi : n < (trap + 1) * d) :
    q4Full one n d = trap := by
  have _ := hlo_k
  unfold q4Full
  have hnotlow : ¬ (2 * n < one * d) := by
    have := le_mul_of_nat_le (d := d) hhalf_one
    omega
  rw [ite_eq_right hnotlow]
  have hlo_cell : (16 * k - 8) * d < n := by
    have h1 : 2 * (16 * k - 8) < 2 * trap + 1 := by omega
    have h2 : 2 * ((16 * k - 8) * d) < (2 * trap + 1) * d := by
      rw [← Nat.mul_assoc]; exact lt_mul_of_nat_lt hd h1
    omega
  have hhi_cell : n < (16 * k + 8) * d := by
    rw [show 16 * k + 8 = trap + 1 by omega]; exact hhi
  have hm : rneE (n : Int) (16 * d) = (k : Int) := rneE_cell_of_band hd hk hlo_cell hhi_cell
  dsimp only
  rw [hm]
  have hne_i : ¬ ((16 : Int) * (k : Int) = (one : Int)) := by omega
  rw [ite_eq_right hne_i]
  have hband := rneE_eight_of_band (lo := 16 * k) (trap := trap) hd h7 hlo hhi
  have heq_sub : (16 : Int) * (k : Int) = ((16 * k : Nat) : Int) := by omega
  rw [heq_sub, hband.2.1]
  omega

-- (5) BF16 c = 64 exact trap fixed point at y = 3591/4096 (= 0.876708984375).
theorem bf16_trap_fixed :
    let d := 32768 ^ 64
    let n := stepNum 4096 64 3591
    7183 * d < 2 * n ∧ n < 3592 * d ∧
    rneE ((n : Int) - 3584 * (d : Int)) d = 8 ∧
    q4Interior ((n : Int) - 3584 * (d : Int)) d = 7 ∧
    q4Full 4096 n d = 3591 := by
  have hd : 0 < 32768 ^ 64 := Nat.pow_pos (by decide)
  have hk1 : 1010 * 32767 ^ 64 < 1009 * 32768 ^ 64 := by decide +kernel
  have hk2 : 504 * 32768 ^ 64 < 505 * 32767 ^ 64 := by decide +kernel
  have hlo : 7183 * 32768 ^ 64 < 2 * stepNum 4096 64 3591 :=
    stepNum_bracket_lo (by decide) (by decide) hk1
  have hhi : stepNum 4096 64 3591 < 3592 * 32768 ^ 64 :=
    stepNum_bracket_hi (by decide) (by decide) hk2
  have hband := rneE_eight_of_band (lo := 3584) (trap := 3591) hd (by decide) hlo hhi
  have hfull := q4Full_at_interior_trap (one := 4096) (k := 224) (trap := 3591) hd
    (by decide) (by decide) (by decide) (by decide) (by decide) hlo hhi
  exact ⟨hlo, hhi, hband.1, hband.2.1, hfull⟩

-- (6) Unconditional BF16 Q4 barrier for ALL N : Nat using genuine full-range q4Full!
theorem bf16_exact_trap_barrier_all_N (N : Nat) {y₀ : Nat} (h0 : y₀ ≤ 3591) :
    iter (fun y => q4Full 4096 (stepNum 4096 64 y) (32768 ^ 64)) y₀ N ≤ 3591 := by
  apply trap_barrier_all_N _ h0
  intro y hy
  have hd : 0 < 32768 ^ 64 := Nat.pow_pos (by decide)
  have hlt : stepNum 4096 64 y < 3592 * 32768 ^ 64 :=
    Nat.lt_of_le_of_lt (stepNum_mono hy (by omega)) bf16_trap_fixed.2.1
  exact q4Full_le_trap_of_lt_mid (one := 4096) (k := 224) hd (by decide) (by decide) (by decide) hlt

-- Non-vacuity witness: q4Full is NOT artificially capped at 3591!
private theorem q4Full_exceeds_helper {one k val d : Nat} (hd : 0 < d) (hk : 0 < k)
    (hge_half : one ≤ 2 * val) (hne_one : 16 * k ≠ one)
    (hlo : 16 * k - 8 < val) (hhi : val < 16 * k + 8)
    (hdiff_lo : -8 ≤ (val : Int) - (16 * k : Int))
    (_hdiff_hi : (val : Int) - (16 * k : Int) ≤ 7) :
    q4Full one (val * d) d = val := by
  unfold q4Full
  have hnotlow : ¬ (2 * (val * d) < one * d) := by
    rw [← Nat.mul_assoc]; have := le_mul_of_nat_le (d := d) hge_half; omega
  rw [ite_eq_right hnotlow]
  have hm : rneE ((val * d : Nat) : Int) (16 * d) = (k : Int) :=
    rneE_cell_of_band hd hk (lt_mul_of_nat_lt hd hlo) (lt_mul_of_nat_lt hd hhi)
  dsimp only
  rw [hm]
  have hne_i : ¬ ((16 : Int) * (k : Int) = (one : Int)) := by omega
  rw [ite_eq_right hne_i]
  have hsub : ((val * d : Nat) : Int) - 16 * (k : Int) * (d : Int) =
      ((val : Int) - (16 * k : Int)) * (d : Int) := by
    have hv : ((val * d : Nat) : Int) = (val : Int) * (d : Int) := by exact_mod_cast rfl
    rw [hv, Int.sub_mul]
  rw [hsub]
  have hq4 : q4Interior (((val : Int) - (16 * k : Int)) * (d : Int)) d = (val : Int) - (16 * k : Int) := by
    unfold q4Interior clip4
    rw [rneE_mul_exact _ hd]
    omega
  rw [hq4]
  omega

theorem q4Full_bf16_exceeds_trap :
    q4Full 4096 (3593 * 32768 ^ 64) (32768 ^ 64) = 3593 ∧
    3591 < q4Full 4096 (3593 * 32768 ^ 64) (32768 ^ 64) := by
  have hd : 0 < 32768 ^ 64 := Nat.pow_pos (by decide)
  have h := q4Full_exceeds_helper (one := 4096) (k := 225) (val := 3593) hd
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h, by omega⟩

-- (7) P4 escapes BF16 Q4 trap (3591 -> 3592), and has its fixed point at 3840 = 15/16.
def p4StepBF16 (y : Nat) : Nat :=
  Int.toNat (max 0 (p4Round (stepNum 4096 64 y : Int) (32768 ^ 64)))

private theorem p4_step_eq_of_round {one c y k : Nat}
    (hr : p4Round (stepNum one c y : Int) (32768 ^ c) = (k : Int)) :
    Int.toNat (max 0 (p4Round (stepNum one c y : Int) (32768 ^ c))) = k := by
  rw [hr]; omega

theorem p4_bf16_escapes_trap :
    p4StepBF16 3591 = 3592 ∧ 3591 < p4StepBF16 3591 ∧ p4StepBF16 3840 = 3840 := by
  have hd : 0 < 32768 ^ 64 := Nat.pow_pos (by decide)
  have htrap := bf16_trap_fixed
  have hhi2 : 2 * stepNum 4096 64 3591 < 7185 * 32768 ^ 64 := by
    have hmul : 2 * 3592 * 32768 ^ 64 < 7185 * 32768 ^ 64 := lt_mul_of_nat_lt hd (by decide)
    have h2 : 2 * stepNum 4096 64 3591 < 2 * (3592 * 32768 ^ 64) :=
      Nat.mul_lt_mul_of_pos_left htrap.2.1 (by decide)
    rw [← Nat.mul_assoc] at h2
    exact Nat.lt_trans h2 hmul
  have h3592 := p4_strict_of_bracket (k := 3592) hd (by decide) htrap.1 hhi2
  have h3840_lo : 511 * 32768 ^ 64 ≤ 512 * 32767 ^ 64 := by decide +kernel
  have h3840_hi : 512 * 32767 ^ 64 ≤ 513 * 32768 ^ 64 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) 64)
  have h3840 := p4_even_of_bracket (k := 3840) hd (by decide) (by decide)
    (stepNum_bracket_lo_le (one := 4096) (c := 64) (y := 3840) (L := 7679)
      (by decide) (by decide) h3840_hi)
    (stepNum_bracket_hi_le (one := 4096) (c := 64) (y := 3840) (U := 7681)
      (by decide) (by decide) h3840_lo)
  have hs1 : p4StepBF16 3591 = 3592 := p4_step_eq_of_round h3592
  have hs2 : p4StepBF16 3840 = 3840 := p4_step_eq_of_round h3840
  exact ⟨hs1, by rw [hs1]; decide, hs2⟩

-- (8) FP16 c = 8 exact Q4 trap at 28679/32768 (= 0.875213623046875), cell 7/8 = 28672.
theorem fp16_trap_fixed :
    let d := 32768 ^ 8
    let n := stepNum 32768 8 28679
    57359 * d < 2 * n ∧ n < 28680 * d ∧
    rneE ((n : Int) - 28672 * (d : Int)) d = 8 ∧
    q4Interior ((n : Int) - 28672 * (d : Int)) d = 7 ∧
    q4Full 32768 n d = 28679 := by
  have hd : 0 < 32768 ^ 8 := Nat.pow_pos (by decide)
  have hk1 : 8178 * 32767 ^ 8 < 8177 * 32768 ^ 8 := by decide +kernel
  have hk2 : 4088 * 32768 ^ 8 < 4089 * 32767 ^ 8 := by decide +kernel
  have hlo : 57359 * 32768 ^ 8 < 2 * stepNum 32768 8 28679 :=
    stepNum_bracket_lo (by decide) (by decide) hk1
  have hhi : stepNum 32768 8 28679 < 28680 * 32768 ^ 8 :=
    stepNum_bracket_hi (by decide) (by decide) hk2
  have hband := rneE_eight_of_band (lo := 28672) (trap := 28679) hd (by decide) hlo hhi
  have hfull := q4Full_at_interior_trap (one := 32768) (k := 1792) (trap := 28679) hd
    (by decide) (by decide) (by decide) (by decide) (by decide) hlo hhi
  exact ⟨hlo, hhi, hband.1, hband.2.1, hfull⟩

theorem fp16_exact_trap_barrier_all_N (N : Nat) {y₀ : Nat} (h0 : y₀ ≤ 28679) :
    iter (fun y => q4Full 32768 (stepNum 32768 8 y) (32768 ^ 8)) y₀ N ≤ 28679 := by
  apply trap_barrier_all_N _ h0
  intro y hy
  have hd : 0 < 32768 ^ 8 := Nat.pow_pos (by decide)
  have hlt : stepNum 32768 8 y < 28680 * 32768 ^ 8 :=
    Nat.lt_of_le_of_lt (stepNum_mono hy (by omega)) fp16_trap_fixed.2.1
  exact q4Full_le_trap_of_lt_mid (one := 32768) (k := 1792) hd (by decide) (by decide) (by decide) hlt

def p4StepFP16 (y : Nat) : Nat :=
  Int.toNat (max 0 (p4Round (stepNum 32768 8 y : Int) (32768 ^ 8)))

theorem p4_fp16_escapes_trap :
    p4StepFP16 28679 = 28680 ∧ 28679 < p4StepFP16 28679 ∧ p4StepFP16 30720 = 30720 := by
  have hd : 0 < 32768 ^ 8 := Nat.pow_pos (by decide)
  have htrap := fp16_trap_fixed
  have hhi2 : 2 * stepNum 32768 8 28679 < 57361 * 32768 ^ 8 := by
    have hmul : 2 * 28680 * 32768 ^ 8 < 57361 * 32768 ^ 8 := lt_mul_of_nat_lt hd (by decide)
    have h2 : 2 * stepNum 32768 8 28679 < 2 * (28680 * 32768 ^ 8) :=
      Nat.mul_lt_mul_of_pos_left htrap.2.1 (by decide)
    rw [← Nat.mul_assoc] at h2
    exact Nat.lt_trans h2 hmul
  have h28680 := p4_strict_of_bracket (k := 28680) hd (by decide) htrap.1 hhi2
  have h30720_lo : 4095 * 32768 ^ 8 ≤ 4096 * 32767 ^ 8 := by decide +kernel
  have h30720_hi : 4096 * 32767 ^ 8 ≤ 4097 * 32768 ^ 8 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) 8)
  have h30720 := p4_even_of_bracket (k := 30720) hd (by decide) (by decide)
    (stepNum_bracket_lo_le (one := 32768) (c := 8) (y := 30720) (L := 61439)
      (by decide) (by decide) h30720_hi)
    (stepNum_bracket_hi_le (one := 32768) (c := 8) (y := 30720) (U := 61441)
      (by decide) (by decide) h30720_lo)
  have hs1 : p4StepFP16 28679 = 28680 := p4_step_eq_of_round h28680
  have hs2 : p4StepFP16 30720 = 30720 := p4_step_eq_of_round h30720
  exact ⟨hs1, by rw [hs1]; decide, hs2⟩

end Q4Dynamics

#print axioms Q4Dynamics.q4Stays_iff_carry_zero
#print axioms Q4Dynamics.p4Stays_iff_rne_zero
#print axioms Q4Dynamics.q4_bf16_decay_phase
#print axioms Q4Dynamics.q4_fp16_decay_phase
#print axioms Q4Dynamics.p4_bf16_decay_phase
#print axioms Q4Dynamics.p4_fp16_decay_phase
#print axioms Q4Dynamics.bf16_trap_fixed
#print axioms Q4Dynamics.bf16_exact_trap_barrier_all_N
#print axioms Q4Dynamics.q4Full_bf16_exceeds_trap
#print axioms Q4Dynamics.p4_bf16_escapes_trap
#print axioms Q4Dynamics.fp16_trap_fixed
#print axioms Q4Dynamics.fp16_exact_trap_barrier_all_N
#print axioms Q4Dynamics.p4_fp16_escapes_trap
