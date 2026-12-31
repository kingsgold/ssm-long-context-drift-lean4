import Init

namespace Cell

-- x is twice the unrounded fine coordinate times d.
-- Ties for the fine lattice go to an even integer.
def Nearest (x d y : Nat) : Prop :=
  x ≤ 2*(y*d)+d ∧ 2*(y*d) ≤ x+d ∧
    (x = 2*(y*d)+d ∨ 2*(y*d) = x+d → y%2 = 0)

-- An even fine-grid point k at a coarse midpoint absorbs BOTH endpoints.
theorem sides {x d y k : Nat} (pos : 0<d) (even : k%2=0) (hn : Nearest x d y) :
    (y < k ↔ x+d < 2*(k*d)) ∧ (k < y ↔ 2*(k*d)+d < x) := by
  obtain ⟨lo,hi,tie⟩ := hn
  have left : y < k → x+d < 2*(k*d) := by
    intro h
    have le := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at le
    by_cases adj : y+1=k
    · have ne : x ≠ 2*(y*d)+d := by
        intro bad
        have := tie (Or.inl bad)
        omega
      omega
    · have gt := Nat.mul_lt_mul_of_pos_right (show y+1<k by omega) pos
      rw [Nat.succ_mul] at gt
      omega
  have right : k < y → 2*(k*d)+d < x := by
    intro h
    have le := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at le
    by_cases adj : k+1=y
    · have ne : 2*(y*d) ≠ x+d := by
        intro bad
        have := tie (Or.inr bad)
        omega
      omega
    · have gt := Nat.mul_lt_mul_of_pos_right (show k+1<y by omega) pos
      rw [Nat.succ_mul] at gt
      omega
  refine ⟨⟨left,?_⟩,⟨right,?_⟩⟩
  · intro h
    exact Nat.lt_of_not_ge fun bad => by
      have le := Nat.mul_le_mul_right d bad
      omega
  · intro h
    exact Nat.lt_of_not_ge fun bad => by
      have le := Nat.mul_le_mul_right d bad
      omega

-- lowerEven says a coarse midpoint goes down, i.e. the upper m is odd.
def lower (lowerEven : Bool) (a b : Nat) := a < b ∨ (a=b ∧ lowerEven=true)

theorem double_iff {x d y k : Nat} (pos : 0<d) (even : k%2=0) (hn : Nearest x d y)
    (lowerEven : Bool) :
    (¬ (lower lowerEven x (2*(k*d)) ↔ lower lowerEven y k)) ↔
    ((lowerEven=true ∧ 2*(k*d)<x ∧ x≤2*(k*d)+d) ∨
     (lowerEven=false ∧ x<2*(k*d) ∧ 2*(k*d)≤x+d)) := by
  obtain ⟨l,r⟩ := sides pos even hn
  cases lowerEven <;> simp [lower] <;> omega

def mid (m : Nat) := 32768*(2*m-1)
def cut (stage : Bool) (m : Nat) :=
  if stage then (if m%2=1 then 2*mid m+1 else 2*mid m-1) else 2*mid m
def fire (stage : Bool) (m x d : Nat) := lower (decide (m%2=1)) x (cut stage m*d)

theorem direct (m x d : Nat) :
    fire false m x d ↔ lower (decide (m%2=1)) x (2*(mid m*d)) := by
  simp [fire,cut,Nat.mul_assoc]

theorem staged {m x d y : Nat} (hm : 0<m) (hd : 0<d) (h : Nearest x d y) :
    fire true m x d ↔ lower (decide (m%2=1)) y (mid m) := by
  have ev : mid m%2=0 := by unfold mid; omega
  obtain ⟨l,r⟩ := sides hd ev h
  by_cases odd : m%2=1
  · simp [fire,cut,odd,lower,Nat.add_mul,Nat.mul_assoc]
    omega
  · have hpos : 0 < 2*mid m := by unfold mid; omega
    have e : (2*mid m-1)*d + d = 2*(mid m*d) := by
      rw [← Nat.succ_mul, show (2*mid m-1).succ = 2*mid m by omega, Nat.mul_assoc]
    simp [fire,cut,odd,lower]
    omega

def priceCode : Nat :=
  90234380974657637696850123031683644663426649412162385021337720131543944019797875901412560143271918331843052493896090521421123802523992807763744457710751588510337559586881894700746979264428898437505426761853855603770967294651255145391995077684763733539594617771336449229252993337980548976454572515745920532801
def fee (b : Bool) (r : Nat) :=
  if b && (r==63) then 85 else priceCode / 256^r % 256

def lhs (m c : Nat) := (131072*m)*32767^c
def rhs (b : Bool) (m c : Nat) := cut b m*32768^c
def bracket (b : Bool) (r : Nat) : Bool :=
  let f := fee b r
  let m := 256-r
  decide (65 ≤ f) && decide (f ≤ 128) &&
    decide (rhs b m (f-1) < lhs m (f-1)) && decide (lhs m f < rhs b m f)
def localOK (r : Nat) : Bool :=
  bracket false r && bracket true r &&
  decide (fee true r ≤ fee false r) &&
  (if r=127 then (fee true r == 128) else decide (fee false r ≤ fee true (r+1)))

-- Constant-size certificate, two strict tests per price (not schedule enumeration).
def all (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => test n && all test n

theorem extract {test : Nat → Bool} {n i : Nat} (h : all test n=true) (hi : i<n) :
    test i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [all,Bool.and_eq_true] at h
    by_cases e : i=n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 4096 in
theorem prices : all localOK 128=true := by decide +kernel

theorem ok {r : Nat} (hr : r<128) :
    bracket false r=true ∧ bracket true r=true ∧ fee true r ≤ fee false r ∧
    (if r=127 then fee true r=128 else fee false r ≤ fee true (r+1)) := by
  have h := extract prices hr
  by_cases p : r=127 <;> simp [localOK,p,and_assoc] at h ⊢ <;> exact h

theorem up {b : Bool} {m c t : Nat} (h : lhs m c < rhs b m c) (le : c≤t) :
    lhs m t < rhs b m t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold lhs rhs at *
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc (cut b m)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k))
    (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide)))

theorem down {b : Bool} {m c t : Nat} (h : rhs b m t < lhs m t) (le : c≤t) :
    rhs b m c < lhs m c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold lhs rhs at *
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc (131072*m)] at h
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)))

theorem tariff {r : Nat} (hr : r<128) (b : Bool) (c : Nat) :
    fire b (256-r) (lhs (256-r) c) (32768^c) ↔ fee b r ≤ c := by
  have hb : bracket b r=true := by
    cases b
    · exact (ok hr).1
    · exact (ok hr).2.1
  simp only [bracket,Bool.and_eq_true,decide_eq_true_eq] at hb
  change lower _ _ (rhs b (256-r) c) ↔ _
  by_cases hit : fee b r ≤ c
  · exact ⟨fun _ => hit,fun _ => Or.inl (up hb.2 hit)⟩
  · have strict := down hb.1.2 (show c≤fee b r-1 by omega)
    unfold lower
    omega

theorem interlace {r : Nat} (h : r<127) : fee false r ≤ fee true (r+1) := by
  have p := (ok (show r<128 by omega)).2.2.2
  rw [ite_eq_right (by omega : r≠127)] at p
  exact p

theorem edge : fee false 127=128 ∧ fee true 127=128 := by decide +kernel
theorem alias : fee false 63=86 ∧ fee true 63=85 := by decide +kernel

theorem split {r : Nat} (hr : r<128) (c : Nat) :
    (fee true r ≤ c ∧ c < fee false r) ↔ r=63 ∧ c=85 := by
  by_cases e : r=63
  · subst r
    have := alias
    omega
  · have same : fee true r = fee false r := by simp [fee,e]
    omega

theorem fee_bounds {r : Nat} (hr : r<128) (b : Bool) : 65 ≤ fee b r ∧ fee b r ≤ 128 := by
  have hb : bracket b r=true := by
    cases b
    · exact (ok hr).1
    · exact (ok hr).2.1
  simp only [bracket,Bool.and_eq_true,decide_eq_true_eq] at hb
  exact hb.1.1

-- Top-row loss is strictly less than one downward gap. By scaling
-- it is less than one gap on every normal row.
theorem noSkip {m c : Nat} (hm : m≤256) (hc : c≤128) :
    m*(32768^c-32767^c) < 32768^c := by
  have start : 255*32768^128 < 256*32767^128 := by decide +kernel
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hc
  rw [hk,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc 256] at start
  have h : 255*32768^c < 256*32767^c :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le start
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)))
  have h1 := Nat.mul_le_mul_right (32768^c-32767^c) hm
  have h2 : 0 < 32768^c := Nat.pow_pos (by decide)
  omega

theorem floorHolds {c : Nat} (hc : c≤128) (b : Bool) :
    ¬ fire b 128 (lhs 128 c) (32768^c) := by
  have lt := down (b:=b) (m:=128) (t:=128) (by cases b <;> decide +kernel) hc
  change ¬ lower _ _ (rhs b 128 c)
  unfold lower
  omega

end Cell
#print axioms Cell.double_iff
#print axioms Cell.staged
#print axioms Cell.prices
#print axioms Cell.tariff
#print axioms Cell.interlace
#print axioms Cell.split
#print axioms Cell.noSkip
#print axioms Cell.floorHolds
