import Init

namespace Budget

-- Precision p gives H=2^(p-1) descending gaps per normal binade.
-- Count down from 1 using rank i. The rank D=H*(-emin) is the least normal.
def digit (H i : Nat) := H+H - i%H
def den (c : Nat) := 32768^c
def gap (c : Nat) := den c - 32767^c
def loss (m c : Nat) := m * gap c

-- Loss in downward grid spacings is loss/den. At a midpoint the current
-- significand is odd iff m is odd (including the power-of-two boundary).
def falls (m c : Nat) : Prop :=
  den c < 2 * loss m c ∨ den c = 2 * loss m c ∧ m%2 = 1

theorem nearest {m c : Nat} (h : loss m c < den c) :
    falls m c ↔ den c - loss m c < loss m c ∨
      den c - loss m c = loss m c ∧ m%2 = 1 := by
  unfold falls
  omega

theorem scaled (m c : Nat) : loss m c * 32768 ≤ loss m (c+1) := by
  unfold loss gap den
  rw [Nat.mul_assoc, Nat.sub_mul, Nat.pow_succ, Nat.pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (Nat.mul_le_mul_left _ (by decide : 32767 ≤ 32768)) _)

theorem grows {m c d : Nat} (h : falls m c) (le : c ≤ d) : falls m d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ i ih =>
    have e : den (c+i+1) = den (c+i) * 32768 := Nat.pow_succ _ _
    have hs := scaled m (c+i)
    change falls m (c+i+1)
    unfold falls at ih ⊢
    omega

theorem below {m c d : Nat} (le : c ≤ d) (h : loss m d < den d) :
    loss m c < den c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact h
  | succ i ih =>
    have e : den (c+i+1) = den (c+i) * 32768 := Nat.pow_succ _ _
    have hs := scaled m (c+i)
    change loss m (c+i+1) < den (c+i+1) at h
    exact ih (by omega)

structure Edges (H T : Nat) : Prop where
  width : 0 < H
  ticks : 0 < T
  small : 2 * loss (H+H) T < den T
  full : loss (H+H) (T+T) < den (T+T)
  last : den (T+T) < 2 * loss (H+1) (T+T)

theorem bf : Edges 128 64 := by constructor <;> decide +kernel
theorem fp : Edges 1024 8 := by constructor <;> decide +kernel

theorem ranges {H T : Nat} (e : Edges H T) (i : Nat) :
    (∀ c, c ≤ T+T → loss (digit H i) c < den c) ∧
    ¬ falls (digit H i) T ∧ falls (digit H i) (T+T) ∧
    (∀ c, c ≤ T+T → ¬ falls H c) := by
  have hm := Nat.mod_lt i e.width
  have lo : H+1 ≤ digit H i := by unfold digit; omega
  have hi : digit H i ≤ H+H := Nat.sub_le _ _
  have hsmall := e.small
  have hlast := e.last
  have hfull := e.full
  refine ⟨fun _ hc => below hc (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hi) hfull), ?_, ?_, ?_⟩
  · have h : loss (digit H i) T ≤ loss (H+H) T := Nat.mul_le_mul_right _ hi
    unfold falls
    omega
  · have h : loss (H+1) (T+T) ≤ loss (digit H i) (T+T) := Nat.mul_le_mul_right _ lo
    exact Or.inl (by omega)
  · intro c hc hx
    have f := grows hx hc
    have eq : loss (H+H) (T+T) = loss H (T+T) + loss H (T+T) := Nat.add_mul _ _ _
    unfold falls at f
    omega

-- Least successful length; no search oracle is needed for its existence.
theorem first {P : Nat → Prop} {b : Nat} (hb : P b) :
    ∃ k, P k ∧ ∀ c, P c → k ≤ c := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : ∃ c, c < b ∧ P c
    · obtain ⟨c,hc,hp⟩ := h
      exact ih c hc hp
    · exact ⟨b,hb,fun c hp => Nat.le_of_not_gt (fun lt => h ⟨c,lt,hp⟩)⟩

theorem prices {H T : Nat} (e : Edges H T) :
    ∃ fee : Nat → Nat, ∀ i, T < fee i ∧ fee i ≤ T+T ∧
      ∀ c, falls (digit H i) c ↔ fee i ≤ c := by
  have ex := fun i => first (P := falls (digit H i)) (ranges e i).2.2.1
  refine ⟨fun i => Classical.choose (ex i), ?_⟩
  intro i
  obtain ⟨hp,hmin⟩ := Classical.choose_spec (ex i)
  exact ⟨Nat.lt_of_not_ge (fun le => (ranges e i).2.1 (grows hp le)),
    hmin _ (ranges e i).2.2.1, fun _ => ⟨hmin _, grows hp⟩⟩

-- Inductive paths count physical writes (n), consumed tokens (l), and final rank (d).
-- At the floor no further move is possible by ranges.
inductive Reach (H D C : Nat) : Nat → Nat → Nat → Prop
  | nil : Reach H D C 0 0 0
  | hold {n l d c} : Reach H D C n l d → 1 ≤ c → c ≤ C →
      (d = D ∨ ¬ falls (digit H d) c) → Reach H D C (n+1) (l+c) d
  | drop {n l d c} : Reach H D C n l d → 1 ≤ c → c ≤ C →
      d < D → falls (digit H d) c → Reach H D C (n+1) (l+c) (d+1)

def toll (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => toll f i + (f i - 1)

def Allowed (f : Nat → Nat) (C d : Nat) := ∀ i, i < d → f i ≤ C

variable {H D C T n l d : Nat} {f : Nat → Nat}

theorem necessary (law : ∀ i c, falls (digit H i) c ↔ f i ≤ c)
    (path : Reach H D C n l d) :
    d ≤ D ∧ d ≤ n ∧ toll f d + n ≤ l ∧ Allowed f C d := by
  induction path with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _, by simp [toll], fun i hi => by omega⟩
  | hold _ h _ _ ih => exact ⟨ih.1, by omega, by omega, ih.2.2.2⟩
  | @drop n l d c _ pos cap de go ih =>
    have pay := (law d c).mp go
    refine ⟨de, by omega, ?_, ?_⟩
    · rw [toll]; omega
    · intro i hi
      by_cases h : i = d
      · subst i; omega
      · exact ih.2.2.2 i (by omega)

-- Any integer amount in [k,kT] fits into k nonmoving prefix writes.
theorem padding (top : T ≤ C) (safe : ¬ falls (digit H 0) T) (k r : Nat)
    (lo : k ≤ r) (hi : r ≤ k*T) : Reach H D C k r 0 := by
  induction k generalizing r with
  | zero =>
    simp at hi
    subst r
    exact Reach.nil
  | succ k ih =>
    rw [Nat.succ_mul] at hi
    let c := min T (r-k)
    have h : c ≤ T := Nat.min_le_left _ _
    have ht : 0 < T := by
      apply Nat.pos_of_ne_zero
      intro hz
      simp [hz] at hi
      omega
    have hk : k ≤ k*T := Nat.le_mul_of_pos_right k ht
    have h1 : 1 ≤ c := by unfold c; omega
    have left : Reach H D C k (r-c) 0 := ih _ (by unfold c; omega) (by unfold c; omega)
    have ans := left.hold h1 (Nat.le_trans h top) (Or.inr (fun bad => safe (grows bad h)))
    rw [Nat.sub_add_cancel (by unfold c; omega : c ≤ r)] at ans
    exact ans

theorem appendDrops (law : ∀ i c, falls (digit H i) c ↔ f i ≤ c)
    (pos : ∀ i, 0 < f i) (pad : Reach H D C n l 0)
    (hd : d ≤ D) (ok : Allowed f C d) :
    Reach H D C (n+d) (l+d+toll f d) d := by
  induction d with
  | zero => simpa [toll] using pad
  | succ i ih =>
    have pref := ih (by omega) (fun j hj => ok j (by omega))
    have step := pref.drop (pos i) (ok i (by omega)) hd ((law i _).mpr (Nat.le_refl _))
    have e : l+i+toll f i+f i = l+(i+1)+toll f (i+1) := by
      have h := pos i
      simp only [toll]
      omega
    rw [e] at step
    exact step

theorem sufficient (e : Edges H T) (cap : T ≤ C)
    (low : ∀ i, T < f i) (law : ∀ i c, falls (digit H i) c ↔ f i ≤ c)
    (hd : d ≤ D) (hn : d ≤ n) (money : toll f d + n ≤ l) (budget : l ≤ n*T)
    (ok : Allowed f C d) : Reach H D C n l d := by
  have bill : d*T ≤ toll f d := by
    clear hd hn money ok
    induction d with
    | zero => simp
    | succ i ih =>
      have h := low i
      rw [toll, Nat.succ_mul]
      omega
  have split : (n-d)*T + d*T = n*T := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hn]
  have pre : Reach H D C (n-d) (l-d-toll f d) 0 :=
    padding cap (ranges e 0).2.1 _ _ (by omega) (by omega)
  have ans := appendDrops law (fun i => Nat.lt_trans e.ticks (low i)) pre hd ok
  rw [Nat.sub_add_cancel hn, show l-d-toll f d + d + toll f d = l by omega] at ans
  exact ans

theorem exactBudget (e : Edges H T) (D : Nat) :
    ∃ f : Nat → Nat, (∀ i, T < f i ∧ f i ≤ T+T ∧
      ∀ c, falls (digit H i) c ↔ f i ≤ c) ∧
    ∀ C n l d, T ≤ C → C ≤ T+T → l ≤ n*T →
      (Reach H D C n l d ↔
        d ≤ D ∧ d ≤ n ∧ toll f d + n ≤ l ∧ Allowed f C d) := by
  obtain ⟨fee,price⟩ := prices e
  have law := fun i => (price i).2.2
  refine ⟨fee,price,?_⟩
  intro C n l d base _cap budget
  exact ⟨necessary law, fun ⟨hd,hn,money,ok⟩ =>
    sufficient e base (fun i => (price i).1) law hd hn money budget ok⟩

-- A one-token wall: with cap below 2T the path cannot even reach 1/2.
theorem barrier (e : Edges H T) (wall : ¬ falls (H+1) (T+T-1))
    (small : C < T+T) (path : Reach H D C n l d) : d < H := by
  obtain ⟨fee,prop⟩ := prices e
  obtain ⟨_,_,_,ok⟩ := necessary (fun i => (prop i).2.2) path
  apply Nat.lt_of_not_ge
  intro hd
  have pos := e.width
  have cost := ok (H-1) (by omega)
  have step := ((prop (H-1)).2.2 C).mpr cost
  have eq : digit H (H-1) = H+1 := by
    unfold digit
    rw [Nat.mod_eq_of_lt (by omega : H-1 < H)]
    omega
  rw [eq] at step
  exact wall (grows step (by omega))

theorem bfWall (small : C < 128) (path : Reach 128 16128 C n l d) : d < 128 := by
  exact barrier bf (by unfold falls; decide +kernel) small path

theorem fpWall (small : C < 16) (path : Reach 1024 14336 C n l d) : d < 1024 := by
  exact barrier fp (by unfold falls; decide +kernel) small path

end Budget

#print axioms Budget.bfWall
#print axioms Budget.fpWall
#print axioms Budget.nearest
#print axioms Budget.bf
#print axioms Budget.fp
#print axioms Budget.ranges
#print axioms Budget.exactBudget
