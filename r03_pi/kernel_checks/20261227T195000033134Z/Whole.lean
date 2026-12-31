import Jump

namespace Whole

open Jump

/-- The assumptions are one-write facts, not a path optimum. Values and
    thresholds are supplied as integer lattice data. The only width upper
    bound in this interface is the independent physical cap C in Walk. -/
structure Spec (v s : Nat → Nat) (D T : Nat) (write : Nat → Nat → Nat → Prop)
    : Prop extends Cells v s D where
  lower : ∀ k, k < D → T ≤ s k
  stay : ∀ c, 0 < c → c ≤ T → write 0 c 0
  adjacent : ∀ k, k < D → write k (s k+1) (k+1)
  ordered : ∀ i c j, i ≤ D → write i c j → i ≤ j ∧ j ≤ D
  crossing : ∀ i c j, i ≤ j → j < D → write i c (j+1) →
    (v i + v i) * num c ≤ (v j + v (j+1)) * den c

inductive Walk (write : Nat → Nat → Nat → Prop) (C : Nat) : Nat → Nat → Nat → Prop
  | start : Walk write C 0 0 0
  | next {n l i c j} : Walk write C n l i → 0 < c → c ≤ C → write i c j →
        Walk write C (n+1) (l+c) j

variable {v s : Nat → Nat} {D T n l d C : Nat} {write : Nat → Nat → Nat → Prop}

theorem limit (a : Spec v s D T write) (p : Walk write C n l d) :
    d ≤ D ∧ bill s d+n ≤ l ∧ ∀ k, k<d → s k < C := by
  induction p with
  | start => exact ⟨Nat.zero_le _,by simp [bill],fun _ h => by omega⟩
  | @next n l i c j _ pos cap move ih =>
    obtain ⟨ord,top⟩ := a.ordered _ _ _ ih.1 move
    have cost : bill s j+1 ≤ bill s i+c := by
      by_cases eq : i=j
      · subst j; omega
      · cases j with
        | zero => omega
        | succ k =>
          have le : i ≤ k := by omega
          have lt : k < D := top
          exact no_discount a.toCells le lt (a.crossing _ _ _ le lt move)
    refine ⟨top, by omega, ?_⟩
    intro k hk
    by_cases earlier : k < i
    · exact ih.2.2 k earlier
    · have head := (prefixCost a.toCells (show i ≤ k by omega) (show k ≤ D by omega)).2
      have tail : bill s (k+1) ≤ bill s j := (prefixCost a.toCells hk top).2
      have eq : bill s (k+1) = bill s k + s k := rfl
      omega

theorem spare (a : Spec v s D T write) (ht : T ≤ C) (lo : n ≤ l) (hi : l ≤ n*T) :
    Walk write C n l 0 := by
  induction n generalizing l with
  | zero =>
    simp at hi
    subst l
    exact Walk.start
  | succ n ih =>
    rw [Nat.succ_mul] at hi
    have pos : 0<T := by
      apply Nat.pos_of_ne_zero
      intro eq
      simp [eq] at hi
      omega
    have h := Nat.le_mul_of_pos_right n pos
    let c := min T (l-n)
    have ok : 0<c ∧ c ≤ T ∧ c ≤ l ∧ n ≤ l-c ∧ l-c ≤ n*T := by unfold c; omega
    have w := (ih ok.2.2.2.1 ok.2.2.2.2).next ok.1 (Nat.le_trans ok.2.1 ht)
      (a.stay c ok.1 ok.2.1)
    rw [Nat.sub_add_cancel ok.2.2.1] at w
    exact w

theorem follow (a : Spec v s D T write) (p : Walk write C n l 0)
    (hd : d ≤ D) (ok : ∀ k, k<d → s k < C) :
    Walk write C (n+d) (l+d+bill s d) d := by
  induction d with
  | zero => simpa [bill] using p
  | succ d ih =>
    have pre := ih (by omega) (fun k h => ok k (by omega))
    have z := pre.next (Nat.succ_pos (s d)) (ok d (by omega)) (a.adjacent d hd)
    have q : l+d+bill s d+(s d+1) = l+(d+1)+bill s (d+1) := by
      simp only [bill]
      omega
    rw [q] at z
    exact z

theorem allCaps (a : Spec v s D T write) (ticks : 0<T) (cap : T≤C) (budget : l≤n*T) :
    Walk write C n l d ↔ d ≤ D ∧ bill s d+n ≤ l ∧ ∀ k, k<d → s k < C := by
  refine ⟨limit a, ?_⟩
  rintro ⟨hd,money,ok⟩
  have cost : d*T ≤ bill s d := by
    clear money ok
    induction d with
    | zero => simp
    | succ k ih =>
      have base := ih (by omega)
      have h := a.lower k hd
      rw [Nat.succ_mul]
      simp only [bill]
      omega
  have hn : d ≤ n := by
    have h : d*T ≤ n*T := by omega
    exact Nat.le_of_mul_le_mul_right h ticks
  have eq : (n-d)*T+d*T=n*T := by rw [← Nat.add_mul,Nat.sub_add_cancel hn]
  have pre : Walk write C (n-d) (l-d-bill s d) 0 := spare a cap (by omega) (by omega)
  have ans := follow a pre hd ok
  rw [Nat.sub_add_cancel hn,show l-d-bill s d+d+bill s d=l by omega] at ans
  exact ans

end Whole
#print axioms Whole.allCaps
