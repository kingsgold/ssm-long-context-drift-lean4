import Init
namespace Jump

-- Prices include the write's mandatory first token. s is the incremental
-- cost of a single drop: price-1. Values are nonnegative integer coordinates.
def num (n : Nat) := 32767^n
def den (n : Nat) := 32768^n

def bill (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => bill s i + s i

def Above (x y t : Nat) := y * den t ≤ x * num t

theorem chain {x y z a b : Nat} (u : Above x y a) (v : Above y z b) :
    Above x z (a+b) := by
  unfold Above den num at *
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm z]
  exact Nat.le_trans (Nat.mul_le_mul_right _ v)
    (by rw [Nat.mul_right_comm y]; exact Nat.mul_le_mul_right _ u)

theorem downward {x y a b : Nat} (lt : y * den b < x * num b) (ab : a ≤ b) :
    y * den a < x * num a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ab
  unfold den num at *
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at lt
  have le := Nat.pow_le_pow_left (by decide : 32767 ≤ 32768) k
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left _ le))

variable {v s : Nat → Nat} {D i j c : Nat}

-- At the last length not yet triggering a drop we sit strictly above
-- the midpoint. This strict inequality and the order are checked externally.
structure Cells (v s : Nat → Nat) (D : Nat) : Prop where
  descending : ∀ k, k < D → v (k+1) < v k
  safe : ∀ k, k < D → (v k + v (k+1)) * den (s k) < (v k + v k) * num (s k)

theorem one (h : Cells v s D) (hi : i < D) : Above (v i) (v (i+1)) (s i) := by
  have m := h.safe i hi
  have a := Nat.mul_le_mul_right (den (s i)) (Nat.le_of_lt (h.descending i hi))
  rw [Nat.add_mul, Nat.add_mul] at m
  unfold Above
  omega

theorem prefixCost (h : Cells v s D) (ij : i ≤ j) (endpt : j ≤ D) :
    Above (v i) (v j) (bill s j - bill s i) ∧ bill s i ≤ bill s j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
  clear ij
  induction k with
  | zero => simp [Above,num,den]
  | succ k ih =>
    obtain ⟨a,le⟩ := ih (by omega)
    have w := chain a (one h (show i+k < D by omega))
    change Above (v i) (v (i+k+1)) (bill s (i+k+1) - bill s i) ∧ bill s i ≤ bill s (i+k+1)
    have e1 : bill s (i+k+1) = bill s (i+k)+s (i+k) := rfl
    rw [e1]
    have e : bill s (i+k)+s (i+k)-bill s i = bill s (i+k)-bill s i+s (i+k) := by omega
    rw [e]
    exact ⟨w,by omega⟩

-- If a write from i can land at j+1 or below, its exact unrounded value
-- cannot exceed the midpoint between j and j+1. Ties allowed here.
theorem no_discount (h : Cells v s D) (ij : i ≤ j) (last : j < D)
    (cross : (v i + v i) * num c ≤ (v j + v (j+1)) * den c) :
    bill s (j+1) + 1 ≤ bill s i + c := by
  obtain ⟨prior,le⟩ := prefixCost h ij (Nat.le_of_lt last)
  have eq : bill s (j+1) - bill s i = (bill s j-bill s i) + s j := by
    rw [bill]; omega
  have strong : (v j+v (j+1)) * den (bill s (j+1)-bill s i) <
      (v i+v i) * num (bill s (j+1)-bill s i) := by
    rw [eq]
    have m := h.safe j last
    have h2 : (v j+v j) * den (bill s j-bill s i) ≤ (v i+v i) * num (bill s j-bill s i) := by
      unfold Above at prior
      rw [Nat.add_mul,Nat.add_mul]
      omega
    generalize bill s j-bill s i = b at h2 ⊢
    have u := Nat.mul_lt_mul_of_pos_right m (Nat.pow_pos (by decide : 0 < 32768) (n := b))
    unfold den num at *
    rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_right_comm (v j+v (j+1))]
    rw [Nat.mul_right_comm (v j+v j)] at u
    exact Nat.lt_of_lt_of_le u (Nat.mul_le_mul_right _ h2)
  have less : bill s (j+1) - bill s i < c := by
    exact Nat.lt_of_not_ge (fun bad => Nat.not_lt_of_ge cross (downward strong bad))
  omega

end Jump
#print axioms Jump.no_discount
