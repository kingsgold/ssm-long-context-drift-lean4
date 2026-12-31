import Budget
namespace Cross

open Budget

theorem cheap {T : Nat} {f : Nat → Nat} (upper : ∀ i, f i ≤ T+T) (d : Nat) :
    toll f d ≤ d*(T+T-1) := by
  induction d with
  | zero => simp [toll]
  | succ k ih =>
    have hi := upper k
    rw [toll, Nat.succ_mul]
    omega

-- Reachability for the explicitly capped semantics. No enumeration of block tables.
theorem band {H T D N L d : Nat} (e : Edges H T) (hd : d ≤ D) (hn : d ≤ N)
    (pay : d*(T+T-1)+N ≤ L) (avg : L ≤ N*T) : Reach H D (T+T) N L d := by
  obtain ⟨f,price,iffBudget⟩ := exactBudget e D
  have hi := fun i => (price i).2.1
  have cost := cheap hi d
  exact (iffBudget (T+T) N L d (by omega) (Nat.le_refl _) avg).mpr
    ⟨hd,hn,by omega,fun i _ => hi i⟩

theorem bfBand (d : Nat) (h : d ≤ 8064) :
    Reach 128 16128 128 16384 1048576 d := by
  apply band bf <;> omega

theorem fpBand (d : Nat) (h : d ≤ 14336) :
    Reach 1024 14336 16 131072 1048576 d := by
  apply band fp <;> omega

-- At these N,L the residual power-of-two barrier goes away at exactly 2T.
-- A witness under cap C also respects every larger cap.
theorem widen {H D n l d c C : Nat} (p : Reach H D c n l d)
    (h : c ≤ C) : Reach H D C n l d := by
  induction p with
  | nil => exact Reach.nil
  | hold _ a b z ih => exact ih.hold a (Nat.le_trans b h) z
  | drop _ a b k z ih => exact ih.drop a (Nat.le_trans b h) k z

theorem bfThreshold (C : Nat) :
    (∃ d, 128 ≤ d ∧ Reach 128 16128 C 16384 1048576 d) ↔ 128 ≤ C := by
  constructor
  · rintro ⟨d,lo,p⟩
    exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge lo (bfWall h p))
  · exact fun h => ⟨8064,by decide,widen (bfBand _ (Nat.le_refl _)) h⟩

theorem fpThreshold (C : Nat) :
    (∃ d, 1024 ≤ d ∧ Reach 1024 14336 C 131072 1048576 d) ↔ 16 ≤ C := by
  constructor
  · rintro ⟨d,lo,p⟩
    exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge lo (fpWall h p))
  · exact fun h => ⟨14336,by decide,widen (fpBand _ (Nat.le_refl _)) h⟩

end Cross

#print axioms Cross.bfBand
#print axioms Cross.fpBand
#print axioms Cross.bfThreshold
#print axioms Cross.fpThreshold
