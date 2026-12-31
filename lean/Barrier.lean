import Cell

namespace Barrier
open Cell

-- Ranks in [0,16128] descend from 1 to min-normal. Every transition
-- either stays or advances by one; see Cell.noSkip and Cell.floorHolds.
def move (b : Bool) (i c : Nat) :=
  if i<16128 ∧ fee b (i%128) ≤ c then i+1 else i

theorem bounds (b : Bool) (i c : Nat) :
    i ≤ move b i c ∧ move b i c ≤ i+1 := by
  unfold move; split <;> omega

theorem stepLaw {i : Nat} (hi : i<16128) (c : Nat) (b : Bool) :
    move b i c = i+1 ↔ fire b (256-i%128) (lhs (256-i%128) c) (32768^c) := by
  rw [tariff (Nat.mod_lt _ (by decide))]
  unfold move
  split <;> omega

theorem monoPair {i j c : Nat} (h : i≤j) : move false i c ≤ move true j c := by
  have h1 := bounds false i c
  have h2 := bounds true j c
  by_cases e : i=j
  · subst j
    have le := (Cell.ok (Nat.mod_lt i (by decide : 0<128))).2.2.1
    unfold move; split <;> split <;> omega
  · omega

-- If the fine-then-coarse path is exactly one rank further down in
-- the same relative binade (possibly one binade ahead), it cannot
-- advance alone unless the reference is on the last rank.
theorem catchStep {i j c : Nat} (limit : i<16128)
    (offset : j%128=i%128+1) (active : j<move true j c) :
    i<move false i c := by
  have lt := Nat.mod_lt j (by decide : 0<128)
  have cmp := interlace (show i%128<127 by omega)
  rw [← offset] at cmp
  unfold move at active ⊢
  split at active <;> split <;> omega

theorem atEnd {c : Nat} (h : 255<move true 255 c) :
    127<move false 127 c := by
  have a := edge
  unfold move at h ⊢
  rw [show 255%128=127 by decide] at h
  rw [show 127%128=127 by decide]
  split at h <;> split <;> omega

structure Safe (i j : Nat) : Prop where
  order : i≤j
  top : i<127 → j≤i+1
  edge : i=127 → j≤255
  second : 128≤i → i≤254 → j≤i+129

theorem preserve {i j : Nat} (h : Safe i j) (c : Nat) :
    Safe (move false i c) (move true j c) := by
  have l := bounds false i c
  have r := bounds true j c
  have top := h.top
  have mid := h.edge
  have snd := h.second
  have catchUp : i%128<127 → j%128=i%128+1 → i<16128 →
      j<move true j c → i<move false i c :=
    fun _ eq hi adv => catchStep hi eq adv
  refine ⟨monoPair h.order,?_,?_,?_⟩
  · intro lt
    by_cases eq : j=i+1
    · have u := catchUp (by omega) (by omega) (by omega)
      omega
    · omega
  · intro e
    by_cases eq : i=127 ∧ j=255
    · obtain ⟨rfl,rfl⟩ := eq
      have u := atEnd (c:=c)
      omega
    · omega
  · intro lo hi
    by_cases eq : 128≤i ∧ j=i+129
    · have u := catchUp (by omega) (by omega) (by omega)
      omega
    · omega

-- Upper cap C, N writes, L tokens, final direct/staged ranks i,j.
inductive Trace (C : Nat) : Nat → Nat → Nat → Nat → Prop
  | start : Trace C 0 0 0 0
  | step {n l i j c} : Trace C n l i j → 0<c → c≤C →
      Trace C (n+1) (l+c) (move false i c) (move true j c)

variable {C n l i j : Nat}

theorem invariant (h : Trace C n l i j) : Safe i j ∧ j≤n ∧ j≤16128 := by
  induction h with
  | start => exact ⟨⟨by decide,by omega,by omega,by omega⟩,by decide,by decide⟩
  | @step n l i j c _ _ _ ih =>
    have hb := bounds true j c
    refine ⟨preserve ih.1 c,by omega,?_⟩
    unfold move
    split <;> omega

theorem watch {c : Nat} {a b : Nat} (limit : a<16128)
    (eq : a=b) (different : move false a c ≠ move true b c) :
    a%128=63 ∧ c=85 := by
  subst b
  have cmp := (Cell.ok (Nat.mod_lt a (by decide : 0<128))).2.2.1
  apply (Cell.split (Nat.mod_lt a (by decide : 0<128)) c).mp
  unfold move at different
  split at different <;> split at different <;> omega

theorem small (cap : C<85) (h : Trace C n l i j) : i=j := by
  induction h with
  | start => rfl
  | @step n l i j c _ _ hc ih =>
    subst j
    have a := Cell.split (Nat.mod_lt i (by decide : 0<128)) c
    have b := (Cell.ok (Nat.mod_lt i (by decide : 0<128))).2.2.1
    unfold move
    split <;> split <;> omega

theorem narrow (cap : C<128) (h : Trace C n l i j) : j≤127 := by
  induction h with
  | start => decide
  | @step n l i j c _ _ hc ih =>
    by_cases e : j=127
    · subst j
      have a := Cell.edge
      unfold move
      rw [show 127%128=127 by decide]
      split <;> omega
    · have a := bounds true j c
      omega

-- Physical value in integer units of the smallest BF16 subnormal.
def units (i : Nat) :=
  if i<16128 then (256-i%128)*2^(125-i/128) else 128

theorem antitone {i j : Nat} (le : i≤j) : units j ≤ units i := by
  unfold units
  split <;> split
  · by_cases e : i/128=j/128
    · rw [e]
      exact Nat.mul_le_mul_right _ (by omega)
    · have one : 125-j/128+1 ≤ 125-i/128 := by omega
      have h1 : (256-j%128)*2^(125-j/128) ≤ 256*2^(125-j/128) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have h2 := Nat.pow_le_pow_right (by decide : 0<2) one
      rw [Nat.pow_succ] at h2
      have h3 : 128*2^(125-i/128) ≤ (256-i%128)*2^(125-i/128) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  · omega
  · have h1 : 0<2^(125-i/128) := Nat.pow_pos (by decide)
    have h2 : 128*2^(125-i/128) ≤ (256-i%128)*2^(125-i/128) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · exact Nat.le_refl _

theorem topUnits (lt : i<128) : units i = (256-i)*2^125 := by
  simp [units, show i<16128 by omega, Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt]

theorem midUnits (lo : 128≤i) (hi : i<256) : units i = (384-i)*2^124 := by
  simp [units, show i<16128 by omega,show i/128=1 by omega,show i%128=i-128 by omega,
        show 256-(i-128)=384-i by omega]

theorem lowUnits (lo : 256≤i) (hi : i<384) : units i = (512-i)*2^123 := by
  simp [units, show i<16128 by omega,show i/128=2 by omega,show i%128=i-256 by omega,
        show 256-(i-256)=512-i by omega]

def gap (i j : Nat) := units i - units j
def maxGap := 129*2^124

theorem middleBound (cap : C<128) (h : Trace C n l i j) : gap i j ≤ 2^125 := by
  have hi := (invariant h).1
  have m := hi.order
  have low := hi.top
  have hj := narrow cap h
  rw [gap,topUnits (by omega : i<128),topUnits (by omega : j<128)]
  omega

theorem sharpBound (h : Trace C n l i j) :
    gap i j ≤ maxGap ∧ (gap i j = maxGap → i=127 ∧ j=255 ∧ 255≤n) := by
  obtain ⟨s,steps,limit⟩ := invariant h
  have o := s.order
  have pos : 0 < units j := by
    have := antitone limit
    rw [show units 16128=128 by decide] at this
    omega
  have lower := s.top
  have upper := s.edge
  have second := s.second
  unfold gap maxGap
  by_cases a : i<127
  · rw [topUnits (by omega : i<128),topUnits (by omega : j<128)]
    omega
  by_cases b : i=127
  · rw [topUnits (by omega : i<128)]
    by_cases lo : j<128
    · rw [topUnits lo]
      omega
    · rw [midUnits (by omega : 128≤j) (by omega : j<256)]
      omega
  by_cases e : i≤254
  · have le := antitone (second (by omega) e)
    rw [lowUnits (by omega : 256≤i+129) (by omega : i+129<384)] at le
    rw [midUnits (by omega : 128≤i) (by omega : i<256)]
    omega
  · have le := antitone (by omega : 255≤i)
    rw [show units 255=129*2^124 by decide] at le
    omega

end Barrier
#print axioms Barrier.stepLaw
#print axioms Barrier.invariant
#print axioms Barrier.watch
#print axioms Barrier.small
#print axioms Barrier.narrow
#print axioms Barrier.middleBound
#print axioms Barrier.antitone
#print axioms Barrier.sharpBound
