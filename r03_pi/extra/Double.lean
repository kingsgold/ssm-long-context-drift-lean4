import Init

namespace TwoRounds

-- Positive numbers measured in 1/256. The witness stays in [1/2,1].
-- Binary32 spacing there is 2^(-16) in these units.
def rn (n d : Nat) :=
  let q := n/d
  let r := 2*(n%d)
  if r < d then q else if d < r then q+1 else q + q%2

def direct (c m : Nat) := rn (m*32767^c) (32768^c)
def first (c m : Nat) := rn (65536*m*32767^c) (32768^c)
def staged (c m : Nat) := rn (first c m) 65536

theorem side :
    let x := 2*193*32767^85
    let mid := 385*32768^85
    mid < x ∧ (x-mid)*65536 < 32768^85 := by decide +kernel

theorem counterexample :
    direct 85 193 = 193 ∧ first 85 193 = 192*65536+32768 ∧ staged 85 193 = 192 := by
  decide +kernel

def rep (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (rep f x n)

theorem fixed {f : Nat → Nat} {x : Nat} (h : f x = x) (n : Nat) : rep f x n = x := by
  induction n with
  | zero => rfl
  | succ i ih => rw [rep,ih,h]

-- Block widths, in order: 1344 copies of 63, 14976 copies of 64, then 64 copies of 85.
def warm (f : Nat → Nat → Nat) := rep (f 64) (rep (f 63) 256 1344) 14976
def final (f : Nat → Nat → Nat) := rep (f 85) (rep (f 85) (warm f) 32) 32

theorem witness : 1344+14976+64=16384 ∧ 1344*63+14976*64+64*85=1048576 ∧
    final direct = 193 ∧ final staged = 192 := by
  have start (f : Nat → Nat → Nat) (a : f 63 256=256) (b : f 64 256=256) : warm f = 256 := by
    rw [warm, fixed a, fixed b]
  have d : rep (direct 85) 256 32 = 224 := by decide +kernel
  have s : rep (staged 85) 256 32 = 224 := by decide +kernel
  refine ⟨by decide,by decide,?_,?_⟩
  · rw [final, start direct (by decide +kernel) (by decide +kernel), d]
    decide +kernel
  · rw [final, start staged (by decide +kernel) (by decide +kernel), s]
    decide +kernel

end TwoRounds
#print axioms TwoRounds.side
#print axioms TwoRounds.counterexample
#print axioms TwoRounds.witness
