import Attain

-- Re-express the trace using only division, remainder and a comparison
-- with the midpoint of the CURRENT downward interval. No fee table here.
namespace Bridge
open Cell Barrier Attain

def rounded (x d : Nat) :=
  let q := x/(2*d)
  let t := x%(2*d)
  if t<d then q else if d<t then q+1 else q+q%2

theorem fine {x d : Nat} (pos : 0<d) : Nearest x d (rounded x d) := by
  have bound := Nat.mod_lt x (show 0<2*d by omega)
  have eq := Nat.mod_add_div x (2*d)
  rw [Nat.mul_assoc 2 d, Nat.mul_comm d (x/(2*d))] at eq
  unfold rounded
  generalize x%(2*d)=r at eq bound ⊢
  generalize x/(2*d)=q at eq ⊢
  simp only [Nearest]
  split
  · omega
  split
  · rw [show (q+1)*d=q*d+d from Nat.succ_mul q d]; omega
  · by_cases odd : q%2=1
    · rw [odd,show (q+1)*d=q*d+d from Nat.succ_mul q d]; omega
    · rw [show q%2=0 by omega,Nat.add_zero]; omega

def choose (tie : Bool) (a b : Nat) := decide (a<b ∨ (a=b ∧ tie=true))

def digit (i : Nat) := if i=16128 then 128 else 256-i%128

def drop (b : Bool) (i c : Nat) : Bool :=
  let m := digit i
  let x := lhs m c
  let d := 32768^c
  let tie := decide (m%2=1)
  if b then choose tie (rounded x d) (mid m)
  else choose tie x (2*(mid m*d))

def store (b : Bool) (i c : Nat) := if drop b i c then i+1 else i

theorem drop_iff (b : Bool) (i c : Nat) :
    drop b i c=true ↔ fire b (digit i) (lhs (digit i) c) (32768^c) := by
  have hm : 0<digit i := by unfold digit; split <;> omega
  have hd : 0<32768^c := Nat.pow_pos (by decide)
  cases b
  · rw [direct]
    simp [drop,choose,lower]
  · rw [staged hm hd (fine hd)]
    simp [drop,choose,lower]

theorem connection {i c : Nat} (b : Bool) (hi : i≤16128) (hc : c≤128) :
    store b i c = move b i c := by
  by_cases floor : i=16128
  · subst i
    have f : drop b 16128 c ≠ true := fun h => floorHolds hc b ((drop_iff b _ _).mp h)
    simp [store,move,f]
  · have e : drop b i c=true ↔ fee b (i%128) ≤ c := by
      rw [drop_iff,digit,ite_eq_right floor,tariff (Nat.mod_lt _ (by decide))]
    simp only [store,move,e,show i<16128 by omega,true_and]

-- The comparison really is between neighboring coarse values.
-- Scale = 65536 fine steps per coarse step, including at the floor.
theorem local_interval {m c : Nat} (mlo : 0<m) (mhi : m≤256) (hc : c≤128) :
    (131072*(m-1))*32768^c < lhs m c ∧ lhs m c ≤ (131072*m)*32768^c := by
  have loss := noSkip mhi hc
  rw [Nat.mul_sub] at loss
  have le := Nat.mul_le_mul_left m (Nat.pow_le_pow_left (by decide : 32767≤32768) c)
  have v : (m-1)*32768^c < m*32767^c := by
    rw [Nat.sub_mul,Nat.one_mul]
    have hi := Nat.mul_le_mul_right (32768^c) mlo
    rw [Nat.one_mul] at hi
    omega
  unfold lhs
  simp only [Nat.mul_assoc]
  exact ⟨Nat.mul_lt_mul_of_pos_left v (by decide),Nat.mul_le_mul_left _ le⟩

inductive Pair (C : Nat) : Nat → Nat → Nat → Nat → Prop
  | start : Pair C 0 0 0 0
  | step {n l i j c} : Pair C n l i j → 0<c → c≤C →
      Pair C (n+1) (l+c) (store false i c) (store true j c)

variable {C n l i j : Nat}
theorem equivTrace (cap : C≤128) : Pair C n l i j ↔ Trace C n l i j := by
  constructor
  · intro p
    induction p with
    | start => exact Trace.start
    | step _ pos le ih =>
      obtain ⟨s,_,hi⟩ := invariant ih
      rw [connection _ (Nat.le_trans s.order hi) (Nat.le_trans le cap),
          connection _ hi (Nat.le_trans le cap)]
      exact ih.step pos le
  · intro p
    induction p with
    | start => exact Pair.start
    | step old pos le ih =>
      obtain ⟨s,_,hi⟩ := invariant old
      rw [← connection _ (Nat.le_trans s.order hi) (Nat.le_trans le cap),
          ← connection _ hi (Nat.le_trans le cap)]
      exact ih.step pos le

theorem worst (base : 64≤C) (cap : C≤128) :
    let v := if C<85 then 0 else if C<128 then 2^125 else 129*2^124
    (∀ a b, Pair C 16384 1048576 a b → units b ≤ units a ∧ units a - units b ≤ v) ∧
    ∃ a b, Pair C 16384 1048576 a b ∧ units a - units b = v := by
  obtain ⟨upper,a,b,path,eq⟩ := spectrum base cap
  refine ⟨?_,a,b,(equivTrace cap).mpr path,eq⟩
  intro i j h
  have tr := (equivTrace cap).mp h
  exact ⟨antitone (invariant tr).1.order,upper _ _ tr⟩

theorem shortest :
    Pair 128 255 29761 127 255 ∧ gap 127 255=maxGap ∧
    ∀ n l i j, Pair 128 n l i j → gap i j=maxGap → 255≤n := by
  obtain ⟨a,b,g⟩ := Attain.shortest
  have cap := Nat.le_refl 128
  exact ⟨(equivTrace cap).mpr a,b,fun _ _ _ _ p => g _ _ _ _ _ ((equivTrace cap).mp p)⟩

theorem ratio :
    Pair 128 16384 1048576 4095 8191 ∧ units 4095 = 2^32 * units 8191 :=
  ⟨(equivTrace (Nat.le_refl 128)).mpr growth.1,growth.2⟩

end Bridge
#print axioms Bridge.fine
#print axioms Bridge.local_interval
#print axioms Bridge.connection
#print axioms Bridge.equivTrace
#print axioms Bridge.worst
#print axioms Bridge.shortest
#print axioms Bridge.ratio
