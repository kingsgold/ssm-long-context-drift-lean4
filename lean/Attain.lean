import Barrier

namespace Attain
open Cell Barrier

variable {C n l i j c k : Nat}

theorem wider (p : Trace C n l i j) {C' : Nat} (le : C≤C') : Trace C' n l i j := by
  induction p with
  | start => exact Trace.start
  | step _ pos cap ih => exact ih.step pos (Nat.le_trans cap le)

def go (b : Bool) (c i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => move b (go b c i k) c

theorem block (p : Trace C n l i j) (pos : 0<c) (cap : c≤C) (r : Nat) :
    Trace C (n+r) (l+r*c) (go false c i r) (go true c j r) := by
  induction r with
  | zero => simpa [go] using p
  | succ r ih =>
    rw [Nat.succ_mul,← Nat.add_assoc l,go,go]
    exact ih.step pos cap

theorem idle {b : Bool} (h : move b i c=i) (r : Nat) : go b c i r=i := by
  induction r with
  | zero => rfl
  | succ r ih => rw [go,ih,h]

theorem travel {b : Bool} (floor : i+k≤16128)
    (active : ∀ r, r<k → fee b ((i+r)%128)≤c) :
    go b c i k=i+k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    have prior := ih (by omega) (fun t h => active _ (by omega : t<r+1))
    rw [go,prior,move]
    rw [ite_eq_left (show i+r<16128 ∧ fee b ((i+r)%128)≤c from ⟨by omega,active r (by omega)⟩),Nat.add_assoc]

theorem full (b : Bool) (limit : i+k≤16128) : go b 128 i k=i+k :=
  travel limit (fun r _ => (fee_bounds (Nat.mod_lt _ (by decide)) b).2)

theorem pad (p : Trace C n l 0 0) (pos : 0<c) (cap : c≤C) (sm : c≤64) (r : Nat) :
    Trace C (n+r) (l+r*c) 0 0 := by
  have hold (b : Bool) : move b 0 c=0 := by
    have lo := (fee_bounds (Nat.mod_lt 0 (by decide : 0<128)) b).1
    unfold move; split <;> omega
  have w := block p pos cap r
  rw [idle (hold false),idle (hold true)] at w
  exact w

theorem before85 : all (fun r => decide (fee false r ≤ 85)) 63=true := by decide +kernel
theorem before127 : all (fun r => decide (fee true r ≤ 127)) 127=true := by decide +kernel

theorem splitAt (p : Trace C n l 0 0) (cap : 85≤C) :
    Trace C (n+64) (l+5440) 63 64 := by
  have first (b : Bool) : go b 85 0 63=63 := by
    apply travel (by decide : 0+63≤16128)
    intro r hr
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega : r<128)]
    have h : fee false r≤85 := of_decide_eq_true (extract before85 hr)
    cases b
    · exact h
    · exact Nat.le_trans (Cell.ok (by omega : r<128)).2.2.1 h
  have w := block p (by decide : 0<85) cap 63
  rw [first,first] at w
  have v := w.step (by decide : 0<85) cap
  rw [show move false 63 85=63 by decide +kernel, show move true 63 85=64 by decide +kernel,
      Nat.add_assoc l] at v
  exact v

-- Following a split, send both paths down 64 steps. Width 127 then
-- holds the direct path and advances the other through 127 more gaps.
theorem finish (p : Trace 128 n l i j)
    (a : i%128=63) (b : j%128=64) (space : j+191≤16128) :
    Trace 128 (n+191) (l+24321) (i+64) (j+191) := by
  have ord := (invariant p).1.order
  have u := block p (by decide : 0<128) (by decide) 64
  rw [full _ (by omega),full _ (by omega)] at u
  have stuck : move false (i+64) 127=i+64 := by
    unfold move
    rw [show (i+64)%128=127 by omega, Cell.edge.1]
    simp
  have active : go true 127 (j+64) 127=j+64+127 := by
    apply travel (by omega)
    intro r hr
    rw [show (j+64+r)%128=r by omega]
    exact of_decide_eq_true (extract before127 hr)
  have w := block u (by decide : 0<127) (by decide) 127
  rw [idle stuck,active,Nat.add_assoc l] at w
  exact w

theorem burst (p : Trace 128 n l 0 0) :
    Trace 128 (n+255) (l+29761) 127 255 := by
  have w := finish (splitAt p (by decide)) (by decide) (by decide) (by decide)
  rw [Nat.add_assoc l] at w
  exact w

theorem shortest :
    Trace 128 255 29761 127 255 ∧ gap 127 255=maxGap ∧
    ∀ C n l i j, Trace C n l i j → gap i j=maxGap → 255≤n :=
  ⟨burst Trace.start,by decide +kernel,fun _ _ _ _ _ h eq => ((sharpBound h).2 eq).2.2⟩

theorem million :
    Trace 128 16384 1048576 127 255 := by
  have a := pad (C:=128) Trace.start (by decide : 0<63) (by decide) (by decide) 13441
  have b := pad a (by decide : 0<64) (by decide) (by decide) 2688
  exact burst b

theorem middle :
    Trace 85 16384 1048576 63 64 := by
  have a := pad (C:=85) Trace.start (by decide : 0<63) (by decide) (by decide) 1344
  have b := pad a (by decide : 0<64) (by decide) (by decide) 14976
  exact splitAt b (by decide)

def Maximum (C g : Nat) :=
  (∀ i j, Trace C 16384 1048576 i j → gap i j ≤ g) ∧
   ∃ i j, Trace C 16384 1048576 i j ∧ gap i j=g

theorem spectrum (base : 64≤C) (cap : C≤128) :
    Maximum C (if C<85 then 0 else if C<128 then 2^125 else maxGap) := by
  split
  next a =>
    have e := pad (C:=C) Trace.start (by decide : 0<64) base (by decide) 16384
    refine ⟨?_,0,0,e,by decide⟩
    intro i j p
    rw [gap,small a p,Nat.sub_self]
    exact Nat.le_refl _
  next a =>
    split
    next b =>
      exact ⟨fun _ _ p => middleBound b p,63,64,wider middle (by omega),by decide +kernel⟩
    next b =>
      exact ⟨fun _ _ p => (sharpBound p).1,127,255,wider million (by omega),by decide +kernel⟩

-- One repeated phase multiplies the ratio by two, until subnormal effects.
theorem amplify (p : Trace 128 n l i j) (a : i%128=127) (b : j%128=127) (lim : j+256≤16128) :
    Trace 128 (n+256) (l+32598) (i+128) (j+256) := by
  have ord := (invariant p).1.order
  have u := block p (by decide : 0<128) (by decide) 64
  rw [full _ (by omega),full _ (by omega)] at u
  have v := u.step (by decide : 0<85) (by decide)
  have stay : move false (i+64) 85=i+64 := by
    unfold move
    rw [show (i+64)%128=63 by omega,alias.1]
    simp
  have fall : move true (j+64) 85=j+64+1 := by
    unfold move
    rw [show (j+64)%128=63 by omega,alias.2]
    split <;> omega
  rw [stay,fall] at v
  have w := finish v (by omega) (by omega) (by omega)
  rw [Nat.add_assoc l,Nat.add_assoc l] at w
  exact w

theorem periods (k : Nat) (lim : 255+k*256≤16128) :
    Trace 128 (8193+255+k*256) (8277+29761+k*32598) (127+k*128) (255+k*256) := by
  induction k with
  | zero =>
    have a := pad (C:=128) Trace.start (by decide : 0<1) (by decide) (by decide) 8109
    have b := pad a (by decide : 0<2) (by decide) (by decide) 84
    exact burst b
  | succ k ih =>
    simp only [Nat.succ_mul,← Nat.add_assoc] at lim ⊢
    have cap := Nat.le_trans (Nat.le_add_right _ _) lim
    have u : (127+k*128)%128=127 := by omega
    have v : (255+k*256)%128=127 := by omega
    exact amplify (ih cap) u v lim

theorem growth :
    Trace 128 16384 1048576 4095 8191 ∧ units 4095 = 2^32 * units 8191 :=
  ⟨periods 31 (by decide),by decide +kernel⟩

end Attain
#print axioms Attain.shortest
#print axioms Attain.spectrum
#print axioms Attain.growth
