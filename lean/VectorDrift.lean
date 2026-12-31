import Init

namespace VectorDrift

-- Integer vector operations for arbitrary dimension d.
def dot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def normSq (v : List Int) : Int := dot v v

def linf : List Int → Nat
  | [] => 0
  | x :: xs => max x.natAbs (linf xs)

def l1 : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + l1 xs

def addV : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: addV xs ys
  | _, _ => []

def subV : List Int → List Int → List Int
  | x :: xs, y :: ys => (x - y) :: subV xs ys
  | _, _ => []

def scaleV (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: scaleV c xs

def diagApply : List Int → List Int → List Int
  | g :: gs, x :: xs => (g * x) :: diagApply gs xs
  | _, _ => []

-- Scaled GDN linear operator: v |-> D * v - B * (k^T v) * k
-- Represents (I - (B / (D * ||k||^2)) k k^T) scaled by D (exact integer arithmetic).
def gdnApply (D B : Int) (k v : List Int) : List Int :=
  subV (scaleV D v) (scaleV (B * dot k v) k)

-- =========================================================================
-- Core geometry & norm inequalities
-- =========================================================================

theorem dot_comm (u v : List Int) : dot u v = dot v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons x xs ih =>
    cases v with
    | nil => rfl
    | cons y ys =>
      simp only [dot, ih ys, Int.mul_comm x y]

theorem dot_scale_left (c : Int) (u v : List Int) :
    dot (scaleV c u) v = c * dot u v := by
  induction u generalizing v with
  | nil => cases v <;> simp [scaleV, dot]
  | cons x xs ih =>
    cases v with
    | nil => simp [scaleV, dot]
    | cons y ys =>
      simp only [scaleV, dot, ih ys, Int.mul_add, Int.mul_assoc]

theorem dot_scale_right (c : Int) (u v : List Int) :
    dot u (scaleV c v) = c * dot u v := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem dot_add_left {u₁ u₂ v : List Int} (h : u₁.length = u₂.length) :
    dot (addV u₁ u₂) v = dot u₁ v + dot u₂ v := by
  induction u₁ generalizing u₂ v with
  | nil =>
    cases u₂ with
    | nil => simp [addV, dot]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases u₂ with
    | nil => simp at h
    | cons y ys =>
      cases v with
      | nil => simp [addV, dot]
      | cons z zs =>
        simp only [addV, dot, ih (by simpa using h) (v := zs), Int.add_mul]
        omega

theorem dot_add_right {u v₁ v₂ : List Int} (h : v₁.length = v₂.length) :
    dot u (addV v₁ v₂) = dot u v₁ + dot u v₂ := by
  rw [dot_comm, dot_add_left h, dot_comm v₁ u, dot_comm v₂ u]

theorem dot_sub_left {u₁ u₂ v : List Int} (h : u₁.length = u₂.length) :
    dot (subV u₁ u₂) v = dot u₁ v - dot u₂ v := by
  induction u₁ generalizing u₂ v with
  | nil =>
    cases u₂ with
    | nil => simp [subV, dot]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases u₂ with
    | nil => simp at h
    | cons y ys =>
      cases v with
      | nil => simp [subV, dot]
      | cons z zs =>
        simp only [subV, dot, ih (by simpa using h) (v := zs), Int.sub_mul]
        omega

theorem dot_sub_right {u v₁ v₂ : List Int} (h : v₁.length = v₂.length) :
    dot u (subV v₁ v₂) = dot u v₁ - dot u v₂ := by
  rw [dot_comm, dot_sub_left h, dot_comm v₁ u, dot_comm v₂ u]

theorem len_scaleV (c : Int) (v : List Int) : (scaleV c v).length = v.length := by
  induction v with
  | nil => rfl
  | cons _ _ ih => simp [scaleV, ih]

theorem len_addV {u v : List Int} (h : u.length = v.length) :
    (addV u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp [addV] at h ⊢
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys => simp [addV, ih (by simpa using h)]

theorem len_subV {u v : List Int} (h : u.length = v.length) :
    (subV u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp [subV] at h ⊢
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys => simp [subV, ih (by simpa using h)]

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := by
      simp [Int.negSucc_mul_negSucc]
    rw [h]
    exact Int.natCast_nonneg _

theorem normSq_nonneg (v : List Int) : 0 ≤ normSq v := by
  induction v with
  | nil => simp [normSq, dot]
  | cons x xs ih =>
    change 0 ≤ x * x + normSq xs
    have hx := sq_nonneg x
    omega

private theorem natAbs_sq (x : Int) : (x.natAbs : Int) * (x.natAbs : Int) = x * x := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    change ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) = Int.negSucc n * Int.negSucc n
    rw [Int.negSucc_mul_negSucc]

theorem linf_sq_le_normSq (v : List Int) :
    (linf v : Int) * (linf v : Int) ≤ normSq v := by
  induction v with
  | nil => simp [linf, normSq, dot]
  | cons x xs ih =>
    simp only [linf]
    change ((max x.natAbs (linf xs) : Nat) : Int) * ((max x.natAbs (linf xs) : Nat) : Int) ≤
      x * x + normSq xs
    have hx := sq_nonneg x
    have hxs := normSq_nonneg xs
    by_cases h : x.natAbs ≤ linf xs
    · have hm : max x.natAbs (linf xs) = linf xs := by omega
      rw [hm]; omega
    · have hm : max x.natAbs (linf xs) = x.natAbs := by omega
      rw [hm, natAbs_sq]; omega

private theorem nat_mul_sq_le {a b : Nat} (h : a ≤ b) :
    (a : Int) * (a : Int) ≤ (b : Int) * (b : Int) := by
  exact Int.mul_le_mul (by omega) (by omega) (Int.natCast_nonneg a) (Int.natCast_nonneg b)

theorem normSq_le_dim_mul_linf_sq (v : List Int) :
    normSq v ≤ (v.length : Int) * ((linf v : Int) * (linf v : Int)) := by
  induction v with
  | nil => simp [normSq, dot, linf]
  | cons x xs ih =>
    simp only [List.length_cons, linf]
    change x * x + normSq xs ≤
      ((xs.length + 1 : Nat) : Int) *
        (((max x.natAbs (linf xs) : Nat) : Int) * ((max x.natAbs (linf xs) : Nat) : Int))
    have hx : x * x ≤ ((max x.natAbs (linf xs) : Nat) : Int) * ((max x.natAbs (linf xs) : Nat) : Int) := by
      rw [← natAbs_sq x]
      exact nat_mul_sq_le (by omega)
    have hlinf : (linf xs : Int) * (linf xs : Int) ≤
        ((max x.natAbs (linf xs) : Nat) : Int) * ((max x.natAbs (linf xs) : Nat) : Int) :=
      nat_mul_sq_le (by omega)
    have hxs : normSq xs ≤
        (xs.length : Int) *
          (((max x.natAbs (linf xs) : Nat) : Int) * ((max x.natAbs (linf xs) : Nat) : Int)) :=
      Int.le_trans ih (Int.mul_le_mul_of_nonneg_left hlinf (Int.natCast_nonneg _))
    rw [show ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 by omega,
        Int.add_mul, Int.one_mul]
    omega

theorem normSq_linear_comb {u v : List Int} (h : u.length = v.length) (a b : Int) :
    normSq (subV (scaleV a u) (scaleV b v)) =
      a * a * normSq u - 2 * a * b * dot u v + b * b * normSq v := by
  unfold normSq
  have hl : (scaleV a u).length = (scaleV b v).length := by
    simp [len_scaleV, h]
  rw [dot_sub_left hl, dot_sub_right hl, dot_sub_right hl,
      dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right,
      dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right,
      dot_comm v u]
  have e1 : a * (a * dot u u) = a * a * dot u u := (Int.mul_assoc a a _).symm
  have e2 : b * (b * dot v v) = b * b * dot v v := (Int.mul_assoc b b _).symm
  have e3 : a * (b * dot u v) = a * b * dot u v := (Int.mul_assoc a b _).symm
  have e4 : b * (a * dot u v) = a * b * dot u v := by
    rw [← Int.mul_assoc, Int.mul_comm b a]
  rw [e1, e2, e3, e4, show 2 * a * b * dot u v = a * b * dot u v + a * b * dot u v by
    rw [Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b), Int.two_mul]]
  omega

theorem normSq_add_expand {u v : List Int} (h : u.length = v.length) :
    normSq (addV u v) = normSq u + 2 * dot u v + normSq v := by
  unfold normSq
  rw [dot_add_left h, dot_add_right h, dot_add_right h, dot_comm v u, Int.two_mul]
  omega

-- Cauchy-Schwarz via normSq_linear_comb.
theorem cauchy_schwarz_sq {u v : List Int} (h : u.length = v.length) :
    dot u v * dot u v ≤ normSq u * normSq v := by
  by_cases hu : normSq u = 0
  · have hz : ∀ xs ys : List Int, xs.length = ys.length → normSq xs = 0 → dot xs ys = 0 := by
      intro xs ys hlen hns
      induction xs generalizing ys with
      | nil => cases ys <;> simp [dot]
      | cons x xs ih =>
        cases ys with
        | nil => simp at hlen
        | cons y ys =>
          change x * x + normSq xs = 0 at hns
          have hx0 := sq_nonneg x
          have hs0 := normSq_nonneg xs
          have hxx : x * x = 0 := by omega
          have hxs : normSq xs = 0 := by omega
          have hx : x = 0 := by
            cases x with
            | ofNat n =>
              cases n with
              | zero => rfl
              | succ k =>
                have hk_pos : (0 : Int) < ((k + 1 : Nat) : Int) := Int.natCast_pos.mpr (Nat.succ_pos k)
                have hp : (0 : Int) < ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) :=
                  Int.mul_pos hk_pos hk_pos
                change ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) = 0 at hxx
                omega
            | negSucc n =>
              have hneg : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := by
                simp [Int.negSucc_mul_negSucc]
              have hp : (0 : Nat) < (n + 1) * (n + 1) :=
                Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
              omega
          simp [dot, hx, ih ys (by simpa using hlen) hxs]
    rw [hz u v h hu, hu]; simp
  · have hu_pos : 0 < normSq u := by
      have := normSq_nonneg u; omega
    have hnn := normSq_nonneg (subV (scaleV (dot u v) u) (scaleV (normSq u) v))
    rw [normSq_linear_comb h] at hnn
    have hfac : normSq u * (normSq u * normSq v - dot u v * dot u v) =
        dot u v * dot u v * normSq u - 2 * dot u v * normSq u * dot u v +
          normSq u * normSq u * normSq v := by
      rw [Int.mul_sub]
      have a1 : normSq u * (normSq u * normSq v) = normSq u * normSq u * normSq v :=
        (Int.mul_assoc _ _ _).symm
      have a2 : dot u v * dot u v * normSq u = normSq u * (dot u v * dot u v) :=
        Int.mul_comm _ _
      have a3 : 2 * dot u v * normSq u * dot u v =
          normSq u * (dot u v * dot u v) + normSq u * (dot u v * dot u v) := by
        rw [Int.mul_comm (2 * dot u v) (normSq u), Int.mul_assoc (normSq u),
            Int.mul_assoc 2 (dot u v) (dot u v), Int.two_mul, Int.mul_add]
      rw [a1, a2, a3]
      omega
    rw [← hfac] at hnn
    refine Classical.byContradiction fun hbad => ?_
    have hneg : normSq u * normSq v - dot u v * dot u v < 0 := by omega
    have hprod_neg : normSq u * (normSq u * normSq v - dot u v * dot u v) < 0 :=
      Int.mul_neg_of_pos_of_neg hu_pos hneg
    omega

-- Integer squared-norm Minkowski triangle inequality (zero square roots).
theorem normSq_add_bound {u v : List Int} {A B : Int}
    (hlen : u.length = v.length) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : normSq u ≤ A * A) (hv : normSq v ≤ B * B) :
    normSq (addV u v) ≤ (A + B) * (A + B) := by
  rw [normSq_add_expand hlen]
  have hcs := cauchy_schwarz_sq hlen
  have hprod_le : normSq u * normSq v ≤ (A * B) * (A * B) := by
    have h1 : normSq u * normSq v ≤ (A * A) * (B * B) :=
      Int.mul_le_mul hu hv (normSq_nonneg v) (Int.mul_nonneg hA hA)
    have h2 : (A * A) * (B * B) = (A * B) * (A * B) := by
      rw [Int.mul_assoc A A, ← Int.mul_assoc A B B, Int.mul_comm A B,
          Int.mul_assoc B A B, ← Int.mul_assoc A B]
      rw [Int.mul_comm B A]
    omega
  have hdot_le : dot u v ≤ A * B := by
    refine Classical.byContradiction fun hgt => ?_
    have hgt' : A * B < dot u v := by omega
    have hAB_nn : 0 ≤ A * B := Int.mul_nonneg hA hB
    have hsq_gt : (A * B) * (A * B) < dot u v * dot u v := by
      have s1 : (A * B) * (A * B) ≤ (A * B) * dot u v :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt') hAB_nn
      have s2 : (A * B) * dot u v < dot u v * dot u v :=
        Int.mul_lt_mul_of_pos_right hgt' (by omega)
      omega
    omega
  have hRHS : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm B A, Int.two_mul]
    omega
  rw [hRHS]
  omega

-- Readout error bounds: L1-Linf and L2-L2 (squared).
theorem readout_l1_linf (q e : List Int) :
    (dot q e).natAbs ≤ l1 q * linf e := by
  induction q generalizing e with
  | nil => simp [dot, l1]
  | cons x xs ih =>
    cases e with
    | nil => simp [dot, linf]
    | cons y ys =>
      simp only [dot, l1, linf]
      have htri : (x * y + dot xs ys).natAbs ≤ (x * y).natAbs + (dot xs ys).natAbs :=
        Int.natAbs_add_le _ _
      have hxy : (x * y).natAbs = x.natAbs * y.natAbs := Int.natAbs_mul x y
      have h1 : x.natAbs * y.natAbs ≤ x.natAbs * max y.natAbs (linf ys) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (dot xs ys).natAbs ≤ l1 xs * linf ys := ih ys
      have h3 : l1 xs * linf ys ≤ l1 xs * max y.natAbs (linf ys) :=
        Nat.mul_le_mul_left _ (by omega)
      have hd : (x.natAbs + l1 xs) * max y.natAbs (linf ys) =
          x.natAbs * max y.natAbs (linf ys) + l1 xs * max y.natAbs (linf ys) :=
        Nat.add_mul _ _ _
      omega

theorem readout_l2_sq {q e : List Int} (h : q.length = e.length) :
    dot q e * dot q e ≤ normSq q * normSq e :=
  cauchy_schwarz_sq h

-- =========================================================================
-- Operator contractivity (SSD / GLA diagonal, GDN rank-1 householder/PSD)
-- =========================================================================

theorem gla_linf_contract {g e : List Int} {ρ : Nat}
    (hg : ∀ x ∈ g, x.natAbs ≤ ρ) :
    linf (diagApply g e) ≤ ρ * linf e := by
  induction g generalizing e with
  | nil => simp [diagApply, linf]
  | cons a gs ih =>
    cases e with
    | nil => simp [diagApply, linf]
    | cons x xs =>
      simp only [diagApply, linf]
      have ha : a.natAbs ≤ ρ := hg a (by simp)
      have hgs : ∀ y ∈ gs, y.natAbs ≤ ρ := fun y hy => hg y (by simp [hy])
      have hhead : (a * x).natAbs ≤ ρ * max x.natAbs (linf xs) := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul ha (by omega)
      have htail : linf (diagApply gs xs) ≤ ρ * max x.natAbs (linf xs) :=
        Nat.le_trans (ih hgs) (Nat.mul_le_mul_left ρ (by omega))
      omega

theorem gla_l2_contract {g e : List Int} {ρ : Nat}
    (hg : ∀ x ∈ g, x.natAbs ≤ ρ) :
    normSq (diagApply g e) ≤ ((ρ : Int) * (ρ : Int)) * normSq e := by
  induction g generalizing e with
  | nil =>
    simp only [diagApply, normSq, dot]
    exact Int.mul_nonneg (sq_nonneg (ρ : Int)) (normSq_nonneg e)
  | cons a gs ih =>
    cases e with
    | nil => simp [diagApply, normSq, dot]
    | cons x xs =>
      simp only [diagApply]
      change (a * x) * (a * x) + normSq (diagApply gs xs) ≤
        ((ρ : Int) * (ρ : Int)) * (x * x + normSq xs)
      have ha : a.natAbs ≤ ρ := hg a (by simp)
      have hgs : ∀ y ∈ gs, y.natAbs ≤ ρ := fun y hy => hg y (by simp [hy])
      have hhead : (a * x) * (a * x) ≤ ((ρ : Int) * (ρ : Int)) * (x * x) := by
        rw [show (a * x) * (a * x) = (a * a) * (x * x) by
          rw [Int.mul_assoc a x, ← Int.mul_assoc x a x, Int.mul_comm x a,
              Int.mul_assoc a x x, ← Int.mul_assoc a a]]
        apply Int.mul_le_mul_of_nonneg_right _ (sq_nonneg x)
        rw [← natAbs_sq a]
        exact nat_mul_sq_le ha
      have htail := ih hgs (e := xs)
      rw [Int.mul_add]
      omega

-- Exact GDN energy identity:
-- ||D*e - B*(k^T e)*k||^2 + B*(2*D - B*||k||^2)*(k^T e)^2 = D^2 * ||e||^2
theorem gdn_energy_identity (D B : Int) {k e : List Int} (h : k.length = e.length) :
    normSq (gdnApply D B k e) + B * (2 * D - B * normSq k) * (dot k e * dot k e) =
      D * D * normSq e := by
  unfold gdnApply
  rw [normSq_linear_comb h.symm D (B * dot k e), dot_comm e k]
  have t1 : 2 * D * (B * dot k e) * dot k e = 2 * D * B * (dot k e * dot k e) := by
    rw [Int.mul_assoc (2 * D) (B * dot k e) (dot k e), Int.mul_assoc B (dot k e) (dot k e),
        ← Int.mul_assoc (2 * D) B]
  have t2 : B * dot k e * (B * dot k e) * normSq k = B * B * normSq k * (dot k e * dot k e) := by
    have h1 : B * dot k e * (B * dot k e) = B * B * (dot k e * dot k e) := by
      rw [Int.mul_assoc B (dot k e), ← Int.mul_assoc (dot k e) B (dot k e), Int.mul_comm (dot k e) B,
          Int.mul_assoc B (dot k e) (dot k e), ← Int.mul_assoc B B]
    rw [h1, Int.mul_assoc (B * B) (dot k e * dot k e) (normSq k),
        Int.mul_comm (dot k e * dot k e) (normSq k), ← Int.mul_assoc (B * B)]
  have t3 : B * (2 * D - B * normSq k) * (dot k e * dot k e) =
      2 * D * B * (dot k e * dot k e) - B * B * normSq k * (dot k e * dot k e) := by
    rw [Int.mul_sub, Int.sub_mul]
    have e1 : B * (2 * D) = 2 * D * B := Int.mul_comm _ _
    have e2 : B * (B * normSq k) = B * B * normSq k := (Int.mul_assoc B B (normSq k)).symm
    rw [e1, e2]
  rw [t1, t2, t3]
  omega

-- GDN L2 contractivity for 0 <= beta * ||k||^2 <= 2 (i.e. 0 <= B and B * ||k||^2 <= 2*D).
theorem gdn_l2_contract {D B : Int} {k e : List Int} (h : k.length = e.length)
    (hB0 : 0 ≤ B) (hB2 : B * normSq k ≤ 2 * D) :
    normSq (gdnApply D B k e) ≤ D * D * normSq e := by
  have hid := gdn_energy_identity D B h
  have hnonneg : 0 ≤ B * (2 * D - B * normSq k) * (dot k e * dot k e) :=
    Int.mul_nonneg (Int.mul_nonneg hB0 (by omega)) (sq_nonneg _)
  omega

-- Exact instability cliff: when beta * ||k||^2 > 2, applying GDN to e = k strictly grows L2 norm!
theorem gdn_instability_beta_gt_2 {D B : Int} {k : List Int}
    (hk : 0 < normSq k) (hB0 : 0 < B) (hBgt : 2 * D < B * normSq k) :
    D * D * normSq k < normSq (gdnApply D B k k) := by
  have hid := gdn_energy_identity D B (k := k) (e := k) rfl
  have hpos_sq : 0 < normSq k * normSq k := Int.mul_pos hk hk
  have hneg_coeff : B * (2 * D - B * normSq k) < 0 :=
    Int.mul_neg_of_pos_of_neg hB0 (by omega)
  have hneg : B * (2 * D - B * normSq k) * (normSq k * normSq k) < 0 :=
    Int.mul_neg_of_neg_of_pos hneg_coeff hpos_sq
  change normSq (gdnApply D B k k) + B * (2 * D - B * normSq k) * (normSq k * normSq k) =
      D * D * normSq k at hid
  omega

-- =========================================================================
-- Multi-step causal drift envelopes (arbitrary chunk count N and dimension d)
-- =========================================================================

-- Scaled integer multi-step recursion:
-- e_{m+1} = step(m, e_m) + delta_m
-- Dimension-free L_inf envelope for SSD & GLA (constant = 1):
def runErr (steps : List (List Int → List Int)) (deltas : List (List Int)) (e₀ : List Int) :
    List Int :=
  match steps, deltas with
  | M :: Ms, d :: ds => runErr Ms ds (addV (M e₀) d)
  | _, _ => e₀

def linfEnvelope (D ρ : Nat) (eps : List Nat) (B₀ : Nat) : Nat :=
  match eps with
  | [] => B₀
  | ε :: es => linfEnvelope D ρ es ((ρ * B₀ + D - 1) / D + ε)

-- Clean exact unscaled integer version: for scaled operators where
-- linf (M e) <= ρ * linf e (with factor D carried inside M, i.e. exact denominator D per step):
def runScaledErr (D : Int) (steps : List (List Int → List Int)) (deltas : List (List Int))
    (e₀ : List Int) : List Int :=
  match steps, deltas with
  | M :: Ms, δ :: ds => runScaledErr D Ms ds (addV (M e₀) (scaleV D δ))
  | _, _ => e₀

-- Note: For exact rational ratio r = ρ / D <= 1, dividing out D gives unscaled bound B_N:
-- B_{m+1} = ρ * B_m + D * ε_m (in D^m-scaled units).
def scaledEnv (D ρ : Nat) (eps : List Nat) (B₀ : Nat) : Nat :=
  match eps with
  | [] => B₀
  | ε :: es => scaledEnv D ρ es (ρ * B₀ + D * ε)

theorem linf_addV_le (u v : List Int) :
    linf (addV u v) ≤ linf u + linf v := by
  induction u generalizing v with
  | nil => simp [addV, linf]
  | cons x xs ih =>
    cases v with
    | nil => simp [addV, linf]
    | cons y ys =>
      simp only [addV, linf]
      have hxy : (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le x y
      have htail := ih ys
      omega

theorem linf_scaleV_le (c : Int) (v : List Int) :
    linf (scaleV c v) ≤ c.natAbs * linf v := by
  induction v with
  | nil => simp [scaleV, linf]
  | cons x xs ih =>
    simp only [scaleV, linf]
    have hx : (c * x).natAbs ≤ c.natAbs * max x.natAbs (linf xs) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (by omega)
    have ht : linf (scaleV c xs) ≤ c.natAbs * max x.natAbs (linf xs) :=
      Nat.le_trans ih (Nat.mul_le_mul_left _ (by omega))
    omega

-- (10) SSD/GLA multi-step L_inf drift envelope (dimension-free constant = 1!).
-- Here steps and deltas are arbitrary lists; at each step, linf (M e) <= ρ * linf e
-- and linf δ <= ε (in unscaled units, or with D=1 directly).
theorem ssd_gla_multistep_linf_drift {D ρ : Nat}
    (steps : List (List Int → List Int)) (deltas : List (List Int)) (eps : List Nat)
    (e₀ : List Int) (B₀ : Nat)
    (hlen_s : steps.length = deltas.length)
    (hlen_e : deltas.length = eps.length)
    (h0 : linf e₀ ≤ B₀)
    (hcontract : ∀ M ∈ steps, ∀ e : List Int, linf (M e) ≤ ρ * linf e)
    (hδ : ∀ i : Nat, (hi : i < deltas.length) →
      linf (deltas[i]) ≤ eps[i]'(by omega)) :
    linf (runScaledErr (D : Int) steps deltas e₀) ≤ scaledEnv D ρ eps B₀ := by
  induction steps generalizing deltas eps e₀ B₀ with
  | nil =>
    cases deltas with
    | nil =>
      cases eps with
      | nil => simpa [runScaledErr, scaledEnv] using h0
      | cons _ _ => simp at hlen_e
    | cons _ _ => simp at hlen_s
  | cons M Ms ih =>
    cases deltas with
    | nil => simp at hlen_s
    | cons δ ds =>
      cases eps with
      | nil => simp at hlen_e
      | cons ε es =>
        simp only [runScaledErr, scaledEnv]
        have hM : linf (M e₀) ≤ ρ * B₀ :=
          Nat.le_trans (hcontract M (by simp) e₀) (Nat.mul_le_mul_left ρ h0)
        have hdelta0 : linf δ ≤ ε := by
          have := hδ 0 (by simp)
          simpa using this
        have hsc : linf (scaleV (D : Int) δ) ≤ D * ε := by
          have h := linf_scaleV_le (D : Int) δ
          have hD : ((D : Int)).natAbs = D := Int.natAbs_natCast D
          rw [hD] at h
          exact Nat.le_trans h (Nat.mul_le_mul_left D hdelta0)
        have hnext : linf (addV (M e₀) (scaleV (D : Int) δ)) ≤ ρ * B₀ + D * ε := by
          have ha := linf_addV_le (M e₀) (scaleV (D : Int) δ)
          omega
        exact ih ds es _ _
          (by simpa using hlen_s)
          (by simpa using hlen_e)
          hnext
          (fun M' hM' => hcontract M' (by simp [hM']))
          (fun i hi => by
            have := hδ (i + 1) (by simp [hi])
            simpa using this)

-- (11) GDN multi-step L_2 drift envelope (arbitrary dimension d, exact sqrt(d) factor).
private theorem sq_pair_rearr (a b : Int) : (a * b) * (a * b) = (b * a) * (b * a) := by
  rw [Int.mul_comm a b]

private theorem gdn_minkowski_step (d : Nat) (A B : Int) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (u v : List Int) (hlen : u.length = v.length)
    (hu : normSq u ≤ (d : Int) * (A * A)) (hv : normSq v ≤ (d : Int) * (B * B)) :
    normSq (addV u v) ≤ (d : Int) * ((A + B) * (A + B)) := by
  rw [normSq_add_expand hlen]
  have hcs := cauchy_schwarz_sq hlen
  have hAB_nn : 0 ≤ (d : Int) * (A * B) :=
    Int.mul_nonneg (Int.natCast_nonneg d) (Int.mul_nonneg hA hB)
  have hprod : normSq u * normSq v ≤ ((d : Int) * (A * B)) * ((d : Int) * (A * B)) := by
    have h1 : normSq u * normSq v ≤ ((d : Int) * (A * A)) * ((d : Int) * (B * B)) :=
      Int.mul_le_mul hu hv (normSq_nonneg v) (Int.mul_nonneg (Int.natCast_nonneg d) (Int.mul_nonneg hA hA))
    have h2 : ((d : Int) * (A * A)) * ((d : Int) * (B * B)) =
        ((d : Int) * (A * B)) * ((d : Int) * (A * B)) := by
      have s1 : (d : Int) * (A * A) * ((d : Int) * (B * B)) =
          ((d : Int) * (d : Int)) * ((A * A) * (B * B)) := by
        rw [Int.mul_assoc (d : Int) (A * A), ← Int.mul_assoc (A * A) (d : Int),
            Int.mul_comm (A * A) (d : Int), Int.mul_assoc (d : Int) (A * A),
            ← Int.mul_assoc (d : Int) (d : Int)]
      have s2 : (A * A) * (B * B) = (A * B) * (A * B) := by
        rw [Int.mul_assoc A A, ← Int.mul_assoc A B B, Int.mul_comm A B,
            Int.mul_assoc B A B, ← Int.mul_assoc A B, Int.mul_comm B A]
      have s3 : ((d : Int) * (d : Int)) * ((A * B) * (A * B)) =
          ((d : Int) * (A * B)) * ((d : Int) * (A * B)) := by
        rw [Int.mul_assoc (d : Int) (d : Int), ← Int.mul_assoc (d : Int) (A * B) (A * B),
            Int.mul_comm (d : Int) (A * B), Int.mul_assoc (A * B) (d : Int),
            ← Int.mul_assoc (d : Int) (A * B)]
        rw [Int.mul_comm (A * B) (d : Int)]
      rw [s1, s2, s3]
    omega
  have hdot_le : dot u v ≤ (d : Int) * (A * B) := by
    refine Classical.byContradiction fun hgt => ?_
    have hlt : (d : Int) * (A * B) < dot u v := by omega
    have s1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hAB_nn
    have s2 := Int.mul_lt_mul_of_pos_right hlt (by omega : 0 < dot u v)
    omega
  have hRHS : (d : Int) * ((A + B) * (A + B)) =
      (d : Int) * (A * A) + 2 * ((d : Int) * (A * B)) + (d : Int) * (B * B) := by
    rw [Int.add_mul A B (A + B), Int.mul_add A A B, Int.mul_add B A B,
        Int.mul_comm B A, Int.mul_add (d : Int), Int.mul_add (d : Int),
        Int.mul_add (d : Int), Int.two_mul]
    omega
  rw [hRHS]
  omega

theorem gdn_multistep_l2_drift {d D ρ : Nat}
    (steps : List (List Int → List Int)) (deltas : List (List Int)) (eps : List Nat)
    (e₀ : List Int) (B₀ : Nat)
    (hlen_s : steps.length = deltas.length)
    (hlen_e : deltas.length = eps.length)
    (hd0 : e₀.length = d)
    (h0 : normSq e₀ ≤ (d : Int) * ((B₀ : Int) * (B₀ : Int)))
    (hdim_M : ∀ M ∈ steps, ∀ e : List Int, e.length = d → (M e).length = d)
    (hcontract : ∀ M ∈ steps, ∀ e : List Int, e.length = d →
      normSq (M e) ≤ ((ρ : Int) * (ρ : Int)) * normSq e)
    (hδ_len : ∀ δ ∈ deltas, δ.length = d)
    (hδ : ∀ i : Nat, (hi : i < deltas.length) →
      linf (deltas[i]) ≤ eps[i]'(by omega)) :
    (runScaledErr (D : Int) steps deltas e₀).length = d ∧
    normSq (runScaledErr (D : Int) steps deltas e₀) ≤
      (d : Int) * ((scaledEnv D ρ eps B₀ : Int) * (scaledEnv D ρ eps B₀ : Int)) ∧
    (linf (runScaledErr (D : Int) steps deltas e₀) : Int) *
      (linf (runScaledErr (D : Int) steps deltas e₀) : Int) ≤
      (d : Int) * ((scaledEnv D ρ eps B₀ : Int) * (scaledEnv D ρ eps B₀ : Int)) := by
  have core : ∀ (ss : List (List Int → List Int)) (ds : List (List Int)) (es : List Nat)
      (e : List Int) (B : Nat),
      ss.length = ds.length →
      ∀ (h2 : ds.length = es.length),
      e.length = d →
      normSq e ≤ (d : Int) * ((B : Int) * (B : Int)) →
      (∀ M ∈ ss, ∀ v : List Int, v.length = d → (M v).length = d) →
      (∀ M ∈ ss, ∀ v : List Int, v.length = d →
        normSq (M v) ≤ ((ρ : Int) * (ρ : Int)) * normSq v) →
      (∀ δ ∈ ds, δ.length = d) →
      (∀ i : Nat, (hi : i < ds.length) → linf (ds[i]) ≤ es[i]'(by omega)) →
      (runScaledErr (D : Int) ss ds e).length = d ∧
      normSq (runScaledErr (D : Int) ss ds e) ≤
        (d : Int) * ((scaledEnv D ρ es B : Int) * (scaledEnv D ρ es B : Int)) := by
    intro ss
    induction ss with
    | nil =>
      intro ds es e B h1 h2 he hB _ _ _ _
      cases ds with
      | nil =>
        cases es with
        | nil => exact ⟨he, hB⟩
        | cons _ _ => simp at h2
      | cons _ _ => simp at h1
    | cons M Ms ih =>
      intro ds es e B h1 h2 he hB hdm hcn hdl hde
      cases ds with
      | nil => simp at h1
      | cons δ ds' =>
        cases es with
        | nil => simp at h2
        | cons ε es' =>
          simp only [runScaledErr, scaledEnv]
          have hMe_len : (M e).length = d := hdm M (by simp) e he
          have hδl : δ.length = d := hdl δ (by simp)
          have hsc_len : (scaleV (D : Int) δ).length = d := by rw [len_scaleV, hδl]
          have hMe_le : normSq (M e) ≤ (d : Int) * (((ρ * B : Nat) : Int) * ((ρ * B : Nat) : Int)) := by
            have hc := hcn M (by simp) e he
            have hm := Int.mul_le_mul_of_nonneg_left hB (sq_nonneg (ρ : Int))
            have hcast : ((ρ * B : Nat) : Int) = (ρ : Int) * (B : Int) := by omega
            have heq : ((ρ : Int) * (ρ : Int)) * ((d : Int) * ((B : Int) * (B : Int))) =
                (d : Int) * (((ρ : Int) * (B : Int)) * ((ρ : Int) * (B : Int))) := by
              rw [← Int.mul_assoc ((ρ : Int) * (ρ : Int)) d,
                  Int.mul_comm ((ρ : Int) * (ρ : Int)) d,
                  Int.mul_assoc d]
              congr 1
              rw [Int.mul_assoc (ρ : Int) (ρ : Int), ← Int.mul_assoc (ρ : Int) (B : Int) (B : Int),
                  Int.mul_comm (ρ : Int) (B : Int), Int.mul_assoc (B : Int) (ρ : Int) (B : Int),
                  ← Int.mul_assoc (ρ : Int) (B : Int), Int.mul_comm (B : Int) (ρ : Int)]
            rw [hcast]
            omega
          have hδ_le_ε : linf δ ≤ ε := hde 0 (Nat.zero_lt_succ _)
          have hδ_ns : normSq δ ≤ (d : Int) * ((ε : Int) * (ε : Int)) := by
            have h := normSq_le_dim_mul_linf_sq δ
            rw [hδl] at h
            exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left (nat_mul_sq_le hδ_le_ε) (Int.natCast_nonneg d))
          have hsc_ns : normSq (scaleV (D : Int) δ) ≤
              (d : Int) * (((D * ε : Nat) : Int) * ((D * ε : Nat) : Int)) := by
            unfold normSq
            rw [dot_scale_left, dot_scale_right]
            change (D : Int) * ((D : Int) * normSq δ) ≤
              (d : Int) * (((D * ε : Nat) : Int) * ((D * ε : Nat) : Int))
            rw [← Int.mul_assoc (D : Int) (D : Int)]
            have hm := Int.mul_le_mul_of_nonneg_left hδ_ns (sq_nonneg (D : Int))
            have hcast : ((D * ε : Nat) : Int) = (D : Int) * (ε : Int) := by omega
            have heq : ((D : Int) * (D : Int)) * ((d : Int) * ((ε : Int) * (ε : Int))) =
                (d : Int) * (((D : Int) * (ε : Int)) * ((D : Int) * (ε : Int))) := by
              rw [← Int.mul_assoc ((D : Int) * (D : Int)) d,
                  Int.mul_comm ((D : Int) * (D : Int)) d,
                  Int.mul_assoc d]
              congr 1
              rw [Int.mul_assoc (D : Int) (D : Int), ← Int.mul_assoc (D : Int) (ε : Int) (ε : Int),
                  Int.mul_comm (D : Int) (ε : Int), Int.mul_assoc (ε : Int) (D : Int) (ε : Int),
                  ← Int.mul_assoc (D : Int) (ε : Int), Int.mul_comm (ε : Int) (D : Int)]
            rw [hcast]
            omega
          have hcomb := gdn_minkowski_step d ((ρ * B : Nat) : Int) ((D * ε : Nat) : Int)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            (M e) (scaleV (D : Int) δ) (by omega) hMe_le hsc_ns
          have hsum_cast : ((ρ * B : Nat) : Int) + ((D * ε : Nat) : Int) = ((ρ * B + D * ε : Nat) : Int) := by
            omega
          rw [hsum_cast] at hcomb
          exact ih ds' es' _ _
            (by simpa using h1)
            (by simpa using h2)
            (by rw [len_addV (by omega), hMe_len])
            hcomb
            (fun M' hM' => hdm M' (by simp [hM']))
            (fun M' hM' => hcn M' (by simp [hM']))
            (fun δ' hδ' => hdl δ' (by simp [hδ']))
            (fun i hi => hde (i + 1) (Nat.succ_lt_succ hi))
  obtain ⟨hlen, hns⟩ := core steps deltas eps e₀ B₀ hlen_s hlen_e hd0 h0 hdim_M hcontract hδ_len hδ
  exact ⟨hlen, hns, Int.le_trans (linf_sq_le_normSq _) hns⟩

-- =========================================================================
-- Sharp GDN L_inf amplification lower-bound witnesses (exact integer math!)
-- =========================================================================

-- (12) d = 4, beta = 1, ||k||_2 = 1: linf amplification = 12 / (4 * 2) = 3/2 = (1 + sqrt(4))/2.
theorem gdn_d4_beta1_amplification :
    let k : List Int := [1, 1, 1, 1]
    let e : List Int := [2, -2, -2, -2]
    normSq k = 4 ∧
    gdnApply 4 1 k e = [12, -4, -4, -4] ∧
    linf e = 2 ∧
    linf (gdnApply 4 1 k e) = 12 ∧
    2 * linf (gdnApply 4 1 k e) = 3 * 4 * linf e := by decide +kernel

-- (13) d = 4, beta = 2, ||k||_2 = 1: linf amplification = 8 / (4 * 1) = 2 = sqrt(4).
theorem gdn_d4_beta2_amplification :
    let k : List Int := [1, 1, 1, 1]
    let e : List Int := [1, -1, -1, -1]
    normSq k = 4 ∧
    gdnApply 4 2 k e = [8, 0, 0, 0] ∧
    normSq (gdnApply 4 2 k e) = 16 * normSq e ∧
    linf e = 1 ∧
    linf (gdnApply 4 2 k e) = 8 ∧
    linf (gdnApply 4 2 k e) = 2 * 4 * linf e := by decide +kernel

-- (14) d = 16, beta = 2, unit dyadic Householder sequence (exact scale D = 4):
-- Applying a single unit-key Householder step k = (1/2, 1/2, 1/2, 1/2) on each 4-block
-- (i.e. 4 orthogonal block steps + 1 cross-block step, each a valid unit-norm key with beta = 2)
-- maps e in {+1, -1}^16 (linf = 1) to [1024, 0, ..., 0] in scale 4^5 = 1024,
--Wait: with D=4 per step, 5 steps scale by 4^5 = 1024, so [4, 0, ..., 0] has value 4 * 1024 = 4096 = sqrt(16) * D^5 * linf(e)!
def householderChain (ks : List (List Int)) (e : List Int) : List Int :=
  match ks with
  | [] => e
  | k :: rest => householderChain rest (gdnApply 4 2 k e)

def k16_b0 : List Int := [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def k16_b1 : List Int := [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
def k16_b2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0]
def k16_b3 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
def k16_cx : List Int := [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
def e16_init : List Int := [1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1]

theorem gdn_d16_sqrt_d_amplification :
    let ks := [k16_b0, k16_b1, k16_b2, k16_b3, k16_cx]
    (∀ k ∈ ks, normSq k = 4) ∧
    e16_init.length = 16 ∧
    linf e16_init = 1 ∧
    householderChain ks e16_init = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4096, 0, 0, 0] ∧
    linf (householderChain ks e16_init) = 4 * 4 ^ 5 * linf e16_init := by
  decide +kernel

-- =========================================================================
-- Algebraic chunk-recurrent equivalence & formal prefix causality
-- =========================================================================

structure AffineOp (α : Type) where
  apply : α → α
  bias : α

def composeOp (add : α → α → α) (f g : AffineOp α) : AffineOp α :=
  { apply := fun x => g.apply (f.apply x)
    bias := add (g.apply f.bias) g.bias }

def applyOp (add : α → α → α) (op : AffineOp α) (x : α) : α :=
  add (op.apply x) op.bias

def evalOps (add : α → α → α) (ops : List (AffineOp α)) (x : α) : α :=
  match ops with
  | [] => x
  | op :: rest => evalOps add rest (applyOp add op x)

def collapseOps (add : α → α → α) (idOp : AffineOp α) : List (AffineOp α) → AffineOp α
  | [] => idOp
  | op :: rest => composeOp add op (collapseOps add idOp rest)

-- (15) Exact chunk-recurrent equivalence for any linear-additive affine sequence (SSD, GLA, GDN).
theorem chunk_recurrent_equiv {α : Type} (add : α → α → α) (zero : α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (_hzero_l : ∀ a, add zero a = a)
    (hzero_r : ∀ a, add a zero = a)
    (ops : List (AffineOp α))
    (hlin : ∀ op ∈ ops, ∀ a b, op.apply (add a b) = add (op.apply a) (op.apply b))
    (x : α) :
    evalOps add ops x = applyOp add (collapseOps add ⟨id, zero⟩ ops) x := by
  have hcoll_lin : ∀ os : List (AffineOp α),
      (∀ op ∈ os, ∀ a b, op.apply (add a b) = add (op.apply a) (op.apply b)) →
      ∀ a b, (collapseOps add ⟨id, zero⟩ os).apply (add a b) =
        add ((collapseOps add ⟨id, zero⟩ os).apply a) ((collapseOps add ⟨id, zero⟩ os).apply b) := by
    intro os
    induction os with
    | nil => intro _ a b; rfl
    | cons op rest ih =>
      intro hl a b
      simp only [collapseOps, composeOp]
      rw [hl op (by simp) a b]
      exact ih (fun o ho => hl o (by simp [ho])) _ _
  induction ops generalizing x with
  | nil =>
    simp [evalOps, collapseOps, applyOp, hzero_r]
  | cons op rest ih =>
    simp only [evalOps, collapseOps, composeOp, applyOp]
    rw [ih (fun o ho => hlin o (by simp [ho])) (add (op.apply x) op.bias)]
    unfold applyOp
    rw [hcoll_lin rest (fun o ho => hlin o (by simp [ho])) (op.apply x) op.bias, hassoc]

theorem chunk_split_equiv {α : Type} (add : α → α → α) (zero : α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (_hzero_l : ∀ a, add zero a = a)
    (hzero_r : ∀ a, add a zero = a)
    (c1 c2 : List (AffineOp α))
    (hlin1 : ∀ op ∈ c1, ∀ a b, op.apply (add a b) = add (op.apply a) (op.apply b))
    (hlin2 : ∀ op ∈ c2, ∀ a b, op.apply (add a b) = add (op.apply a) (op.apply b))
    (x : α) :
    evalOps add (c1 ++ c2) x =
      applyOp add (collapseOps add ⟨id, zero⟩ c2)
        (applyOp add (collapseOps add ⟨id, zero⟩ c1) x) := by
  have heval_app : ∀ (a b : List (AffineOp α)) (s : α),
      evalOps add (a ++ b) s = evalOps add b (evalOps add a s) := by
    intro a b
    induction a with
    | nil => intro s; rfl
    | cons op rest ih => intro s; simp only [List.cons_append, evalOps, ih]
  rw [heval_app,
      chunk_recurrent_equiv add zero hassoc _hzero_l hzero_r c1 hlin1 x,
      chunk_recurrent_equiv add zero hassoc _hzero_l hzero_r c2 hlin2]

-- (16) Formal prefix causality invariance for any streaming step + deterministic boundary due : Nat -> Bool.
def runCausal {σ τ γ : Type} (step : σ → τ → Bool → σ × γ) (due : Nat → Bool)
    (idx : Nat) (s : σ) : List τ → List (σ × γ)
  | [] => []
  | tok :: rest =>
    let res := step s tok (due idx)
    res :: runCausal step due (idx + 1) res.1 rest

theorem causal_prefix_invariance {σ τ γ : Type}
    (step : σ → τ → Bool → σ × γ) (due : Nat → Bool)
    (idx : Nat) (s : σ) (xs ys : List τ) (t : Nat)
    (hagree : xs.take t = ys.take t) :
    (runCausal step due idx s xs).take t = (runCausal step due idx s ys).take t := by
  induction t generalizing idx s xs ys with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [runCausal]
      | cons _ _ => simp at hagree
    | cons x xrest =>
      cases ys with
      | nil => simp at hagree
      | cons y yrest =>
        simp only [List.take_succ_cons] at hagree
        have hxy : x = y := by injection hagree
        have htail : xrest.take k = yrest.take k := by injection hagree
        subst y
        simp only [runCausal, List.take_succ_cons]
        rw [ih (idx + 1) (step s x (due idx)).1 xrest yrest htail]

end VectorDrift

#print axioms VectorDrift.cauchy_schwarz_sq
#print axioms VectorDrift.normSq_add_bound
#print axioms VectorDrift.readout_l1_linf
#print axioms VectorDrift.readout_l2_sq
#print axioms VectorDrift.gla_linf_contract
#print axioms VectorDrift.gla_l2_contract
#print axioms VectorDrift.gdn_energy_identity
#print axioms VectorDrift.gdn_l2_contract
#print axioms VectorDrift.gdn_instability_beta_gt_2
#print axioms VectorDrift.ssd_gla_multistep_linf_drift
#print axioms VectorDrift.gdn_multistep_l2_drift
#print axioms VectorDrift.gdn_d4_beta1_amplification
#print axioms VectorDrift.gdn_d4_beta2_amplification
#print axioms VectorDrift.gdn_d16_sqrt_d_amplification
#print axioms VectorDrift.chunk_recurrent_equiv
#print axioms VectorDrift.chunk_split_equiv
#print axioms VectorDrift.causal_prefix_invariance
