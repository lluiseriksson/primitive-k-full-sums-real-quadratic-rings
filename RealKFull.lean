import RealKFull.Pivot
import RealKFull.Units
import RealKFull.Ring
import RealKFull.Endpoints

namespace RealKFull
abbrev Triple := Z × Z × Z

def catalog (D : Nat) : List (Triple × List Nat) :=
  match D with
  | 5 => [(((-1,1),(0,-1),(1,0)),[])]
  | 8 => [(((-3,2),(0,-4),(3,2)),[5])]
  | 13 => [(((-17,2),(-15,-2),(32,0)),[5,5,5])]
  | 17 => [(((-151,59),(-92,-59),(243,0)),[5,5,5]),
           (((-41,16),(-11,-1),(52,-15)),[7,10]),
           (((-25,-16),(-12,1),(37,15)),[7,10]),
           (((-5,2),(-4,3),(9,-5)),[5,6]),
           (((-3,-2),(-1,-3),(4,5)),[5,6])]
  | _ => []

def full (k : Nat) (orders : List Nat) : Prop := ∀ n ∈ orders, k ≤ n

theorem lowerOrder {k j : Nat} {orders : List Nat} (hle : j ≤ k)
    (h : full k orders) : full j orders := fun n hn => Nat.le_trans hle (h n hn)

def filtered (D k : Nat) := (catalog D).filter (fun a => a.2.all (fun n => decide (k ≤ n)))

theorem finiteCounts :
    [5,8,12,13,17].map (fun d => [5,6,7,8].map fun k => (filtered d k).length) =
    [[1,1,1,1],[1,0,0,0],[0,0,0,0],[1,0,0,0],[5,2,2,0]] := by decide +kernel

theorem persistent {k : Nat} (hk : 8 ≤ k) (x : Entry) (hx : x ∈ entries) :
    filtered x.D k = filtered x.D 8 := by
  simp [entries] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp [filtered,catalog,List.filter_cons,show ¬k ≤ 5 by omega,show ¬k ≤ 7 by omega]

/-- The two external implications are respectively the comparison in the paper
and the order-five enumeration. The search returns the list of positive orders. -/
theorem classified (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 6 ≤ k)
    (t : Triple) (orders : List Nat) (h : full k orders) (inside : Prop)
    (spectral : 1000*num x k < 40*69314718*den k → inside)
    (search : inside → full 5 orders → (t,orders) ∈ catalog x.D) :
    (t,orders) ∈ filtered x.D k := by
  apply List.mem_filter.mpr
  exact ⟨search (spectral (coverage x hx k hk)) (lowerOrder (by omega) h),
    List.all_eq_true.mpr (fun n hn => decide_eq_true (h n hn))⟩

/-- The factor bases below have prime absolute norm, or are the indicated
inert rational primes. Test powers by integral division with unit quotient. -/
def primeBases : Nat → List Z
  | 8 => [(0,1)]
  | 13 => [(1,-1),(0,1),(2,0)]
  | 17 => [(1,1),(2,-1),(3,0)]
  | _ => []

def dividesWithUnit (d : Nat) (x y : Z) : Bool :=
  let n := N d y
  let z := mul d x (conj d y)
  n != 0 && z.1 % n == 0 && z.2 % n == 0 && (N d (z.1/n,z.2/n)).natAbs == 1

def termOrders (d : Nat) (x : Z) : List Nat :=
  if (N d x).natAbs == 1 then []
  else match (List.range 11).find? fun j =>
         (primeBases d).any fun p => dividesWithUnit d x (power d p j) with
    | none => [0]
    | some j => [j]

def gcdOne (d : Nat) (x y : Z) : Bool :=
  let z := mul d x (conj d y)
  Nat.gcd (Nat.gcd (N d x).natAbs (N d y).natAbs) (Nat.gcd z.1.natAbs z.2.natAbs) == 1

def rowCheck (d : Nat) (a : Triple × List Nat) : Bool :=
  let (x,y,z) := a.1
  let orders := termOrders d x ++ termOrders d y ++ termOrders d z
  add (add x y) z == (0,0) && gcdOne d x y && orders == a.2 &&
    orders.all (fun n => decide (5 ≤ n))

theorem catalogProof : entries.all (fun x => (catalog x.D).all (rowCheck x.D)) = true :=
  by decide +kernel

/-- After sorting exponents and dividing out the smallest, each successive
gap is at most one by the two real triangle inequalities. -/
def unitBox (d : Nat) (e : Z) : List (Nat × Nat × Bool × Bool) :=
  [0,1].flatMap fun i => [0,1].flatMap fun j =>
    [false,true].flatMap fun b => [false,true].filterMap fun c =>
      let y := power d e i
      let z := power d e (i+j)
      let r := add (add (1,0) (if b then y else neg y)) (if c then z else neg z)
      if r == (0,0) then some (i,j,b,c) else none

theorem unitBoxes :
    unitBox 5 (0,1) = [(1,1,true,false)] ∧ unitBox 8 (1,1) = [] ∧
    unitBox 12 (2,1) = [] ∧ unitBox 13 (1,1) = [] ∧ unitBox 17 (3,2) = [] :=
  by decide +kernel

theorem consecutiveBounds (n j fuel l u : Nat) (h : between n j fuel l u = true) :
    ∃ a : Nat, a^j < n ∧ n < (a+1)^j := by
  induction fuel generalizing l u with
  | zero =>
    simp only [between, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨l,h.1.1,by rw [← h.2]; exact h.1.2⟩
  | succ fuel ih =>
    rw [between] at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨l,h.1,by rw [← (beq_iff_eq.mp he)]; exact h.2⟩
    · dsimp only at h
      split at h <;> exact ih _ _ h

theorem gapExcludes (n j : Nat) (hj : j ∈ [5,6,7,8,9]) (h : gapTest n = true) (b : Nat) :
    b^j ≠ n := by
  obtain ⟨a,ha,hb⟩ := consecutiveBounds n j 28 0 (2^27) (List.all_eq_true.mp h j hj)
  by_cases e : b ≤ a
  · have := Nat.pow_le_pow_left e j
    omega
  · have := Nat.pow_le_pow_left (show a+1 ≤ b by omega) j
    omega
end RealKFull
