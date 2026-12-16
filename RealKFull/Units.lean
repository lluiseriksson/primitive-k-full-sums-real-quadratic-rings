import Init
namespace RealKFull
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Prove the bounds on powers of a possible residual prime by bisection. -/
def between (n j : Nat) : Nat → Nat → Nat → Bool
  | 0, l, u => l^j < n && n < u^j && u == l+1
  | fuel+1, l, u =>
    if u == l+1 then l^j < n && n < u^j
    else
      let m := (l+u)/2
      if m^j < n then between n j fuel m u else between n j fuel l m

def gapTest (n : Nat) : Bool :=
  [5,6,7,8,9].all fun j => between n j 28 0 (2^27)

def strip (p : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel+1, n => if n%p == 0 then strip p fuel (n/p) else n

/-- Exhaustion returns false so a fuel limit cannot justify rejection. -/
def trial : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, p, n =>
    if p^10 > n then gapTest n
    else if n%p != 0 then trial fuel (p+1) n
    else if n%(p^5) != 0 then true
    else trial fuel (p+1) (strip p 123 n)

def reject (n : Nat) : Bool := n == 0 || trial 5000 2 n

/-- Both signs of 1 plus a power, via trace and signed norm. -/
def sieve (t δ : Int) : Nat → Int → Int → Int → Nat → List (Nat × Bool × Nat)
  | 0, _, _, _, _ => []
  | r+1, a, b, u, i =>
    let plus := (1+u+a).natAbs
    let minus := (1+u-a).natAbs
    let tail := sieve t δ r b (t*b-δ*a) (δ*u) (i+1)
    let rest := if reject minus then tail else (i,false,minus)::tail
    if reject plus then rest else (i,true,plus)::rest

def candidates (t δ : Int) (n : Nat) := sieve t δ n 2 t 1 0

theorem fiveSieve : candidates 1 (-1) 139 =
    [(1,true,1),(1,false,1),(2,false,1)] := by decide +kernel
theorem eightSieve : candidates 2 (-1) 81 = [(4,false,32)] := by decide +kernel
theorem twelveSieve : candidates 4 1 58 = [] := by decide +kernel
theorem thirteenSieve : candidates 3 (-1) 68 = [] := by decide +kernel
theorem seventeenSieve : candidates 8 (-1) 41 = [(2,false,64)] := by decide +kernel

end RealKFull
