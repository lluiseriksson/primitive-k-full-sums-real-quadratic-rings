import Init
namespace RealKFull
set_option maxHeartbeats 6000000

def binaryNorm (t c a b : Int) := a*a+t*a*b-c*b*b

theorem productNorm (t c a b e f : Int) :
    binaryNorm t c (a*e+c*b*f) (a*f+b*(e+t*f)) =
      binaryNorm t c a b * binaryNorm t c e f := by
  unfold binaryNorm
  grind

theorem idealMinors (t c a b e f : Int) :
    let D := a*f-b*e
    let E := a*(e+t*f)-c*b*f
    a*(a+t*b)-b*(c*b) = binaryNorm t c a b ∧
    e*(e+t*f)-f*(c*f) = binaryNorm t c e f ∧
    a*(e+t*f)-b*(c*f) = E ∧
    (c*b)*f-(a+t*b)*e = t*D-E ∧
    (c*b)*(e+t*f)-(a+t*b)*(c*f) = -c*D := by
  unfold binaryNorm
  grind

theorem residueKey (t c a b e f : Int) :
    let x := a*e+c*b*f
    let y := a*f+b*(e+t*f)
    x*(e+t*f)-c*y*f = a*binaryNorm t c e f ∧
    y*e-x*f = b*binaryNorm t c e f := by
  unfold binaryNorm
  grind

theorem binaryResidue (a b c : Nat) (h : (a+b+c)%2 = 0) :
    a%2=0 ∨ b%2=0 ∨ c%2=0 := by omega
theorem pageCover (i j : Nat) (hi : i < 512) (hj : j < 512) :
    ((i+j)%512+512-i)%512 = j := by omega

abbrev Z := Int × Int
def neg (x : Z) : Z := (-x.1,-x.2)
def add (x y : Z) : Z := (x.1+y.1,x.2+y.2)
def mul (D : Nat) (x y : Z) : Z :=
  (x.1*y.1+((D/4:Nat):Int)*x.2*y.2,x.1*y.2+x.2*y.1+((D%2:Nat):Int)*x.2*y.2)
def N (D : Nat) (x : Z) : Int := binaryNorm (D%2) (D/4:Nat) x.1 x.2
def conj (D : Nat) (x : Z) : Z := (x.1+((D%2:Nat):Int)*x.2,-x.2)
def pos (D : Nat) (x : Z) : Bool :=
  let a := 2*x.1+((D%2:Nat):Int)*x.2
  let b := x.2
  if b == 0 then decide (a > 0) else
  if a*b ≥ 0 then decide (b > 0) else decide (a*a > D*b*b) == decide (a > 0)
def larger (D : Nat) (x y : Z) := if pos D (add x (neg y)) then x else y
def ab (D : Nat) (x : Z) := if pos D x then x else neg x
def power (D : Nat) (x : Z) : Nat → Z
  | 0 => (1,0)
  | j+1 => mul D x (power D x j)
def capUnit (D : Nat) (e : Z) (j b : Nat) : Bool :=
  let cut : Z := (2^(2*b),0)
  pos D (add cut (neg (power D e (j-1)))) &&
  !pos D (add cut (neg (power D e j)))

theorem exponentLimits :
    capUnit 5 (0,1) 139 48 && capUnit 8 (1,1) 81 51 &&
    capUnit 12 (2,1) 58 55 && capUnit 13 (1,1) 68 58 &&
    capUnit 17 (3,2) 41 61 := by decide +kernel

def box (D : Nat) (e : Z) : Bool :=
  let coords := (List.range 19).map (fun (i : Nat) => (i:Int)-9)
  (N D e).natAbs == 1 && pos D (add e (-1,0)) && pos D (add (9,0) (neg e)) &&
    coords.all fun a => coords.all fun b =>
      let x : Z := (a,b)
      (N D x).natAbs != 1 || !pos D (add x (-1,0)) || !pos D (add e (neg x))
theorem fundamental :
    box 5 (0,1) && box 8 (1,1) && box 12 (2,1) && box 13 (1,1) && box 17 (3,2) :=
  by decide +kernel

def assoc (D : Nat) (x p : Z) (j : Nat) (u : Z) : Bool :=
  (N D u).natAbs == 1 && mul D (power D p j) u == x

def rowWitness (D : Nat) (x y z a b h : Z) : Bool :=
  let M := fun (x y z : Z) => larger D (ab D x) (larger D (ab D y) (ab D z))
  add (add x y) z == (0,0) && add (mul D x a) (mul D y b) == (1,0) &&
  mul D (M x y z) (M (conj D x) (conj D y) (conj D z)) == h

theorem witnesses :
    rowWitness 5 (-1,1) (0,-1) (1,0) (0,1) (0,0) (1,1) &&
    rowWitness 8 (-3,2) (0,-4) (3,2) (-3,-2) (0,0) (17,12) &&
    rowWitness 13 (-17,2) (-15,-2) (32,0) (7,6) (-4,-4) (1024,0) &&
    rowWitness 17 (-151,59) (-92,-59) (243,0) (-3,-2) (146,-57) (22388,14337) &&
    rowWitness 17 (-41,16) (-11,-1) (52,-15) (-25,-16) (0,0) (1024,0) &&
    rowWitness 17 (-25,-16) (-12,1) (37,15) (-41,16) (0,0) (1024,0) &&
    rowWitness 17 (-5,2) (-4,3) (9,-5) (3,2) (0,0) (64,0) &&
    rowWitness 17 (-3,-2) (-1,-3) (4,5) (5,-2) (0,0) (64,0) := by decide +kernel

theorem factorizations :
    N 5 (-1,1) == -1 && N 5 (0,-1) == -1 && N 8 (-3,2) == 1 && N 8 (3,2) == 1 &&
    assoc 8 (0,-4) (0,1) 5 (-1,0) &&
    assoc 13 (-17,2) (1,-1) 5 (1,1) && assoc 13 (-15,-2) (0,1) 5 (2,-1) &&
    assoc 13 (32,0) (2,0) 5 (1,0) &&
    assoc 17 (-151,59) (1,1) 5 (2705,-1056) && assoc 17 (-92,-59) (2,-1) 5 (1649,1056) &&
    assoc 17 (243,0) (3,0) 5 (1,0) &&
    N 17 (-41,16) == 1 && N 17 (-25,-16) == 1 &&
    assoc 17 (-11,-1) (1,1) 7 (333,-130) && assoc 17 (52,-15) (2,-1) 10 (1649,1056) &&
    assoc 17 (-12,1) (2,-1) 7 (203,130) && assoc 17 (37,15) (1,1) 10 (2705,-1056) &&
    N 17 (-5,2) == -1 && N 17 (-3,-2) == -1 &&
    assoc 17 (-4,3) (2,-1) 5 (-25,-16) && assoc 17 (9,-5) (1,1) 6 (333,-130) &&
    assoc 17 (-1,-3) (1,1) 5 (-41,16) && assoc 17 (4,5) (2,-1) 6 (203,130) := by decide +kernel

theorem exceptionalNorm :
    mul 17 (3,2) (8,0) = add (power 17 (3,2) 2) (-1,0) ∧
    N 17 (1,1) = -2 ∧ N 17 (2,-1) = -2 ∧ N 8 (0,1) = -2 ∧
    N 13 (1,-1) = -3 ∧ N 13 (0,1) = -3 := by decide +kernel

end RealKFull
