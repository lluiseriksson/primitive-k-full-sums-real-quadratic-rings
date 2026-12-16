import Init
namespace RealKFull
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def scale := 10^13
def partialLog (a b : Nat) : Nat :=
  (List.range 13).foldl (fun s i =>
    let j := 2*i+1
    s + 2*scale*(a-b)^j / (j*(a+b)^j)) 0

def logCert (a b e floor : Nat) : Bool :=
  let d := b*2^e
  let l := partialLog a d + e * partialLog 2 1
  decide (0 < b ∧ d ≤ a ∧ a ≤ 2*d ∧
    floor*100000 < l ∧ l + (e+1)*14 < (floor+1)*100000)

theorem tailBound : 2*scale*9 < 27*8*3^27 := by decide
theorem logTable :
    logCert 2 1 0 69314718 && logCert 3 1 1 109861228 &&
    logCert 5 1 2 160943791 && logCert 13 1 3 256494935 &&
    logCert 11 1 3 239789527 && logCert 17 1 4 283321334 &&
    logCert 19 1 4 294443897 && logCert 27 2 3 260268968 &&
    logCert 4357 1000 2 147178374 && logCert 17256 10000 0 54557481 &&
    logCert 1852 1000 0 61626613 && logCert 100 1 6 460517018 &&
    logCert 62831852 (10^7) 2 183787704 &&
    logCert 1000000 381966 1 96242367 := by decide +kernel

def harmonic := (List.range 100).foldl (fun s j => s + scale / (j+1)) 0
def atanPart (p n parity : Nat) :=
  ((List.range n).filter (fun i => i%2 == parity)).foldl (fun s i =>
    s + scale/((2*i+1)*p^(2*i+1))) 0

theorem machin :
    31415926*10^6 + 16*(atanPart 5 8 1 + 4) + 4*(atanPart 239 5 0 + 3)
    < 16*atanPart 5 8 0 + 4*atanPart 239 5 1 := by decide +kernel
theorem gammaBound :
    (241508000 + 460517019 + 500000)*100000 < harmonic + 183787704*100000 :=
  by decide +kernel
theorem fee :
    100*69314719+626*109861229+34*283321335+368*33454000 <
    160*160943791+88*239789527+38*294443897+164*241508000 := by decide
theorem overweight :
    260268969 < 2*130200000 ∧
    30*10^8 > 5*69314719 + 3*109861229 + 12*(33454000+130200000) ∧
    26*10^8 > 2*69314719 + 3*109861229 + 12*(33454000+130200000) := by decide

theorem selection :
    5*10^12 < (3000000-2*381966)^2 ∧ 96242368 < 2*48122000 ∧
    381966*10^6 < (10^6-381966)^2 := by decide

theorem archSix :
    618^2 < 381966 ∧ 7256^3 > 382*10^9 ∧ 54557482 < 2*27280000 ∧
    852^3 > 618034*1000 ∧ 2*69314719+3*61626614 < 12*27280000 := by decide

theorem leader :
    3*2087*10^6 < 2087^3 ∧ (2087^3-3*2087*10^6)^2 > 8*10^18 ∧
    2087^2 < 4357000 ∧ 147178375 < 4*36800000 := by decide

def cells : List (Nat × Nat) := [
  (20207,20070),(20409,20000),(20607,19929),(20801,19856),
  (20992,19783),(21180,19708),(21364,19632),(21545,19554),
  (21723,19474),(21898,19393),(22071,19310),(22240,19225),
  (22408,19138),(22572,19049),(22735,18958),(22895,18864),
  (23053,18767),(23208,18667),(23362,18564),(23514,18457),
  (23664,18346),(23812,18231),(23958,18110),(24102,17984),
  (24245,17851),(24385,17710),(24525,17559),(24663,17396),
  (24799,17218),(24934,17018),(25067,16788),(25199,16499)]

def cubic (u v z : Nat) : Bool :=
  decide (27*32*v^2*z^3*10^24 < (32*z^3-2*u*10^12)^3)
theorem archTwelve : cells.length = 32 ∧ (cells.zipIdx.all fun r =>
    let i := r.2
    cubic (33+i) (33+i) r.1.1 && cubic (33+i) (32-i) r.1.2 &&
    decide (r.1.1*r.1.2 < 435700000)) = true := by decide +kernel

/-- Twice the contact and derivative depths, weight in thousandths. -/
def test (c d j w e f g : Nat) : Bool :=
  let charge := if j = 0 then 2*69314719-109861228 else 2*69314719+109861229
  logCert (d^2*(2*c-d)^2*1000^4) (384*w^4) e f &&
  decide (8*w ≤ 3000*d ∧ d ≤ c ∧ 1000*(2*c-d) ≤ 8*w ∧
    92000*g + 18*w*charge + 17000*c*10^8 < 36*w*f + 144*w*10^8)

theorem gainRows :
    test 2 2 0 436 0 14239831 31262342 &&
    test 2 2 1 331 1 124449378 14878602 &&
    test 6 4 0 1233 0 14302835 82082528 &&
    test 6 4 1 1000 1 98082925 35414709 &&
    test 10 8 0 2135 0 14418724 149420226 &&
    test 10 8 1 1622 1 124341400 69156625 &&
    test 12 10 0 2578 0 14458667 181849129 &&
    test 12 10 1 1959 1 124290573 84921635 &&
    test 14 12 0 3020 0 14332086 213938527 &&
    test 14 12 1 2294 1 124316011 100428661 &&
    test 16 14 0 3460 0 14314126 245818291 &&
    test 16 14 1 2628 1 124332321 115776409 &&
    test 7 5 0 1462 0 14346098 99465213 &&
    test 9 7 1 1453 1 124244675 61121364 &&
    test 4 2 1 750 0 16989903 12001123 := by decide +kernel

theorem edgeLogs :
    logCert 4 3 0 28768207 && logCert 9 8 0 11778303 &&
    logCert 3 2 0 40546510 := by decide +kernel

theorem edgeGains :
    test 4 2 0 750 0 16989903 44200000 ∧
    92*45500000 + 36*11778304 + 18*(2*69314719-109861228)
      < 36*28768207 + 5*10^8 + 36*10^8 ∧
    184*19000000 + 18*(2*69314719+109861229)
      < 36*(28768207+11778303)+72*40546510+36*10^8 := by decide +kernel
end RealKFull
