/- Pure integer arithmetic for the four-term inequality.
   One unit of the index is a bin, high indices have offset 72000.
   State A means s = A/1000 in these units. The only computational result
   needed is validity of an explicit trial, not how it was constructed. -/
namespace DropFour.Num
structure Profile where
  lo : Nat → Nat
  hi : Nat → Nat
  f : Nat
  g : Nat
structure Sums where
  lo : Nat → Nat → Nat → Nat
  hi : Nat → Nat → Nat → Nat

def shiftL (A i : Nat) := 7*A/1000 + 10*i
def shiftH (A i : Nat) := (7*A+999)/1000 + 10*i + 16 - 696000
def lCut (A i : Nat) := shiftL A i / 7
def hCut (A i : Nat) := shiftH A i / 7

def fromL (q : Nat) := 30000000 + 105*q
def fromH (q : Nat) := 22440000 + 105*q
def fromFL (i : Nat) := 31560000 + 79*i
def fromFH (i : Nat) := 22080000 + 79*(i+1)

def loEnd (q : Nat) := min 120000 q
def loStart (q : Nat) :=
  loEnd q - min 80000 (60000+(200*q-13440000)/156)
def freeEnd (i : Nat) := (38976000+1137*i)/1000
def reach (i : Nat) := (38976000+1137*(i+1)+999)/1000
def width (i : Nat) := if i < 30000 then 60000 else
  (min 80000 (min ((64000+7*i)/5) (min ((2367000+116*i)/105) ((2476800+94*i)/93))))
def freeStart (i : Nat) := reach i - width i
def freeCut (i : Nat) := (38976000+1137*(i+1)+72000000+999-136440000)/1000
def notchPart (u w a v : Nat) := ((u-4)*(v+w)-a*w)/(v+w)
def notchEnd (i : Nat) :=
  (min (notchPart (freeEnd i) (i+1) 109600 30000) (min (notchPart (freeEnd i) (i+1) 118000 33000) (min (notchPart (freeEnd i) (i+1) 141200 43500) (notchPart (freeEnd i) (i+1) 160000 52800))))
def copyEnd (i : Nat) := min (min 60000 (freeEnd i)) (notchEnd i)

def pad (a u : Nat) := (4*(u-a)+5-240000)/6
def halfRow (S : Sums) (f A a u : Nat) :=
  S.lo A a (min u 60000) + (u-60000)*f
def low (S : Sums) (f A a u : Nat) :=
  halfRow S f A a u + halfRow S f A (a+pad a u) (u-pad a u)
def high (S : Sums) (A q : Nat) :=
  S.lo A (q-72000) 60000 + S.hi A (max 60000 (q-72000)) 180000
def mainL (S : Sums) (f q : Nat) := low S f (fromL q) (loStart q) (loEnd q)
def mainH (S : Sums) (q : Nat) := high S (fromH q) q
def freeL (S : Sums) (f i : Nat) := low S f (fromFL i) (freeStart i) (freeEnd i)
def freeH (S : Sums) (i : Nat) := high S (fromFH i) (freeCut i)
def copied (S : Sums) (i : Nat) :=
  S.lo (fromFL i) (freeStart i) (copyEnd i)

def sumAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => sumAux f k (a+f k)
def acc (f : Nat → Nat) (n : Nat) := sumAux f n 0
def auxTotal (S : Sums) (f : Nat) :=
  acc (freeL S f) 60000 + acc (fun i => freeH S (60000+i)) 120000 +
    acc (copied S) 30000

def check (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => if p k then check p k else false

structure Prefix where
  l : Nat → Nat
  h : Nat → Nat
def diff (p sh : Nat → Nat) (a b : Nat) :=
  if a < b then p (sh b) - p (sh a) else 0
def fast (p : Prefix) : Sums where
  lo A := diff p.l (shiftL A)
  hi A := diff p.h (shiftH A)

def okPre (p : Prefix) (v : Profile) : Bool :=
  check (fun i => p.l (i+10) == p.l i + v.lo (i/7)) 1008000 &&
  check (fun i => p.h (i+10) == p.h i + v.hi (i/7)) 1512000
def okVal (p : Prefix) (v : Profile) : Bool :=
  let S := fast p
  check (fun i => let q := 19200+i
                  decide (v.lo q ≤ 30000000 ∧ 544700*v.lo q ≤ 4*mainL S v.f q)) 124801 &&
  check (fun q => decide (v.hi q ≤ 30000000 ∧ 544700*v.hi q ≤ 4*mainH S q)) 216001 &&
  decide (v.f ≤ 30000000 ∧ 0 < v.g ∧ v.g ≤ 30000000 ∧
    544700*v.f ≤ 4*240000*v.g ∧ 544700*240000*v.g ≤ 4*auxTotal S v.f)

def certify (p : Prefix) (v : Profile) := okPre p v && okVal p v

-- The next code is only used to produce a candidate.
def lookup (a : Array Nat) (i : Nat) := a[i]?.getD 0
def prefixArray (f : Nat → Nat) (size : Nat) : Array Nat := Id.run do
  let mut a := Array.emptyWithCapacity (size+10)
  for _ in [:10] do a := a.push 0
  for i in [:size] do a := a.push (lookup a i + f (i/7))
  return a
def mkPrefix (v : Profile) : Prefix :=
  ⟨lookup (prefixArray v.lo 1008000),lookup (prefixArray v.hi 1512000)⟩
def tab (f : Nat → Nat) (size : Nat) : Array Nat := Id.run do
  let mut a := Array.emptyWithCapacity size
  for i in [:size] do a := a.push (f i)
  return a
def trial : Nat → Profile
  | 0 => ⟨fun _ => 10000000,fun _ => 10000000,10000000,10000000⟩
  | d+1 =>
    let v := trial d
    let S := fast (mkPrefix v)
    let l := tab (fun q => if q < 19200 then 0 else mainL S v.f q / 135000) 144001
    let h := tab (fun q => mainH S q / 135000) 216001
    ⟨lookup l,lookup h,16*v.g/9,auxTotal S v.f / 32400000000⟩

def fullTest : Bool :=
  let v := trial 26
  certify (mkPrefix v) v
end DropFour.Num
