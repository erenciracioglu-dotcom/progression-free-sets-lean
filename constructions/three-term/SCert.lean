/- Pure integer arithmetic for the signed-state inequality.
   One unit of the index is a bin, high indices have offset 72000.
   State A means s = A/5000 in these units. The only computational result
   needed is validity of an explicit trial, not how it was constructed. -/
namespace DropThree.Num
structure Profile where
  lo : Nat → Nat
  hi : Nat → Nat
  f : Nat
  g : Nat
structure Sums where
  lo : Nat → Nat → Nat → Nat
  hi : Nat → Nat → Nat → Nat

def shiftL (A i : Nat) := A / 200 + 37*i
def shiftH (A i : Nat) := (A+199)/200 + 37*i + 61 - 2640000
def lCut (A i : Nat) := shiftL A i / 25
def hCut (A i : Nat) := shiftH A i / 25

def fromL (q : Nat) := 156720000 - 260*q
def fromH (q : Nat) := 175440000 - 260*q
def fromFL (i : Nat) := 158640000 - 110*i
def fromFH (i : Nat) := 171840000 - 110*(i+1)

def loEnd (q : Nat) := min 120000 q
def loStart (q : Nat) := loEnd q - 60000
def freeEnd (i : Nat) := (40896000+1163*i)/1000
def reach (i : Nat) := (40896000+1163*(i+1)+999)/1000
def width (i : Nat) := if i < 30000 then 60000 else
  (min 60000 (min ((192000+19*i)/15) (min ((291000+16*i)/15) ((297600+11*i)/12))))
def freeStart (i : Nat) := reach i - width i
def freeCut (i : Nat) := (40896000+1163*(i+1)+72000000+999-139560000)/1000
def notchPart (u w a v : Nat) := ((u-4)*(v+w)-a*w)/(v+w)
def notchEnd (i : Nat) :=
  (min (notchPart (freeEnd i) (i+1) 101600 30000) (min (notchPart (freeEnd i) (i+1) 109200 33000) (min (notchPart (freeEnd i) (i+1) 115600 36000) (notchPart (freeEnd i) (i+1) 120000 38400))))
def copyEnd (i : Nat) := min (min 60000 (freeEnd i)) (notchEnd i)

def low (S : Sums) (f A a u : Nat) :=
  2*(S.lo A a (min u 60000) + (u-60000)*f)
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
  check (fun i => p.l (i+37) == p.l i + v.lo (i/25)) 3600000 &&
  check (fun i => p.h (i+37) == p.h i + v.hi (i/25)) 5400000
def okVal (p : Prefix) (v : Profile) : Bool :=
  let S := fast p
  check (fun i => let q := 19200+i
                  decide (v.lo q ≤ 30000000 ∧ 538150*v.lo q ≤ 4*mainL S v.f q)) 124801 &&
  check (fun q => decide (v.hi q ≤ 30000000 ∧ 538150*v.hi q ≤ 4*mainH S q)) 216001 &&
  decide (v.f ≤ 30000000 ∧ 0 < v.g ∧ v.g ≤ 30000000 ∧
    538150*v.f ≤ 4*240000*v.g ∧ 538150*240000*v.g ≤ 4*auxTotal S v.f)

def certify (p : Prefix) (v : Profile) := okPre p v && okVal p v

-- The next code is only used to produce a candidate.
def lookup (a : Array Nat) (i : Nat) := a[i]?.getD 0
def prefixArray (f : Nat → Nat) (size : Nat) : Array Nat := Id.run do
  let mut a := Array.emptyWithCapacity (size+37)
  for _ in [:37] do a := a.push 0
  for i in [:size] do a := a.push (lookup a i + f (i/25))
  return a
def mkPrefix (v : Profile) : Prefix :=
  ⟨lookup (prefixArray v.lo 3600000),lookup (prefixArray v.hi 5400000)⟩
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
end DropThree.Num
