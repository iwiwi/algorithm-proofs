module

meta import Solution
import Solution

set_option autoImplicit false
/-! Executable smoke tests only. Neither Solution nor Challenge imports
this module. Integer masks give an independent enumeration of all cuts. -/

open MSSC

def matchesArray : Datum → List Int → Bool
  | .nil, [] => true
  | .cons (.signed i) xs, j::ys => i == j && matchesArray xs ys
  | _, _ => false

/-- Independent check of the initial scan. Try every candidate width
up to the bound for this test and take the first one that works. -/
def headerMatches (n b : Nat) (xs ys : List Int) (input : Datum) : Bool :=
  let k := ((List.range (b+1)).find? fun j =>
    (xs++ys).all fun v => decide (v.natAbs < 2^j)).getD (b+1)
  match execute 100000 Header.prepare input with
  | some (.pair (.num m) (.pair (.num c) (.pair u v))) =>
      n == m && k == c && matchesArray u xs && matchesArray v ys
  | _ => false

def testArrays (n b : Nat) (f g : Nat → Int) (groupedOnly : Bool := false) : Bool :=
  let xs := List.range (2^n)
  let raw := Datum.pair (.store ((xs.map f).map Datum.signed)) (.store ((xs.map g).map Datum.signed))
  let memory := Datum.pair (.num n) (.pair (.num b) raw)
  let expected := xs.map fun s =>
    ((List.range (s+1)).filter (fun a => a &&& s == a)).foldl
      (fun z a => min z (f a + g (s ^^^ a))) (f 0 + g s)
  let indices := xs.map fun s =>
    (((List.range (s+1)).find? (fun a =>
      a &&& s == a && f a + g (s ^^^ a) == expected.getD s 0)).getD (s+1) : Int)
  if !headerMatches n b (xs.map f) (xs.map g) raw then false
  else if groupedOnly then
    match dispatch 100000 quadraticWitness memory, dispatch 100000 blockWitness memory with
    | some (.pair u v), some (.pair a b') =>
      matchesArray u expected && matchesArray v indices &&
      matchesArray a expected && matchesArray b' indices
    | _, _ => false
  else match execute 100000 Header.values raw, execute 100000 Header.both raw,
      dispatch 100000 peakAlgorithm memory, dispatch 100000 Header.serial raw,
      dispatch 100000 quadraticAlgorithm memory, dispatch 100000 quadraticWitness memory,
      dispatch 100000 blockAlgorithm memory, dispatch 100000 blockWitness memory,
      dispatch 100000 (digitAlgorithm 3) memory, dispatch 100000 (digitWitness 3) memory,
      pipeline Witness.Start.prepare.program Reserve.program Witness.Finish.recover.program
        100000 n b (xs.map f) (xs.map g) with
  | some result, some (.pair h w), some v, some (.pair a b'),
    some q, some (.pair r u), some z, some (.pair l j), some z', some (.pair l' j'),
    some (.pair c d) =>
      matchesArray z' expected && matchesArray l' expected && matchesArray j' indices &&
      matchesArray z expected && matchesArray l expected && matchesArray j indices &&
      matchesArray q expected && matchesArray r expected && matchesArray u indices &&
      matchesArray c expected && matchesArray d indices &&
      matchesArray result expected && matchesArray h expected && matchesArray w indices &&
      matchesArray v expected && matchesArray a expected && matchesArray b' indices &&
      stream (.localRun algorithm) 100000 (kept n) b (n-kept n) (xs.map f) (xs.map g) == some expected &&
      repeatPass Reserve.program 100000 n b (xs.map f) (xs.map g) (passes n) (ceilingArray n b) == some expected
  | _, _, _, _, _, _, _, _, _, _, _ => false

def buildRow (p : Nat) (f : Nat → Int) :=
  Datum.build true ((List.range (2^p)).map fun i => Datum.pair (.num i) (.signed (f i)))

def productCheck (p : Nat) (f g : Nat → Int) : Bool :=
  let u := Datum.pair (.num p) (.pair (buildRow p f) (buildRow p g))
  match execute 20000 Shifts.Plan.cost.program u with
  | some v => (List.range (2^p + 2)).all fun z =>
      match v.lookup (.num z) with
      | .signed w => w == cyclic (2^p) f g z
      | _ => false
  | none => false

def signedBlock (i : Nat) : Int := if i%2=0 then i+1 else -((i:Int)+1)
def oppositeBlock (i : Nat) : Int := (3-(i:Int)) * 2^137 + i%11

def streamCheck (k : Nat) : Bool :=
  let a : Int := 2^k - 1
  let one := fun (key : Nat) (v : Int) => Datum.pair (.num key) (.signed v)
  let data := [[one 1 a, one 0 (-a)], [], [one 0 (-a), one 1 7, one 1 (-a)], [one 0 a]]
  let entry := fun l => Datum.pair .nil (.store (l.map fun d => Datum.store [d]))
  let input := Datum.pair .nil (.store (data.map entry))
  let body := Producer.many (.prep (.atom .snd) (.many (.send (.atom .snd))))
  match dispatch 200 (.gather true body) input, dispatch 200 (.gather false body) input with
  | some u, some v =>
    (u.lookup (.num 0)).integer == -a && (u.lookup (.num 1)).integer == 7 &&
    (u.lookup (.num 2)).integer == 0 &&
    matchesArray (v.lookup (.num 0)) [-a,-a,a] &&
    matchesArray (v.lookup (.num 1)) [a,7,-a] &&
    matchesArray (v.lookup (.num 2)) [] &&
    (dispatch 1 (.gather true body) input).isNone
  | _, _ => false

/-! Exercise the sharing and correction programs directly, below
the cutoff of the complete algorithms. A six-bit mask consists of a
three-bit prefix and a three-bit suffix. Both left ranks are one.
The test addresses have two bits and the cyclic modulus is four. -/

namespace Sharing

def word (w i : Nat) := ((List.range w).reverse.map (fun j => i.testBit j))
def pack (v : Mask) := Datum.store (v.map Datum.flag)
def key (a b s : Nat) := Datum.pair (.pair (pack (word 3 a)) (pack (word 3 b))) (pack (word 3 s))

abbrev Source := Nat → Int

structure Data where
  x : Source
  y : Source
  z : Source
  f : Source
  g : Source

def values (f : Source) (s : Mask) : Int :=
  if s.length == 6 && (f (index s)).natAbs < 2^300 then f (index s) else 0

def table (f : Source) := Datum.build true <| (List.range 64).map fun i =>
  Datum.pair (pack (word 6 i)) (.signed (f i))

def trial (u : Data) : Probe :=
  ⟨3,1,1,1,3,2,2,by decide,2,by decide,values u.x,values u.y,values u.z,values u.f,values u.g,0⟩

def env (u : Data) (c : Code) (d : Mask) (r : Pair) :=
  (values u.x,values u.y,values u.z,values u.f,values u.g,c,d,r)

def input (u : Data) (c : Code) (d : Mask) (r : Pair) : Datum :=
  .pair (table u.x) (.pair (table u.y) (.pair (table u.z) (.pair (table u.f)
    (.pair (table u.g) (.pair (.store (c.map pack)) (.pair (pack d) (.pair (pack r.1) (pack r.2))))))))

def size (_ : Unit) := 6

theorem bound (f : Source) : ShortTable size (fun _ => values f) := by
  apply Small.int
  apply (Small.const (2^300 : Nat)).le
  intro z
  simp only [values,Bool.and_eq_true,decide_eq_true_eq]
  split
  · next h => exact Nat.le_of_lt h.2
  · exact Nat.zero_le _

def ready (u : Data) (c : Code) (d : Mask) (r : Pair) :
    Ready size (fun _ => env u c d r) (fun _ => trial u) := by
  let h := Fast.id (n := size) (fun _ => env u c d r)
  exact ⟨.const _ 3,.const _ 1,.const _ 1,.const _ 1,.const _ 3,.const _ 2,
    .const _ 2,.const _ 2,⟨h.fst,bound _⟩,⟨h.snd.fst,bound _⟩,⟨h.snd.snd.fst,bound _⟩,
    ⟨h.snd.snd.snd.fst,bound _⟩,⟨h.snd.snd.snd.snd.fst,bound _⟩,.int _ 0⟩

def tiny : SplitPlan :=
  ⟨6,3,3,2,1,1,1,1,1,1,0,100000,0,Band.b001.bias,rfl,rfl,rfl,rfl,
    Band.b001.left_pos,Band.b001.move_pos,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

def clean (u : Data) (c : Code) (hc : c.length = 3) : Program :=
  let h := Fast.id (n := size) (fun _ => env u c [] ([],[]))
  let a := h.snd.snd.snd.snd.snd.fst.see (Small.const c)
  ((ready u c [] ([],[])).clean a (fun _ => hc) (fun _ => show 2 ≤ 3 by decide)).program

def samples (u : Data) (c : Code) (r : Pair) : Program :=
  let h := (Fast.id (n := size) (fun _ => env u c [] r)).snd.snd.snd.snd.snd
  let a := h.fst.see (Small.const c)
  let b := h.snd.snd.see (Small.const r)
  ((ready u c [] r).samples a b).value.code.program

def debits (u : Data) (c : Code) (d : Mask) (hd : d.length = 3) : Schedule :=
  let h := (Fast.id (n := size) (fun _ => env u c d ([],[]))).snd.snd.snd.snd.snd
  let v := h.snd.fst.see (Small.const d)
  let p := (ready u c d ([],[])).flowDebits (t := fun _ => tiny) v (fun _ => hd)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  .gather true p.producer

/-- Direct calculation on integers. Give the donor left mask its
displacement before imposing the left rank. -/
def raw (u : Data) (a b s d : Nat) : Int :=
  let i := a ^^^ (d &&& (7 ^^^ b))
  if i ∈ [1,2,4] then
    ([1,2,4] : List Nat).foldl (fun t v =>
      let l := 8*i+v
      let r := 8*b+(s ^^^ v)
      if s &&& v == v && (u.x l + u.y r - u.z (8*(a+b)+s))%4 == 0 then t+u.f l*u.g r else t) 0
  else 0

def test (u : Data) (p q : Nat) : Bool := Id.run do
  let c := ([4,2,1] : List Nat).map fun j => [p &&& j == j, q &&& j == j]
  let deltas := [p,q,p ^^^ q]
  let some res := execute 50000 (clean u c rfl) (input u c [] ([],[])) | return false
  let mut payload := []
  for r in selected 3 1 2 c do
    let some recs := execute 50000 (samples u c r) (input u c [] r) | return false
    payload := recs.items ++ payload
  let groups := Datum.build false payload
  let mut bills := []
  for d in deltas do
    let some debit := dispatch 50000 (debits u c (word 3 d) rfl) (input u c (word 3 d) ([],[]))
      | return false
    bills := (d,debit) :: bills
  let mut count := 0
  for a in [1,2,4] do
    for b in [1,2,4] do
      if a == b then continue
      for s in [3,5,6] do
        let tag := key a b s
        let direct := raw u a b s 0
        let want := direct + (deltas.map (raw u a b s)).sum
        let vals := (groups.lookup tag).items
        if vals.isEmpty || !(vals.all (fun v => (v.integer == want))) then return false
        if (res.lookup tag).integer != direct then return false
        for (d,acc) in bills do
          if (acc.lookup tag).integer != raw u a b s d then return false
        count := count + 1
  return count == 18

def all : Bool :=
  let h : Int := 2^249-1
  let x := fun i : Nat => h-(i%3 : Nat)
  let y := fun i : Nat => -h+(i%4 : Nat)
  let z := fun i : Nat => (i%5 : Nat) - (2 : Int)
  let f := fun i : Nat => if i%2 == 1 then h else (i:Int) - h
  let g := fun i : Nat => ((i%13:Int) - 5)*h
  let zero := fun _ : Nat => (0 : Int)
  let one := fun _ : Nat => (1 : Int)
  [Data.mk x y z f g, Data.mk zero zero zero one one, Data.mk zero zero zero f g].all fun u =>
    [(3,5),(6,6),(0,0)].all fun (p,q) => test u p q

end Sharing

namespace DigitTests

open Heavy

/- Exercise both conversion programs without enumerating a prime pool.
The synthetic intermediate stack comes from exhaustive signed prefix minima. -/

abbrev Large := {p : Input // 2^(p.n/3) ≤ p.b+1}
def src : Big (fun z : Large => scale z.val) (fun z => z.val.data) Subtype.val :=
  ⟨Fast.id _,dimension,precision,fun z => z.property⟩

def splitProgram : Program :=
  (src.load.save (((src.tree.attach _).leaves (Fast.id _).snd).budget src.fee)).program

def mergeProgram : Program :=
  let t (z : Large) := depth z.val.n (z.val.b+1)
  let r (z : Large) := complete z.val.n
  let a (z : Large) := (start z.val).stack (r z) (t z) (2^t z)
  ((src.tree.attach a).decode (r:=r) (fun _ => complete_full _) (Fast.id _).snd).program

def key (m : Mask) := Datum.store (m.map Datum.flag)

def tab (n : Nat) (v : Nat → Int) :=
  Datum.build true (((cube n).zip (List.range (2^n))).map fun p =>
    Datum.pair (key p.1) (.signed (v p.2)))

def sameTable (n : Nat) (d : Datum) (v : Nat → Int) : Bool :=
  ((cube n).zip (List.range (2^n))).all fun p =>
    match d.lookup (key p.1) with
    | .signed u => u == v p.2
    | _ => false

def conversion (n b : Nat) : Bool :=
  let k : Int := 2^b-1
  let f := fun i : Nat => if i%3=0 then -k else k-(i%2:Int)
  let g := fun i : Nat => if i%2=0 then k else -k
  let x := Datum.pair (.num n) (.pair (.num b) (.pair (tab n f) (tab n g)))
  let w := stride n
  let m := 2^depth n (b+1)
  let B : Int := 2^w
  let read := fun (v : Nat → Int) (j i : Nat) => (v i + 2^b) / 2^(j*w)
  let best := fun (j s : Nat) =>
    ((List.range (s+1)).filter (fun a => a &&& s == a)).foldl
      (fun t a => min t (read f j a + read g j (s ^^^ a))) (read f j 0 + read g j s)
  let a := Datum.store ((List.range m).map fun j =>
    tab n fun s => best j s - best (j+1) s * B)
  match execute 100000 splitProgram x, execute 100000 mergeProgram (.pair x a) with
  | some nodes, some root =>
    sameTable n root (best 0) &&
    (List.range m).all fun i =>
      let u := Datum.head .nil (nodes.lookup (.num i))
      u.fst.natural == n && u.snd.fst.natural == w &&
      sameTable n u.snd.snd.fst (fun s => read f (m-1-i) s % B) &&
      sameTable n u.snd.snd.snd (fun s => read g (m-1-i) s % B)
  | _, _ => false

structure Case where
  q : Digit
  s : Mask
  l : List Item
  valid : s ∈ cube q.n
  width : q.w = stride q.n
  nonempty : 0 < l.length
  legal : ∀ a ∈ l, Eligible s a

def Case.size (c : Case) := c.q.n + bits c.l.length
def Case.data (c : Case) := (c.q.data,c.s,c.l)

def caseRow : Row Case.size Case.data Case.q Case.s Case.l :=
  let x := Fast.id (n:=Case.size) Case.data
  ⟨⟨x.fst,(Poly.base _).mono fun _ => Nat.le_add_right ..,Case.width⟩,
   Case.valid,x.snd.fst,x.snd.snd,Case.nonempty,Case.legal,
   (Poly.base _).mono fun _ => Nat.le_add_left ..⟩

/- Check the grouped scan, including ties and an empty last piece.
All cuts in these synthetic rows have a single-bit union. -/
def grouped (n m : Nat) : Bool :=
  let w := stride n
  let z := key (zeros n)
  let s := key (true :: zeros (n-1))
  let B : Int := 2^w
  let u := Datum.build true [.pair z (.signed (B-1)),.pair s (.signed 0)]
  let v := Datum.build true [.pair z (.signed 1),.pair s (.signed (B-1))]
  let block := Datum.pair (.num n) (.pair (.num w) (.pair u v))
  let row := Datum.store ((List.range m).map fun i =>
    if i+1=m then .pair s (.pair z (.signed 0))
    else if i%2=0 then .pair z (.pair s (.signed 0))
    else .pair s (.pair z (.signed 1)))
  match dispatch 100000 caseRow.grouped.schedule (.pair block (.pair s row)) with
  | some (.signed t) => t == 1
  | _ => false

/- Inject a short prime list and its matching cache for this component
test only. All chosen primes exceed the possible differences. -/
def usePair {A B C D I : Type} [Model A] [Model B] [Model C] [Model D]
    {n b v : I → Nat} {x : I → A} {f : I → B} {g : I → C} {z : I → D}
    (a : Fast n (fun i => (x i,f i,g i)) f → Fast n (fun i => (x i,f i,g i)) g →
      Act n v (fun i => (x i,f i,g i)) z b) : Schedule :=
  let t := (Fast.id (n:=n) (fun i => (x i,f i,g i))).snd
  (a t.fst t.snd).schedule

def anchorProgram : Schedule :=
  let aux (c : Case) := (keys c.q.w,c.q.cache)
  usePair (x:=Case.data) (f:=poolOf Case.q) (g:=fun c => c.q.cache)
    (fun u v => (caseRow.attach aux).anchor u v (fun _ => 1))

def anchor (m k : Nat) : Bool :=
  let n := 9
  let z := key (zeros n)
  let u := Datum.build true [.pair z (.signed 0)]
  let v := Datum.build true [.pair z (.signed 1)]
  let block := Datum.pair (.num n) (.pair (.num 4) (.pair u v))
  let row := Datum.store ((List.range m).map fun i =>
    Datum.pair z (.pair z (.signed (if i < k then 1 else 0))))
  let primes := [53,59,61,67,71,73,79]
  let dict := Datum.build false (primes.map fun p =>
    Datum.pair (.num p) (.pair u (.pair v (.signed 16))))
  let input := Datum.pair (.pair block (.pair z row))
    (.pair (.store (primes.map Datum.num)) dict)
  match dispatch 100000 anchorProgram input with
  | some (.signed t) => t == if 2*k ≥ m then 17 else 1
  | _ => false

def run : IO Unit := do
  for n in [0,1,3] do
    for b in [1,4,10,17] do
      unless conversion n b do throw <| IO.userError s!"Incorrect digit conversion for n={n} and b={b}"
  for n in [1,9,18,27] do
    for m in [1,2,3,4,5,7,8,9,15,16,17] do
      unless grouped n m do throw <| IO.userError s!"Incorrect serial minimum for n={n} and length={m}"
  for k in [0,1,2,3,4,6,7,8,15,16,31,32,33,63,64,65,128] do
    unless anchor 128 k do throw <| IO.userError s!"Incorrect center with {k} leading high entries"
  IO.println "The center program passed 17 reduced-pool tests using 128 entries each."
  IO.println "Both conversion programs passed 12 tests. The serial minimum passed 44 scans."

end DigitTests


namespace PrecisionTests

/- The wide branch uses its full program and threshold. Use four
levels on the ordinary side to keep its program tree small. -/
def both : Schedule :=
  .seq (.localRun (.pair (.atom .copy) Ultra.gate.program))
    (.test (.localRun Ultra.packed) (digitWitness 3))

def oracle (n : Nat) (f g : Nat → Int) :=
  (List.range (2^n)).map fun s =>
    ((List.range (s+1)).filter (fun a => a &&& s == a)).foldl (fun p a =>
      let v := f a + g (s ^^^ a)
      if v < p.1 then (v,(a:Int)) else p) (f 0+g s,(0:Int))

def check (n b : Nat) (f g : Nat → Int) : Bool :=
  let l := List.range (2^n)
  let x := arrays n b (l.map f) (l.map g)
  let answer := oracle n f g
  match execute 100000 Ultra.gate.program x, dispatch 100000 both x with
  | some (.flag large), some (.pair v w) =>
    large == decide (2^(n*n+3*n) ≤ b) && matchesArray v (answer.map Prod.fst) &&
    matchesArray w (answer.map Prod.snd)
  | _, _ => false

def sweep (n b : Nat) (f g : Nat → Int) : Bool :=
  let l := List.range (2^n)
  let x := arrays n b (l.map f) (l.map g)
  let answer := oracle n f g
  match execute 100000 Ultra.packed x with
  | some (.pair v w) =>
    matchesArray v (answer.map Prod.fst) &&
    matchesArray w (answer.map Prod.snd)
  | _ => false

def small : IO Unit := do
  for (n,b) in [(0,0),(1,0),(1,1),(1,3),(1,7),(1,15),(2,0),(2,2)] do
    let z : Int := 2^b-1
    let f := fun i : Nat => if i%2=0 then z else -z
    let g := fun i : Nat => if i%3=0 then -z else z
    unless sweep n b f g do
      throw <| IO.userError s!"Incorrect additive bound program at n={n}, b={b}"
  IO.println "The direct digit program passed eight tests below the gate threshold."

def run : IO Unit := do
  for (n,b) in [(0,0),(0,1),(0,1025),(1,15),(1,16),(1,17),(1,130)] do
    let z : Int := 2^b-1
    let f := fun i : Nat => if i=0 then z else -z
    unless check n b f (fun _ => z) do
      throw <| IO.userError s!"Incorrect precision branch at n={n}, b={b}"
  unless check 1 16 (fun _ => 0) (fun _ => 0) do
    throw <| IO.userError "Incorrect precision test on ties"
  IO.println "The precision gate and both branches passed eight array tests."

def splitCheck (m n b : Nat) (f g : Nat → Int) : Bool :=
  let l := List.range (2^n)
  let answer := oracle n f g
  let leaf := Schedule.seq both (.localRun (.atom .fst))
  match tuned Wide.prepare.program leaf Wide.recover.program 100000 m n b (l.map f) (l.map g) with
  | some (.pair v w) =>
    matchesArray v (answer.map Prod.fst) && matchesArray w (answer.map Prod.snd)
  | _ => false

def splits : IO Unit := do
  for n in List.range 4 do
    for m in List.range (n+1) do
      for b in [0,9] do
        let z : Int := 2^b-1
        let f := fun i : Nat => if i%3=1 then -z else z
        let g := fun i : Nat => if i%4=3 then z else -z
        unless splitCheck m n b f g do
          throw <| IO.userError s!"Incorrect split at m={m}, n={n}, b={b}"
  unless splitCheck 1 2 14 (fun x => if x%2=0 then 8192 else -8192) (fun _ => 1) do
    throw <| IO.userError "Incorrect split using the wide branch"
  IO.println "All split depths passed 21 tests, including ties across separate leaves."

end PrecisionTests

public def main : IO Unit := do
  PrecisionTests.run
  PrecisionTests.small
  PrecisionTests.splits
  DigitTests.run
  unless Sharing.all do
    throw <| IO.userError "Incorrect coefficient, correction or cleaned output"
  IO.println "Nine sharing tests passed, including repeated columns, zero columns and 249-bit weights."
  for k in [0,1,2,31,63,65,129,257,1025] do
    unless streamCheck k do
      throw <| IO.userError s!"Incorrect streamed updates at width {k}"
  IO.println "Nested streaming passed 9 tests for order, cancellation, missing keys and insufficient fuel."
  for n in List.range 6 do
    let k : Int := 2^257 - 1
    let f := fun i : Nat => if i%3=1 then k else -k+i
    let g := fun i : Nat => if i%3=0 then k-i else -k
    unless testArrays n 257 f g && testArrays n 257 g f &&
        testArrays n 257 (fun _ => -k) (fun _ => -k) &&
        testArrays n 0 (fun _ => 0) (fun _ => 0) do
      throw <| IO.userError s!"Incorrect array for n={n}"
  let z : Int := 2^1025 - 1
  unless testArrays 1 1025 (fun i => if i=0 then -z else z) (fun i => if i=0 then z else -z) do
    throw <| IO.userError "Incorrect array at the extended precision limit"
  for (n,b,u,v) in ([(0,17,0,0),(0,4,1,-1),(1,5,0,-2),(2,5,0,3),(3,31,-8,7)] :
      List (Nat × Nat × Int × Int)) do
    unless testArrays n b (fun _ => u) (fun _ => v) do
      throw <| IO.userError s!"Incorrect array with a loose bit bound at n={n}"
  IO.println "The thirteen array checks passed 30 signed array tests through dimension 5."
  let big : Int := 2^17-1
  unless testArrays 10 17 (fun i => if i%3=1 then big else -big+i)
      (fun i => if i%3=0 then big-i else -big) true do
    throw <| IO.userError "Incorrect grouped enumeration"
  IO.println "Both precision schedules passed 1024 outputs with witnesses in two and four groups."
  for p in List.range 9 do
    unless productCheck p signedBlock oppositeBlock do
      throw <| IO.userError s!"Incorrect cyclic product at length {2^p}"
  IO.println "The recursive product program passed 9 tests through length 256."
  IO.println "All 31 scans computed the least magnitude bit bound and the dimension."
