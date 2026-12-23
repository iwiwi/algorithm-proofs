module

public import Diameter.CycleRanks

@[expose] public section

/-!
# A table indexed by cycle name and rank

A prefix count allocates disjoint contiguous ranges. The sum of
their lengths is exactly the number of incidences.
-/

namespace Diameter.CycleRanks

open Planar.QCircuit Planar.Credit Cycles Buckets

variable {D F : Type} {h f k : Nat} {a : D → F} {s : D → D} {r : D → Nat}
  {I : Index D h} {J : Index F f} {x y : F} {i j : Nat}

structure Chart (s : D → D) (a : D → F) (h : Nat) where
  len : F → Nat
  pos : D → Nat
  get : F → Nat → D
  limit : ∀ x, 0 < len x ∧ len x ≤ h
  fits : ∀ d, pos d < len (a d)
  left : ∀ d, get (a d) (pos d) = d
  right : ∀ x i, i < len x → a (get x i) = x ∧ pos (get x i) = i
  next : ∀ d, pos (s d) = roll (len (a d)) (pos d)

def Good (I : Index D h) (J : Index F f) (a : D → F) (t : Array Nat) :=
  ∀ j, j ≤ f → series t j = I.count (fun d => code J (a d) < j)

variable {t : Array Nat}

namespace Good

def root (J : Index F f) (t : Array Nat) (x : F) := series t (code J x)
def size (J : Index F f) (t : Array Nat) (x : F) :=
  series t (code J x+1) - root J t x

variable (ok : Good I J a t)
include ok

theorem split (x : F) :
    series t (code J x+1) = root J t x + I.count (fun y => a y = x) := by
  have l : code J x < f := (J.key x).isLt
  rw [root,ok _ l,ok _ (Nat.le_of_lt l),Index.count,Index.count,Index.count,
    Index.mass,Index.mass,Index.mass,←total_add]
  apply total_congr
  intro d _
  have eq : a d = x ↔ code J (a d) = code J x :=
    ⟨fun e => congrArg (code J) e,fun e => J.inj (Fin.ext e)⟩
  simp only [eq]
  split <;> split <;> split <;> omega

theorem size_eq (x : F) : size J t x = I.count (fun y => a y = x) := by
  rw [size,ok.split,Nat.add_sub_cancel_left]

theorem small (x : F) : root J t x + size J t x ≤ h := by
  rw [ok.size_eq,←ok.split,ok (code J x+1) (J.key x).isLt]
  exact I.bound _

theorem before (e : code J x < code J y) : root J t x + size J t x ≤ root J t y := by
  rw [ok.size_eq,←ok.split,root,ok (code J x+1) (J.key x).isLt,ok (code J y) (Nat.le_of_lt (J.key y).isLt)]
  exact I.mono _ (fun _ p => Nat.lt_of_lt_of_le p e)

theorem separate (l : i < size J t x) (m : j < size J t y)
    (eq : root J t x + i = root J t y + j) : x = y ∧ i = j := by
  by_cases h₁ : code J x < code J y
  · have := ok.before h₁; omega
  by_cases h₂ : code J y < code J x
  · have := ok.before h₂; omega
  obtain rfl := J.inj (show J.key x = J.key y from Fin.ext (show code J x = code J y by omega))
  exact ⟨rfl,by omega⟩

end Good

open Good

def address (n : Nat) (z : Nat) (p : 0 < n) : Fin n :=
  if h : z < n then ⟨z,h⟩ else ⟨0,p⟩

theorem val {p : 0 < h} (q : i < h) : (address h i p).val = i := by simp [address,q]

structure Plan (a : D → F) (r : D → Nat) (J : Index F f) (t : Array Nat)
    (b : D → Fin h) : Prop where
  right : ∀ d, (b d).val = root J t (a d) + r d
  fits : ∀ d, r d < size J t (a d)
  one : ∀ d e, b d = b e → d = e

theorem plan (o : Orbits s a) (ok : Good I J a t) (q : Ranks s a r) (p : 0 < h) :
    Plan a r J t (fun d => address h (root J t (a d) + r d) p) := by
  have b (d) : r d < size J t (a d) := by rw [ok.size_eq]; exact small I o q d
  have l (d) : root J t (a d) + r d < h :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (b d) _) (ok.small _)
  refine ⟨fun d => val (l d),b,?_⟩
  intro d e eq
  have g := congrArg Fin.val eq
  rw [val (l d),val (l e)] at g
  obtain ⟨v,h⟩ := ok.separate (b d) (b e) g
  exact one o q v h

theorem onto {b : D → Fin h} (I : Index D h) (q : ∀ d e, b d = b e → d = e)
    (i : Fin h) : ∃ d, b d = i := by
  obtain ⟨d,e⟩ := onto_of_one I (fun x => I.val (b x))
    (fun d e h => q d e (by simpa only [I.right] using congrArg I.key h)) (I.val i)
  exact ⟨d,by simpa only [I.right] using congrArg I.key e⟩

variable [Inhabited D] [DecidableEq D]

def fee (h f k : Nat) :=
  (3*k+14)*h+(k+4)*f+5 + (Buckets.fee h f k+5*f+3) + Injection.fee h h k + 10

def build (I : Index D h) (J : Index F f) (o : Orbits s a) (d : D)
    (lim : h ≤ 2^k) (cap : f ≤ 2^k) : Meter (Chart s a h) :=
  let u := positions I J a s
  let b := partials I (fun y => code J (a y)) (fun _ => 1) f
  let t := b.out
  let r := order I u.out
  have p : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) (I.key d).isLt
  let z (y) := address h (root J t (a y)+r y) p
  let g := Injection.inverse I (Index.fin h) z
  let read (x i) := (g.out (address h (root J t x+i) p)).getD d
  have q : Ranks s a r := (positions_spec I J o lim cap).1
  have h1 : Good I J a t := (partials_spec I (fun y => (J.key (a y)).isLt)
    (fun _ => 1) cap).1
  have m : Plan a r J t z := plan o h1 q p
  have data : ∀ i y, g.out i = some y ↔ z y = i :=
    (Injection.inverse_spec m.one I (Index.fin h) lim).1
  have left (y) : read (a y) (r y) = y := by
    change (g.out (z y)).getD d = _
    rw [(data ..).mpr rfl];rfl
  have right (x i) (e : i < size J t x) : a (read x i) = x ∧ r (read x i) = i := by
    obtain ⟨y,h2⟩ := onto I m.one (address h (root J t x+i) p)
    have e1 := congrArg Fin.val h2
    rw [m.right,val (Nat.lt_of_lt_of_le (Nat.add_lt_add_left e _) (h1.small _))] at e1
    unfold read
    rw [(data ..).mpr h2]
    exact h1.separate (m.fits y) e e1
  have count (x) : 0 < size J t x ∧ size J t x ≤ h := by
    obtain ⟨y,rfl⟩ := o.full x
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (m.fits y),by rw [h1.size_eq];exact I.bound _⟩
  have after (y) : r (s y) = roll (size J t (a y)) (r y) := by
    rw [h1.size_eq];exact step I o q y
  ⟨⟨size J t,r,read,count,m.fits,left,right,after⟩,u.work+b.work+g.work+10⟩

theorem cost (I : Index D h) (J : Index F f) (o : Orbits s a) (d : D)
    (lim : h ≤ 2^k) (cap : f ≤ 2^k) :
    (build I J o d lim cap).work ≤ fee h f k := by
  have t := positions_spec I J o lim cap
  have b := partials_spec I (key:=fun y => code J (a y)) (fun y => (J.key (a y)).isLt)
    (fun _ => 1) cap
  have p : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) (I.key d).isLt
  have g := plan o (show Good I J a _ from b.1) t.1 p
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t.2 b.2)
    (Injection.inverse_spec g.one I (Index.fin h) lim).2) _

end Diameter.CycleRanks
