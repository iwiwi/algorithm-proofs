module

public import RangeMode.TintOffset

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

structure Card where
  choose : Mask
  val : Vec

structure Link where
  first : Nat
  other : Nat
  third : Nat
  shift : Nat

def Link.words (a : Link) : Mem :=
  fun i => if i=0 then a.first else if i=1 then a.other else if i=2 then a.third else a.shift
def Link.get (m : Mem) : Link := ⟨(m 0).toNat,(m 1).toNat,(m 2).toNat,(m 3).toNat⟩

theorem Link.get_eq {a : Link} {m : Mem} (h : Agrees 4 m a.words) : get m = a := by
  rw [get,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  rfl

structure Family where
  left : Nat → Card
  right : Nat → Card
  third : Nat → Card
  route : Nat → Link

def Family.raw (u : Family) (i : Nat) : Raw :=
  let d := u.route i
  let a := u.left d.first
  let b := u.right d.other
  ⟨a.choose,b.choose,(u.third d.third).choose,a.val,b.val,d.shift⟩

structure Catalog where
  p : Kit
  R : Nat
  A : Nat
  F : Nat

namespace Catalog

def mods (z : Catalog) (u : Family) := schedule z.p z.R u.raw
def salts (z : Catalog) (u : Family) := fun i => assn z.p z.R u.raw (i%z.p.groups)
def Awords (z : Catalog) := z.A*z.p.big
def Bwords (z : Catalog) := z.A*extended z.p
def Fwords (z : Catalog) := z.F*z.p.smallCap
def words (z : Catalog) := z.R*4+(z.p.groups+(z.p.groups+(z.Awords+(z.Bwords+z.Fwords))))

def strip (z : Catalog) (m : Vec) (a : Card) := z.p.bins a.choose (label z.p m a.val 0)
def write (z : Catalog) (u : Family) : Mem :=
  let m := z.mods u
  let s := z.salts u
  append (z.R*4) (pack 4 fun i => (u.route i).words)
    (append z.p.groups (fun i => modWord m i)
     (append z.p.groups (fun i => s i)
      (append z.Awords (pack z.p.big fun i => z.p.table (z.strip m (u.left i)))
       (append z.Bwords (pack (extended z.p) fun i => opposite z.p m (u.right i).choose (u.right i).val)
        (pack z.p.smallCap fun i => tape z.p (z.strip m (u.third i)) s)))))

def header (z : Catalog) (a : Mem) := view a (z.R*4)
def saltsAt (z : Catalog) (a : Mem) : Vec :=
  fun i => (view (z.header a) z.p.groups (i%z.p.groups)).toNat
def Apos (z : Catalog) (a : Mem) := view (view (z.header a) z.p.groups) z.p.groups
def Bpos (z : Catalog) (a : Mem) := view (z.Apos a) z.Awords
def Fpos (z : Catalog) (a : Mem) := view (z.Bpos a) z.Bwords

def queryWith (z : Catalog) (a : Mem) (d : Link) (g : Vec) :=
  let x := view (z.Apos a) (d.first*z.p.big)
  let y := switched z.p (view (z.Bpos a) (d.other*extended z.p)) (z.header a) d.shift
  let f := view (z.Fpos a) (d.third*z.p.smallCap)
  Tint.query z.p x y f (z.saltsAt a) g

def run (z : Catalog) (a : Mem) (i : Nat) (g : Vec) : Work Nat :=
  let v := z.queryWith a (Link.get (view a (i*4))) g
  ⟨v.val,128+32*v.time⟩

structure Valid (z : Catalog) (u : Family) (i : Nat) : Prop where
  first : (u.route i).first < z.A
  other : (u.route i).other < z.A
  third : (u.route i).third < z.F
  agree : (u.third (u.route i).third).val = (u.left (u.route i).first).val

end Catalog

end RangeMode.Tint
