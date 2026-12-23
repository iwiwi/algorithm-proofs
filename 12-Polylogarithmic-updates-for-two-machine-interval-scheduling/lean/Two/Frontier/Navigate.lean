module
public import Two.Frontier.SkipTree

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Keys

def fields (c : Zone) :=
  pair (pair (num c.P) (num c.h))
    (pair (pair (num c.z) (beacon c.p))
      c.t.bytes)

def dimension (c : Zone) := c.H+bits c.P

structure Nav (δ : Nat) (D : Context I) (c : I → Zone) where
  ok : ∀ i, (c i).Ok
  width : Poly D (fun i => dimension (c i))
  read : Fast δ D (fun i => fields (c i))

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {c : I → Zone}

def Nav.raiseTo (v : Nav δ D c) (j : Nat) (le : δ ≤ j := by decide) :
    Nav j D c := ⟨v.ok,v.width,v.read.raiseTo j le⟩

def Nav.atCtx (v : Nav δ D c) (u : Access E D e) :
    Nav δ E (fun i => c (e i)) :=
  ⟨fun _ => v.ok _,v.width.atCtx u,v.read.atCtx u⟩

def Nav.per (v : Nav δ D c) : Period δ D (fun i => (c i).P) :=
  ⟨⟨v.read.left.left,v.width.mono (by intro i; dsimp only [dimension]; omega)⟩,fun i => (v.ok i).pos⟩

def Nav.tape (v : Nav δ D c) : TapeRead δ D (fun i => (c i).P) (fun i => (c i).t) :=
  ⟨v.per,fun i => (v.ok i).valid,v.read.right.right⟩

theorem Nav.large (v : Nav δ D c) : Poly D (fun i => (c i).H) :=
  v.width.mono (by intro i; dsimp only [dimension]; omega)

theorem Nav.small (v : Nav δ D c) : Poly D (fun i => (c i).h) :=
  v.large.mono (by intro i; have := (v.ok i).limit; omega)

def Nav.height (v : Nav δ D c) : Word δ D (fun i => (c i).h) :=
  ⟨v.read.left.right,Short.nat v.small⟩

def Nav.start (v : Nav δ D c) : Word δ D (fun i => (c i).z) :=
  ⟨v.read.right.left.left,(Short.int _ 0).inside v.per.depth.powTwo (fun i => (v.ok i).lo)
    (fun i => Int.le_trans (Int.le_add_of_nonneg_right (Int.le_of_lt (twoPos _))) (v.ok i).hi)⟩

def Nav.endpt (v : Nav δ D c) : Word (δ+1) D (fun i => (c i).z+2^(c i).h) :=
  v.start.next.add (v.height.power v.small)

def Nav.signal (v : Nav δ D c) : SignalRead δ D (fun i => (c i).p) :=
  SignalRead.ofRead v.per (fun i => (v.ok i).mark) v.read.right.left.right

def Nav.tag (_v : Nav δ D c) : Test δ D (fun i => (c i).tag=true) :=
  Fast.bitTest (Fast.bitConst D true)

def Nav.terminal (v : Nav δ D c) : Test δ D (fun i => (c i).h=0) :=
  v.height.eqNat (m:=fun _ => 0) (Word.int _ 0)

def Nav.base (v : Nav δ D c) (b : Bool) : Word (δ+1) D (fun i => (c i).base b) := by
  cases b
  · exact v.start.next
  have y := v.height.natSub (m:=fun _ => 1) (Word.int D 1)
  exact v.start.next.add (y.power (v.small.mono (fun _ => Nat.sub_le ..)))

theorem dimension_child (c : Zone) (b : Bool) :
    dimension (c.kid b)=dimension c := rfl

def Nav.below (v : Nav 1 D c) (b : Bool) (p : I → Signal)
    (h : Fast 2 D (fun i => beacon (p i))) :
    Fast 2 D (fun i => fields { (c i).kid b with p := p i }) :=
  let y := v.height.natSub (m:=fun _ => 1) (Word.int D 1)
  ((v.per.read.read.both y.read).raiseTo 2).both
    (((v.base b).read.both h).both (v.tape.read.raiseTo 2))

def ZoneStart (c : Zone) : Zone := { c with p := some 0 }

theorem startOk {c : Zone} (v : c.Ok) : (ZoneStart c).Ok :=
  ⟨v.pos,v.large,v.limit,v.lo,v.hi,v.valid,⟨Int.le_refl _,v.pos⟩,by intro _ h; cases h⟩

def Nav.blank (v : Nav 1 D c) (h : ∀ i, 0<(c i).h) (b : Bool) :
    Nav 2 D (fun i => ZoneStart ((c i).kid b)) :=
  ⟨fun i => startOk ((v.ok i).child (h i) b),v.width,
    v.below b _ (SignalRead.constant (Word.int _ 0)).read⟩

end Two.Machine
