module
public import Two.Frontier.Lookup

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Orchard Agenda

structure Canopy (δ : Nat) (D : Context I) (c : I → Zone) (d : I → Agenda) (f : I → Orchard) where
  good : ∀ i, (f i).Good (c i) (d i)
  per : Period δ D (fun i => (c i).P)
  height : Poly D (fun i => (c i).h)
  clock : Poly D (fun i => (d i).len)
  read : Fast δ D (fun i => (f i).bytes (c i) (d i))

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {c : I → Zone} {d : I → Agenda} {f : I → Orchard}

def Canopy.raiseTo (v : Canopy δ D c d f) (j : Nat) (le : δ ≤ j := by decide) :
    Canopy j D c d f := ⟨v.good,v.per.raiseTo j le,v.height,v.clock,v.read.raiseTo j le⟩

def Canopy.atCtx (v : Canopy δ D c d f) (r : Access E D e) :
    Canopy δ E (fun i => c (e i)) (fun i => d (e i)) (fun i => f (e i)) :=
  ⟨fun _ => v.good _,v.per.atCtx r,v.height.atCtx r,v.clock.atCtx r,v.read.atCtx r⟩

def Canopy.empty (v : Canopy δ D c d f) :
    Test δ D (fun i => (d i).used (f i).head.width=0) :=
  v.read.isNil.iff (fun _ => Orchard.test ..)

def Canopy.full (v : Canopy δ D c d f)
    (h : ∀ i, (d i).used (f i).head.width≠0) :
    Fast δ D (fun i => pair ((f i).head.header (c i).P (c i).tag (d i))
      ((f i).rest (c i) (d i))) :=
  v.read.eq (by intro i; rw [Orchard.store,bundle,ite_eq_right (h i)])

def Canopy.header (v : Canopy δ D c d f) :
    Fast δ D (fun i => (f i).head.header (c i).P (c i).tag (d i)) := by
  apply v.empty.choose
  · intro J E e r g
    apply ((Word.int _ 0).read.both ((unitSite E (fun i => (c (e i)).P)
      (fun i => (c (e i)).tag)).both (Fast.nil E))).eq
    intro i
    rw [Deck.header,row,g,rack,atSite,(v.good _).crown.loc.state.unit]; rfl
  intro J E e r g
  exact ((v.atCtx r).full g).left

def Canopy.deck (v : Canopy δ D c d f) :
    DeckRead δ D (fun i => (c i).P) (fun i => (c i).tag) d (fun i => (f i).head) :=
  ⟨v.clock,⟨v.header.left,Short.nat (v.clock.mono (fun _ => used_le ..))⟩,v.header.right⟩

def Canopy.column (v : Canopy δ D c d f) :
    Column δ 1 D (fun i => (c i).P) (fun i => (c i).H) (fun i => (c i).depth+1)
      (fun i => (c i).level) d (fun i => (f i).showTo (c i)) :=
  v.deck.column v.per (h:=fun i => (c i).depth) (v.height.add (Poly.const D 1))
    (l:=fun i => (f i).left (c i) (d i)) (r:=fun i => (f i).right (c i) (d i))
    (fun i => (v.good i).crown.loc) (fun _ => rfl)

def Canopy.below (v : Canopy δ D (fun i => (c i).kid b) d f)
    (h : ∀ i, 0<(c i).h) :
    Column δ 2 D (fun i => (c i).P) (fun i => (c i).H) (fun i => (c i).depth)
      (fun i => (c i).rank) d (fun i => (f i).showTo ((c i).kid b)) := by
  have z := v.column
  have y (i : I) : ((c i).kid b).depth+1=(c i).depth :=
    congrArg Nat.succ (Zone.height (h i) b)
  simp only [y,fun i => Zone.kidRank (h i) b] at z
  refine ⟨z.perm,z.clock,z.depth,z.ok,?_⟩
  intro J E e r n w g
  exact (z.fetch r w g).raiseTo _ (by omega)

def Canopy.spread (v : Canopy δ D c d f) (h : ∀ i, 0<(c i).h) :
    Fast δ D (fun i => pair (((f i).kid false).bytes ((c i).kid false) (d i))
      (((f i).kid true).bytes ((c i).kid true) (d i))) := by
  have k : Fast δ D (fun i => (f i).rest (c i) (d i)) := by
    apply v.empty.choose
    · intro J E e r z
      exact ((Fast.nil E).both (Fast.nil E)).eq
        (by intro i; rw [(v.good _).nilRest (z i),ite_eq_right (Nat.ne_of_gt (h _))])
    intro J E e r z; exact ((v.atCtx r).full z).right
  apply k.eq
  intro i
  conv => lhs; arg 3; rw [(v.good _).branch (h _)]
  rfl

def Canopy.child (v : Canopy δ D c d f) (h : ∀ i, 0<(c i).h) (b : Bool) :
    Canopy δ D (fun i => (c i).kid b) d (fun i => (f i).kid b) := by
  refine ⟨fun i => (v.good i).child (h i) b,v.per,
    v.height.mono (fun _ => Nat.sub_le ..),v.clock,?_⟩
  cases b
  · exact (v.spread h).left
  exact (v.spread h).right

def Canopy.pins (v : Canopy δ D c d f) (h : ∀ i, (c i).h=0) :
    Fast δ D (fun i => Machine.pins (d i) (f i).twig) := by
  have k : Fast δ D (fun i => (f i).rest (c i) (d i)) := by
    apply v.empty.choose
    · intro J E e r z
      exact ((clearPin E).both (Fast.nil E)).eq
        (by intro i
            rw [(v.good _).nilRest (z i),ite_eq_left (h _),Machine.pins,
              show Token.blank.width=fun _ => 0 from rfl,used_zero]
            rfl)
    intro J E e r z; exact ((v.atCtx r).full z).right
  apply k.eq
  intro i
  conv => lhs; arg 3; rw [((v.good _).leaf (h _)).1]
  rfl

def Canopy.pin (v : Canopy δ D c d f) (u : ∀ i, (c i).Ok) (h : ∀ i, (c i).h=0) :
    Pin δ D (fun i => (c i).P) (fun i => (c i).H) d (fun i => (c i).jobs)
      (fun i => (f i).twig) := by
  have a (i : I) := ((v.good i).leaf (h i)).2
  exact ⟨v.per,fun i => (u i).large,fun i => (v.good i).crown.loc.live,fun i => (a i).1,
    fun i => (a i).2.1,fun i => (u i).legal,fun i => (u i).leaf (h i),v.clock,
    v.deck.top.eq (by intro i; rw [(a i).2.2]),v.pins h⟩

end Two.Machine
