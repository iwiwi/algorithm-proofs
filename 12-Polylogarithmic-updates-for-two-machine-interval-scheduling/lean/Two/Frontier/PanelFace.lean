module
public import Two.Frontier.WinUpdate
public import Two.Frontier.Witness

@[expose] public section
namespace Two
open Keys Duo Change Lamp

/-- Data visible to the parent for one time rank. -/
structure Face where
  value : Triple
  signs : Marks
  edge : Window
  sent : Keys

/-- The rest of the data at a node for this time rank. -/
structure Site where
  base : Lamp
  mature : Bool
  exposed : Marks
  edge : Window
  sent : Keys

namespace Face

def duo (x : Face) := x.value.duo
def val (x : Face) := x.value.mark
def book (x : Face) := x.edge.data
def kw (x : Face) := x.edge.other
def unit : Face := ⟨Triple.unit,Marks.blank,Window.null,empty⟩

structure Good (P : Int) (x : Face) : Prop where
  ok : x.value.Ok P
  tags : Tags P x.duo x.val x.signs
  mask : x.signs.Valid P
  inside : x.edge.Valid P
  insideSent : Inside P x.sent

structure Peer (P : Int) (x y : Face) : Prop extends Window.Links P x.value y.value x.edge where
  kept : Release P x.sent x.val y.val
def product (l r : Face) := l.value.followed r.value
def plan (P : Int) (l r : Face) := placards P l.duo r.duo r.val l.signs r.signs
def box (P : Int) (l r pr : Face) := ship P l.duo r.duo pr.duo l.book r.book
def shell (P : Int) (l r : Face) (z : Site) (older : Keys) :=
  Lamp.wire P r.val l.sent r.sent z.edge.data older z.base

theorem pure (P : Int) : Good P unit := by
  have h : Inside P empty := fun _ m => (not_mem _ m).elim
  refine ⟨Triple.neutral _,⟨fun _ => Int.le_refl _,?_,?_,?_⟩,⟨h,h,h⟩,(Window.itself P Triple.unit).valid,fun _ m => (not_mem _ m).elim⟩
  all_goals intro z e; exact False.elim ((Int.lt_irrefl z) e)

theorem self (P : Int) : Peer P unit unit := ⟨Window.itself ..,(Window.itself P Triple.unit).extra⟩

end Face

namespace Site

def face (P : Int) (b : Bool) (x : Site) : Face :=
  ⟨Triple.ofLamp P b x.base,x.exposed,x.edge,x.sent⟩

def shadow (x : Site) := if x.mature then x.base.backstop else empty

def unit : Site :=
  ⟨⟨Triple.unit.duo,id,Marks.blank,empty,none⟩,false,Marks.blank,Window.null,empty⟩

def echo (x : Site) : Site := { x with edge := Window.null, sent := empty }

/-- A saturated response has no strictly intermediate output.
Only the optional unadjusted response needs the third raw set. -/
def reveal (b : Bool) (x : Lamp) : Marks :=
  ⟨x.seen.fronts.union x.onSet,x.seen.high,if b then empty else x.seen.middle⟩

def combine (P : Int) (x : Lamp) (b : Bool) := Triple.ofLamp P b x

/-- A public triple may keep earlier labels. -/
def Contains (l r : Marks) :=
  (∀ z ∈ l.fronts, z ∈ r.fronts) ∧
  (∀ z ∈ l.high, z ∈ r.high) ∧
  (∀ z ∈ l.middle, z ∈ r.middle)

structure Good (P : Int) (b : Bool) (x : Site) : Prop where
  base : x.base.Ok P
  view : (x.face P b).Good P
  hot : x.mature → x.base.cap = none ∧ Contains (reveal b x.base) x.exposed
  cold : x.mature = false → x.base.onSet.size ≤ 1 ∧
    x.base.seen.total ≤ 12 ∧ x.exposed.fronts.size ≤ 1 ∧
    x.exposed.high.size ≤ 1 ∧ x.exposed.middle.size ≤ 1
  full : x.mature = true → x.base.Full
  exactSet : b = true → x.exposed.fronts = x.base.onSet
  smallMiddle : b = true → x.exposed.middle.size ≤ 1
  subset : ∀ a ∈ x.sent, a ∈ x.edge.other

structure Fits (P : Int) (l r : Face) (x : Site) : Prop where
  duo : x.base.duo = (l.product r).duo
  raw : x.base.raw = (l.product r).mark
  signs : (l.plan P r).Ready P x.base.seen.pure
  new : x.mature = false → x.base.seen.fronts = (l.plan P r).base.keys

def quiet (x : Site) := { x with base.cap := none }

structure Wall (P : Int) (l r pr : Face) (z x : Site) : Prop where
  data : (l.box P r pr).Ready P x.edge.data
  fence : Parcel.Ready P (l.shell P r x.quiet z.shadow) x.edge.other

variable {P : Int} {b : Bool} {x : Site}

theorem unit_light (P : Int) (b : Bool) : unit.base.light P b = id := by
  cases b with
  | false => rfl
  | true => exact effect_none (a:=Triple.unit.duo) (u:=id) (fun _ => Int.le_refl _) P

theorem unit_face (P : Int) (b : Bool) : unit.face P b = Face.unit := by
  unfold face Triple.ofLamp
  rw [unit_light]
  rfl

theorem initial (_hp : 0 < P) (b : Bool) : Good P b unit := by
  have h := Face.pure P
  refine ⟨⟨h.ok.core,Circle.id _,h.tags,h.mask,fun _ e => (not_mem _ e).elim⟩,
    ?_,fun z => Bool.noConfusion z,fun _ => ?_,fun z => Bool.noConfusion z,fun _ => rfl,fun _ => Nat.zero_le _,fun _ => id⟩
  · rw [unit_face]; exact h
  · simp [unit,Marks.total,Marks.blank,Keys.size,Keys.empty]

theorem Good.shadow (h : Good P b x) : Inside P x.shadow := by
  unfold Site.shadow
  split
  · exact h.base.supports
  exact fun _ m => (not_mem _ m).elim

theorem Good.echo (v : Good P b x) : Good P b x.echo :=
  ⟨v.base,⟨v.view.ok,v.view.tags,v.view.mask,(Window.itself P Triple.unit).valid,fun _ m => (not_mem _ m).elim⟩,v.hot,v.cold,v.full,v.exactSet,v.smallMiddle,fun _ => id⟩

theorem Good.settled (v : Good P b x) (e : b=true) :
    Settled P (x.face P b).duo (x.face P b).val := by
  cases m : x.mature with
  | false =>
    have t := (v.cold m).2.2
    exact .small v.view.tags (Nat.add_le_add t.1 t.2.2)
  | true =>
    subst b
    change Settled P x.base.duo (x.base.light P true)
    have eq : x.base.light P true = x.base.mixed P := by
      funext z; simp [Lamp.light,effect,(v.hot m).1,clamp,mixed,Lamp.q]
    rw [eq]
    exact Settled.mixed v.base (v.full m)

theorem echo_peer (P : Int) (b : Bool) (x : Site) : (x.echo.face P b).Peer P (x.face P b) :=
  ⟨Window.itself ..,(Window.itself P (x.face P b).value).extra⟩

end Site
end Two
