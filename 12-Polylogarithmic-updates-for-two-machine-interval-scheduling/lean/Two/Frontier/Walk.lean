module
public import Two.Frontier.Plant

@[expose] public section
namespace Two
open Agenda Orchard

structure Walk where
  w : Motion
  d : Agenda
  e : Agenda
  k : Nat

structure Delivery where
  tree : Orchard
  events : Nat → Notice
  fee : Nat

namespace Walk

abbrev src (a : Walk) := a.w.old
abbrev dst (a : Walk) := a.w.fresh

def kid (a : Walk) (b : Bool) := {a with w := a.w.kid b}

def token (a : Walk) (t : Token) :=
  t.edit a.src.P a.d a.k a.w.mass a.w.n a.dst.jobs

def bottom (a : Walk) (x : Deck) (t : Token) : Transition :=
  ⟨t.tape a.src.P a.d,Ribbon.nil,x,(a.token t).tape a.src.P a.e,Ribbon.nil,
    t.events a.src.P a.w.n,fun _ => Notice.quiet,a.k,a.w.point⟩

def branch (a : Walk) (x : Deck) (l r : Orchard) (s u : Delivery) : Transition :=
  ⟨l.showTo (a.src.kid false),r.showTo (a.src.kid true),x,
    s.tree.showTo (a.dst.kid false),u.tree.showTo (a.dst.kid true),
    s.events,u.events,a.k,a.w.point⟩

def send (a : Walk) (t : Transition) := t.send a.src.P a.src.tag a.d a.w.mass
def delta (a : Walk) (t : Transition) := t.flash a.src.P a.src.tag a.d a.w.mass
def bill (a : Walk) (t : Transition) := t.bill a.src.P a.src.tag a.src.H a.src.level a.d a.w.mass

def deliver (a : Walk) (t : Transition) (build : Deck → Orchard) : Delivery :=
  ⟨build (a.send t),a.delta t,a.bill t⟩

def run (a : Walk) : Orchard → Delivery
  | leaf x t => a.deliver (a.bottom x t) (fun y => leaf y (a.token t))
  | node x l r =>
    let s := run (a.kid false) l
    let u := run (a.kid true) r
    a.deliver (a.branch x l r s u) (fun y => node y s.tree u.tree)

def trans (a : Walk) : Orchard → Transition
  | leaf x t => a.bottom x t
  | node x l r => a.branch x l r ((a.kid false).run l) ((a.kid true).run r)

def volume (a : Walk) (f : Orchard) := a.d.arrive f.head.width a.k a.w.mass
def old (a : Walk) (f : Orchard) := f.showTo a.src
def next (a : Walk) (f : Orchard) := (a.run f).tree
def new (a : Walk) (f : Orchard) := (a.next f).showTo a.dst
def newScore (a : Walk) (f : Orchard) := (a.next f).score a.dst a.e
def oldScore (a : Walk) (f : Orchard) := f.score a.src a.d
def paid (a : Walk) (f : Orchard) := a.newScore f - a.oldScore f

structure Valid (a : Walk) (f : Orchard) : Prop where
  ok : a.w.Ok
  tick : Next a.src.H a.d a.e a.k
  good : f.Good a.src a.d

structure Finished (a : Walk) (f : Orchard) : Prop where
  good : (a.next f).Good a.dst a.e
  change : (a.old f).Alter a.src.P a.src.H (a.src.depth+1) a.d a.k
    a.w.mass a.w.n (a.new f) (a.run f).events
  fee : Machine.affordable (a.old f) (a.new f) (a.run f).events a.k (a.run f).fee
  money : a.oldScore f+(a.run f).fee ≤ a.newScore f

variable {a : Walk} {f : Orchard}

theorem Valid.kid (v : a.Valid f) (h : 0<a.src.h) (b : Bool) :
    (a.kid b).Valid (f.kid b) :=
  ⟨v.ok.child h b,v.tick,v.good.child h b⟩

theorem Finished.below (u : (a.kid b).Finished f) (h : 0<a.src.h) :
    (f.showTo (a.src.kid b)).Alter a.src.P a.src.H a.src.depth a.d a.k
      (a.w.kid b).mass (a.w.kid b).n (((a.kid b).next f).showTo (a.dst.kid b))
      ((a.kid b).run f).events := by
  have q := u.change
  have e : (a.kid b).src.depth+1=a.src.depth := congrArg Nat.succ (Zone.height h b)
  rw [e] at q
  exact q

theorem top (a : Walk) (f : Orchard) : (a.next f).head=a.send (a.trans f) := by
  cases f <;> rw [next,trans,run] <;> rfl

theorem release (a : Walk) (f : Orchard) : (a.run f).events=a.delta (a.trans f) := by
  cases f <;> rw [trans,run] <;> rfl

theorem price (a : Walk) (f : Orchard) : (a.run f).fee=a.bill (a.trans f) := by
  cases f <;> rw [trans,run] <;> rfl

theorem prior (a : Walk) (f : Orchard) : (a.trans f).prior=f.head := by
  cases f <;> rw [trans] <;> rfl

theorem keep (a : Walk) (f : Orchard) : (a.trans f).keep=a.k := by
  cases f <;> rw [trans] <;> rfl

theorem point (a : Walk) (f : Orchard) : (a.trans f).point=a.w.point := by
  cases f <;> rw [trans] <;> rfl

theorem vol (a : Walk) (f : Orchard) : (a.trans f).volume a.d a.w.mass=a.volume f := by
  rw [Transition.volume,prior,keep]; rfl

theorem before (a : Walk) (f : Orchard) :
    (a.trans f).left=f.left a.src a.d ∧ (a.trans f).right=f.right a.src a.d := by
  cases f <;> rw [trans] <;> exact ⟨rfl,rfl⟩

theorem after (a : Walk) (f : Orchard) :
    (a.trans f).newL=(a.next f).left a.dst a.e ∧
    (a.trans f).newR=(a.next f).right a.dst a.e := by
  cases f <;> rw [trans,next,run] <;> exact ⟨rfl,rfl⟩

end Walk
end Two
