module
public import Two.Frontier.IdleCells
public import Two.Frontier.ReversePair

@[expose] public section

variable {δ ζ : Nat}
namespace Two.Machine
open Cell Keys Duo Change

structure Column (δ ζ : Nat) (D : Context I) (P : I → Int) (H h j : I → Nat) (d : I → Agenda)
    (l : I → Ribbon) where
  perm : Period δ D P
  clock : Poly D (fun i => (d i).len)
  depth : Poly D h
  ok : ∀ i, (l i).Valid (P i) (H i) (h i) (j i) (d i)
  fetch : Fetch δ (δ+ζ) D (fun i => (d i).len) (fun i k => visible (P i) ((l i).face k))

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P : I → Int} {H h j n : I → Nat} {d : I → Agenda} {l : I → Ribbon}

def Column.atCtx (v : Column δ ζ D P H h j d l) (r : Access E D e) :
    Column δ ζ E (fun i => P (e i)) (fun i => H (e i)) (fun i => h (e i)) (fun i => j (e i))
      (fun i => d (e i)) (fun i => l (e i)) :=
  ⟨v.perm.atCtx r,v.clock.atCtx r,v.depth.atCtx r,fun _ => v.ok _,fun k => v.fetch (r.comp k)⟩

def Column.bounded (v : Column δ ζ D P H h j d l) (b : ∀ i, n i ≤ (d i).len) :
    Limited D P (fun i => ((l i).face (n i)).value) :=
  ⟨fun i => ((v.ok i).ok _ (b i)).ok,_,v.depth.powTwo.mul v.perm.read.small,
    fun i => (v.ok i).range _ (b i)⟩

/-- The requested coordinate determines the running state. A scalar
scan only reads its own samples. -/
def Column.scan {x : I → Int} (v : Column δ ζ D P H h j d l)
    (k : Word δ D (fun i => n i)) (b : ∀ i, n i ≤ (d i).len) (w : Word δ D x)
    (st : Int → Triple → Int → Cell)
    (zero : Fast δ D (fun i => st (P i) Triple.unit (x i)))
    (step : ∀ {J : Type} {E : Context J} {q y : J → Int}
      {a u : J → Triple} {r : J → Two.Window},
      Period (δ+ζ) E q → Limited E q a → Limited E q u →
      (∀ i, Two.Window.Links (q i) (a i) (u i) (r i)) →
      SetRead (δ+ζ) E (fun i => (r i).data.mid) →
      Fast (δ+ζ) E (fun i => (r i).moves (q i) (a i)) →
      Word (δ+ζ) E y → Fast (δ+ζ) E (fun i => st (q i) (u i) (y i)) →
      Fast (δ+ζ) E (fun i => st (q i) (a i) (y i))) :
    Fast (δ+ζ+1) D (fun i => st (P i) ((l i).face (n i)).value (x i)) := by
  apply Work.fast (e:=(v.clock.mono b).add (.const D 1))
  apply forNat (k.raiseTo (δ+ζ) (by omega)) (fun i y => st (P i) ((l i).face y).value (x i))
  · simp only [(fun i => (v.ok i).unit)]
    exact zero.raiseTo _ (by omega)
  intro J E e r t g s f
  have q := v.atCtx r
  have b₁ (i : J) := Nat.le_trans (Nat.le_of_lt (g i)) (b _)
  have b₂ (i : J) := Nat.le_trans (g i) (b _)
  have a := q.bounded b₁
  have z := q.bounded (n:=fun i => t i+1) b₂
  have c : Fast (δ+ζ) E (fun i => visible (P (e i)) ((l (e i)).face (t i+1))) := by
    apply s.succ.read.save δ
    intro F u y
    exact v.fetch (r.comp u) ⟨y,s.succ.small.atCtx u⟩ b₂
  have y (i : J) := (q.ok i).link (t i+1) (Nat.succ_pos _) (b₂ i)
  apply c.save (δ+ζ)
  intro F u c
  exact step (r:=fun i => ((l (e i)).face (t i+1)).edge)
    ((q.perm.atCtx u).raiseTo _ (by omega)) (z.atCtx u) (a.atCtx u)
    (fun i => (y i).toLinks) (unpack c.left.left).2.1 c.right.right
    ((w.atCtx (r.comp u)).raiseTo _ (by omega)) (f.atCtx u)

def Column.answer {x : I → Int} (v : Column δ ζ D P H h j d l)
    (k : Word δ D (fun i => n i)) (b : ∀ i, n i ≤ (d i).len) (w : Word δ D x) :
    Answer (δ+ζ+1) D (fun i => ((l i).face (n i)).value) x := by
  apply (v.bounded b).decode (w.raiseTo _ (by omega))
  exact v.scan k b w (fun _ => Window.result) (w.read.both (w.read.both w.read))
    (fun p a u l d m x y => (a.restore p u l d m x (u.decode x y)).read)

def Column.back {x : I → Int} (v : Column δ ζ D P H h j d l)
    (k : Word δ D (fun i => n i)) (b : ∀ i, n i ≤ (d i).len) (w : Word δ D x) :
    InverseAnswer (δ+ζ+1) D P (fun i => ((l i).face (n i)).value) x := by
  apply (v.bounded b).decodeBack (v.perm.raiseTo _ (by omega)) (w.raiseTo _ (by omega))
  apply v.scan k b w reversePair
  · exact (w.read.both (w.read.both w.read)).eq
      fun i => by simp only [reversePair,Triple.unit,floorOut,adjIdentity (v.perm.pos i)]; rfl
  exact fun p a u l d m x y => a.turn p u l d m x (u.decodeBack p x y)

/-- First and marked outputs each need just one scalar per iteration. -/
def singleValue (marked : Bool) (x : Triple) := if marked then x.mark else x.duo.f

def singleSet (marked : Bool) (d : Two.Window) := if marked then d.other else d.data.base

theorem single_ok (marked : Bool) {a : Triple} {P : Int} (v : a.Ok P) :
    Circle P (singleValue marked a) ∧
    (∀ x, a.duo.f x ≤ singleValue marked a x) ∧ (∀ x, singleValue marked a x ≤ x) := by
  cases marked
  · exact ⟨v.core.base,fun _ => Int.le_refl _,v.low⟩
  exact ⟨v.residual,v.above,v.marked⟩

theorem single_link (marked : Bool) {a u : Triple} {P : Int} {r : Two.Window}
    (y : Window.Links P a u r) :
    Inside P (singleSet marked r) ∧
    Release P (singleSet marked r) (singleValue marked a) (singleValue marked u) := by
  cases marked
  · exact ⟨y.valid.1.1,y.ordinary.fast⟩
  exact ⟨y.valid.2,y.extra⟩

def side (marked backwards : Bool) (P : Int) (a : Triple) :=
  if backwards then adj P (singleValue marked a) else singleValue marked a

theorem Limited.sideSize {a : I → Triple} {x : I → Int} (p : Period δ D P) (v : Limited D P a)
    (marked backwards : Bool) (w : Word δ D x) :
    Short D (fun i => side marked backwards (P i) (a i) (x i)) := by
  obtain ⟨B,s,h⟩ := v.bounded
  have l (i : I) := single_ok marked (v.ok i)
  have e (i : I) (z : Int) := Int.le_trans (h i z) ((l i).2.1 _)
  cases backwards
  · exact (w.small.sub s).inside w.small (fun i => e i _) (fun i => (l i).2.2 _)
  exact shortAdj (f:=fun i => singleValue marked (a i)) p w
    (fun i => (l i).1) (fun i => (l i).2.2) ⟨B,s,e⟩

def Column.single {x : I → Int} (v : Column δ ζ D P H h j d l)
    (k : Word δ D (fun i => n i)) (b : ∀ i, n i ≤ (d i).len) (w : Word δ D x)
    (marked backwards : Bool) :
    Word (δ+ζ+1) D (fun i => side marked backwards (P i) ((l i).face (n i)).value (x i)) := by
  refine ⟨v.scan k b w (fun P a z => num (side marked backwards P a z)) ?_ ?_,
    (v.bounded b).sideSize v.perm marked backwards w⟩
  · exact w.read.eq (fun i => by cases backwards <;> cases marked <;>
      simp [side,singleValue,Triple.unit,adjIdentity (v.perm.pos i)])
  intro J E p y a u r per low high lm _ data t input
  have sl (i : J) := single_link marked (lm i)
  have lo (i : J) := (single_ok marked (low.ok i)).1
  have hi (i : J) := (single_ok marked (high.ok i)).1
  have z : Fast (δ+ζ) E (fun i =>
      sheet (p i) (singleSet marked (r i)) (adj (p i) (singleValue marked (a i)))) := by
    cases marked
    · exact data.left
    exact data.right.right
  have len : Short E (fun i => adj (p i) (singleValue marked (a i)) 0) :=
    low.sideSize per marked true (Word.int _ 0)
  have old : Word (δ+ζ) E (fun i => side marked backwards (p i) (u i) (y i)) :=
    ⟨input,high.sideSize per marked backwards t⟩
  cases backwards
  · have v := sampleRead (base:=fun i => singleValue marked (u i)) per
      (fun i => (sl i).1) (fun i => (lo i).adjoint (per.pos i)) z.left len t old
    exact v.read.eq fun i => congrArg num (congrFun
      (overlay_eq (per.pos i) (lo i) (sl i).1 (sl i).2.le (sl i).2.whereAt) _)
  have z₀ := readFloor per (fun i => (lo i).adjoint (per.pos i)) len z.right t old
  exact z₀.read.eq fun i => congrArg num
    ((sl i).2.reverse (per.pos i) (lo i) (hi i) (sl i).1 _)

def Column.view (v : Column δ ζ D P H h j d l)
    (k : Word δ D (fun i => n i)) (b : ∀ i, n i ≤ (d i).len) :
    PublicView (δ+ζ+1) D P (fun i => (l i).face (n i)) :=
  by
  refine ⟨fun i => (v.ok i).ok _ (b i),(v.fetch (.refl _) k b).raiseTo _ (by omega),?_,?_,?_⟩
  · apply Fibre.fromAdj (fun i => ((v.bounded b).ok i).core.base)
    · intro J E e r x w
      apply w.bind (ε:=δ) (by omega)
      intro y
      have a := r.comp (Access.plus E (fun j => num (x j)))
      exact (v.atCtx a).single (k.atCtx a) (fun _ => b _) y false false
    · intro J E e r x w
      apply w.bind (ε:=δ) (by omega)
      intro y
      have a := r.comp (Access.plus E (fun j => num (x j)))
      exact (v.atCtx a).single (k.atCtx a) (fun _ => b _) y false true
  · apply Fibre.fromAdj (fun i => ((v.bounded b).ok i).core.high)
    · intro J E e r x w
      apply w.bind (ε:=δ) (by omega)
      intro y
      have a := r.comp (Access.plus E (fun j => num (x j)))
      exact ((v.atCtx a).answer (k.atCtx a) (fun _ => b _) y).hi
    · intro J E e r x w
      apply w.bind (ε:=δ) (by omega)
      intro y
      have a := r.comp (Access.plus E (fun j => num (x j)))
      exact ((v.atCtx a).back (k.atCtx a) (fun _ => b _) y).last
  · apply Fibre.fromAdj (fun i => ((v.bounded b).ok i).residual)
    · intro J E e r x w
      apply w.bind (ε:=δ) (by omega)
      intro y
      have a := r.comp (Access.plus E (fun j => num (x j)))
      exact (v.atCtx a).single (k.atCtx a) (fun _ => b _) y true false
    · intro J E e r x w
      apply w.bind (ε:=δ) (by omega)
      intro y
      have a := r.comp (Access.plus E (fun j => num (x j)))
      exact (v.atCtx a).single (k.atCtx a) (fun _ => b _) y true true

end Two.Machine
