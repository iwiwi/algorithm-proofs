module
public import Planar.QNoticeBill

@[expose] public section

namespace Planar.QFast
open Planar.QSettle

variable {V E : Type} {b : Book V} {x : Hub} {r : Labels V}
    {s v w : V} {a c H : Nat} {P : Problem V E} {δ : V → Nat}

def Tile.edge (t : Tile V) (v w : V) (c : Nat) :=
  ∃ i j, i < t.n ∧ j < t.m ∧ t.row i = v ∧ t.col j = w ∧ t.price i j = c

def Page.edge : Page V → V → V → Nat → Prop
  | .seed ..,_,_,_ => False
  | .rect t,v,w,c => t.edge v w c

def Page.base : Page V → V → Nat → Prop
  | .seed v y,w,c => v = w ∧ y = some c
  | .rect ..,_,_ => False

def Book.edge (b : Book V) (v w : V) (c : Nat) :=
  ∃ i, i < b.count ∧ (b.get i).edge v w c

def Book.base (b : Book V) (v : V) (c : Nat) :=
  ∃ i, i < b.count ∧ (b.get i).base v c

def Arc (P : Problem V E) (v w : V) (c : Nat) :=
  P.active v ∧ P.active w ∧ ∃ e, P.graph.tail e = v ∧ P.graph.head e = w ∧ P.cost e = c

structure Matches (P : Problem V E) (b : Book V) : Prop where
  edge : ∀ v w c, b.edge v w c ↔ Arc P v w c
  base : ∀ v c, b.base v c ↔ P.active v ∧ P.seed v c

def Tag (p : Page V) (y : Frame) (r : Labels V) :=
  ∀ k, k < p.size → y.seen k = r (p.vertex k)

variable {p : Page V} {y : Frame}

theorem Book.Agrees.tag (g : b.Agrees x r) {i} (h : i < b.count) :
    Tag (b.get i) (x.state i) r := fun k f => g (i,k) ⟨h,f⟩

theorem Tag.source {t : Tile V} (g : Tag (.rect t) y r) {i} (a : i < t.n) :
    y.seen i = r (t.row i) := by
  have u := g i (show i < t.n+t.m by omega)
  rwa [Page.vertex,ite_eq_left a] at u

theorem Tag.sink {t : Tile V} (g : Tag (.rect t) y r) {j} (a : j < t.m) :
    y.seen (t.n+j) = r (t.col j) := by
  have u := g (t.n+j) (show t.n+j < t.n+t.m by omega)
  simpa [Page.vertex,show ¬t.n+j < t.n by omega] using u

theorem Tag.meaning (g : Tag p y r) :
    p.offer y w c ↔ r w = none ∧
      (p.base w c ∨ ∃ v a d, p.edge v w d ∧ r v = some a ∧ a+d = c) := by
  cases p with
  | seed v z =>
    have q : y.seen 0 = r v := g 0 (Nat.zero_lt_succ _)
    simp only [Page.offer,Page.edge,Page.base,q]
    grind
  | rect t =>
    constructor
    · rintro ⟨i,j,⟨a,u⟩,⟨f,h⟩,rfl,rfl⟩
      refine ⟨(g.sink f).symm.trans h,.inr ⟨_,_,_,
        ⟨i,j,a,f,rfl,rfl,rfl⟩,?_,rfl⟩⟩
      rw [←g.source a]
      cases e : y.seen i
      · contradiction
      · simp [Frame.atRow,e]
    · rintro ⟨free,z|⟨_,a,_,⟨i,j,l,h,rfl,rfl,rfl⟩,q,rfl⟩⟩
      · exact False.elim z
      have e := (g.source l).trans q
      exact ⟨i,j,⟨l,by rw [e];simp⟩,⟨h,(g.sink h).trans free⟩,rfl,by simp [Frame.atRow,e]⟩

theorem Book.Agrees.meaning (g : b.Agrees x r) :
    b.offer x w c ↔ r w = none ∧
      (b.base w c ∨ ∃ v a d, b.edge v w d ∧ r v = some a ∧ a+d = c) := by
  constructor
  · rintro ⟨i,u,t⟩
    rcases (g.tag u).meaning.mp t with ⟨f,d|⟨v,a,z,h,l,e⟩⟩
    · exact ⟨f,.inl ⟨i,u,d⟩⟩
    · exact ⟨f,.inr ⟨v,a,z,⟨i,u,h⟩,l,e⟩⟩
  · rintro ⟨f,⟨i,u,t⟩|⟨v,a,z,⟨i,u,h⟩,l,e⟩⟩
    · exact ⟨i,u,(g.tag u).meaning.mpr ⟨f,.inl t⟩⟩
    · exact ⟨i,u,(g.tag u).meaning.mpr ⟨f,.inr ⟨v,a,z,h,l,e⟩⟩⟩

theorem Matches.offer (m : Matches P b) (g : b.Agrees x r) (h : Sound P δ r) :
    b.offer x w c ↔ QSettle.offer P r w c := by
  rw [g.meaning]
  constructor
  · rintro ⟨f,y|⟨v,a,d,t,l,e⟩⟩
    · have q := (m.base _ _).mp y
      exact ⟨⟨q.1,f⟩,.inl q.2⟩
    · obtain ⟨_,u,k,rfl,rfl,rfl⟩ := (m.edge _ _ _).mp t
      exact ⟨⟨u,f⟩,.inr ⟨k,a,rfl,l,e⟩⟩
  · rintro ⟨⟨u,f⟩,y|⟨k,a,rfl,l,rfl⟩⟩
    · exact ⟨f,.inl ((m.base _ _).mpr ⟨u,y⟩)⟩
    · exact ⟨f,.inr ⟨_,_,_,(m.edge _ _ _).mpr ⟨(h _ _ l).1,u,k,rfl,rfl,rfl⟩,l,rfl⟩⟩

theorem Matches.best (m : Matches P b) (p : b.Ok x) (g : b.Agrees x r)
    (h : Sound P δ r) (z : b.top x = some (w,c)) : QSettle.Best P r (w,c) := by
  refine ⟨(m.offer g h).mp (p.offered z),?_⟩
  intro v a t
  obtain ⟨v',a',e,u⟩ := p.minimum ((m.offer g h).mpr t)
  rw [z] at e
  cases e
  exact u

theorem Matches.done (m : Matches P b) (p : b.Ok x) (g : b.Agrees x r)
    (h : Sound P δ r) (z : b.top x = none) (t : Starts P s δ) :
    ∀ w, P.active w → r w = some (δ w) := by
  intro w a
  cases f : r w with
  | some y => exact congrArg some (h _ _ f).2.symm
  | none =>
    obtain ⟨_,_,o,_⟩ := t.access h (x:=w) ⟨a,f⟩
    obtain ⟨_,_,bad,_⟩ := p.minimum ((m.offer g h).mpr o)
    rw [z] at bad;contradiction

end Planar.QFast
