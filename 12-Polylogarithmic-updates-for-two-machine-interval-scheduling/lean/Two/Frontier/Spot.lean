module
public import Two.Frontier.DeskRun
public import Two.TapeRead

@[expose] public section

variable {δ : Nat}
namespace Two
open Keys Agenda

def Token.Small (d : Agenda) (t : Token) := ∀ i, i ≤ d.len → (t.key i).size ≤ 1

theorem Token.Small.update {t : Token} {d e : Agenda} {H k : Nat}
    (v : t.Small d) (g : Next H d e k) (P : Int) (a n : Nat) (r : List Job) :
    (t.edit P d k a n r).Small e := by
  intro i _
  simp only [edit]
  split
  next u => exact v i (Nat.le_trans u g.stop)
  split
  · exact Nat.zero_le _
  exact size ..

theorem Token.Small.init (P : Int) (l : List Job) (a : Nat) :
    (Token.initial P l a).Small Agenda.initial := by
  intro i _
  simp only [initial]
  split
  · exact Nat.zero_le _
  exact size ..

namespace Machine
open Cell

def singleCell : List Job → Cell
  | [] => .nil
  | j::_ => j.bytes

structure Spot (δ : Nat) (D : Context I) (P : I → Int) (s : I → List Job) where
  legal : ∀ i, Legal (P i) (s i)
  count : ∀ i, (s i).length ≤ 1
  read : Fast δ D (fun i => singleCell (s i))

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P : I → Int} {s : I → List Job} {k : I → Keys}

def Spot.raiseTo (v : Spot δ D P s) (j : Nat) (le : δ ≤ j := by decide) :
    Spot j D P s := ⟨v.legal,v.count,v.read.raiseTo _ le⟩

def Spot.atCtx (v : Spot δ D P s) (r : Access E D e) :
    Spot δ E (fun i => P (e i)) (fun i => s (e i)) :=
  ⟨fun _ => v.legal _,fun _ => v.count _,v.read.atCtx r⟩

def Spot.empty (D : Context I) (P : I → Int) : Spot δ D P (fun _ => []) :=
  ⟨by simp [Legal],fun _ => Nat.zero_le _,Fast.nil D⟩

def Spot.test (v : Spot δ D P s) : Test δ D (fun i => s i=[]) :=
  v.read.isNil.iff (by intro i; cases s i <;> simp [singleCell,Job.bytes])

def Spot.single (v : Spot δ D P s) (p : Period δ D P) (u : ∀ i, s i ≠ []) :
    Σ' j : I → Job, (∀ i, s i=[j i]) ×' JobWords δ D j := by
  let j := fun i => (s i).headD ⟨0,0,0⟩
  have h (i : I) : s i=[j i] := by
    have a := v.count i
    have b := u i
    unfold j
    generalize s i=l at *
    cases l with
    | nil => contradiction
    | cons x l => simp only [List.length_cons] at a
                  rw [List.eq_nil_of_length_eq_zero (show l.length=0 by omega)]; rfl
  exact ⟨j,h,JobRead.words (v.read.eq (by intro i; rw [h]; rfl)) p
    (by intro i; apply v.legal; rw [h]; simp)⟩

def Spot.query (v : Spot δ D P s) (p : Period δ D P) :
    Query δ D (fun i => first (P i) (s i)) := by
  intro J E e r x w
  apply (v.test.atCtx r).casesWord
  · intro K F f a b
    exact (w.atCtx a).eq (by intro i; dsimp only; rw [b]; rfl)
  intro K F f a b
  have c := r.comp a
  obtain ⟨j,h,y⟩ := (v.atCtx c).single (p.atCtx c) b
  exact (Word.doGate (p.atCtx c) (y.r.sub (p.atCtx c).read) y.l (w.atCtx a)).eq
    (by intro i; dsimp only; rw [h]; rfl)

def Spot.fibre (v : Spot δ D P s) (p : Period δ D P) :
    Fibre δ D P (fun i => first (P i) (s i)) := by
  apply Fibre.fromAdj (fun i => (first_lift (p.pos _) (v.legal i).valid).circle) (v.query p)
  intro J E e r x w
  apply (v.test.atCtx r).casesWord
  · intro K F f a b
    apply (w.atCtx a).eq
    intro i
    dsimp only
    rw [b]
    exact (adjIdentity (p.pos _) _).symm
  intro K F f a b
  have c := r.comp a
  obtain ⟨j,h,y⟩ := (v.atCtx c).single (p.atCtx c) b
  have lt (i : K) := (v.legal (e (f i))).valid (j i) (by rw [h]; simp)
  have l := Word.doGateAdj (p.atCtx c) (y.r.sub (p.atCtx c).read) y.l
    (fun i => Int.sub_lt_sub_right (Int.ofNat_lt.mpr (lt i)) _) (w.atCtx a)
  exact l.eq (by intro i; dsimp only; rw [h]; rfl)

def Spot.peg (v : Spot δ D P s) (p : Period δ D P) :
    Fast δ D (fun i => (Token.peg (P i) (s i)).index) := by
  apply v.test.choose
  · intro J E e r b; exact (nilIndex E).eq (by intro i; rw [b]; rfl)
  intro J E e r b
  have q := p.atCtx r
  obtain ⟨j,h,y⟩ := (v.atCtx r).single q b
  exact (Batch.one ((y.r.sub q.read).mod q.read)).store.eq (by intro i; rw [h]; rfl)

def Spot.display (v : Spot δ D P s) (p : Period δ D P) (z : SetRead δ D k)
    (h : ∀ i, Inside (P i) (k i)) (u : ∀ i, (k i).size ≤ 1) :
    Fast (δ+1) D (fun i => visible (P i) (Token.record (P i) (s i) (k i))) := by
  have a := v.fibre p
  have b := p.list z h (Budget.le u) (fun _ => Nat.le_refl _)
  have y := Batch.empty (δ:=δ) D
  apply Work.raiseTo (d:=δ) _ _ (by omega)
  exact visibleNew p (fun i => (Token.nice (p.pos i) (v.legal i).valid (v.count i) (h i)).1)
    ⟨a,Fibre.identity p.pos,a⟩ ⟨b,y,y⟩ b b ⟨y,y,y⟩

end Machine
end Two
