module
public import Two.Frontier.Spot

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Cell Agenda

def pin (t : Token) (i : Nat) := pair (singleCell (t.job i)) (t.key i).index
def pins (d : Agenda) (t : Token) := rack (pin t) (d.used t.width)

structure Pin (δ : Nat) (D : Context I) (P : I → Int) (H : I → Nat) (d : I → Agenda)
    (s : I → List Job) (t : I → Token) where
  per : Period δ D P
  large : ∀ i, Large (H i)
  valid : ∀ i, (d i).Valid (H i)
  live : ∀ i, (t i).Live (P i) (H i) (d i) (s i)
  tiny : ∀ i, (t i).Small (d i)
  legal : ∀ i, Legal (P i) (s i)
  count : ∀ i, (s i).length ≤ 1
  len : Poly D (fun i => (d i).len)
  top : Word δ D (fun i => (d i).used (t i).width)
  read : Fast δ D (fun i => pins (d i) (t i))

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P : I → Int} {s : I → List Job} {d : I → Agenda} {H k : I → Nat} {t : I → Token}

def Pin.raiseTo (v : Pin δ D P H d s t) (j : Nat) (le : δ ≤ j := by decide) :
    Pin j D P H d s t := ⟨v.per.raiseTo j le,v.large,v.valid,v.live,v.tiny,v.legal,v.count,
      v.len,v.top.raiseTo j le,v.read.raiseTo j le⟩

def Pin.atCtx (v : Pin δ D P H d s t) (a : Access E D e) :
    Pin δ E (fun i => P (e i)) (fun i => H (e i)) (fun i => d (e i)) (fun i => s (e i))
      (fun i => t (e i)) :=
  ⟨v.per.atCtx a,fun _ => v.large _,fun _ => v.valid _,fun _ => v.live _,fun _ => v.tiny _,
    fun _ => v.legal _,fun _ => v.count _,v.len.atCtx a,v.top.atCtx a,v.read.atCtx a⟩

def Pin.get (v : Pin δ D P H d s t)
    (w : Word δ D (fun i => k i)) (l : ∀ i, k i ≤ (d i).len) :
    Fast (δ+1) D (fun i => pin (t i) (k i)) := by
  have f : Fetch δ (δ+1) D (fun i => (d i).used (t i).width) (fun i => pin (t i)) :=
    Fetch.rack v.read v.top (v.len.mono (fun _ => used_le ..))
  apply ((w.leNat v.top).raiseTo _ (Nat.le_succ _)).choose
  · intro J E e a b; exact f a (w.atCtx a) b
  intro J E e a b
  have y := f a (v.top.atCtx a) (fun _ => Nat.le_refl _)
  apply (y.left.both (nilIndex E)).eq
  intro i
  have g := v.live (e i)
  have u := l (e i)
  have h := Nat.lt_of_not_ge (b i)
  have z := g.copy _ (Nat.le_trans (Nat.succ_pos _) h) u (used_empty (Nat.le_refl _) h u)
  rw [pin,z,g.latestAt (v.valid _) ((billable _ _ _ 0).mpr ⟨rfl,Nat.le_of_lt h⟩) u,
    g.latestAt (v.valid _) ((billable _ _ _ 0).mpr ⟨rfl,Nat.le_refl _⟩) (used_le ..)]

def Pin.spot (v : Pin δ D P H d s t)
    (w : Word δ D (fun i => k i)) (l : ∀ i, k i ≤ (d i).len) :
    Spot (δ+1) D P (fun i => (t i).job (k i)) := by
  refine ⟨?_,fun i => ((v.live i).each (v.legal i).valid (v.count i) (l i)).2,(v.get w l).left⟩
  intro i
  rcases (v.live i).sub _ (l i) with h|h
  · rw [h]; simp [Legal]
  rw [h]; exact v.legal i

def Pin.column (v : Pin δ D P H d s t) :
    Column δ 2 D P H (fun _ => 1) (fun _ => 0) d (fun i => (t i).tape (P i) (d i)) := by
  refine ⟨v.per,v.len,Poly.const _ _,fun i => (v.live i).valid
    (v.per.pos i) (v.large i) (v.legal i).valid (v.count i),?_⟩
  intro J E e a n w u
  have y := v.atCtx a
  exact (y.spot w u).display y.per.next (y.get w u).right
    (fun i => (y.live i).ok _ (u i)) (fun i => y.tiny i _ (u i))

def clearPin (D : Context I) :
    Fast δ D (fun _ => pair (singleCell []) Keys.empty.index) :=
  (Fast.nil _).both (nilIndex _)

def Spot.init (v : Spot δ D P s) (p : Period δ D P) {a : I → Nat} (pos : ∀ i, 0<a i) :
    Fast δ D (fun i => pins Agenda.initial (Token.initial (P i) (s i) (a i))) := by
  apply ((v.read.both (v.peg p)).both ((clearPin D).both (Fast.nil D))).eq
  intro i
  have g : Agenda.initial.used (Token.initial (P i) (s i) (a i)).width = 1 := by
    simp only [used,Agenda.initial,highest,Token.initial,ite_true,ite_eq_right (Nat.ne_of_gt (pos i))]
  rw [pins,g]
  rfl

end Two.Machine
