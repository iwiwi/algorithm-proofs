module
public import Reach.FastAccess

@[expose] public section

/-! A charged right-to-left fold for the reference tie-breaking rule. Only the three integer fields of the winner survive. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I} {ρ : K → J}
  {l : I → List Arc} {v w : I → List Nat} {A B : I → Wave.Arcs}
  {p x y z a b n m : I → Nat} {Q : I → Tree Nat} {D : I → PairTable}
  {s t : I → Option Nat} {u : I → Bool}
variable {pos : I → Nat → Nat} {F G : I → Column}
  {d e : I → Hit} {r q : I → Option Hit} {o : I → Choice}

def toHit (h : Hit) := (h.source,h.left,h.right)
instance : Store Hit := ⟨fun h => put (toHit h)⟩
def toChoice (c : Choice) := (c.a,c.b,c.p,c.q)
instance : Store Choice := ⟨fun c => put (toChoice c)⟩

theorem hit_read (h : Quick Γ d) : Quick Γ (fun i => toHit (d i)) := h.eq (fun _ => rfl)
theorem choice_read (h : Quick Γ o) : Quick Γ (fun i => toChoice (o i)) := h.eq (fun _ => rfl)

theorem make_hit (a : Quick Γ x) (b : Quick Γ y) (c : Quick Γ z) :
    Quick Γ (fun i => Hit.mk (x i) (y i) (z i)) :=
  (a.pair (b.pair c)).eq (fun _ => rfl)

theorem make_choice (i : Quick Γ x) (j : Quick Γ y) (p : Quick Γ s) (h : Quick Γ t) :
    Quick Γ (fun l => Choice.mk (x l) (y l) (s l) (t l)) :=
  (i.pair (j.pair (p.pair h))).eq (fun _ => rfl)

theorem fast_prefer (h : Quick Γ d) (l : Quick Γ r) :
    Quick Γ (fun i => prefer (d i) (r i)) := by
  apply l.optionCases
  · intro J Δ π u e
    exact (u.get h).some.congr (by intro j; rw [e]; rfl)
  intro J Δ π x u e q
  have p := u.get h
  exact ((hit_read p).second.first.ifLe (hit_read q).second.first p.some q.some).congr
    (by intro j; rw [e]; rfl)

abbrev Attempt := Nat × Option Nat × Option Nat
def compete (r : Option Hit) (z : Attempt) :=
  match z.2.1,z.2.2 with
  | some x,some y => prefer ⟨z.1,x,y⟩ r
  | _,_ => r

theorem fast_compete {a : I → Attempt} (l : Quick Γ r) (h : Quick Γ a) :
    Quick Γ (fun i => compete (r i) (a i)) := by
  have p := h.second.first
  have q := h.second.second
  have z := make_hit h.first (p.getD (constant _ 0)) (q.getD (constant _ 0))
  apply ((p.isSome.both q.isSome).ifTrue (fast_prefer z l) l).congr
  intro i
  cases e : a i with
  | mk x b => rcases b with ⟨_|y,_|z⟩ <;> rfl

theorem copies_compete : Copies compete := by
  rintro B l t ⟨i,p,q⟩ h g
  cases p <;> cases q <;> simp only [compete] <;> try exact h
  cases t
  · exact ⟨l,g.1,g.2.1.2,g.2.2.2⟩
  simp only [prefer]
  split
  · exact ⟨l,g.1,g.2.1.2,g.2.2.2⟩
  exact h

def attempt (f g : Column) (i : Nat) : Attempt := (i,f i,g i)

theorem compete_eq (f g : Column) (L : List Nat) :
    ((L.map (attempt f g)).reverse.foldl compete none) = candidates f g L := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
    rfl

theorem make_candidates (g : Access Γ F) (h : Access Γ G) (q : Quick Γ v) :
    Makes Γ (fun i => candidates (F i) (G i) (v i)) (fun i => (v i).length) := by
  apply (q.mapRev (m:=fun i => attempt (F i) (G i))
    (fun _ _ _ p _ a => a.pair ((g _ _ _ p a).pair (h _ _ _ p a)))).join
  intro J Δ π p w
  exact ((w.foldCopy (missing _) copies_compete (fun _ _ _ => fast_compete)).relax
    (b:=fun i => (v (π i)).length) (by intro i; simp)).congr (fun _ => compete_eq ..)

end Reach.Sweeps
