module
public import Two.Frontier.Cross
public import Two.Frontier.MirrorBuild

@[expose] public section

namespace Two.Machine
variable {δ : Nat} {I : Type} {D : Context I} {P : I → Int} {a b : I → Int → Int}

theorem adjIdentity {P : Int} (p : 0<P) (x : Int) : adj P id x=x :=
  Int.le_antisymm (adj_at p (Circle.id _) _) ((adj_le p (Circle.id _) ..).mpr (Int.le_refl _))

def Fibre.fromAdj (c : ∀ i, Circle (P i) (a i)) (q : Query δ D a)
    (u : Query δ D (fun i => adj (P i) (a i))) : Fibre δ D P a :=
  ⟨q,fun k _ w => (u k (w.sub (Word.int _ 1))).add (Word.int _ 1),c⟩

def Fibre.identity (hp : ∀ i, 0<P i) : Fibre δ D P (fun _ => id) :=
  .fromAdj (fun _ => Circle.id _) (fun _ _ w => w)
    (fun _ _ w => w.eq fun _ => (adjIdentity (hp _) _).symm)

def Fibre.prev (hp : ∀ i, 0<P i) : Fibre δ D P (fun _ x => x-1) := by
  have c (i : I) : Circle (P i) (fun x => x-1) :=
    ⟨fun _ => by omega,fun _ _ _ => by omega⟩
  refine .fromAdj c (fun _ _ x => x.sub (Word.int _ 1)) ?_
  intro J E e k y w
  apply (w.add (Word.int _ 1)).eq
  intro i
  exact Int.le_antisymm ((adj_le (hp _) (c _) ..).mpr (by omega))
    (by have := adj_at (hp (e i)) (c (e i)) (y i); dsimp only at *; omega)

def Fibre.inverse (hp : ∀ i, 0<P i) (v : Fibre δ D P a) :
    Fibre δ D P (fun i => adj (P i) (a i)) :=
  ⟨v.upper,fun k _ w => (v.forward k w).eq
    (fun _ => (lower_inverse (hp _) (v.ok _)).symm),fun i => (v.ok i).adjoint (hp i)⟩

def Fibre.raiseTo (v : Fibre δ D P a) (j : Nat) (le : δ ≤ j := by decide) :
    Fibre j D P a :=
  ⟨Query.raiseTo (u:=a) v.forward j le,Query.raiseTo (u:=fun i => lower (P i) (a i)) v.back j le,v.ok⟩

theorem lower_maximum {P y : Int} {a b : Int → Int} (hp : 0 < P)
    (u : Circle P a) (v : Circle P b) :
    lower P (fun x => max (a x) (b x)) y = min (lower P a y) (lower P b y) := by
  have h (t : Int) : lower P (fun x => max (a x) (b x)) y ≤ t ↔
      min (lower P a y) (lower P b y) ≤ t := by
    rw [lower_le hp (u.max v)]
    have := lower_le hp u t y
    have := lower_le hp v t y
    omega
  exact Int.le_antisymm ((h _).mpr (Int.le_refl _)) ((h _).mp (Int.le_refl _))

def Fibre.maximum (hp : ∀ i, 0 < P i) (x : Fibre δ D P a) (y : Fibre δ D P b) :
    Fibre δ D P (fun i t => max (a i t) (b i t)) := by
  refine ⟨?_,?_,fun _ => (x.ok _).max (y.ok _)⟩
  · intro J E e k w v
    apply v.bind (Nat.le_refl _)
    intro z
    have r := k.comp (Access.plus E (fun j => Cell.num (w j)))
    exact (x.forward r z).max (y.forward r z)
  · intro J E e k w v
    apply v.bind (Nat.le_refl _)
    intro z
    have r := k.comp (Access.plus E (fun j => Cell.num (w j)))
    exact ((x.back r z).min (y.back r z)).eq (fun _ =>
      (lower_maximum (hp _) (x.ok _) (y.ok _)).symm)

def Fibre.choose {p : I → Prop} [DecidablePred p] (h : Test δ D p)
    (x : Fibre δ D P a) (y : Fibre δ D P b) :
    Fibre δ D P (fun i => if p i then a i else b i) := by
  refine ⟨?_,?_,?_⟩
  · intro J E e k w v
    exact ((h.atCtx k).word (x.forward k v) (y.forward k v)).eq (by intro i; dsimp only; split <;> rfl)
  · intro J E e k w v
    exact ((h.atCtx k).word (x.back k v) (y.back k v)).eq (by intro i; dsimp only; split <;> rfl)
  · intro i
    split
    · exact x.ok i
    · exact y.ok i

/-- The last acceptable argument is the farther of the given level and
the right endpoint of the last gate whose left endpoint is acceptable. -/
theorem adjGate {P a b : Int} (p : 0<P) (low : b-P < a) (y : Int) :
    adj P (gate P a b) y = max y (b + (turn P y a - a)) := by
  have c := lift_gate p low
  apply Int.le_antisymm
  · generalize z : adj P (gate P a b) y = x
    have t := adj_at p c.circle y
    rw [z] at t
    by_cases e : turn P b x ≤ a
    · rw [gate_idle e] at t
      omega
    rw [gate_hit (by omega : a ≤ turn P b x)] at t
    have d : P ∣ (a + off P b x - turn P y a) :=
      div_diff.mpr ((shift_mod _ (off_dvd ..)).trans (turn_mod ..).symm)
    have := turn_bounds p y a
    have := turn_bounds p b x
    by_cases r : turn P y a < a + off P b x
    · have := Int.le_of_dvd (by omega) d
      omega
    unfold off at r
    omega
  · apply Int.max_le.mpr
    refine ⟨(adj_le p c.circle ..).mpr (c.down _),(adj_le p c.circle ..).mpr ?_⟩
    rw [c.shift _ _ (div_diff.mpr (turn_mod ..))]
    have := turn_bounds p y a
    unfold gate off
    rw [turn_eq (by omega : b-P < b) (Int.le_refl _)]
    omega

def Word.doGateAdj {a b y : I → Int} (q : Period δ D P)
    (u : Word δ D a) (v : Word δ D b) (low : ∀ i, b i-P i < a i) (w : Word δ D y) :
    Word δ D (fun i => adj (P i) (gate (P i) (a i) (b i)) (y i)) :=
  (w.max (v.add ((w.sub ((w.sub u).mod q.read)).sub u))).eq
    fun _ => (adjGate (q.pos _) (low _) _).symm

end Two.Machine
