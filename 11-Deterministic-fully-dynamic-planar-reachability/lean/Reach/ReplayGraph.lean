module
public import Reach.PeriodicRAM

@[expose] public section

/-! On-wire endpoint representation and exact evaluation of a journal in most-recent-first order. -/
namespace Reach.Process
open Word Alg Model Routine
abbrev Arcs := Alg.Wave.Arcs
abbrev Cmd := Nat × Nat × Nat
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}

def showOp (o : Op n) : Cmd := (tagOf o.kind,o.a.val,o.b.val)

abbrev affects (u : Cmd) (e : Nat × Nat) := u.1 ≠ 3 ∧ u.2 = e

def liveAt : List Cmd → Nat × Nat → Prop
  | [],_ => False
  | u::l,e => if affects u e then u.1=1 else liveAt l e

def initialArcs (A : Arcs) : List Cmd := A.map (fun e => (1,e))

def target (A : Arcs) (L : List Cmd) : Rel Nat :=
  fun x y => liveAt (L ++ initialArcs A) (x,y)

theorem start_live (A : Arcs) (x y : Nat) : target A [] x y ↔ (x,y) ∈ A := by
  induction A with
  | nil => exact iff_of_false id (by simp)
  | cons e A ih =>
    change liveAt ((1,e)::initialArcs A) (x,y) ↔ _
    change liveAt (initialArcs A) (x,y) ↔ _ at ih
    rw [liveAt,ih]
    simp [affects]; grind

def applied (L : List (Fin n × Fin n)) : List (Op n) → Graph n
  | [] => inputGraph L
  | h::t => after (applied L t) h

variable {B : List (Fin n × Fin n)} {H : List (Op n)}

theorem true_at (B : List (Fin n × Fin n)) (H : List (Op n)) (x y : Nat) :
    target (Word.raw B) (H.map showOp) x y ↔
      ∃ u v : Fin n, x = u.val ∧ y = v.val ∧ applied B H u v := by
  induction H with
  | nil =>
    rw [List.map_nil,start_live,Word.raw,List.mem_map]
    constructor
    · rintro ⟨⟨u,v⟩,h,e⟩; exact ⟨u,v,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm,h⟩
    · rintro ⟨u,v,rfl,rfl,h⟩; exact ⟨(u,v),h,rfl⟩
  | cons o H ih =>
    rw [List.map_cons,target,List.cons_append,liveAt,applied]
    unfold target at ih
    rw [ih]
    obtain ⟨k,u,v⟩ := o
    cases k <;> simp [affects,showOp,after,tagOf] <;> grind

theorem target_spec (B : List (Fin n × Fin n)) (H : List (Op n)) (x y : Fin n) :
    target (Word.raw B) (H.map showOp) x.val y.val ↔ applied B H x y := by
  rw [true_at]
  constructor
  · rintro ⟨u,v,h,k,e⟩; rwa [Fin.ext h, Fin.ext k]
  exact fun h => ⟨x,y,rfl,rfl,h⟩

theorem walk_target {x y : Fin n} :
    Path (target (Word.raw B) (H.map showOp)) x.val y.val ↔ Path (applied B H) x y := by
  constructor
  · intro h
    suffices ∀ v, Path (target (Word.raw B) (H.map showOp)) x.val v →
        ∃ z : Fin n, v = z.val ∧ Path (applied B H) x z by
      obtain ⟨z,e,k⟩ := this _ h
      rwa [Fin.ext e]
    intro v p
    induction p with
    | nil => exact ⟨x,rfl,.nil⟩
    | step _ e ih =>
      obtain ⟨z,t,f⟩ := ih
      obtain ⟨a,b,u,v,k⟩ := (true_at ..).mp e
      have eq : z = a := Fin.ext (t.symm.trans u)
      subst a; exact ⟨b,v,f.step k⟩
  intro h
  induction h with
  | nil => exact .nil
  | step _ e ih => exact ih.step ((target_spec ..).mpr e)

end Reach.Process
