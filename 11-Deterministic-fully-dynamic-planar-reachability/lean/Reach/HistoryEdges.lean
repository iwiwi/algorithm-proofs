module
public import Reach.SnapshotOrder

@[expose] public section

/-! The phase log. The snapshot loses arcs monotonically. A separate relation contains exactly the live insertions. -/
namespace Reach.Snapshot
open Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

def commandPair (o : Op n) : Key n := (o.a,o.b)

def denies (H : List (Op n)) (e : Key n) :=
  ∃ o ∈ H, o.kind = .delete ∧ e = commandPair o

def remains (G : Graph n) (H : List (Op n)) : Graph n :=
  fun x y => G x y ∧ ¬denies H (x,y)

def extra : List (Op n) → Graph n
  | [] => fun _ _ => False
  | o::H => after (extra H) o

def current (G : Graph n) (H : List (Op n)) := add (remains G H) (extra H)

def named (H : List (Op n)) (x : Fin n) :=
  ∃ o ∈ H, x=o.a ∨ x=o.b

theorem denies_next {e : Key n} :
    denies (o::H) e ↔ o.kind = .delete ∧ e = commandPair o ∨ denies H e := by
  simp [denies,or_and_right,exists_or]

theorem named_next : named (o::H) x ↔ (x=o.a ∨ x=o.b) ∨ named H x := by
  simp [named,or_and_right,exists_or]

theorem named_cap (H : List (Op n)) : size (named H) ≤ H.length*2 :=
  many_fibers (fun o x => x=o.a ∨ x=o.b) H (fun _ _ => two_size_le ..)

theorem extra_named (p : extra H x y) : named H x ∧ named H y := by
  induction H with
  | nil => exact p.elim
  | cons o H ih =>
    have k (s : extra H x y) : named (o::H) x ∧ named (o::H) y :=
      ⟨named_next.mpr (.inr (ih s).1),named_next.mpr (.inr (ih s).2)⟩
    rw [extra] at p
    cases f : o.kind <;> simp only [after,f] at p
    · rcases p with p|p
      · exact k p
      exact ⟨named_next.mpr (.inl (.inl p.1)),named_next.mpr (.inl (.inr p.2))⟩
    · exact k p.1
    exact k p

theorem current_empty (G : Graph n) : current G [] = G := by
  funext x y; simp [current,add,remains,extra,denies]

theorem current_cons (G : Graph n) (H : List (Op n)) (o : Op n) :
    current G (o::H) = after (current G H) o := by
  funext x y; apply propext
  cases o with
  | mk kind a b =>
    cases kind <;>
      simp only [current,remains,denies_next,extra,after,add,commandPair,Prod.mk.injEq] <;> grind

def raw (L : List (Key n)) : Graph n := fun x y => (x,y) ∈ L

theorem raw_join (L K : List (Key n)) : raw (L++K) = add (raw L) (raw K) :=
  funext fun _ => funext fun _ => propext List.mem_append

theorem raw_base (s : sequence G L) : raw L = base G :=
  funext fun x => funext fun y => propext (s.1.2 (x,y))

theorem walk_current (G : Graph n) (H : List (Op n)) :
    Path (current (base G) H) x y ↔ Path (current G H) x y := by
  constructor
  · intro p; apply p.expand
    rintro u v (⟨h|h,t⟩|j)
    · subst v; exact .nil
    · exact .edge (.inl ⟨h,t⟩)
    exact .edge (.inr j)
  intro p; apply p.expand
  rintro u v (⟨h,t⟩|j)
  · exact .edge (.inl ⟨.inr h,t⟩)
  exact .edge (.inr j)

end Reach.Snapshot
