module
public import Reach.Subfaces

@[expose] public section

/-! Extend a set of tree edges by all spokes. No property of the
drawing is needed for spanning and crossing labels. -/
namespace Reach.Thirds
open Flux Tape Boundary
variable {V E : Type} {p : Ends V E} {t : PredV E} {a : Signal V}

def tree (t : PredV E) : PredV (Rail E)
  | .inl _ => True
  | .inr e => t e

def area (p : Ends V E) (a : Signal V) (x : Point V E) := a (owner p x)

theorem via {f : PredV (Rail E)} {x y : V} {e : E} (j : joins p e x y)
    (n : f (.inr e)) (l : f (.inl (e,false))) (r : f (.inl (e,true))) :
    Path (links (ends p) f) (.inl x) (.inl y) := by
  have q : Path (links (ends p) f) (.inl (p e).1) (.inl (p e).2) :=
    (((Path.edge (E := links (ends p) f) (x := .inl (p e).1) (y := .inr (e,false))
      ⟨.inl (e,false),l,.inl rfl⟩).step (v := .inr (e,true))
        ⟨.inr e,n,.inl rfl⟩).step ⟨.inl (e,true),r,.inr rfl⟩)
  rcases j with h|h <;> rw [h] at q
  · exact q
  · exact reverse q

theorem lift {x y : V} (h : Path (links p t) x y) :
    Path (links (ends p) (tree t)) (.inl x) (.inl y) := by
  induction h with
  | nil => exact .nil
  | step _ h ih =>
    obtain ⟨e,n,j⟩ := h
    exact ih.trans (via j n True.intro True.intro)

theorem out (p : Ends V E) (t : PredV E) (x : Point V E) :
    Path (links (ends p) (tree t)) (.inl (owner p x)) x := by
  cases x
  · exact .nil
  · exact .edge ⟨.inl _,True.intro,.inl rfl⟩

theorem owners (x y : Point V E) (h : Path (links p t) (owner p x) (owner p y)) :
    Path (links (ends p) (tree t)) x y :=
  (reverse (out p t x)).trans ((lift h).trans (out p t y))

theorem covers (h : ∀ e, Path (links p t) (p e).1 (p e).2) (z : Rail E) :
    Path (links (ends p) (tree t)) (ends p z).1 (ends p z).2 := by
  apply owners
  cases z
  · exact .nil
  · exact h _

theorem match_cut (p : Ends V E) (a : Signal V) (z : Rail E) :
    cut (ends p) (area p a) z ↔ ∃ e, z = .inr e ∧ cut p a e := by
  rcases z with x|e
  · simp [cut,ends,area,owner]
  · simp [cut,ends,area,owner,site]

theorem budget {f : PredV E} {w : Nat} (n : Budget f w) :
    Budget (fun z : Rail E => ∃ e, z = .inr e ∧ f e) w := by
  obtain ⟨l,k,h⟩ := n
  refine ⟨l.map Sum.inr,by simpa using k,?_⟩
  rintro _ ⟨e,rfl,m⟩
  exact List.mem_map.mpr ⟨e,h e m,rfl⟩

theorem boundary {w : Nat} (n : Budget (cut p a) w) :
    Budget (cut (ends p) (area p a)) w :=
  (budget n).sub (Nat.le_refl _) (fun _ h => (match_cut _ _ _).mp h)

theorem sparse_lift (s : sparse p t a) : sparse (ends p) (tree t) (area p a) := by
  apply (budget s).sub (Nat.le_refl _)
  rintro z ⟨tr,c⟩
  obtain ⟨e,rfl,m⟩ := (match_cut _ _ _).mp c
  exact ⟨e,rfl,tr,m⟩

theorem exit {x : Dart (Rail E)}
    (m : unglued (ends p) (area p a) (internal (ends p) (area p a)) x) :
    ∃ u, x = inner u := by
  obtain ⟨e,eq,_⟩ := (match_cut _ _ _).mp (off_exit m)
  rcases x with ⟨f,b⟩
  change f = .inr e at eq
  subst f
  exact ⟨(e,b),rfl⟩

theorem slots_distinct (p : Ends V E) (a : Signal V) : uniqueSlots (ends p) (area p a) := by
  intro x y m n h
  obtain ⟨u,rfl⟩ := exit m
  obtain ⟨v,rfl⟩ := exit n
  rw [site_inner,site_inner] at h
  exact congrArg inner (Sum.inr.inj h)

end Reach.Thirds
