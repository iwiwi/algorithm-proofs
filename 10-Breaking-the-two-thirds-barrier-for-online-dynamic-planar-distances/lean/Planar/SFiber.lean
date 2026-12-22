module
public import Planar.SJump

@[expose] public section

namespace Planar.SCPU
open QCircuit
open scoped Classical

namespace Dict
variable {A B : Type} (d : Dict A) (g : A → B) (h : ∀ y, ∃ x, g x = y)

noncomputable def rep (h : ∀ y, ∃ x, g x = y) (y) := d.menu.find (fun x => g x = y) (h y)

theorem rep_ok (y) : g (d.rep g h y) = y := d.menu.ok (fun x => g x = y) (h y)

def chosen (h : ∀ y, ∃ x, g x = y) (x) := d.rep g h (g x) = x

noncomputable def chosenRep (h : ∀ y, ∃ x, g x = y) (y : B) : {x // d.chosen g h x} :=
  ⟨d.rep g h y,by unfold chosen;rw [d.rep_ok g h y]⟩

noncomputable def image (h : ∀ y, ∃ x, g x = y) : Dict B :=
  (d.restrict (d.chosen g h)).transfer (fun x => g x.val) (d.chosenRep g h)
    (d.rep_ok g h) (fun x => Subtype.ext x.property)

theorem image_key (x) : (d.image g h).key (g x) = d.key (d.rep g h (g x)) := rfl

end Dict

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {A B : I → Type}
   {d : ∀ i, Dict (A i)} {g : ∀ i, A i → B i} {x : ∀ i, A i}

theorem Enum.rep (u : G.Enum d) (t : G.Adj d (fun i x y => g i x = g i y))
    (h : ∀ i y, ∃ x, g i x = y) (k : G.Idx (fun i => (d i).key (x i))) :
    G.Idx (fun i => (d i).key ((d i).rep (g i) (h i) (g i (x i)))) :=
  u.find (fun i z => g i z = g i (x i)) (fun i => h i _) (t u.access u.idx (k.pull u.access))

theorem Enum.chosen (u : G.Enum d) (t : G.Adj d (fun i x y => g i x = g i y))
    (h : ∀ i y, ∃ x, g i x = y) :
    G.Inspect d (fun i => (d i).chosen (g i) (h i)) := by
  intro J H f x a m
  have w := u.pull a
  exact w.eq (w.rep (g:=fun j => g (f j)) (t.pull a) (fun j => h (f j)) m) m

theorem Enum.image (u : G.Enum d) (t : G.Adj d (fun i x y => g i x = g i y))
    (h : ∀ i y, ∃ x, g i x = y) :
    G.Enum (fun i => (d i).image (g i) (h i)) :=
  (u.restrict (u.chosen t h)).transfer (fun i x => g i x.val)
    (fun i => (d i).chosenRep (g i) (h i)) (fun i => (d i).rep_ok (g i) (h i))
    (fun _ x => Subtype.ext x.property)

theorem Enum.project (u : G.Enum d) (t : G.Adj d (fun i x y => g i x = g i y))
    (h : ∀ i y, ∃ x, g i x = y) (k : G.Idx (fun i => (d i).key (x i))) :
    G.Idx (fun i => ((d i).image (g i) (h i)).key (g i (x i))) := u.rep t h k

theorem Enum.back {z : ∀ i, B i} (u : G.Enum d) (h : ∀ i y, ∃ x, g i x = y)
    (k : G.Idx (fun i => ((d i).image (g i) (h i)).key (z i))) :
    G.Idx (fun i => (d i).key ((d i).rep (g i) (h i) (z i))) := by
  exact ⟨k.1,u.codes.count _⟩

end Ctx
end Planar.SCPU
