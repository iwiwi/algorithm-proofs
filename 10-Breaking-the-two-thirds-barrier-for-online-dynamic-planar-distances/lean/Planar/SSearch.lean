module
public import Planar.SJob

@[expose] public section

namespace Planar.SCPU
open QPiece QFast QSettle QCircuit Cell
variable {V T E : Type} {P : Problem V E} {R : List (Rect T V)} {a : T → V → V → Nat}

def flipJob (P : Problem V E) : Problem V E := ⟨transpose P.graph,P.cost,P.active,P.seed⟩

theorem Rect.flip_cover (h : Rect.Cover a R (Arc P)) :
    Rect.Cover (fun t x y => a t y x) (R.map Rect.flip) (Arc (flipJob P)) := by
  constructor
  · intro r m
    obtain ⟨q,t,rfl⟩ := List.mem_map.mp m
    exact ⟨(h.ok _ t).1.flip,(h.ok _ t).2.symm⟩
  intro x y c
  have z : Arc (flipJob P) x y c ↔ Arc P y x c :=
    ⟨fun ⟨u,v,e,w,t,b⟩ => ⟨v,u,e,t,w,b⟩,fun ⟨u,v,e,w,t,b⟩ => ⟨v,u,e,t,w,b⟩⟩
  rw [z,←h.edges]
  constructor
  · rintro ⟨r,m,u,v,b⟩
    obtain ⟨q,t,rfl⟩ := List.mem_map.mp m
    exact ⟨q,t,v,u,b⟩
  · rintro ⟨r,m,u,v,b⟩
    exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,v,u,b⟩

namespace Ctx
variable {I : Type} {G : Ctx I} {T V E : I → Type}
  {e : ∀ i, V i → Nat} {g : ∀ i, T i → Nat} {a : ∀ i, T i → V i → V i → Nat}
  {P : ∀ i, Problem (V i) (E i)} {R : ∀ i, List (Rect (T i) (V i))} {t : I → Nat}

theorem Job.flip (p : G.Job g e R a P t) :
    G.Job g e (fun i => (R i).map Rect.flip) (fun i j x y => a i j y x)
      (fun i => flipJob (P i)) t := by
  refine ⟨p.tags,p.codes,p.inj,p.plot.flip,?_,fun i => Rect.flip_cover (p.covers i)⟩
  intro J H f r x y h m u v k z w
  apply p.prices (z:=fun j => (r j).flip) (x:=y) (y:=x) h _ v u k w z
  intro i;obtain ⟨q,l,s⟩ := List.mem_map.mp (m i)
  rw [←s];exact l

theorem Job.weaken (p : G.Job g e R a P t) {s} (q : G.Bound t s) :
    G.Job g e R a P s :=
  ⟨p.tags,p.codes,p.inj,p.plot.weaken q,p.prices,p.covers⟩

variable {d : I → Deck} {S A : ∀ i, (d i).V → Prop} {c : ∀ i, Crop (d i) (S i) (A i)}

theorem Aisle.job (z : G.Aisle c) (base : ∀ i, (d i).V → Nat → Prop) :
    G.Job (T:=fun i => (d i).C.I) (V:=fun i => (d i).V) (E:=fun i => (d i).C.Arc (S i))
      (fun i => (d i).tag) (fun i => (d i).b.a.v) (fun i => (c i).rects)
      (fun i => (d i).price) (fun i => (d i).network (S i) (A i) (base i))
      (fun i => (c i).work) :=
  ⟨z.tags,z.codes,fun i => (d i).b.a.inj,z.plot,z.entries,fun i => (c i).covers (base i)⟩

end Ctx

namespace Deck
variable (d : Deck) (S : d.V → Prop) {s : d.V}

noncomputable def all (s : d.V) :=
  d.network S (d.C.visible S) (fun v a => v = s ∧ a = 0)

theorem seeds (q : d.C.visible S s) :
    Seeds (d.all S s) [s] (fun _ => some 0) := by
  intro v a
  change _ ↔ d.C.visible S v ∧ v = s ∧ a = 0
  simp;grind

theorem forth (q : d.C.visible S s) :
    Starts (d.all S s) s (d.b.cost s) := by
  refine ⟨fun x a => (d.exact S q a).1,fun _ => ⟨rfl,rfl⟩,?_,
    (snap d.b.c d.b.w).model.E.zero _,?_,?_⟩
  · rintro _ _ _ ⟨rfl,rfl⟩;exact Nat.le_of_eq ((snap d.b.c d.b.w).model.E.zero _)
  · exact (d.C.endpoints S).edge (w:=d.table S) (δ:=d.b.cost s) (s:=s)
      (fun i => d.exact S q i.property)
  · intro e no;exact False.elim (no ((d.C.all_visible _ _ _).mpr e.a))

theorem back (q : d.C.visible S s) :
    Starts (flipJob (d.all S s)) s (fun x => d.b.cost x s) := by
  refine ⟨fun x a => (dual (d.exact S a q)).1,fun _ => ⟨rfl,rfl⟩,?_,
    (snap d.b.c d.b.w).model.E.zero _,?_,?_⟩
  · rintro _ _ _ ⟨rfl,rfl⟩;exact Nat.le_of_eq ((snap d.b.c d.b.w).model.E.zero _)
  · exact (d.C.endpoints S).flip.edge (w:=d.table S) (δ:=fun x => d.b.cost x s) (s:=s)
      (fun i => dual (d.exact S i.property q))
  · intro e no;exact False.elim (no ((d.C.all_visible _ _ _).mpr e.b))

end Deck
end Planar.SCPU
