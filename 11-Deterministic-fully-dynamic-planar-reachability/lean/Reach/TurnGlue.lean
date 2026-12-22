module
public import Reach.StarSequence

@[expose] public section

/-! For a fixed source and destination component, use the middle
component containing the port in question. Even if no component
survives as a whole, adjacent clean ports use the same middle one. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Naming Model
variable {n k i : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {D R : PredV Nat}
  {V E : Type} {g h : Group n V E} {G H A F : List (Group n V E)}
  {c d : Component n}

abbrev Match (c d : Component n) (D : PredV Nat) (s : Signal c.ports) :=
  Edit c.f.ends d.f.ends c.f.rot d.f.rot (c.f.dir c.M) (d.f.dir d.M) c.a d.a D s

theorem choose_sign {L : Type} (m : clean H) (a : L → Nat)
    (f : ∀ h, h ∈ H → L → h.c.ports → Bool) :
    ∃ t : Signal L, ∀ v h (q : h ∈ H) x, a v = h.c.a x → t v = f h q v x := by
  classical
  have one (v) : ∃ t, ∀ h (q : h ∈ H) x, a v = h.c.a x → t = f h q v x := by
    by_cases d : ∃ g, g ∈ H ∧ ∃ y, a v = g.c.a y
    · obtain ⟨g,t,y,b⟩ := d
      refine ⟨f g t v y,?_⟩
      intro h q x e
      obtain rfl := name_group m t q (b.symm.trans e)
      obtain rfl := g.c.inject (b.symm.trans e)
      rfl
    exact ⟨false,fun h q x e => (d ⟨_,q,_,e⟩).elim⟩
  exact ⟨fun v => (one v).choose,fun v => (one v).choose_spec⟩

theorem Match.both {f : Signal c.ports} (m : Match c d D f)
    (e) {v : d.ports} (clean : ¬D (c.a (c.f.ends e).1))
    (l : c.a (c.f.ends e).1 = d.a v) :
    ∃ y, d.a (site d.f.ends y) = c.a (c.f.ends e).1 ∧
      d.a (site d.f.ends (twin y)) = c.a (c.f.ends e).2 := by
  obtain ⟨y,_,a,_⟩ := (m.compare _ _ l clean).around (e,false) rfl
  have b := Prod.mk.inj a.pair
  exact ⟨_,b.1.symm,b.2.symm⟩

theorem uniform {f : Signal c.ports} (l : Match c d D f) (e : c.f.Edge)
    (g : Signal d.ports) (k : parallel d.f.ends (R ∘ d.a) g) {v : d.ports}
    (q : c.a (c.f.ends e).1 = d.a v)
    (t : Signal c.ports)
    (rule : ∀ x y, c.a x = d.a y → t x = (f x ^^ g y))
    (u : ¬ (D (c.a (c.f.ends e).1) ∨ R (c.a (c.f.ends e).1)))
    (w : ¬ (D (c.a (c.f.ends e).2) ∨ R (c.a (c.f.ends e).2))) :
    t (c.f.ends e).1 = t (c.f.ends e).2 := by
  obtain ⟨y,a,b⟩ := Match.both l e (fun z => u (.inl z)) q
  have d1 : ¬ (R ∘ d.a) (site d.f.ends y) := by
    rw [Function.comp_apply,a]; exact fun z => u (.inr z)
  have d2 : ¬ (R ∘ d.a) (site d.f.ends (twin y)) := by
    rw [Function.comp_apply,b]; exact fun z => w (.inr z)
  have eq : g (site d.f.ends y) = g (site d.f.ends (twin y)) := by
    rcases y with ⟨i,j⟩; cases j
    · exact k i d1 d2
    exact (k i d2 d1).symm
  rw [rule _ _ a.symm,rule _ _ b.symm,eq,l.edges e (fun z => u (.inl z)) (fun z => w (.inl z))]

end Reach.Pairs
