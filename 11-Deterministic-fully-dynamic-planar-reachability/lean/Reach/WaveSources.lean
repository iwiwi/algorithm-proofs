module
public import Reach.WaveClosed

@[expose] public section

/-! Exact labels and first-reaching-source semantics. A later source cannot overwrite an earlier successful one. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
namespace Wave
variable {E : Arcs} {q : Queue X} {T : Tree X} {r : Seeds X}

def From (E : Arcs) (r : Seeds X) (v : Nat) (a : X) :=
  ∃ s, (s,a) ∈ r ∧ Path (arc E) s v

theorem finish_sound (E : Arcs) (q : Queue X) (v : Nat) (a : X)
    (h : (finish E q).get v = some a) :
    q.1.get v = some a ∨ From E q.2 v a := by
  match q with
  | (T,[]) => rw [finish_nil] at h; exact .inl h
  | (T,z::r) =>
    rw [finish_cons] at h
    have w := finish_sound E (offer (group E) T z r) v a h
    unfold offer at w
    split at w
    · rcases w with w|⟨s,k,p⟩
      · exact .inl w
      · exact .inr ⟨s,List.mem_cons_of_mem _ k,p⟩
    rcases w with w|⟨s,k,p⟩
    · change (T.save z).get v = some a at w
      rw [Tree.save,Tree.get_set] at w
      split at w
      · rename_i e
        have f := Option.some.inj w
        exact .inr ⟨v,List.mem_cons.mpr (.inl (Prod.ext e.symm f.symm)),.nil⟩
      · exact .inl w
    rcases List.mem_append.mp k with k|k
    · obtain ⟨u,m,b⟩ := List.mem_map.mp k
      have y : u = s := congrArg Prod.fst b
      have l : z.2 = a := congrArg Prod.snd b
      subst u
      exact .inr ⟨z.1,List.mem_cons.mpr (.inl (Prod.ext rfl l.symm)),
        (Path.edge (E:=arc E) (bucket_mem.mp m)).trans p⟩
    exact .inr ⟨s,List.mem_cons_of_mem _ k,p⟩
termination_by rank E q
decreasing_by exact cons_pays E T z r

theorem search_sound {v : Nat} {a : X} (h : (search E r).get v = some a) :
    From E r v a := by
  rcases finish_sound E (.tip,r) v a h with eq|f
  · simp [Tree.tip_get] at eq
  · exact f

theorem search_iff (E : Arcs) (r : Seeds X) (v : Nat) :
    marked (search E r) v ↔ ∃ s a, (s,a) ∈ r ∧ Path (arc E) s v := by
  constructor
  · intro h
    obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨s,k,p⟩ := search_sound e
    exact ⟨s,a,k,p⟩
  · rintro ⟨s,a,h,p⟩; exact search_reached h p

theorem first_source (E : Arcs) (p r : Seeds X) (s v : Nat) (a : X)
    (skip : ∀ t b, (t,b) ∈ p → ¬ Path (arc E) t v) (hit : Path (arc E) s v) :
    (search E (p++(s,a)::r)).get v = some a := by
  have d : marked (search E (p++[(s,a)])) v :=
    search_reached (s:=s) (x:=a) (by simp) hit
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp d
  obtain ⟨t,l,f⟩ := search_sound e
  have k : b = a := by
    rcases List.mem_append.mp l with l|l
    · exact False.elim (skip t b l f)
    · exact congrArg Prod.snd (List.mem_singleton.mp l)
  subst b
  rw [show p++(s,a)::r = (p++[(s,a)])++r by simp,search,finish_append]
  exact preserves E _ v a e

def reach (E : Arcs) (s v : Nat) := ((search E [(s,true)]).get v).isSome

theorem reach_spec (E : Arcs) (s t : Nat) : reach E s t = true ↔ Path (arc E) s t := by
  change marked _ t ↔ _
  rw [search_iff]
  simp

end Wave

end Reach.Alg
