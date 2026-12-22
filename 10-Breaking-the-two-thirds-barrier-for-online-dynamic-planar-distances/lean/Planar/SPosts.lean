module
public import Planar.SChampion

@[expose] public section

namespace Planar.SCPU.Deck
open Cell QCircuit QCircuit.Layout QPiece RTrace Credit
open scoped Classical

variable (d : Deck) (X : List d.V)
abbrev Post := Σ i, d.C.V i

def markOf (s : d.Post) : d.V := d.link s.1 s.2
def badge (s : d.Post) := pair (nat (d.tag s.1)) (nat (d.b.a.v (d.markOf s)))
noncomputable def aisle (i : d.C.I) := ((d.a i).marks ++ d.extras X i).map (fun x => (⟨i,x⟩ : d.Post))
noncomputable def posts := d.children.flatMap (d.aisle X)
noncomputable def exposed := (d.posts X).map d.markOf

theorem member (s : d.Post) : s ∈ d.posts X ↔ d.C.showAt (d.want X) s.1 s.2 := by
  obtain ⟨i,x⟩ := s
  have t : (x ∈ (d.a i).marks ++ d.extras X i) ↔ d.C.showAt (d.want X) i x := by
    have m := (d.crop X).has i x
    exact m.trans ⟨And.left,fun h => ⟨h,(d.C.all_visible _ _ _).mpr h⟩⟩
  rw [posts,List.mem_flatMap]
  constructor
  · rintro ⟨j,_,h⟩
    obtain ⟨y,p,e⟩ := List.mem_map.mp h
    cases e; exact t.mp p
  · intro h
    exact ⟨i,d.perm.mem_iff.mpr (d.C.idx.all _),List.mem_map.mpr ⟨_,t.mpr h,rfl⟩⟩

theorem visible (s : d.Post) (u : s ∈ d.posts X) : d.C.visible (d.want X) (d.markOf s) :=
  (d.C.all_visible _ _ _).mpr ((d.member X _).mp u)

theorem covers (x : d.V) : x ∈ d.exposed X ↔ d.C.visible (d.want X) x := by
  rw [exposed,List.mem_map]
  constructor
  · rintro ⟨p,h,rfl⟩;exact d.visible X p h
  · intro h
    obtain ⟨j,y,rfl⟩ := d.C.at_vertex x
    exact ⟨⟨j,y⟩,(d.member X _).mpr ((d.C.all_visible _ _ _).mp h),rfl⟩

theorem control : (d.posts X).length ≤ d.C.dimension + X.length*d.C.len := by
  have h (i) (_ : i ∈ d.children) : (d.aisle X i).length ≤ (d.a i).marks.length+X.length := by
    rw [aisle,List.length_map,List.length_append]
    exact Nat.add_le_add_left (d.short X i) _
  rw [posts,flatten_len]
  apply Nat.le_trans (total_le _ _ _ h)
  have e := d.work X
  change d.children.length + total (fun i => (d.a i).marks.length) d.children =
    d.C.len+d.C.dimension at e
  have v : d.children.length = d.C.len := d.perm.length_eq.trans d.C.idx.length
  rw [total_add,total_const,v];omega

theorem bill : d.children.length+total (fun i => (d.aisle X i).length) d.children ≤
    (X.length+1)*(d.C.len+d.C.dimension+1) := by
  have h := d.control X
  rw [posts,flatten_len] at h
  rw [d.perm.length_eq,d.C.idx.length,Nat.succ_mul,Nat.mul_add,Nat.mul_add]
  omega

noncomputable def visitors (y : d.V) :=
  ((d.posts X).filter (fun s => decide (d.markOf s = y))).map (fun s => s.1)
noncomputable def chart (y : d.V) := sparse d.tag (fun _ => nat 1) (d.visitors X y)

theorem visits (y : d.V) (i : d.C.I) :
    i ∈ d.visitors X y ↔ ∃ v, d.link i v = y ∧ d.C.showAt (d.want X) i v := by
  rw [visitors,List.mem_map]
  constructor
  · rintro ⟨⟨j,x⟩,p,rfl⟩
    have q := List.mem_filter.mp p
    exact ⟨x,of_decide_eq_true q.2,(d.member X _).mp q.1⟩
  · rintro ⟨x,h,p⟩
    exact ⟨⟨i,x⟩,List.mem_filter.mpr ⟨(d.member X _).mpr p,decide_eq_true h⟩,rfl⟩

theorem visit_test (y : d.V) (i : d.C.I) :
    (!(Trie.get (d.chart X y) (d.tag i)).nilp) = true ↔ i ∈ d.visitors X y := by
  rw [chart,sparse.read d.inj]
  by_cases h : i ∈ d.visitors X y
  · rw [ite_eq_left h];exact iff_of_true rfl h
  · rw [ite_eq_right h];exact iff_of_false (by decide) h

theorem shows_at {s : d.Post} {y : d.V} (m : s ∈ d.posts X)
    (v : s.1 ∈ d.visitors X y) :
    d.shows (d.want X) (d.C.visible (d.want X)) s.1 (d.markOf s) y := by
  obtain ⟨u,rfl,t⟩ := (d.visits X _ _).mp v
  exact ⟨s.2,u,rfl,rfl,⟨(d.member X _).mp m,d.visible X s m⟩,t,(d.C.all_visible _ _ _).mpr t⟩

end Planar.SCPU.Deck
