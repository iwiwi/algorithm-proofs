module
public import Reach.RankIndex

@[expose] public section

/-! The directory's second level stores one bounded address per present key. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

abbrev Dir (n : Nat) := Key n → Address

noncomputable def bucket (L : List (Key n)) (i : Nat) : Dir n :=
  open Classical in fun e => if stored L i e then locate L e else []

theorem directory_read (s : sequence G L) (a : planar G) (e : Key n) :
    bucket L (seek (index L) e) e = locate L e := by
  by_cases m : e ∈ L
  · exact ite_eq_left ⟨m,(seek_present s.1.1 (s.length a) m).symm⟩
  rw [bucket,ite_eq_right (fun h => m h.1),locate,ite_eq_right m]

def dirOK (D : Dir n) :=
  size (fun e => D e ≠ []) ≤ radius n ∧ ∀ e, (D e).length ≤ tall n

theorem bucket_ok (L : List (Key n)) (i : Nat) : dirOK (bucket L i) := by
  constructor
  · apply Nat.le_trans _ (bin_size L i)
    apply size_mono
    intro e t
    exact Classical.byContradiction (fun f => t (ite_eq_right f))
  intro e
  unfold bucket
  split
  · exact locate_size _ _
  exact Nat.zero_le _

def dirWords (n : Nat) := radius n * (2+tall n * 2+1)

theorem bool_word {b} (m : 2 ≤ b) : Fits b 1 (fun _ : Bool => True) :=
  word (fun t => if t then 1 else 0)
    (fun x _ => by cases x <;> simp <;> omega)
    (fun x y _ _ h => by cases x <;> cases y <;> simp_all)

theorem dir_words {b} (h : n+3 ≤ b) : Fits b (dirWords n) (dirOK (n:=n)) := by
  have m := ((key_words (n:=n) (b:=b) (by omega)).pair
    ((bool_word (b:=b) (by omega)).list (by omega) (tall n))).list (by omega) (radius n)
  let R := fun (D : Dir n) (k : List (Key n × Address)) =>
    ∀ e z, (e,z) ∈ k ↔ D e ≠ [] ∧ D e=z
  apply m.rel R
  · intro D q
    obtain ⟨l,t⟩ := listing (fun e => D e ≠ [])
    refine ⟨l.map (fun e => (e,D e)),⟨?_,?_⟩,?_⟩
    · rw [List.length_map,←t.size_eq]; exact q.1
    · intro v a
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp a
      exact ⟨trivial,q.2 _,fun _ _ => trivial⟩
    intro e z
    rw [List.mem_map]
    constructor
    · rintro ⟨u,h,a⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact ⟨(t.2 _).mp h,rfl⟩
    rintro ⟨h,rfl⟩
    exact ⟨_,(t.2 _).mpr h,rfl⟩
  intro D F k _ _ s t
  funext e
  by_cases g : D e = []
  · by_cases u : F e = []
    · exact g.trans u.symm
    exact ((s _ _).mp ((t e _).mpr ⟨u,rfl⟩)).2
  exact ((t _ _).mp ((s e _).mpr ⟨g,rfl⟩)).2.symm

noncomputable def buckets (I : Index n) (o : Op n) := (route o).map (seek I)

theorem bucket_routes (s : sequence G L) (a : planar G) (t : sequence D K) (b : planar D)
    (e : index L = index K)
    (u : ∀ j ∈ buckets (index L) o, bucket L j = bucket K j) : sameRoutes L K o := by
  intro f m
  rw [←directory_read s a,←directory_read t b,u _ (List.mem_map_of_mem m),e]

end Reach.Snapshot
