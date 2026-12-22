module
public import Reach.Counting

@[expose] public section

/-! Counts of equivalence classes, with no requirements on the type
of class names. -/
namespace Reach.Wagner
open Flux Tape

variable {X Y Z W : Type}

noncomputable def parts (f : X → Y) := size (ran f)

theorem Lists.cons {u : Y} {l : List Y} {A : PredV Y} (e : Lists A l) (k : ¬ A u) :
    Lists (fun x => x = u ∨ A x) (u::l) :=
  ⟨List.nodup_cons.mpr ⟨fun m => k ((e.2 u).mp m),e.1⟩,by simp [e.2]⟩

theorem size_inject {A : PredV X} {B : PredV Y} {l}
    (e : Lists A l) (f : X → Y) (i : ∀ x, A x → ∀ y, A y → f x = f y → x = y)
    (onto : ∀ y, B y ↔ ∃ x, A x ∧ f x = y) : size B = size A := by
  rw [e.size_eq,←List.length_map (f:=f)]
  apply Lists.size_eq
  exact ⟨map_nd e.1 (fun x a y b => i x ((e.2 x).mp a) y ((e.2 y).mp b)), by
    intro y; simp only [List.mem_map,e.2,onto y]⟩

theorem parts_by_list {f : X → Y} {l : List X}
    (nd : (l.map f).Nodup) (hit : ∀ x, ∃ a, a ∈ l ∧ f a = f x) :
    parts f = l.length := by
  rw [parts,←List.length_map (f:=f)]
  refine Lists.size_eq ⟨nd,?_⟩
  intro y
  rw [List.mem_map]
  exact ⟨fun ⟨x,_,e⟩ => ⟨x,e⟩,fun ⟨x,e⟩ => e ▸ hit x⟩

theorem representatives [Listed X] (f : X → Y) :
    ∃ l : List X, (l.map f).Nodup ∧ ∀ x, ∃ a, a ∈ l ∧ f a = f x := by
  obtain ⟨s,z,h⟩ := image_list f
  have preimage (y : {a // a ∈ s}) : ∃ x, f x = y.val := (h _).mp y.property
  obtain ⟨g,q⟩ := Classical.axiomOfChoice preimage
  have eq : (s.attach.map g).map f = s := by
    rw [List.map_map, Function.comp_def, List.map_congr_left (g:=Subtype.val) (fun x _ => q x)]
    change s.attach.unattach = s
    rw [List.unattach_attach]
  refine ⟨_,eq.symm ▸ z,?_⟩
  intro x
  have m : f x ∈ s := (h _).mpr ⟨_,rfl⟩
  exact List.mem_map.mp (eq.symm ▸ m : f x ∈ (s.attach.map g).map f)

theorem parts_transfer [Listed X] {f : X → Y} {g : Z → W} (h : X → Z)
    (matchName : ∀ x y, g (h x) = g (h y) ↔ f x = f y)
    (cover : ∀ z, ∃ x, g (h x) = g z) : parts g = parts f := by
  obtain ⟨l,z,k⟩ := representatives f
  have nd := unmap z
  have t : ((l.map h).map g).Nodup := by
    rw [List.map_map]
    apply map_nd nd
    intro a m b n eq
    have same := (matchName a b).mp eq
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
    rw [List.map_append,List.map_cons] at z
    rcases List.mem_append.mp n with left|right
    · exact (List.nodup_append.mp z).2.2 _ (List.mem_map_of_mem left) _ (.head _) same.symm |>.elim
    rcases List.mem_cons.mp right with rfl|right
    · rfl
    exact ((List.nodup_cons.mp (List.nodup_append.mp z).2.1).1
      (same.symm ▸ List.mem_map_of_mem right)).elim
  have v : ∀ y, ∃ a, a ∈ l.map h ∧ g a = g y := by
    intro y
    obtain ⟨x,u⟩ := cover y
    obtain ⟨b,m,e⟩ := k x
    exact ⟨_,List.mem_map_of_mem m,((matchName _ _).mpr e).trans u⟩
  rw [parts_by_list t v,List.length_map,parts_by_list z k]

theorem parts_eq [Listed X] {f : X → Y} {g : X → Z}
    (h : ∀ x y, f x = f y ↔ g x = g y) : parts f = parts g :=
  parts_transfer id h (fun x => ⟨x,rfl⟩)

theorem parts_sum [Listed X] [Listed Z] (f : X → Y) (g : Z → W) :
    parts (Sum.map f g) = parts f + parts g := by
  obtain ⟨l,z,k⟩ := representatives f
  obtain ⟨d,p,q⟩ := representatives g
  have nd : ((Ports.sums l d).map (Sum.map f g)).Nodup := by
    simpa [Ports.sums,Function.comp_def] using Ports.sums_nd z p
  rw [parts_by_list nd,Ports.sums_size,parts_by_list z k,parts_by_list p q]
  intro x
  cases x with
  | inl x =>
    obtain ⟨a,m,e⟩ := k x
    exact ⟨.inl a, List.mem_append_left _ (List.mem_map_of_mem m), congrArg Sum.inl e⟩
  | inr x =>
    obtain ⟨a,m,e⟩ := q x
    exact ⟨.inr a, List.mem_append_right _ (List.mem_map_of_mem m), congrArg Sum.inr e⟩

theorem merge_count [Listed X] {f : X → Y} {g : X → Z} {a b : X}
    (ne : f a ≠ f b)
    (eq : ∀ x y, g x = g y ↔
      f x = f y ∨ (f x = f a ∧ f y = f b) ∨ (f x = f b ∧ f y = f a)) :
    parts g + 1 = parts f := by
  classical
  let h := fun x => if f x = f b then f a else f x
  have e : parts g = parts h := by
    apply parts_eq
    intro x y
    rw [eq]
    dsimp [h]; split <;> split <;> grind
  obtain ⟨l,z,m⟩ := image_list h
  have free : ¬ran h (f b) := by
    rintro ⟨x,c⟩
    dsimp [h] at c
    split at c <;> contradiction
  have same (y) : ran f y ↔ y = f b ∨ ran h y := by
    constructor
    · rintro ⟨x,rfl⟩
      by_cases s : f x = f b
      · exact .inl s
      exact .inr ⟨x,ite_eq_right s⟩
    rintro (rfl|⟨x,rfl⟩)
    · exact ⟨_,rfl⟩
    unfold h
    split <;> exact ⟨_,rfl⟩
  rw [e,parts,parts,size_ext same,(Lists.cons ⟨z,m⟩ free).size_eq,(Lists.size_eq ⟨z,m⟩),List.length_cons]

end Reach.Wagner
