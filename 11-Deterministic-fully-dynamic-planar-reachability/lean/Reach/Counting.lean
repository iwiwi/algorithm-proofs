module
public import Reach.SphereInput

@[expose] public section

/-! Finite carriers and sizes of sets used in the construction of rotations.
The ambient type of a finite image need not itself be finite. -/
namespace Reach.Wagner
open Flux Tape
variable {X Y Z : Type}

def Lists (A : PredV X) (l : List X) := l.Nodup ∧ ∀ x, x ∈ l ↔ A x

class Listed (X : Type) : Prop where
  witness : ∃ l : List X, Lists (fun _ => True) l

theorem reduce (l : List X) : ∃ k, Lists (fun x => x ∈ l) k := by
  classical
  induction l with
  | nil => exact ⟨[],.nil,fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨k,z,h⟩ := ih
    by_cases m : a ∈ l
    · exact ⟨k,z,fun x => (h x).trans ⟨fun s => .tail _ s,fun s => by
        rcases List.mem_cons.mp s with rfl|v
        · exact m
        · exact v⟩⟩
    exact ⟨a::k,List.nodup_cons.mpr ⟨fun v => m ((h a).mp v),z⟩,by simp [h]⟩

theorem of_cover (l : List X) (h : ∀ x, x ∈ l) : Listed X := by
  obtain ⟨k,z,m⟩ := reduce l
  exact ⟨k,z,fun x => (m x).trans (iff_true_intro (h x))⟩

noncomputable def enum (X : Type) [Listed X] := Classical.choose (Listed.witness (X:=X))
theorem unique (X : Type) [Listed X] : (enum X).Nodup :=
  (Classical.choose_spec (Listed.witness (X:=X))).1
theorem all [Listed X] (x : X) : x ∈ enum X :=
  (Classical.choose_spec (Listed.witness (X:=X))).2 x |>.mpr trivial

theorem listing_all (X : Type) [Listed X] [Nonempty X] : Universe (enum X) :=
  ⟨unique _,all,⟨Classical.choice inferInstance,all _⟩⟩

instance listedFin (n : Nat) : Listed (Fin n) :=
  of_cover (List.finRange n) (fun x => List.mem_iff_getElem.mpr ⟨x.val,by simp,by simp⟩)

instance listedBool : Listed Bool := of_cover [false,true] (by intro x; cases x <;> simp)

instance listedSum [Listed X] [Listed Y] : Listed (X ⊕ Y) :=
  ⟨_,Ports.sums_nd (unique X) (unique Y),fun x => iff_true_intro (Ports.sums_all all all x)⟩

instance listedProd [Listed X] [Listed Y] : Listed (X × Y) :=
  of_cover ((enum X).flatMap fun x => (enum Y).map (Prod.mk x)) (by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,all _,List.mem_map.mpr ⟨y,all _,rfl⟩⟩)

instance listedSub [Listed X] (P : PredV X) : Listed (Subtype P) :=
  ⟨_,Ports.take_nd (unique X) P,fun x => iff_true_intro (Ports.take_all all P x)⟩

noncomputable def size (A : PredV X) :=
  open Classical in if h : ∃ l, Lists A l then (Classical.choose h).length else 0

variable {A B : PredV X} {l : List X}

theorem Lists.size_eq (h : Lists A l) : size A = l.length := by
  have q : ∃ k, Lists A k := ⟨l,h⟩
  rw [size,dite_eq_left q]
  obtain ⟨d,m⟩ := Classical.choose_spec q
  exact (tally d h.1 (fun x => (m x).trans (h.2 x).symm)).length_eq

theorem size_empty (X : Type) : size (fun _ : X => False) = 0 :=
  Lists.size_eq (l := []) ⟨.nil,by simp⟩

theorem listing [Listed X] (A : PredV X) : ∃ l, Lists A l :=
  ⟨(enum (Subtype A)).map Subtype.val,map_nd (unique _) (fun _ _ _ _ e => Subtype.ext e),by
    intro x
    rw [List.mem_map]
    exact ⟨fun ⟨y,_,e⟩ => e ▸ y.property,fun a => ⟨⟨x,a⟩,all _,rfl⟩⟩⟩

noncomputable def pop (X : Type) [Listed X] := (enum X).length

theorem size_all (X : Type) [Listed X] : size (fun _ : X => True) = pop X :=
  Lists.size_eq ⟨unique X,fun x => iff_true_intro (all x)⟩

theorem pop_sub [Listed X] (A : PredV X) : pop (Subtype A) = size A := by
  symm
  rw [pop,←List.length_map (f := Subtype.val)]
  exact Lists.size_eq ⟨map_nd (unique _) (fun _ _ _ _ e => Subtype.ext e),by
    intro x; rw [List.mem_map]
    exact ⟨fun ⟨y,_,e⟩ => e ▸ y.property,fun a => ⟨⟨x,a⟩,all _,rfl⟩⟩⟩

theorem pop_of_list [Listed X] (l : List X) (z : l.Nodup) (h : ∀ x, x ∈ l) :
    pop X = l.length := (tally (unique _) z (fun x => ⟨fun _ => h x,fun _ => all x⟩)).length_eq

theorem pop_bool : pop Bool = 2 :=
  pop_of_list [false,true] (by simp) (by intro x; cases x <;> simp)

theorem pop_sum (X Y : Type) [Listed X] [Listed Y] : pop (X ⊕ Y) = pop X + pop Y := by
  rw [pop_of_list _ (Ports.sums_nd (unique X) (unique Y)) (Ports.sums_all all all),Ports.sums_size]
  rfl

theorem size_ext (h : ∀ x, A x ↔ B x) : size A = size B :=
  congrArg size (funext fun x => propext (h x))

theorem size_mono [Listed X] (h : ∀ x, A x → B x) : size A ≤ size B := by
  classical
  obtain ⟨_,q⟩ := listing A
  obtain ⟨_,r⟩ := listing B
  rw [q.size_eq,r.size_eq]
  exact Same.smaller q.1 fun x m => (r.2 x).mpr (h x ((q.2 x).mp m))

theorem size_lt [Listed X] (h : ∀ x, A x → B x) (g : ∃ x, B x ∧ ¬A x) :
    size A < size B := by
  classical
  obtain ⟨l,q⟩ := listing A
  obtain ⟨k,r⟩ := listing B
  obtain ⟨x,m,e⟩ := g
  have t := Same.smaller (List.nodup_cons.mpr ⟨fun a => e ((q.2 x).mp a),q.1⟩)
    (r := k) (by
      intro y u
      apply (r.2 y).mpr
      rcases List.mem_cons.mp u with rfl|v
      · exact m
      exact h _ ((q.2 y).mp v))
  rw [q.size_eq,r.size_eq]
  exact t

theorem size_union [Listed X] (dis : ∀ x, A x → B x → False) :
    size (fun x => A x ∨ B x) = size A + size B := by
  obtain ⟨l,q⟩ := listing A
  obtain ⟨k,r⟩ := listing B
  rw [q.size_eq,r.size_eq,←List.length_append]
  refine Lists.size_eq ⟨List.nodup_append.mpr ⟨q.1,r.1,?_⟩,?_⟩
  · rintro x u _ v rfl
    exact dis _ ((q.2 x).mp u) ((r.2 x).mp v)
  intro x; rw [List.mem_append,q.2,r.2]

theorem size_add {a : X} [Listed X] (h : ¬A a) :
    size (fun x => x = a ∨ A x) = size A + 1 := by
  obtain ⟨l,q⟩ := listing A
  rw [q.size_eq,←List.length_cons (a:=a)]
  exact Lists.size_eq ⟨List.nodup_cons.mpr ⟨fun m => h ((q.2 a).mp m),q.1⟩,by simp [q.2]⟩

def ran (f : X → Y) (y : Y) := ∃ x, f x = y

theorem image_list [Listed X] (f : X → Y) : ∃ l, Lists (ran f) l := by
  obtain ⟨l,z,m⟩ := reduce ((enum X).map f)
  exact ⟨l,z,by intro y; rw [m]; simp [all,ran]⟩

theorem size_ran [Listed X] {f : X → Y} (i : Inject f) : size (ran f) = pop X := by
  rw [pop,←List.length_map (f:=f)]
  refine Lists.size_eq ⟨map_nd (unique X) (fun _ _ _ _ e => i e),?_⟩
  intro y; simp [ran,all]

theorem onto_inj [Listed X] {f : X → X} (i : Inject f) : ∀ y, ran f y := by
  classical
  intro y
  apply Classical.byContradiction; intro h
  have l := size_lt (A:=ran f) (B:=fun _ => True) (fun _ _ => trivial) ⟨y,trivial,h⟩
  rw [size_all,size_ran i] at l; omega

end Reach.Wagner
