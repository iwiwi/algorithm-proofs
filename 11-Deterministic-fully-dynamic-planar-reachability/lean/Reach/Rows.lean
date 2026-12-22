module
public import Reach.Contours

@[expose] public section

/-! A single ordinary range representation shared by the lifted and
projected emulators. All private entries have been eliminated here. -/
namespace Reach.Contours
open Gap Signs Extract Same Publish Linear

structure Slice (V : Type) where
  dest : Bool
  cells : List Nat
  bands : V → List Band

variable {V : Type} {E H : Net V} {T : PredV V}
    {c : Frame V} {u : Bool} {x y : V} {v : List Nat} {i : Nat}
    {z : Slice V} {L M : List (Slice V)}

def width (L : List (Slice V)) := (L.map (fun a => a.cells.length)).sum
def load (L : List (Slice V)) (x : V) := (L.map (fun a => (a.bands x).length)).sum

def target (c : Frame V) (z : Slice V) (i : Nat) := c.port z.dest (point z.cells i)

def hit (c : Frame V) (z : Slice V) (x y : V) :=
  ∃ i, i < z.cells.length ∧ used (z.bands x) i ∧ target c z i = y

def read (c : Frame V) (L : List (Slice V)) (x y : V) :=
  ∃ z, z ∈ L ∧ hit c z x y

structure Fine (c : Frame V) (T : PredV V) (z : Slice V) : Prop where
  sorted : Ordered (c.len z.dest) z.cells
  bounds : ∀ x, inside z.cells.length (z.bands x)
  valid : ∀ x a b, (a,b) ∈ z.bands x → T x

structure Plan (c : Frame V) (T : PredV V) (L : List (Slice V))
    (a b : Nat) (R : Rel V) : Prop where
  slices : ∀ z, z ∈ L → Fine c T z
  targets : width L ≤ a
  requests : ∀ x, load L x ≤ b
  exact : ∀ x y, read c L x y ↔ R x y

theorem plus_list (a b : List Nat) : (a++b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x l ih => simp [ih,Nat.add_assoc]

theorem union_plan {a b s t : Nat} {P Q : Rel V}
    (first : Plan c T L a b P) (second : Plan c T M s t Q) :
    Plan c T (L++M) (a+s) (b+t) (fun x y => P x y ∨ Q x y) := by
  refine ⟨fun z m => (List.mem_append.mp m).elim (first.slices z) (second.slices z),?_,?_,?_⟩
  · simp only [width,List.map_append,plus_list]
    exact Nat.add_le_add first.targets second.targets
  · intro x
    simp only [load,List.map_append,plus_list]
    exact Nat.add_le_add (first.requests x) (second.requests x)
  · intro x y
    rw [← first.exact,← second.exact]
    simp only [read,List.mem_append,or_and_right,exists_or]

def betweenSides (c : Frame V) (T : PredV V) (E : Net V) (p q : Bool) : Rel V :=
  fun x y => on c T p x ∧ on c T q y ∧ Path (plain E) x y

noncomputable def row (c : Frame V) (T : PredV V) (u : Bool) (b : Block) : Slice V :=
  open Classical in
    ⟨u,b.cells,fun x => if on c T u x then
          linearize (c.len u) b.pole b.cells (b.row (c.rank x)) else []⟩

theorem row_good {b : Block} (o : Ordered (c.len u) b.cells) :
    Fine c T (row c T u b) := by
  classical
  refine ⟨o,?_,?_⟩
  · intro x
    by_cases e : on c T u x
    · simpa only [row,ite_eq_left e] using (cyclic o b.pole (b.row (c.rank x))).1
    · simp [row,e,inside]
  · intro x a y m
    by_cases e : on c T u x
    · exact e.1
    · simp [row,e] at m

theorem row_reads (f : Fitted c T) {b : Block} (o : Ordered (c.len u) b.cells) :
    hit c (row c T u b) x y ↔ on c T u x ∧ on c T u y ∧
      serves (c.len u) b (c.rank x) (c.rank y) := by
  classical
  constructor
  · rintro ⟨i,l,s,rfl⟩
    have lt : i < b.cells.length := l
    have m := point_mem lt
    obtain ⟨t,h,e⟩ := f.inside _ _ (o.valid _ m)
    by_cases a : on c T u x
    · refine ⟨a,⟨t,h⟩,?_⟩
      change serves _ _ _ (c.rank (c.port u (point b.cells i)))
      rw [e]
      refine ⟨m,((cyclic o b.pole (b.row (c.rank x))).2 i lt).mp ?_⟩
      simpa only [row,ite_eq_left a] using s
    · simp [row,a,used] at s
  · rintro ⟨a,d,m,k⟩
    obtain ⟨i,l,p⟩ := locate m
    refine ⟨i,l,?_,?_⟩
    · simp only [row,ite_eq_left a]
      exact ((cyclic o b.pole (b.row (c.rank x))).2 i l).mpr (by rw [p]; exact k)
    · change c.port u (point b.cells i) = y
      rw [p]
      exact (reverse_index f d).2

theorem row_width (c : Frame V) (T : PredV V) (u : Bool) (t : Table) :
    width (t.map (row c T u)) = volume t := by
  simp only [width,volume,List.map_map]
  rfl

theorem row_load (c : Frame V) (T : PredV V) (u : Bool) (t : Table) (x : V) :
    load (t.map (row c T u)) x ≤ 2 * count t (c.rank x) := by
  classical
  induction t with
  | nil => simp [load,count]
  | cons b l ih =>
    simp only [load,List.map_cons,List.sum_cons,count,List.countP_cons] at ih ⊢
    by_cases a : on c T u x
    · simp only [row,ite_eq_left a,Linear.size] at ih ⊢
      split <;> omega
    · simp only [row,ite_eq_right a,List.length_nil] at ih ⊢
      omega

theorem diagonal (g : Drawn c T E) (h : Cert E H T) (u : Bool) :
    ∃ L, Plan c T L (2*c.len u) (2*(16*(c.len u).log2+33)) (betweenSides c T E u u) := by
  have eq (i j : Nat) (l : i < c.len u) (r : j < c.len u) :=
    h.proj _ _ (g.inside _ _ l).1 (g.inside _ _ r).1
  obtain ⟨t,ord,num,runs,spec⟩ := explicit_bounds (pos := c.port u) (H := plain H)
    (g.ordinary u) eq
  refine ⟨t.map (row c T u),?_,by rw [row_width]; exact num,
    fun x => Nat.le_trans (row_load _ _ _ _ _) (Nat.mul_le_mul_left 2 (runs _)),?_⟩
  · intro z m
    obtain ⟨b,a,rfl⟩ := List.mem_map.mp m
    exact row_good (ord b a)
  · intro x y
    constructor
    · rintro ⟨z,m,k⟩
      obtain ⟨b,a,rfl⟩ := List.mem_map.mp m
      obtain ⟨d,e,s⟩ := (row_reads g.toFitted (ord b a)).mp k
      have r := ((spec _ _).mp ⟨b,a,s⟩).2.2
      rw [(reverse_index g.toFitted d).2,(reverse_index g.toFitted e).2] at r
      exact ⟨d,e,r⟩
    · rintro ⟨d,e,r⟩
      obtain ⟨p,px⟩ := reverse_index g.toFitted d
      obtain ⟨q,qy⟩ := reverse_index g.toFitted e
      obtain ⟨b,a,s⟩ := (spec _ _).mpr ⟨p,q,by rw [px,qy]; exact r⟩
      exact ⟨_,List.mem_map.mpr ⟨b,a,rfl⟩,(row_reads g.toFitted (ord b a)).mpr ⟨d,e,s⟩⟩

end Reach.Contours
