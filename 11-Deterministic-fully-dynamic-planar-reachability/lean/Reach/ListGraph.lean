module
public import Reach.Wire

@[expose] public section

/-! Materializing the signed emulator as a list of ordinary triples.
Each triple has two integer labels and a bit. No implicit complete
terminal relation is charged as a unit-cost edge. -/
namespace Reach.Contours
open Signs _root_.Reach.Dyadic Assembly

abbrev Arc := Nat × Nat × Bool

def graph (l : List Arc) : Net Nat := fun p q => (p.1,q.1,p.2 ^^ q.2) ∈ l

variable {A B : Type} {T : PredV Nat} {c : Frame Nat}
    {L : List (Slice Nat)} {a b : Nat} {R : Rel Nat} {base : Nat}

def labels (c : Frame Nat) :=
  (List.range (c.len false)).map (c.port false) ++ (List.range (c.len true)).map (c.port true)

theorem labels_size (c : Frame Nat) : (labels c).length = total c := by
  simp [labels,total]

theorem labels_all (g : Fitted c T) (x : Nat) (h : T x) : x ∈ labels c := by
  obtain ⟨l,e⟩ := g.back x h
  apply List.mem_append.mpr
  cases k : c.side x <;> rw [k] at l e
  · exact .inl (List.mem_map.mpr ⟨_,List.mem_range.mpr l,e⟩)
  · exact .inr (List.mem_map.mpr ⟨_,List.mem_range.mpr l,e⟩)

theorem flat_bound (s : List A) (f : A → List B) (w : Nat)
    (h : ∀ a, a ∈ s → (f a).length ≤ w) :
    (s.flatMap f).length ≤ w*s.length := by
  induction s with
  | nil => simp
  | cons x t ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have u := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    have := h x List.mem_cons_self
    omega

def descendants (c : Frame Nat) (L : List (Slice Nat)) (base : Nat) (k : Key L) : List Arc :=
  let i := k.1
  let send := fun v => (reserve base L i k.2,v,false)
  match k.2 with
  | (u,0) => if u < (L.get i).cells.length then [send (target c (L.get i) u)] else []
  | (u,h+1) => [send (reserve base L i (u,h)),send (reserve base L i (u+2^h,h))]

def internal (c : Frame Nat) (L : List (Slice Nat)) (base : Nat) :=
  (stock L).flatMap (descendants c L base)

theorem internal_size (c : Frame Nat) (L : List (Slice Nat)) (base : Nat) :
    (internal c L base).length ≤ 2*(stock L).length := by
  apply flat_bound
  rintro ⟨i,u,_|h⟩ _
  · simp only [descendants]
    split <;> simp
  · exact Nat.le_refl _

theorem stock_exact {a : Fin L.length} {e : Cell} :
    (a,e) ∈ stock L ↔ e ∈ Dyadic.all (depth (L.get a)) 0 := by
  refine ⟨?_,stored _ _ _⟩
  intro m
  obtain ⟨b,_,k⟩ := List.mem_flatMap.mp m
  obtain ⟨v,w,eq⟩ := List.mem_map.mp k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact w

theorem internal_correct (c : Frame Nat) (L : List (Slice Nat)) (base : Nat)
    (d : Publish.Layout Nat) (x y : Nat) (j : Bool) :
    (x,y,j) ∈ internal c L base ↔
      Segments.Below (tagged (blocks c L base) d) x y ∧ j = false := by
  constructor
  · intro m
    obtain ⟨⟨a,u,h⟩,w,k⟩ := List.mem_flatMap.mp m
    have ok : Segments.stored (tagged (blocks c L base) d) a (u,h) := stock_exact.mp w
    cases h with
    | zero =>
      simp only [descendants] at k
      split at k
      · rename_i p
        obtain ⟨rfl,e⟩ := Prod.mk.inj (List.mem_singleton.mp k)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨.link ok p,rfl⟩
      · contradiction
    | succ h =>
      simp only [descendants,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
      rcases k with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact ⟨.child ok (.left _ _),rfl⟩
      · exact ⟨.child ok (.right _ _),rfl⟩
  · rintro ⟨e,rfl⟩
    cases e with
    | @child a f e w step =>
      refine List.mem_flatMap.mpr ⟨(a,f),stock_exact.mpr w,?_⟩
      cases step
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    | @link a u w p =>
      refine List.mem_flatMap.mpr ⟨(a,(u,0)),stock_exact.mpr w,?_⟩
      have e : u < (L.get a).cells.length := p
      simp only [descendants,ite_eq_left e]
      exact List.mem_cons_self

def selectedLinks (L : List (Slice Nat)) (base x : Nat) (a : Fin L.length)
    (p : Bands.Chunk) : List Arc :=
  (select p.1 p.2.1 (depth (L.get a)) 0).map (fun t => (x,reserve base L a t,p.2.2))

def toBlock (c : Frame Nat) (L : List (Slice Nat)) (base : Nat)
    (d : Publish.Layout Nat) (x : Nat) (a : Fin L.length) :=
  (L.get a).bands x |>.flatMap (fun e =>
    (parts (blocks c L base) d x a e.1 e.2).flatMap (selectedLinks L base x a))

def fromSource (c : Frame Nat) (L : List (Slice Nat)) (base : Nat)
    (d : Publish.Layout Nat) (x : Nat) :=
  (List.finRange L.length).flatMap (toBlock c L base d x)

def terminals (c : Frame Nat) (L : List (Slice Nat)) (base : Nat) (d : Publish.Layout Nat) :=
  (labels c).flatMap (fromSource c L base d)

theorem source_correct (g : Fitted c T) (p : Plan c T L a b R)
    (base : Nat) (d : Publish.Layout Nat) (x y : Nat) (j : Bool) :
    (x,y,j) ∈ terminals c L base d ↔
      Segments.incoming (tagged (blocks c L base) d) x y j := by
  constructor
  · intro m
    obtain ⟨s,_,k⟩ := List.mem_flatMap.mp m
    obtain ⟨i,_,w⟩ := List.mem_flatMap.mp k
    obtain ⟨⟨l,r⟩,raw,z⟩ := List.mem_flatMap.mp w
    obtain ⟨⟨u,v,t⟩,part,q⟩ := List.mem_flatMap.mp z
    obtain ⟨e,sel,eq⟩ := List.mem_map.mp q
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨i,u,v,e,⟨l,r,raw,part⟩,sel,rfl⟩
  · rintro ⟨i,u,v,e,⟨l,r,raw,part⟩,sel,rfl⟩
    have tx := (p.slices _ (L.get_mem i)).valid x l r raw
    refine List.mem_flatMap.mpr ⟨x,labels_all g _ tx,List.mem_flatMap.mpr
      ⟨i,all_indices i,List.mem_flatMap.mpr ⟨(l,r),raw,
          List.mem_flatMap.mpr ⟨(u,v,j),part,List.mem_map.mpr ⟨e,sel,rfl⟩⟩⟩⟩⟩

end Reach.Contours
