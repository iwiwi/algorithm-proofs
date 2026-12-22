module
public import Reach.PromoGroup

@[expose] public section

/-! The two possible initial colors give the two linearizations of the forbidden alternation. -/
namespace Reach.Promote
open Alg Gap Contours Sweeps
variable {i j k n m x y p a b d : Nat} {L B : List Nat} {E F : Wave.Arcs}
  {pos : Nat → Nat} {G : Rel Nat} {T : PredV Nat} {c : Frame Nat}
  {u : Bool} {P Q : Nat → Bool}

theorem gaps (g : Facial G pos n) (e : Faithful G E B pos n) (s : x ∈ B) (p) :
    Convex (hit E pos x) (group E B pos n p) := by
  intro a l b m d r ab bd
  let L := group E B pos n p
  let P := hit E pos x
  let j := L.headD 0
  obtain ⟨u,h⟩ := others_iff.mp l
  obtain ⟨v,t⟩ := others_iff.mp r
  change P a ≠ P j at h
  change P d ≠ P j at t
  have a0 : j ∈ L := headD_member u _
  have b0 : j < a := (hd_bound (group_order ..) u 0).resolve_left (fun f => h (congrArg P f.symm))
  refine others_iff.mpr ⟨m,fun w => ?_⟩
  change P b = P j at w
  cases z : P j with
  | false =>
    exact fan g e s (a:=a) (b:=j) (c:=d) (d:=b) (.inr ⟨b0,ab,bd⟩) u a0 v m
      (by change P a = true; grind) z
      (by change P d = true; grind) (w.trans z)
  | true =>
    rw [z] at h t
    exact fan g e s (a:=j) (b:=a) (c:=b) (d:=d) (.inl ⟨b0,ab,bd⟩) a0 u m v
      z (Bool.eq_false_iff.mpr h) (w.trans z) (Bool.eq_false_iff.mpr t)

abbrev Band := Nat × Nat × Pattern
abbrev Dot := Nat × Nat × Nat

def band (E : Wave.Arcs) (B : List Nat) (pos : Nat → Nat) (n x p : Nat) : Band :=
  (x,p,pattern (hit E pos x) (group E B pos n p))
def bands (E : Wave.Arcs) (B : List Nat) (pos : Nat → Nat) (n : Nat) :=
  B.flatMap fun x => B.map (band E B pos n x)

def owned (E : Wave.Arcs) (B : List Nat) (pos : Nat → Nat) (i : Nat) :=
  ((first E B).get (pos i)).isSome
def dot (E : Wave.Arcs) (B : List Nat) (pos : Nat → Nat) (i : Nat) : Dot :=
  (pos i,((first E B).get (pos i)).getD 0,i)
def dots (E : Wave.Arcs) (B : List Nat) (pos : Nat → Nat) (n : Nat) :=
  ((List.range n).filter (owned E B pos)).map (dot E B pos)

theorem dots_iff : (y,p,i) ∈ dots E B pos n ↔ y = pos i ∧ i ∈ group E B pos n p := by
  rw [dots,List.mem_map,group_mem]
  constructor
  · rintro ⟨j,l,e⟩
    obtain ⟨d,h⟩ := List.mem_filter.mp l
    obtain ⟨a,m⟩ := Option.isSome_iff_exists.mp h
    simp [dot,m] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨rfl,List.mem_range.mp d,m⟩
  rintro ⟨rfl,d,h⟩
  exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr d,Option.isSome_iff_exists.mpr ⟨_,h⟩⟩,
    by simp [dot,h]⟩

theorem dots_len (E B pos n) : (dots E B pos n).length ≤ n :=
  by rw [dots,List.length_map]; exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)

theorem bands_len (E B pos n) : (bands E B pos n).length ≤ B.length*B.length :=
  Contours.flat_bound _ _ _ (fun _ _ => Nat.le_of_eq (List.length_map _))

end Reach.Promote
