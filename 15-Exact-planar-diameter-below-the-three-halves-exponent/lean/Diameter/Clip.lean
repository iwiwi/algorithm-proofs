module

public import Diameter.Masks

@[expose] public section

namespace Diameter.Masks

open Cluster Climb TimeLine Planar.QCircuit Planar.Credit

variable {D F : Type} {K : D → Nat} {k l r i : Nat} {ds : List D}
  {xs : List (Row D F)} {jobs : List (Span D)}

structure Split (D F : Type) where
  here : List (Row D F)
  below : List (Row D F)

def remove (K : D → Nat) (xs : List (Row D F)) (ds : List D) :=
  xs.map (mask (bit K ds))

def split (K : D → Nat) (l r : Nat) (xs : List (Row D F)) (jobs : List (Span D)) :
    Meter (Split D F) :=
  let a := mark K (stable l r jobs)
  let b := mark K ((moving l r jobs).map Span.data)
  let read := fun u : Trie Bool => fun d => (u.key (K d)).out
  let reduced := xs.map (mask (read a.out))
  let p := read b.out
  let item := fun d => (a.out.key (K d)).work+2*(b.out.key (K d)).work+4
  ⟨⟨held p reduced, passed p reduced⟩,
    a.work+b.work+total item (darts xs)+4*xs.length+6*jobs.length+2⟩

theorem remove_perm (key : Keys K k) {ds es : List D} (p : ds.Perm es)
    (xs : List (Row D F)) : remove K xs ds = remove K xs es := by
  have same : bit K ds = bit K es := by
    funext d
    exact Bool.eq_iff_iff.mpr (by rw [bit_iff key,bit_iff key,p.mem_iff])
  rw [remove,remove,same]

theorem remove_more (key : Keys K k) (xs : List (Row D F)) (ds es : List D) :
    remove K xs (ds++es) = remove K (remove K xs ds) es := by
  have same : bit K (ds++es) = fun d => bit K ds d || bit K es d := by
    funext d
    exact Bool.eq_iff_iff.mpr (by rw [Bool.or_eq_true,bit_iff key,bit_iff key,bit_iff key,
      List.mem_append])
  simp only [remove,List.map_map,same,Function.comp_def,masked]

theorem untouched (key : Keys K k) (xs : List (Row D F)) (ds es : List D)
    (sub : es ⊆ ds) : remove K (held (bit K ds) xs) es = held (bit K ds) xs := by
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro x m
  have no : ¬ x.rim.any (bit K ds) := by
    have := (List.mem_filter.mp m).2
    simpa [touched] using this
  have h : x.rim.filter (fun d => !bit K es d) = x.rim := by
    apply List.filter_eq_self.mpr
    intro d md
    have neg : ¬bit K es d := fun b =>
      no (List.any_eq_true.mpr ⟨d,md,(bit_iff key _ _).mpr (sub ((bit_iff key _ _).mp b))⟩)
    simp [neg]
  simp [mask,h]

theorem split_spec (key : Keys K k) (lo : l ≤ i) (hi : i < r) (xs : List (Row D F))
    (jobs : List (Span D)) :
    let z := (split K l r xs jobs).out
    (z.here ++ remove K z.below (now i (moving l r jobs))).Perm (remove K xs (now i jobs)) := by
  let ds := stable l r jobs
  let es := (moving l r jobs).map Span.data
  let p := bit K es
  let ys := remove K xs ds
  have sub : now i (moving l r jobs) ⊆ es := (List.filter_sublist.map _).subset
  rw [remove_perm key (decomposition lo hi jobs),remove_more key]
  change (held p ys ++ remove K (passed p ys) (now i (moving l r jobs))).Perm
    (remove K ys (now i (moving l r jobs)))
  have z := (partition p ys).map (mask (bit K (now i (moving l r jobs))))
  rw [List.map_append] at z
  have keep := untouched key ys es (now i (moving l r jobs)) sub
  unfold remove at keep
  unfold p at z ⊢
  rwa [keep] at z

theorem split_small (key : Keys K k) (u : Small xs) (jobs : List (Span D)) (l r : Nat) :
    let z := (split K l r xs jobs).out
    Small z.below ∧ z.below.length ≤ TimeLine.changes l r jobs ∧ z.here.length ≤ xs.length := by
  let ys := xs.map (mask (bit K (stable l r jobs)))
  let p := bit K ((moving l r jobs).map Span.data)
  have step : Small ys := u.mask _
  have c := charge key step ((moving l r jobs).map Span.data)
  rw [List.length_map] at c
  refine ⟨step.pass p,Nat.le_trans c (moving_length l r jobs),?_⟩
  exact Nat.le_trans (List.length_filter_le _ ys) (Nat.le_of_eq (List.length_map _))

theorem split_cost (key : Keys K k) (u : Small xs) (jobs : List (Span D)) (l r : Nat) :
    (split K l r xs jobs).work ≤ (xs.length+jobs.length+1)*(9*k+26) := by
  let ds := stable l r jobs
  let es := (moving l r jobs).map Span.data
  let item := fun d => ((mark K ds).out.key (K d)).work+2*((mark K es).out.key (K d)).work+4
  have count := total_bound (w:=item) (c:=3*k+7) (darts xs) (by
    intro d _
    have := (mark K ds).out.key_cost (key.size d)
    have := (mark K es).out.key_cost (key.size d)
    dsimp only [item]
    omega)
  have a := Nat.le_trans (mark_fee key ds) (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (stable_length l r jobs)) _)
  have m : es.length ≤ jobs.length := by
    rw [show es.length = (moving l r jobs).length from List.length_map _]
    exact List.length_filter_le _ _
  have b := Nat.le_trans (mark_fee key es) (Nat.add_le_add_left (Nat.mul_le_mul_right _ m) _)
  have x := Nat.le_trans count (Nat.mul_le_mul_left _ (darts_bound u.1))
  change (mark K ds).work+(mark K es).work+total item (darts xs)+4*xs.length+
    6*jobs.length+2 ≤ _
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_left_comm k 3 xs.length,
    Nat.mul_comm xs.length k,Nat.mul_comm jobs.length k,
    Nat.mul_left_comm xs.length 9 k,Nat.mul_left_comm jobs.length 9 k] at x a b ⊢
  omega

end Diameter.Masks
