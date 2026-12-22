module
public import Reach.Trips

@[expose] public section

/-! Split a face using two new spokes. The two ends may coincide, in
which case the new spokes form a parallel pair. -/
namespace Reach.Words
open Flux
variable {V E : Type} {p : Ends V E} {x y z : V} {l k w a b : List E} {W : List (List E)}

abbrev WithPair (E : Type) := Sum E Bool
def center (p : Ends V E) (x y : V) : Ends (Option V) (WithPair E)
  | .inl e => (some (p e).1,some (p e).2)
  | .inr false => (none,some x)
  | .inr true => (none,some y)

def old (w : List E) : List (WithPair E) := w.map Sum.inl
def across (w : List E) (d : Bool) : List (WithPair E) := old w ++ [.inr d,.inr (!d)]
def more (l : List E) : List (WithPair E) := across l false
def splitFaces (a b : List E) (W : List (List E)) :=
  across a true :: across b false :: W.map old

theorem fresh (nd : l.Nodup) : (old l).Nodup := by
  induction l with
  | nil => simp [old]
  | cons e l ih =>
    obtain ⟨k,m⟩ := List.nodup_cons.mp nd
    simp only [old,List.map_cons,List.nodup_cons]
    exact ⟨by simp [k],ih m⟩

theorem more_unique (nd : l.Nodup) : (more l).Nodup := by
  rw [more,across,List.nodup_append]
  refine ⟨fresh nd,by simp,?_⟩
  intro e a
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
  simp

theorem old_join {e : E} {u v : V} (j : joins p e u v) :
    joins (center p x y) (.inl e) (some u) (some v) := by
  rcases j with r|r <;> simp [joins,center,r]

theorem retain {u v : V} (r : Walk p u v l) :
    Walk (center p x y) (some u) (some v) (old l) :=
  convert _ _ _ (fun _ _ _ => old_join) r

theorem walk_in {x y : V} (r : Walk p x y a) :
    Walk (center p x y) (some x) (some x) (across a true) :=
  compose (retain r) (.step (.inr rfl) (.step (.inl rfl) (.nil _)))

theorem walk_out {x y : V} (r : Walk p y x b) :
    Walk (center p x y) (some y) (some y) (across b false) :=
  compose (retain r) (.step (.inr rfl) (.step (.inl rfl) (.nil _)))

theorem old_flat (W : List (List E)) : (W.map old).flatten = old W.flatten := by
  induction W with
  | nil => rfl
  | cons a W ih => rw [List.map_cons,List.flatten_cons,ih,List.flatten_cons]; simp [old]

theorem split_count (twice : (w::W).flatten.Perm (l++l)) (h : w.Perm (a++b)) :
    (splitFaces a b W).flatten.Perm (more l ++ more l) := by
  classical
  letI : BEq (WithPair E) := instBEqOfDecidableEq
  have r := (h.symm.append_right W.flatten).trans twice
  have q := r.map (Sum.inl (β := Bool))
  rw [splitFaces,List.flatten_cons,List.flatten_cons,old_flat]
  apply List.perm_iff_count.mpr
  intro e
  have k := q.count_eq e
  simp only [List.map_append,List.count_append] at k
  simp only [more,across,old,List.count_append,List.count_cons,Bool.not_true,Bool.not_false]
  omega

theorem orig {s : Signal (WithPair E)} (l : List E) :
    parity (old l) s = parity l (fun e => s (.inl e)) :=
  mapped (f := Sum.inl) (fun _ _ => rfl)

theorem collapse {s : Signal (WithPair E)} (h : w.Perm (a++b))
    (z : flat (splitFaces a b W) s) : flat (w::W) (fun e => s (.inl e)) := by
  have first := z _ (.head _)
  have second := z _ (.tail _ (.head _))
  intro e m
  rcases List.mem_cons.mp m with rfl|m
  · rw [perm h,append,← orig,← orig]
    simp only [across,append,parity,Bool.xor_false,Bool.not_true,Bool.not_false] at first second
    rw [Bool.xor_comm (s (.inr false))] at second
    simp_all
  · rw [← orig]
    exact z _ (.tail _ (.tail _ (List.mem_map.mpr ⟨_,m,rfl⟩)))

def extra (c : Signal V) (t : Bool) : Signal (Option V)
  | none => t
  | some u => c u

theorem insert_spokes (g : Map p l (w::W)) (h : w.Perm (a++b))
    (r : Walk p x y a) (q : Walk p y x b) :
    Map (center p x y) (more l) (splitFaces a b W) := by
  refine ⟨split_count g.twice h,?_,?_⟩
  · intro f m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,walk_in r⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,walk_out q⟩
    obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,j⟩ := g.closed _ (.tail _ k)
    exact ⟨_,retain j⟩
  · intro s v
    obtain ⟨c,sw⟩ := g.switches _ (collapse h v)
    have old_ok : parity (old a) s = (c x ^^ c y) := by
      rw [orig,← gradient r]
      apply equal
      intro e m
      exact sw e (g.presence (.head _) (h.mem_iff.mpr (List.mem_append.mpr (.inl m))))
    have test := v _ (.head _)
    rw [across,append,old_ok] at test
    refine ⟨extra c (s (.inr false) ^^ c x),?_⟩
    intro e m
    rcases List.mem_append.mp m with olde|newe
    · obtain ⟨u,k,rfl⟩ := List.mem_map.mp olde
      exact sw u k
    · simp only [Bool.not_false,List.mem_cons,List.not_mem_nil,or_false] at newe
      rcases newe with rfl|rfl
      · simp [delta,center,extra]
      · simp only [delta,center,extra,parity,Bool.not_true,Bool.xor_false] at test ⊢
        generalize c x = a, c y = b, s (.inr false) = u, s (.inr true) = v at test ⊢
        cases a <;> cases b <;> cases u <;> cases v <;> simp_all

end Reach.Words
