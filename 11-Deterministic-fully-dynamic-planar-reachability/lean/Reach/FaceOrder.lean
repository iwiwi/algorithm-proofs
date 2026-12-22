module
public import Reach.MinCut

@[expose] public section

/-! No two disjoint fans with alternating ends can exist on one
face of a map satisfying the bit equations. -/
namespace Reach.Words
open Flux Gap
variable {V E : Type} {p : Ends V E} {L w : List E} {W : List (List E)}
    {G : Rel V} {a b x y : V} {pos : Nat → V} {n : Nat}

def InGraph (G : Rel V) (p : Ends V E) (L : List E) :=
  ∀ a b, G a b → ∃ e, e ∈ L ∧ joins p e a b

def Circuit (p : Ends V E) (w : List E) (a b c d : V) :=
  ∃ r s t u, w.Perm (r++s++t++u) ∧ Walk p a b r ∧ Walk p b c s ∧
    Walk p c d t ∧ Walk p d a u

def Rim (p : Ends V E) (w : List E) (pos : Nat → V) (n : Nat) :=
  ∀ i j k l, i < j → j < k → k < l → l < n →
    Circuit p w (pos i) (pos j) (pos k) (pos l)

theorem fixed_path {U : PredV V} {c f : Signal V}
    (inside : InGraph G p L) (d : under L (delta p f) (delta p c))
    (const : ∀ x y, U x → U y → c x = c y)
    (r : Path (fun u v => G u v ∧ U u ∧ U v) a b) : f a = f b := by
  induction r with
  | nil => rfl
  | @step u v _ e ih =>
    obtain ⟨h,m,arc⟩ := inside _ _ e.1
    have no : delta p c h = false := by
      rw [delta_pair arc,const _ _ e.2.1 e.2.2,Bool.xor_self]
    have forced := d.off m no
    rw [delta_pair arc] at forced
    exact ih.trans (by simpa using forced)

theorem different (c : Signal V) (e : c a ≠ c b) (r : Walk p a b w) :
    1 ≤ (w.filter (delta p c)).length := by
  have eq := (common (delta p c) w).trans (gradient r c)
  cases h : w.filter (delta p c) with
  | nil => simp [h,parity] at eq; contradiction
  | cons => simp

theorem transitions {c d : V} (witness : Circuit p w a b c d) (f : Signal V)
    (abr : f a ≠ f b) (bcr : f b ≠ f c) (cdr : f c ≠ f d) (dar : f d ≠ f a) :
    4 ≤ (w.filter (delta p f)).length := by
  obtain ⟨r,s,t,u,h,i,j,k,l⟩ := witness
  have m := (h.filter (delta p f)).length_eq
  simp only [List.filter_append,List.length_append] at m
  have := different f abr i
  have := different f bcr j
  have := different f cdr k
  have := different f dar l
  omega

variable [DecidableEq E]

theorem meet {c d : V} {U D : PredV V} (g : Map p L W) (nd : L.Nodup)
    (inside : InGraph G p L) (m : w ∈ W) (order : Circuit p w a b c d)
    (one : Star G U a c) (two : Star G D b d) : ∃ v, U v ∧ D v := by
  classical
  by_cases e : ∃ v, U v ∧ D v
  · exact e
  apply False.elim
  obtain ⟨u,ra,rc,hu⟩ := one
  obtain ⟨v,rb,rd,hv⟩ := two
  let color := fun x => decide (U x)
  have yes (x) (h : U x) : color x = true := decide_eq_true h
  have no (x) (h : D x) : color x = false :=
    decide_eq_false (fun f => e ⟨x,f,h⟩)
  have diff : color u ≠ color v := by rw [yes _ hu,no _ hv]; decide
  obtain ⟨f,⟨apart,sub⟩,low⟩ := transition_bound nd g color diff
  have left (x y) (a : U x) (b : U y) : color x = color y := (yes _ a).trans (yes _ b).symm
  have right (x y) (a : D x) (b : D y) : color x = color y := (no _ a).trans (no _ b).symm
  have i := fixed_path inside sub left ra
  have j := fixed_path inside sub right rb
  have k := fixed_path inside sub left rc
  have l := fixed_path inside sub right rd
  refine Nat.not_le.mpr (low w m) (transitions order f ?_ ?_ ?_ ?_) <;>
    simp only [← i,← j,← k,← l] <;> first | exact apart | exact Ne.symm apart

theorem face (g : Map p L W) (nd : L.Nodup) (inside : InGraph G p L)
    (m : w ∈ W) (order : Rim p w pos n) : Facial G pos n := by
  intro a b c d k hc hd X Y left right
  rcases k with ⟨r,s,t⟩|⟨r,s,t⟩
  · exact meet g nd inside m (order _ _ _ _ r s t hd) left right
  · obtain ⟨x,y,z⟩ := meet g nd inside m (order _ _ _ _ r s t hc) right left
    exact ⟨x,z,y⟩

end Reach.Words
