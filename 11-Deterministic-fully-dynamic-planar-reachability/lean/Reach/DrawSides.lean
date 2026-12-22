module
public import Reach.PatchEdge

@[expose] public section

/-! Recursion on the live labels. Neither component size nor
separator cost is inferred from the ambient vertex type. -/
namespace Reach.Wagner
variable {V : Type} [Listed V] {G : Rel V} {A S : PredV V} {a b : V}

def Smaller (G : Rel V) [Listed V] :=
  ∀ H : Rel V, size (endAt H) < size (endAt G) → both H → clean H →
    allowed H → linked H → (∃ x, endAt H x) → Nonempty (Drawing H)

theorem draw_side (ih : Smaller G) (s : both G) (k : clean G)
    (q : Shore G S A) (t : S a) (r : arms G A a)
    (alive : ∀ x, S x → endAt G x) (ok : allowed (side G S A)) :
    Nonempty (Drawing (side G S A)) :=
  ih _ (q.smaller (side_upper q alive)) (side_sym s S A) (side_clean k S A) ok
    (side_linked s t r) ⟨a,side_active q s t r⟩

theorem draw_cut_vertex (ih : Smaller G) (s : both G) (k : clean G)
    (ok : allowed G) (l : linked G) (bad : ¬ robust G) : Nonempty (Drawing G) := by
  obtain ⟨a,n⟩ := Classical.not_forall.mp bad
  obtain ⟨A,q,_⟩ := separated s n
  obtain ⟨r,m⟩ := single_arms q s l
  obtain ⟨t,_⟩ := single_arms (q.reverse s) s l
  have alive : ∀ x, one a x → endAt G x := fun x e => e.symm ▸ m
  have z : one a a := rfl
  obtain ⟨d⟩ := draw_side ih s k q z r alive (side_one_allowed ok a _)
  obtain ⟨f⟩ := draw_side ih s k (q.reverse s) z t alive (side_one_allowed ok a _)
  exact (side_split q s k l alive).one d f (side_active q s z r)
    (side_active (q.reverse s) s z t) (fun _ => sides_common)

theorem draw_cut_pair (ih : Smaller G) (s : both G) (k : clean G)
    (ok : allowed G) (l : linked G) (c : robust G) (bad : ¬ strong G) :
    Nonempty (Drawing G) := by
  obtain ⟨a,n⟩ := Classical.not_forall.mp bad
  obtain ⟨b,n⟩ := Classical.not_forall.mp n
  obtain ⟨A,q,_⟩ := separated s n
  obtain ⟨r,_,ma,mb,ne⟩ := double_arms q c
  obtain ⟨t,_⟩ := double_arms (q.reverse s) c
  have alive : ∀ x, two a b x → endAt G x := by
    rintro x (h|h)
    · exact h.symm ▸ ma
    exact h.symm ▸ mb
  have za : two a b a := .inl rfl
  have zb : two a b b := .inr rfl
  obtain ⟨d⟩ := draw_side ih s k q za r alive (patch_allowed q s c ok)
  obtain ⟨f⟩ := draw_side ih s k (q.reverse s) za t alive (patch_allowed (q.reverse s) s c ok)
  exact (side_split q s k l alive).two d f ne (side_edge za zb ne G _)
    (side_edge za zb ne G _) (fun _ => sides_common)

end Reach.Wagner
