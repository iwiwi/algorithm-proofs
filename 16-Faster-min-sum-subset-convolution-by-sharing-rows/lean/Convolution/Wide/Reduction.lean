module

public import Convolution.Wide.Cuts

@[expose] public section
set_option autoImplicit false

namespace MSSC.Wide

variable {L c : Nat} {q : Query} {s : Mask}

/-- The images agree at every point where the output is requested. -/
structure Image (q r : Chart) (s : Mask) (L c : Nat) : Prop where
  plan : r.plan = q.plan
  X : ∀ a, r.X a = q.X a % L
  Y : ∀ a, r.Y a = q.Y a % L
  Z : r.Z s = q.Z s % L + c

theorem Image.exchange {q r : Chart} (h : Image q r s L c) :
    Image q.exchange r.exchange s L c := ⟨h.plan,h.Y,h.X,h.Z⟩

theorem image {t : Profile} {D : Mask} (hs : s ∈ cube q.n)
    (ht : t.n = q.n) (hD : D.length = t.n) :
    Image (q.chart t D) ((reduced q L c).chart t D) (pack D s) L c := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro a
    change Query.rearrange t.n D (residues q.n L 0 q.X) a = _
    rw [← ht,rearrange_mod hD]
    rfl
  · intro a
    change Query.rearrange t.n D (residues q.n L 0 q.Y) a = _
    rw [← ht,rearrange_mod hD]
    rfl
  · have h := (mem_cube.mp hs).trans ht.symm
    simp only [Query.chart,reduced,Query.packed_read _ hD h]
    simp [residues,support,hs]

theorem halves {q r v : Chart} (hp : 0 < L) (a : Image q r s L 0) (b : Image q v s L L) :
    r.halfTable s + v.halfTable s = total (off q s) (divides L) := by
  have ar : r.domain r.plan.k = q.domain q.plan.k := by rw [Chart.domain,a.plan]; rfl
  have bv : v.domain v.plan.k = q.domain q.plan.k := by rw [Chart.domain,b.plan]; rfl
  rw [Chart.halfTable,Chart.halfTable,scatter_apply,scatter_apply,Chart.records,Chart.records,
    total_map,total_map,ar,bv,← total_add,off,total_flatMap]
  apply total_congr
  intro z _
  dsimp only
  split
  · rename_i e
    rw [Chart.count,Chart.count,a.plan,b.plan,← total_add,total_map]
    apply total_congr
    intro u _
    simp only [Chart.x,Chart.y,Chart.target,Chart.residual,a.X,a.Y,b.X,b.Y,e,a.Z,b.Z,
      Int.natCast_zero,Int.add_zero]
    exact carry hp _ _ _
  · rfl

theorem chart_counts {r v t : Chart} (hp : 0 < L)
    (a : Image t r s L 0) (b : Image t v s L L) :
    r.values s + v.values s = total (errors t s) (divides L) := by
  rw [Chart.values,Chart.values,errors,total_append,← halves hp a b,
    ← halves hp a.exchange b.exchange]
  omega

def counts (q : Query) (L : Nat) :=
  support (cube q.n) (fun s => (reduced q L 0).result s + (reduced q L L).result s)

theorem counts_eq (hs : s ∈ cube q.n) (hp : 0 < L) :
    counts q L s = total (row q s) (divides L) := by
  rw [counts,support,ite_eq_left hs,
    Query.result_eq (q := reduced q L 0) hs,Query.result_eq (q := reduced q L L) hs,row,total_flatMap]
  change total q.ranks (fun w => total (q.profile w).masks fun D =>
        ((reduced q L 0).chart (q.profile w) D).values (pack D s)) +
      total q.ranks (fun w => total (q.profile w).masks fun D =>
        ((reduced q L L).chart (q.profile w) D).values (pack D s)) = _
  rw [← total_add]
  apply total_congr
  intro w _
  rw [← total_add,total_flatMap]
  apply total_congr
  intro D hD
  have h := (mem_layer.mp (Profile.valid_mask hD)).1
  exact chart_counts hp (image hs (q.profile_dim w) h) (image hs (q.profile_dim w) h)

theorem result_off (q : Query) (h : s ∉ cube q.n) : q.result s = 0 := by
  rw [Query.result,scatter_apply,Query.entries,total_flatMap,total_vanish]
  intro w _
  rw [Query.collect,total_flatMap,total_vanish]
  intro D _
  rw [Query.perMask,total_map,total_vanish]
  intro a ha
  exact ite_eq_right (by intro e; exact h (by rw [← e,q.profile_dim] at *; exact ha))

end MSSC.Wide
