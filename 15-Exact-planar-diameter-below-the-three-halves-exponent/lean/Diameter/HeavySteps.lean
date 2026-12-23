module

public import Diameter.HeavyOffer

@[expose] public section

namespace Diameter.Cuts.Frame.Heavy

open Window Envelope Names Minima

variable {X U : Type} {b m n H : Nat} {c : Cuts b m} {d : Cuts b n} {q : Heavy X U c d}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {S : Shared} {r : SheetRows}

theorem monotone {i j : Nat} (l : i ≤ j) (h : j < c.len q.index) :
    (q.block i).val ≤ (q.block j).val := by
  apply q.cuts.small.ordered
  rw [c.col_num _ (by omega),c.col_num _ h];omega

theorem offset_eq {i j : Nat} (a : i < c.len q.index) (b : j < c.len q.index)
    (e : q.offset i = q.offset j) : q.block i = q.block j := by
  have := monotone (Nat.zero_le _) a
  have := monotone (Nat.zero_le _) b
  unfold offset at e
  exact Fin.ext (by omega)

theorem rewrite_code (q : Heavy X U c d) (u : U) (j : Nat) :
    q.code u j = ⟨(q.P.home j).val+q.offset (q.chosen u j),
      q.id (q.K (q.chosen u j)).lo ((q.fine (q.block (q.chosen u j))).code u).tag,
      ((q.fine (q.block (q.chosen u j))).code u).initial⟩ := rfl

variable (g : q.Good f w) (u : U)
include g

theorem Good.advance {i j : Nat} (le : i ≤ j) (top : j < q.targets.size) :
    (q.P.home i).val ≤ (q.P.home j).val ∧
    q.offset (q.chosen u i) ≤ q.offset (q.chosen u j) := by
  have ord := g.order _ _ le top
  have z := monotone_choice (fun _ h => h) ord (g.first u i) (g.first u j)
  rw [g.home,g.home]
  exact ⟨Nat.add_le_add (bin_mono ord g.cut.part.inside)
    (bin_mono ord (fun _ h => g.cut.part.inside _ (g.cut.sub h))),Nat.sub_le_sub_right
    (monotone z (g.limit u _)) _⟩

theorem Good.offer_spec :
    q.P.Offered q.targets.size (q.priceAt u) (q.build.out.offer u) q.build.out.groups 52 where
  price _ _ := Nat.le_refl _
  bound j _ :=
    Nat.add_lt_add (q.P.home j).isLt (g.steps _ (g.limit u _))
  active j _ := (g.active u j).1
  exact j _ := g.answer u j
  mono _ _ le top :=
    Nat.add_le_add (g.advance u le top).1 (g.advance u le top).2
  same i j le top h := by
    obtain ⟨l,r⟩ := g.advance u le top
    change (q.P.home i).val+q.offset (q.chosen u i) =
      (q.P.home j).val+q.offset (q.chosen u j) at h
    have h₁ : q.P.home i = q.P.home j := Fin.ext (by omega)
    have h₂ := offset_eq (g.limit u i) (g.limit u j) (by omega)
    refine ⟨h₁,?_⟩
    change q.code u i = q.code u j
    rw [rewrite_code,rewrite_code,h₁,h₂,show q.K (q.chosen u i) = q.K (q.chosen u j)
      from q.cuts.part_eq _ h₂,show q.offset (q.chosen u i) = q.offset (q.chosen u j) by omega]

theorem Good.real (a : Points c q.index f q.targets S r H) (s : Small w H) :
    Real c q.index f w q.targets S r q.build.out (price q.scale) 52 := by
  refine ⟨g.complete a s,fun u => ⟨_,g.scores u,?_⟩⟩
  rw [a.size]
  exact g.offer_spec u

end Diameter.Cuts.Frame.Heavy
