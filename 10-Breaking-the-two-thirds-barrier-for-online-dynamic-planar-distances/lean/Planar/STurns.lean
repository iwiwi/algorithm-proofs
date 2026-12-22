module
public import Planar.STags

@[expose] public section

namespace Planar.SCPU.Ctx
open Target QAugment QCircuit QCircuit.Layout QSplit QCap Cell

variable {I : Type} {G : Ctx I} {D E : Nat} {a : I → Problem D E}
    {w : ∀ i, Weights (a i).m}

theorem Given.edges (g : G.Given a w) : G.Enum (fun i => Dict.fin (a i).r) :=
  Enum.fin g.r g.few

theorem Given.vertices (g : G.Given a w) : G.Enum (fun i => Dict.fin (a i).n) :=
  Enum.fin g.n g.small

theorem Given.actual (g : G.Given a w) : G.Enum (fun i => Dict.fin (a i).m) :=
  Enum.fin g.m (((Small.const _ D).mul g.small).le (fun i => (a i).sparse))

theorem Given.atV (g : G.Given a w) :
    G.ReadAt (fun i => Dict.port (a i).r) (fun i x => nat ((a i).g.atV x).val) := by
  apply ReadAt.port
  · intro J H f e h k
    exact ((g.pull h).data (e:=e) k 0 (by decide)).same
      (fun j => congrArg nat ((a (f j)).data _ (e j) 0 (by decide)))
  · intro J H f e h k
    exact ((g.pull h).data (e:=e) k 1 (by decide)).same
      (fun j => congrArg nat ((a (f j)).data _ (e j) 1 (by decide)))

theorem Given.rot (g : G.Given a w) :
    G.Follow (fun i => Dict.port (a i).r) (fun i => (a i).g.rot) := by
  apply g.edges.port.follow
  apply ReadAt.port
  · intro J H f e h k
    exact ((g.pull h).data (e:=e) k 2 (by decide)).same
      (fun j => congrArg nat (((a (f j)).data _ (e j) 2 (by decide)).trans (Dict.port_code _).symm))
  · intro J H f e h k
    exact ((g.pull h).data (e:=e) k 3 (by decide)).same
      (fun j => congrArg nat (((a (f j)).data _ (e j) 3 (by decide)).trans (Dict.port_code _).symm))

theorem Given.flip (g : G.Given a w) :
    G.Follow (fun i => Dict.port (a i).r) (fun _ => Target.flip) := by
  apply g.edges.port.follow
  apply ReadAt.port
  · intro J H f e h k;exact k.timesTwoPlus.1
  · intro J H f e h k;exact k.timesTwo.1

theorem Given.rev3 (g : G.Given a w) :
    G.Follow (fun i => (Dict.port (a i).r).part) (fun i => (original (a i).g).split.rev) := by
  apply g.edges.port.part.follow
  apply ReadAt.part
  · intro J H f e h k;exact (g.flip h k).timesTwoPlus.timesTwoPlus.1
  · intro J H f e h k;exact (g.flip h k).timesTwo.timesTwoPlus.1
  · intro J H f e h k;exact (g.flip h k).timesTwo.1

theorem Given.turn3 (g : G.Given a w) :
    G.Follow (fun i => (Dict.port (a i).r).part) (fun i => (original (a i).g).split.rot) := by
  apply g.edges.port.part.follow
  apply ReadAt.part
  · intro J H f e h k;exact (g.rot h k).timesTwo.1
  · intro J H f e h k;exact (g.flip h k).timesTwoPlus.timesTwoPlus.1
  · intro J H f e h k;exact (g.flip h k).timesTwo.timesTwoPlus.1

theorem Given.next3 (g : G.Given a w) :
    G.Follow (fun i => (Dict.port (a i).r).part) (fun i => (original (a i).g).split.next) :=
  fun ⦃_ _ _ _⦄ h k => g.turn3 h (g.rev3 h k)

theorem Given.prev3 (g : G.Given a w) :
    G.Follow (fun i => (Dict.port (a i).r).part) (fun i => previous (a i).g) := by
  intro J H f x h m
  have u := g.edges.port.part.pull h
  have s (j) := inverse (a (f j)).g (a (f j)).ok
  exact u.one (fun j y => (original (a (f j)).g).split.next y = x j)
    (fun j => previous (a (f j)).g (x j)) (fun j => (s j).right _)
    (fun j y t => (s j).one _ _ (t.trans ((s j).right _).symm))
    ((u.pull u.access).eq (g.next3 (h.comp u.access) u.idx) (m.pull u.access))

theorem Given.aug (g : G.Given a w) : G.Enum (fun i => SCPU.aug (a i).r) :=
  g.edges.port.part.ray

theorem Given.reverse (g : G.Given a w) :
    G.Follow (fun i => SCPU.aug (a i).r) (fun i => (plane (a i).g (a i).ok).rev) := by
  apply g.aug.follow
  unfold SCPU.aug
  apply ReadAt.ray
  · intro J H f e h k;exact (g.rev3 h k).timesTwo.timesTwo.1
  · intro J H f e h k;exact (g.rev3 h k).timesTwo.timesTwoPlus.timesTwoPlus.timesTwoPlus.1
  · intro J H f e h k;exact k.timesTwo.timesTwo.timesTwoPlus.1
  · intro J H f e h k;exact k.timesTwoPlus.timesTwoPlus.timesTwo.1
  · intro J H f e h k;exact (g.prev3 h k).timesTwo.timesTwoPlus.timesTwoPlus.1
  · intro J H f e h k;exact k.timesTwoPlus.timesTwoPlus.timesTwoPlus.timesTwoPlus.1
  · intro J H f e h k;exact (g.next3 h k).timesTwo.timesTwoPlus.timesTwo.timesTwoPlus.1
  · intro J H f e h k;exact (g.rev3 h k).timesTwo.timesTwoPlus.timesTwo.1
  · intro J H f e h k;exact k.timesTwoPlus.timesTwoPlus.timesTwo.timesTwoPlus.1

theorem Given.turn (g : G.Given a w) :
    G.Follow (fun i => SCPU.aug (a i).r) (fun i => (plane (a i).g (a i).ok).rot) := by
  apply g.aug.follow
  unfold SCPU.aug
  apply ReadAt.ray
  · intro J H f e h k;exact k.timesTwo.timesTwoPlus.timesTwo.1
  · intro J H f e h k;exact (g.turn3 h k).timesTwoPlus.timesTwoPlus.timesTwo.1
  · intro J H f e h k;exact k.timesTwo.timesTwo.1
  · intro J H f e h k;exact k.timesTwo.timesTwoPlus.timesTwo.timesTwoPlus.1
  · intro J H f e h k;exact k.timesTwoPlus.timesTwoPlus.timesTwo.timesTwoPlus.1
  · intro J H f e h k;exact k.timesTwo.timesTwoPlus.timesTwoPlus.1
  · intro J H f e h k;exact k.timesTwo.timesTwoPlus.timesTwoPlus.timesTwoPlus.1
  · intro J H f e h k;exact k.timesTwo.timesTwo.timesTwoPlus.1
  · intro J H f e h k;exact (g.prev3 h k).timesTwoPlus.timesTwoPlus.timesTwoPlus.timesTwoPlus.1

end Planar.SCPU.Ctx
