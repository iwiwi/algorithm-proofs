module
public import Planar.SSets

@[expose] public section

namespace Planar.SCPU
open QCircuit Cell

def Net.data (b : Net) (e : b.D) :=
  pair (nat (b.v.key (b.A.vertex e))) (pair (nat (b.d.key (b.A.rev e)))
    (pair (nat (b.d.key (b.A.rot e))) (nat (b.f.key (b.face e)))))

def fields (x y z w : Nat) := pair (nat x) (pair (nat y) (pair (nat z) (nat w)))

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
  {A B : I → Type} {d : ∀ i, Dict (A i)} {t : ∀ i, Dict (B i)}
  {u : ∀ i, A i → Cell} {p : ∀ i, A i → Prop} {b : I → Net}
  {x y z w : I → Nat}

def ReadAt (G : Ctx I) {A : I → Type} (d : ∀ i, Dict (A i)) (u : ∀ i, A i → Cell) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, A (f j)⦄,
    Access G H f → H.Idx (fun j => (d (f j)).key (x j)) → H.Fast (fun j => u (f j) (x j))

theorem ReadAt.pull (a : G.ReadAt d u) (h : Access G H f) :
    H.ReadAt (A:=fun i => A (f i)) (fun i => d (f i)) (fun i => u (f i)) :=
  fun ⦃_ _ _ _⦄ g => a (h.comp g)

theorem ReadAt.run (a : G.ReadAt d u) {v : ∀ i, A i}
    (e : G.Idx (fun i => (d i).key (v i))) : G.Fast (fun i => u i (v i)) :=
  a (Access.refl G) e

theorem ReadAt.tab (a : G.ReadAt d u) (v : G.Enum d) :
    G.Fast (fun i => (d i).record (u i)) := v.tab u (a v.access v.idx)

theorem ReadAt.fromTab (h : G.Fast (fun i => (d i).record (u i))) : G.ReadAt d u :=
  fun ⦃_ _ _ _⦄ g m => (h.pull g).digit m

theorem ReadAt.transfer (f : ∀ i, A i → B i) (g : ∀ i, B i → A i)
    (fg : ∀ i b, f i (g i b) = b) (gf : ∀ i a, g i (f i a) = a)
    (v : ∀ i, B i → Cell) (h : G.ReadAt d (fun i x => v i (f i x))) :
    G.ReadAt (fun i => (d i).transfer (f i) (g i) (fg i) (gf i)) v := by
  intro J H r y a m
  exact (h (x:=fun j => g (r j) (y j)) a m).same (fun j => congrArg _ (fg _ _))

theorem ReadAt.sum (v : ∀ i, A i ⊕ B i → Cell)
    (u : G.ReadAt d (fun i x => v i (.inl x))) (q : G.ReadAt t (fun i x => v i (.inr x))) :
    G.ReadAt (fun i => (d i).sum (t i)) v := by
  intro J H r y a m
  let z j := ((d (r j)).sum (t (r j))).key (y j)
  let l j := z j % 2 = 0
  have test : H.Check l := Check.eq (m.rem (Idx.const _ 2)) (Idx.const _ 0)
  have key : H.Idx (fun j => z j / 2) := m.div (Idx.const _ 2)
  apply test.sides
  · have f (j : Subtype l) : ∃ x, y j.val = .inl x := by
      have p := j.property
      unfold l z at p
      cases eq : y j.val with
      | inl x => exact ⟨_,rfl⟩
      | inr b =>
        rw [eq] at p
        simp only [Dict.sum,Dict.alt] at p
        omega
    have e := a.comp (Access.use H (Subtype.val : Subtype l → J))
    refine (u (x:=fun j => (f j).choose) e ?_).same (fun j => congrArg _ (f j).choose_spec.symm)
    apply (key.use Subtype.val).same
    intro j
    unfold z
    conv => lhs; rw [(f j).choose_spec]
    simp [Dict.sum,Dict.alt]
  · have f (j : {j // ¬l j}) : ∃ x, y j.val = .inr x := by
      have p := j.property
      unfold l z at p
      cases eq : y j.val with
      | inr x => exact ⟨_,rfl⟩
      | inl b => rw [eq] at p;simp [Dict.sum,Dict.alt] at p
    have e := a.comp (Access.use H (Subtype.val : {j // ¬l j} → J))
    refine (q (x:=fun j => (f j).choose) e ?_).same (fun j => congrArg _ (f j).choose_spec.symm)
    apply (key.use Subtype.val).same
    intro j
    unfold z
    conv => lhs; rw [(f j).choose_spec]
    simp only [Dict.sum,Dict.alt]
    omega

theorem Idx.fields (a : G.Idx x) (b : G.Idx y) (c : G.Idx z) (d : G.Idx w) :
    G.Fast (fun i => SCPU.fields (x i) (y i) (z i) (w i)) :=
  a.1.pair (b.1.pair (c.1.pair d.1))

theorem Network.form (v : G.Enum (fun i => (b i).v)) (d : G.Enum (fun i => (b i).d))
    (u : G.Enum (fun i => (b i).f)) (l : G.ReadAt (fun i => (b i).d) (fun i => (b i).data)) :
    G.Network b := by
  refine ⟨v,d,u,?_⟩
  intro J H f x h m
  have r := l h m
  exact ⟨⟨r.left,(v.codes.pull h).count _⟩,⟨r.right.left,(d.codes.pull h).count _⟩,
    ⟨r.right.right.left,(d.codes.pull h).count _⟩,⟨r.right.right.right,(u.codes.pull h).count _⟩⟩

theorem Network.data (a : G.Network b) :
    G.ReadAt (fun i => (b i).d) (fun i => (b i).data) := by
  intro J H f x h m
  obtain ⟨i,j,k,l⟩ := a.get h m
  exact i.fields j k l

end Ctx
end Planar.SCPU
