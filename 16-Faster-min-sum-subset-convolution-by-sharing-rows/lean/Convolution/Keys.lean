module

public import Convolution.Ops

@[expose] public section
set_option autoImplicit false

namespace MSSC
variable {A B : Type} [Model A] [Model B] {k : A → Nat}

/-- For a key the representation is both functional and injective. -/
def Faithful (T : Type) [Model T] :=
  ∀ {x y : T} {u v : Datum}, fits x u → fits y v → (x=y ↔ u=v)

theorem Key.faithful (h : Key k) : Faithful A := by
  induction h with
  | bool => intro x y u v h g; rw [fits_bool.mp h,fits_bool.mp g,Datum.flag.injEq]
  | nat => intro x y u v h g; rw [fits_nat.mp h,fits_nat.mp g,Datum.num.injEq]
  | int => intro x y u v h g; rw [fits_int.mp h,fits_int.mp g,Datum.signed.injEq]
  | prod _ _ ih ig =>
    intro x y u v h g
    obtain ⟨a,b,rfl,ha,hb⟩ := h
    obtain ⟨c,d,rfl,hc,hd⟩ := g
    rw [Datum.pair.injEq,← ih ha hc,← ig hb hd]
    exact ⟨fun e => by rw [e]; simp,fun e => Prod.ext e.1 e.2⟩
  | list _ ih =>
    intro x y u v h g
    obtain ⟨a,rfl,h⟩ := h
    obtain ⟨b,rfl,g⟩ := g
    induction h generalizing y b with
    | nil => cases g <;> simp [Datum.store]
    | cons hx _ hi =>
      cases g with
      | nil => simp [Datum.store]
      | cons hy g =>
        rw [List.cons.injEq,Datum.store,Datum.store,Datum.cons.injEq,hi _ g,ih hx hy]

theorem Key.width (hk : Key k) {x : A} {v : Datum} (h : fits x v) : k x = v.width := by
  induction hk generalizing v with
  | bool => rw [fits_bool.mp h]; rfl
  | nat => rw [fits_nat.mp h]; rfl
  | int => rw [fits_int.mp h]; rfl
  | prod _ _ ih ig =>
    obtain ⟨a,b,rfl,ha,hb⟩ := h
    simp only [Datum.width,ih ha,ig hb]
  | list _ ih =>
    obtain ⟨a,rfl,h⟩ := h
    induction h with
    | nil => rfl
    | cons hx _ hi =>
      rw [Datum.store,Datum.width,← ih hx,← hi]
      simp [mass,Nat.add_assoc]

theorem Key.paths (hk : Key k) {x y : A} {u v : Datum} (h : fits x u) (g : fits y v) :
    (u.path [] = v.path []) ↔ x=y := by
  rw [hk.faithful h g]
  exact ⟨fun e => (Datum.path_unique e).1,fun e => by rw [e]⟩

theorem Key.group [DecidableEq A] (hk : Key k) {xs : List (A × B)} {l : List Datum}
    (h : Linked xs l) : fits (MSSC.group xs) (.build false l) := by
  intro a z ha
  induction h with
  | nil => rw [Datum.lookup_empty]; exact fits_nil
  | @cons p d xs l hp _ ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := hp
    simp only [Datum.lookup_step,hk.paths ha hu]
    by_cases e : p.1=a
    · simp only [MSSC.group,List.filter_cons,decide_eq_true_eq,e,↓reduceIte,List.map_cons,
        Bool.false_eq_true]
      exact fits_cons hv ih
    · simp only [MSSC.group,List.filter_cons,decide_eq_true_eq,e,Ne.symm e,↓reduceIte]
      exact ih

theorem Key.scatter [DecidableEq A] (hk : Key k) {xs : List (A × Int)} {l : List Datum}
    (h : Linked xs l) : fits (MSSC.scatter xs) (.build true l) := by
  intro a z ha
  induction h with
  | nil => rw [Datum.lookup_empty]; exact fits_int.mpr rfl
  | @cons p d xs l hp _ ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := hp
    simp only [Datum.lookup_step,hk.paths ha hu]
    rw [fits_int,fits_int.mp hv,fits_int.mp ih]
    by_cases e : p.1=a
    · simp [MSSC.scatter,MSSC.group,e,Datum.integer]
    · simp [MSSC.scatter,MSSC.group,e,Ne.symm e]

theorem maxInput_eq {xs : List (A × Int)} {l : List Datum} (h : Linked xs l) :
    maxInput xs = Datum.maxBits l := by
  induction h with
  | nil => rfl
  | cons hp _ ih =>
    obtain ⟨u,v,rfl,_,hv⟩ := hp
    simp only [maxInput,Datum.maxBits,List.foldr_cons,Datum.snd,fits_int.mp hv,Datum.integer] at ih ⊢
    rw [ih]

end MSSC
