import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
open scoped BigOperators
open Finset


namespace RankGap
variable {α : Type*} [DecidableEq α]
abbrev Fam (α : Type*) := Finset (Finset α)
def UC (F : Fam α) : Prop := ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ∪ B ∈ F
inductive MeetGen (F : Fam α) : Finset α → Prop
  | old {A} : A ∈ F → MeetGen F A
  | both {A B} : MeetGen F A → MeetGen F B → MeetGen F (A ∩ B)
def IsAtom (F : Fam α) (E : Finset α) : Prop :=
  MeetGen F E ∧ E.Nonempty ∧
    ∀ S, MeetGen F S → S.Nonempty → S ⊆ E → S = E
def Gap (F : Fam α) : Prop :=
  ∀ S, MeetGen F S → S ∉ F → ∀ A ∈ F, A.Nonempty → S.card ≤ A.card
def AtomGap (F : Fam α) (E : Finset α) : Prop :=
  ∀ S, MeetGen F S → S ∉ F →
    ∀ A ∈ F, Disjoint A E → A.Nonempty → S.card < A.card + E.card

/-- The large missing intersections irrelevant to the chosen atom impose no restriction. -/
def LocalAtomGap (F : Fam α) (E : Finset α) : Prop :=
  ∀ S, MeetGen F S → S ∉ F → E ⊆ S →
    ∀ A ∈ F, Disjoint A E → A.Nonempty → S.card < A.card + E.card

theorem AtomGap.localize {F : Fam α} {E : Finset α} (h : AtomGap F E) :
    LocalAtomGap F E :=
  fun S hS hm _ => h S hS hm

private theorem inter_union_right (A B C : Finset α) :
    (A ∩ B) ∪ C = (A ∪ C) ∩ (B ∪ C) := by
  ext x
  simp only [mem_union, mem_inter]
  tauto

theorem MeetGen.subset_old {F : Fam α} {A : Finset α}
    (h : MeetGen F A) : ∃ B ∈ F, A ⊆ B := by
  induction h with
  | old h => exact ⟨_, h, fun _ t => t⟩
  | both _ _ ih _ =>
    obtain ⟨C, hC, hs⟩ := ih
    exact ⟨C, hC, fun _ ht => hs (mem_inter.mp ht).1⟩

theorem MeetGen.union_right {F : Fam α} (hF : UC F) {A B : Finset α}
    (h : MeetGen F A) (hB : MeetGen F B) : MeetGen F (A ∪ B) := by
  induction h with
  | old hA =>
    induction hB with
    | old hB => exact MeetGen.old (hF hA hB)
    | both _ _ iC iD =>
      rw [union_comm, inter_union_right]
      simpa only [union_comm] using MeetGen.both iC iD
  | both _ _ iA iC =>
    rw [inter_union_right]
    exact MeetGen.both iA iC

theorem exists_atom {F : Fam α} (hn : ∃ A ∈ F, (A : Finset α).Nonempty) :
    ∃ E, IsAtom F E := by
  classical
  have ex : ∃ n : ℕ, ∃ A, MeetGen F A ∧ A.Nonempty ∧ A.card = n := by
    obtain ⟨A, hA, hne⟩ := hn
    exact ⟨A.card, A, .old hA, hne, rfl⟩
  obtain ⟨E, hE, he, hcard⟩ := Nat.find_spec ex
  refine ⟨E, hE, he, ?_⟩
  intro S hs hn hsub
  apply eq_of_subset_of_card_le hsub
  rw [hcard]
  exact Nat.find_min' ex ⟨S, hs, hn, rfl⟩

theorem IsAtom.cases_old {F : Fam α} {E A : Finset α}
    (hE : IsAtom F E) (hA : A ∈ F) : Disjoint A E ∨ E ⊆ A := by
  by_cases h : (A ∩ E).Nonempty
  · right
    have hi : A ∩ E = E :=
      hE.2.2 (A ∩ E) (.both (.old hA) hE.1) h inter_subset_right
    rw [← hi]
    exact inter_subset_left
  · left
    exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)

theorem IsAtom.oneHole {F : Fam α} {E A : Finset α}
    (hF : UC F) (hE : IsAtom F E) (hG : AtomGap F E)
    (hA : A ∈ F) (hd : Disjoint A E) (hn : A.Nonempty) : A ∪ E ∈ F := by
  by_contra h
  have hi := hG (A ∪ E) (MeetGen.union_right hF (.old hA) hE.1) h A hA hd hn
  simp only [card_union_of_disjoint hd, lt_self_iff_false] at hi

theorem IsAtom.oneHoleLocal {F : Fam α} {E A : Finset α}
    (hF : UC F) (hE : IsAtom F E) (hG : LocalAtomGap F E)
    (hA : A ∈ F) (hd : Disjoint A E) (hn : A.Nonempty) : A ∪ E ∈ F := by
  by_contra h
  have hi := hG (A ∪ E) (MeetGen.union_right hF (.old hA) hE.1) h
    subset_union_right A hA hd hn
  simp only [card_union_of_disjoint hd, lt_self_iff_false] at hi

end RankGap

namespace RankGap
variable {α : Type*} [DecidableEq α]
def PositiveOn (F : Fam α) (w : Finset α → ℝ) : Prop := ∀ A ∈ F, 0 < w A
def IsotoneOn (F : Fam α) (w : Finset α → ℝ) : Prop :=
  ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊆ B → w A ≤ w B
noncomputable def total (F : Fam α) (w : Finset α → ℝ) : ℝ :=
  ∑ A ∈ F, w A
noncomputable def occurs (F : Fam α) (w : Finset α → ℝ) (x : α) : ℝ :=
  ∑ A ∈ F, if x ∈ A then w A else 0
def Majority (F : Fam α) (w : Finset α → ℝ) : Prop :=
  ∃ x : α, total F w ≤ 2 * occurs F w x

private theorem bare_of_missing_x {F : Fam α} {E A : Finset α} {x : α}
    (hE : IsAtom F E) (hx : x ∈ E) (hA : A ∈ F) (hn : x ∉ A) : Disjoint A E := by
  rcases hE.cases_old hA with hd | hs
  · exact hd
  · exact (hn (hs hx)).elim

private theorem union_inj_on_disjoint {E A B : Finset α}
    (ha : Disjoint A E) (hb : Disjoint B E) (h : A ∪ E = B ∪ E) : A = B := by
  apply Finset.Subset.antisymm
  · intro z hz
    have h1 : z ∈ B ∪ E := h ▸ mem_union_left _ hz
    exact (mem_union.mp h1).resolve_right (disjoint_left.mp ha hz)
  · intro z hz
    have h1 : z ∈ A ∪ E := h.symm ▸ mem_union_left _ hz
    exact (mem_union.mp h1).resolve_right (disjoint_left.mp hb hz)

private theorem image_all_paid {F : Fam α} {E : Finset α} {x : α}
    {w : Finset α → ℝ}
    (hE : IsAtom F E) (hx : x ∈ E) (hemp : ∅ ∈ F)
    (hpos : PositiveOn F w) (hiso : IsotoneOn F w)
    (hshift : ∀ A ∈ F, Disjoint A E → A.Nonempty → A ∪ E ∈ F)
    (hless : 2 * occurs F w x < total F w) :
    F.filter (fun A => x ∈ A) =
      ((F.filter (fun A => x ∉ A)).erase ∅).image (fun A => A ∪ E) := by
  classical
  let H := F.filter (fun A => x ∉ A)
  let P := F.filter (fun A => x ∈ A)
  let D := H.erase ∅
  let f : Finset α → Finset α := fun A => A ∪ E
  let I := D.image f
  have hb {A} (hA : A ∈ H) : Disjoint A E :=
    bare_of_missing_x hE hx (mem_filter.mp hA).1 (mem_filter.mp hA).2
  have hdold {A} (hA : A ∈ D) : A ∈ F :=
    (mem_filter.mp (mem_erase.mp hA).2).1
  have hDshift {A} (hA : A ∈ D) : f A ∈ F :=
    hshift A (hdold hA) (hb (mem_erase.mp hA).2)
      (nonempty_of_ne_empty (mem_erase.mp hA).1)
  have hinj : Set.InjOn f (↑D : Set (Finset α)) := by
    intro A ha B hb' hn
    exact union_inj_on_disjoint (hb (mem_erase.mp ha).2)
      (hb (mem_erase.mp hb').2) hn
  have hsub : I ⊆ P := by
    intro B hB
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hB
    exact mem_filter.mpr ⟨hDshift ha, mem_union_right _ hx⟩
  refine Finset.Subset.antisymm ?_ hsub
  intro Q hQ
  by_contra hQI
  have hinsert : insert Q I ⊆ P := by
    intro C hC
    rcases mem_insert.mp hC with rfl | hCI
    · exact hQ
    · exact hsub hCI
  have hsum : (∑ A ∈ insert Q I, w A) ≤ ∑ A ∈ P, w A :=
    sum_le_sum_of_subset_of_nonneg hinsert (fun A hA _ => (hpos A (mem_filter.mp hA).1).le)
  rw [sum_insert hQI, sum_image hinj] at hsum
  have hpairs : (∑ A ∈ D, w A) ≤ ∑ A ∈ D, w (f A) :=
    Finset.sum_le_sum (fun A hA => hiso (hdold hA) (hDshift hA) subset_union_left)
  have hzero : (∅ : Finset α) ∈ H := mem_filter.mpr ⟨hemp, notMem_empty x⟩
  have hsumH : (∑ A ∈ D, w A) + w ∅ = ∑ A ∈ H, w A :=
    sum_erase_add H w hzero
  have hq : w ∅ ≤ w Q := hiso hemp (mem_filter.mp hQ).1 (empty_subset _)
  have hfSum : (∑ A ∈ P, w A) + ∑ A ∈ H, w A = total F w :=
    sum_filter_add_sum_filter_not F (fun A => x ∈ A) w
  have hpay : (∑ A ∈ P, w A) = occurs F w x := sum_filter _ _
  linarith
end RankGap

namespace RankGap
variable {α : Type*} [DecidableEq α]

private noncomputable def reducedWeight (E : Finset α) (w : Finset α → ℝ)
    (A : Finset α) : ℝ := if A = ∅ then w A else w A + w (A ∪ E)

private theorem pair_sum_preserve {F : Fam α} {E : Finset α} {x : α}
    (hE : IsAtom F E) (hx : x ∈ E) (hemp : ∅ ∈ F)
    (hImg : F.filter (fun A => x ∈ A) =
      ((F.filter (fun A => x ∉ A)).erase ∅).image (fun A => A ∪ E))
    (w c : Finset α → ℝ)
    (hc : ∀ A, c (A ∪ E) = c A) :
    (∑ A ∈ F.filter (fun A => x ∉ A), c A * reducedWeight E w A) =
      ∑ A ∈ F, c A * w A := by
  classical
  let H := F.filter (fun A => x ∉ A)
  let P := F.filter (fun A => x ∈ A)
  let D := H.erase ∅
  let f : Finset α → Finset α := fun A => A ∪ E
  let u := reducedWeight E w
  have hb {A} (a : A ∈ D) : Disjoint A E :=
    bare_of_missing_x hE hx (mem_filter.mp (mem_erase.mp a).2).1
      (mem_filter.mp (mem_erase.mp a).2).2
  have hinj : Set.InjOn f (↑D : Set (Finset α)) := by
    intro A ha B hb' heq
    exact union_inj_on_disjoint (hb ha) (hb hb') heq
  have h0 : (∅ : Finset α) ∈ H := mem_filter.mpr ⟨hemp, notMem_empty x⟩
  have hp : (∑ A ∈ P, c A * w A) = ∑ A ∈ D, c A * w (f A) := by
    change (∑ A ∈ F.filter (fun A => x ∈ A), c A * w A) = _
    rw [hImg, sum_image hinj]
    exact sum_congr rfl (fun A _ => by rw [show c (f A) = c A from hc A])
  have hh : (∑ A ∈ D, c A * u A) =
      (∑ A ∈ D, c A * w A) + ∑ A ∈ D, c A * w (f A) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro A hA
    simp only [u, reducedWeight, (mem_erase.mp hA).1, ite_false, f, mul_add]
  have heU : (∑ A ∈ D, c A * u A) + c ∅ * w ∅ = ∑ A ∈ H, c A * u A := by
    simpa only [u, reducedWeight, ite_true, D] using
      (sum_erase_add H (fun A => c A * u A) h0)
  have heW : (∑ A ∈ D, c A * w A) + c ∅ * w ∅ = ∑ A ∈ H, c A * w A :=
    sum_erase_add H (fun A => c A * w A) h0
  have part : (∑ A ∈ P, c A * w A) + ∑ A ∈ H, c A * w A = ∑ A ∈ F, c A * w A :=
    sum_filter_add_sum_filter_not F (fun A => x ∈ A) (fun A => c A * w A)
  change (∑ A ∈ H, c A * u A) = _
  linarith

private theorem old_atom_majority {F : Fam α} {E : Finset α} {w : Finset α → ℝ}
    (hF : UC F) (hE : IsAtom F E) (hreal : E ∈ F) (hemp : ∅ ∈ F)
    (hp : PositiveOn F w) (hi : IsotoneOn F w) : Majority F w := by
  classical
  obtain ⟨x,hx⟩ := hE.2.1
  unfold Majority
  by_contra! hbad
  have hImg := image_all_paid hE hx hemp hp hi
    (fun A hA _ _ => hF hA hreal) (hbad x)
  have ep : E ∈ F.filter (fun A => x ∈ A) := mem_filter.mpr ⟨hreal,hx⟩
  rw [hImg] at ep
  obtain ⟨B,hB,heq⟩ := mem_image.mp ep
  obtain ⟨hne,hB⟩ := mem_erase.mp hB
  have d := bare_of_missing_x hE hx (mem_filter.mp hB).1 (mem_filter.mp hB).2
  have b0 : B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact disjoint_left.mp d hz (heq ▸ mem_union_left E hz)
  exact hne b0

private theorem bare_meet_disjoint {F : Fam α} {E S : Finset α} {x : α}
    (ha : IsAtom F E) (hx : x ∈ E)
    (hS : MeetGen (F.filter (fun A => x ∉ A)) S) : Disjoint S E := by
  induction hS with
  | old h =>
    exact bare_of_missing_x ha hx (mem_filter.mp h).1 (mem_filter.mp h).2
  | both _ _ iA _ =>
    exact disjoint_left.mpr fun _ h => disjoint_left.mp iA (mem_inter.mp h).1

private theorem bare_meet_lift {F : Fam α} {E S : Finset α} {x : α}
    (hshift : ∀ A ∈ F.filter (fun A => x ∉ A), A.Nonempty → A ∪ E ∈ F)
    (hS : MeetGen (F.filter (fun A => x ∉ A)) S) (hn : S.Nonempty) :
    MeetGen F (S ∪ E) := by
  induction hS with
  | old h => exact MeetGen.old (hshift _ h hn)
  | both _ _ iA iB =>
    obtain ⟨z,hz⟩ := hn
    rw [inter_union_right]
    exact MeetGen.both (iA ⟨z,(mem_inter.mp hz).1⟩)
      (iB ⟨z,(mem_inter.mp hz).2⟩)

private theorem bare_lift_missing {F : Fam α} {E S : Finset α} {x : α}
    (ha : IsAtom F E) (hx : x ∈ E)
    (hImg : F.filter (fun A => x ∈ A) =
      ((F.filter (fun A => x ∉ A)).erase ∅).image (fun A => A ∪ E))
    (hS : MeetGen (F.filter (fun A => x ∉ A)) S)
    (hmiss : S ∉ F.filter (fun A => x ∉ A)) :
    S ∪ E ∉ F := by
  classical
  intro hmem
  have p : S ∪ E ∈ F.filter (fun A => x ∈ A) :=
    mem_filter.mpr ⟨hmem,mem_union_right _ hx⟩
  rw [hImg] at p
  obtain ⟨B,hB,eq⟩ := mem_image.mp p
  have b := (mem_erase.mp hB).2
  have hdB := bare_of_missing_x ha hx (mem_filter.mp b).1 (mem_filter.mp b).2
  have id := union_inj_on_disjoint hdB (bare_meet_disjoint ha hx hS) eq
  exact hmiss (id ▸ b)
end RankGap

namespace RankGap
variable {α : Type*} [DecidableEq α]
def Bad (F : Fam α) (w : Finset α → ℝ) : Prop :=
  ∀ x : α, 2 * occurs F w x < total F w

structure Reduction (F : Fam α) where
  fam : Fam α
  law : Finset α → ℝ
  smaller : fam ⊂ F
  uc : UC fam
  empty : ∅ ∈ fam
  nonemptyRow : ∃ A ∈ fam, A.Nonempty
  positive : PositiveOn fam law
  isotone : IsotoneOn fam law
  gap : Gap fam
  bad : Bad fam law

private theorem recover_bare {F : Fam α} {E : Finset α} {w : Finset α → ℝ}
    (hF : UC F) (hE : IsAtom F E) (hemp : ∅ ∈ F)
    (hp : PositiveOn F w) (hi : IsotoneOn F w)
    (hG : LocalAtomGap F E) (hbad : Bad F w) :
    Nonempty (Reduction F) := by
  classical
  obtain ⟨x,hx⟩ := hE.2.1
  let H := F.filter (fun A => x ∉ A)
  let P := F.filter (fun A => x ∈ A)
  let u := reducedWeight E w
  have hold {A} (hA : A ∈ H) : A ∈ F := (mem_filter.mp hA).1
  have hbare {A} (hA : A ∈ H) : Disjoint A E :=
    bare_of_missing_x hE hx (hold hA) (mem_filter.mp hA).2
  have lift {A} (hA : A ∈ H) (hne : A.Nonempty) : A ∪ E ∈ F :=
    hE.oneHoleLocal hF hG (hold hA) (hbare hA) hne
  have hImg := image_all_paid hE hx hemp hp hi
    (fun A hA hd hn => hE.oneHoleLocal hF hG hA hd hn) (hbad x)
  have h0 : (∅ : Finset α) ∈ H := mem_filter.mpr ⟨hemp, notMem_empty x⟩
  have hHC : UC H := by
    intro A B hA hB
    refine mem_filter.mpr ⟨hF (hold hA) (hold hB), ?_⟩
    intro hxAB
    rcases mem_union.mp hxAB with h | h
    · exact (mem_filter.mp hA).2 h
    · exact (mem_filter.mp hB).2 h
  obtain ⟨C,hC,hCE⟩ := hE.1.subset_old
  have hCx : x ∈ C := hCE hx
  have hHp : H ⊂ F := Finset.ssubset_iff_subset_ne.mpr
    ⟨filter_subset _ _, fun eq => (mem_filter.mp (eq.symm ▸ hC : C ∈ H)).2 hCx⟩
  have hHne : ∃ A ∈ H, (A : Finset α).Nonempty := by
    have hCP : C ∈ P := mem_filter.mpr ⟨hC,hCx⟩
    change C ∈ F.filter (fun A => x ∈ A) at hCP
    rw [hImg] at hCP
    obtain ⟨B,hB,_⟩ := mem_image.mp hCP
    exact ⟨B,(mem_erase.mp hB).2,nonempty_of_ne_empty (mem_erase.mp hB).1⟩
  have hposH : PositiveOn H u := by
    intro A hA
    by_cases he : A = ∅
    · simpa only [u,reducedWeight,he,ite_true] using hp ∅ hemp
    · simpa only [u,reducedWeight,he,ite_false] using
        add_pos (hp A (hold hA)) (hp (A ∪ E) (lift hA (nonempty_of_ne_empty he)))
  have hisoH : IsotoneOn H u := by
    intro A B hA hB hAB
    by_cases heA : A = ∅
    · subst A
      by_cases heB : B = ∅
      · subst B
        exact le_rfl
      · have p := hp (B ∪ E) (lift hB (nonempty_of_ne_empty heB))
        have c := hi hemp (hold hB) hAB
        simp only [u,reducedWeight,ite_true,heB,ite_false]
        linarith
    · have heB : B ≠ ∅ := by
        intro eq
        exact heA (subset_empty.mp (eq ▸ hAB))
      simp only [u,reducedWeight,heA,heB,ite_false]
      exact add_le_add (hi (hold hA) (hold hB) hAB)
        (hi (lift hA (nonempty_of_ne_empty heA)) (lift hB (nonempty_of_ne_empty heB))
          (union_subset_union hAB (fun _ h => h)))
  have hGapH : Gap H := by
    intro S hs hSmiss A hA hAne
    have hSne : S.Nonempty := nonempty_of_ne_empty (fun eq => hSmiss (eq ▸ h0))
    have huv := bare_meet_lift (fun B hb hne => lift hb hne) hs hSne
    have hm := bare_lift_missing hE hx hImg hs hSmiss
    have ineq := hG (S ∪ E) huv hm subset_union_right A (hold hA) (hbare hA) hAne
    rw [card_union_of_disjoint (bare_meet_disjoint hE hx hs)] at ineq
    omega
  have ht : total H u = total F w := by
    simpa only [total,one_mul] using
      pair_sum_preserve hE hx hemp hImg w (fun _ => 1) (fun _ => rfl)
  have hremain : Bad H u := by
    intro z
    by_cases hz : z ∈ E
    · have hz0 : occurs H u z = 0 := by
        apply sum_eq_zero
        intro A hA
        simp [show z ∉ A from fun hzA => disjoint_left.mp (hbare hA) hzA hz]
      have htPos : 0 < total H u := sum_pos hposH ⟨∅,h0⟩
      linarith
    · have eq : occurs H u z = occurs F w z := by
        simpa only [occurs,ite_mul,one_mul,zero_mul] using
          pair_sum_preserve hE hx hemp hImg w (fun A => if z ∈ A then 1 else 0)
            (fun A => by simp [mem_union,hz])
      rw [eq,ht]
      exact hbad z
  exact ⟨⟨H,u,hHp,hHC,h0,hHne,hposH,hisoH,hGapH,hremain⟩⟩
end RankGap

namespace RankGap
variable {α : Type*} [DecidableEq α]

private theorem majority_of_not_bad {F : Fam α} {w : Finset α → ℝ}
    (hn : ¬ Bad F w) : Majority F w := by
  classical
  by_contra h
  apply hn
  intro x
  exact lt_of_not_ge (fun hx => h ⟨x,hx⟩)

private theorem rank_gap_by_card (n : ℕ) :
    ∀ (F : Fam α) (w : Finset α → ℝ), F.card = n →
      UC F → ∅ ∈ F → (∃ A ∈ F, A.Nonempty) →
      PositiveOn F w → IsotoneOn F w → Gap F → ¬ Bad F w := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F w hn hF he hne hp hi hG hbad
    obtain ⟨E,hE⟩ := exists_atom hne
    have hAG : AtomGap F E := by
      intro S hs hSmiss A hA _ hAne
      have k := hG S hs hSmiss A hA hAne
      have e := Finset.card_pos.mpr hE.2.1
      omega
    obtain ⟨R⟩ := recover_bare hF hE he hp hi hAG.localize hbad
    have hsm := Finset.card_lt_card R.smaller
    rw [hn] at hsm
    exact ih R.fam.card hsm R.fam R.law rfl R.uc R.empty R.nonemptyRow
      R.positive R.isotone R.gap R.bad

/-- The complete weighted intersection-rank gap theorem on distinct original finite rows. -/
theorem weighted_intersection_rank_gap {F : Fam α} {w : Finset α → ℝ}
    (hF : UC F) (he : ∅ ∈ F) (hne : ∃ A ∈ F, A.Nonempty)
    (hp : PositiveOn F w) (hi : IsotoneOn F w) (hG : Gap F) :
    Majority F w :=
  majority_of_not_bad (rank_gap_by_card F.card F w rfl hF he hne hp hi hG)

/-- The stronger version needs the rank bound relative to only one virtual atom. -/
theorem weighted_intersection_atom_gap {F : Fam α} {E : Finset α}
    {w : Finset α → ℝ} (hF : UC F) (he : ∅ ∈ F)
    (hp : PositiveOn F w) (hi : IsotoneOn F w) (hE : IsAtom F E)
    (hAG : AtomGap F E) : Majority F w := by
  apply majority_of_not_bad
  intro hbad
  obtain ⟨R⟩ := recover_bare hF hE he hp hi hAG.localize hbad
  obtain ⟨x,hx⟩ := weighted_intersection_rank_gap R.uc R.empty R.nonemptyRow
    R.positive R.isotone R.gap
  exact (not_lt_of_ge hx) (R.bad x)

#print axioms weighted_intersection_rank_gap
#print axioms weighted_intersection_atom_gap
end RankGap

namespace RankGap
variable {α : Type*} [DecidableEq α]

/-- An extensional certificate that S is the intersection of a nonempty finite set of true rows. -/
def FiniteMeetOf (F : Fam α) (S : Finset α) : Prop :=
  ∃ G : Fam α, G.Nonempty ∧ G ⊆ F ∧
    ∀ x, x ∈ S ↔ ∀ A ∈ G, x ∈ A

theorem meetGen_iff_finiteMeetOf {F : Fam α} {S : Finset α} :
    MeetGen F S ↔ FiniteMeetOf F S := by
  classical
  constructor
  · intro hs
    induction hs with
    | @old A hA =>
      refine ⟨{A}, singleton_nonempty A, ?_, ?_⟩
      · intro B hB
        simpa only [mem_singleton.mp hB] using hA
      · intro x
        constructor
        · intro hx C hC
          simpa only [mem_singleton.mp hC] using hx
        · intro hx
          exact hx A (mem_singleton_self A)
    | both _ _ ih1 ih2 =>
      obtain ⟨G,hG,hGF,g⟩ := ih1
      obtain ⟨H,_,hHF,h⟩ := ih2
      refine ⟨G ∪ H, ?_, union_subset hGF hHF, ?_⟩
      · exact hG.mono subset_union_left
      · intro x
        rw [mem_inter,g x,h x]
        constructor
        · rintro ⟨a,b⟩ C hC
          rcases mem_union.mp hC with hc | hc
          · exact a C hc
          · exact b C hc
        · intro hmem
          exact ⟨fun C hc => hmem C (mem_union_left _ hc),
            fun C hc => hmem C (mem_union_right _ hc)⟩
  · rintro ⟨G,hG,hGF,hS⟩
    induction G using Finset.induction_on generalizing S with
    | empty => exact (not_nonempty_empty hG).elim
    | @insert A G _ ih =>
      have hAF : A ∈ F := hGF (mem_insert_self _ _)
      by_cases ge : G = ∅
      · subst G
        have eq : S = A := by
          ext x
          rw [hS x]
          constructor
          · intro allold
            exact allold A (mem_insert_self _ _)
          · intro hx B hB
            have eqB : B = A := mem_singleton.mp hB
            simpa only [eqB] using hx
        exact eq.symm ▸ .old hAF
      · obtain ⟨B,hB⟩ := nonempty_of_ne_empty ge
        let T := B.filter (fun x => ∀ C ∈ G, x ∈ C)
        have hT : ∀ x, x ∈ T ↔ ∀ C ∈ G, x ∈ C := by
          intro x
          exact ⟨fun hx => (mem_filter.mp hx).2, fun h => mem_filter.mpr ⟨h B hB,h⟩⟩
        have hGenT : MeetGen F T := ih ⟨B,hB⟩
          (fun _ h => hGF (mem_insert_of_mem h)) hT
        have eq : S = A ∩ T := by
          ext x
          rw [hS x, mem_inter,hT x]
          exact forall_mem_insert A G _
        exact eq.symm ▸ MeetGen.both (.old hAF) hGenT

/-- Same full theorem with an extensional true finite-intersection statement. -/
theorem weighted_rank_gap_of_finite_intersections
    {F : Fam α} {w : Finset α → ℝ}
    (hF : UC F) (he : ∅ ∈ F) (hne : ∃ A ∈ F, A.Nonempty)
    (hp : PositiveOn F w) (hi : IsotoneOn F w)
    (hG : ∀ S, FiniteMeetOf F S → S ∉ F → ∀ A ∈ F, A.Nonempty → S.card ≤ A.card) :
    Majority F w :=
  weighted_intersection_rank_gap hF he hne hp hi
    (fun S hS => hG S (meetGen_iff_finiteMeetOf.mp hS))

private theorem insert_empty_uc {F : Fam α} (hF : UC F) :
    UC (insert ∅ F) := by
  intro A B hA hB
  rcases mem_insert.mp hA with rfl | a
  · simpa only [empty_union] using hB
  · rcases mem_insert.mp hB with rfl | b
    · simpa only [union_empty] using hA
    · exact mem_insert_of_mem (hF a b)

private theorem strict_of_augmented
    {F : Fam α} {w : Finset α → ℝ}
    (hF : UC F) (he : ∅ ∉ F) (hne : ∃ A ∈ F, A.Nonempty)
    (hp : PositiveOn F w) (hi : IsotoneOn F w)
    (accept : ∀ u : Finset α → ℝ, UC (insert ∅ F) →
      (∅ : Finset α) ∈ insert ∅ F →
      (∃ A ∈ insert ∅ F, A.Nonempty) → PositiveOn (insert ∅ F) u →
      IsotoneOn (insert ∅ F) u → Majority (insert ∅ F) u) :
    ∃ x, total F w < 2 * occurs F w x := by
  classical
  obtain ⟨B,hB,hBn⟩ := hne
  obtain ⟨C,hC,hmin⟩ := Finset.exists_min_image F w ⟨B,hB⟩
  let w0 : ℝ := w C
  let u : Finset α → ℝ := fun A => if A = ∅ then w0 else w A
  have hp0 : 0 < w0 := hp C hC
  have hmemold {A} (hA : A ∈ F) : A ≠ ∅ := fun eq => he (eq ▸ hA)
  have agree {A} (hA : A ∈ F) : u A = w A := by
    simp only [u,hmemold hA,ite_false]
  have up : PositiveOn (insert ∅ F) u := by
    intro A hA
    rcases mem_insert.mp hA with rfl | ha
    · simpa only [u,ite_true] using hp0
    · rw [agree ha]
      exact hp A ha
  have ui : IsotoneOn (insert ∅ F) u := by
    intro A D hA hD hAD
    rcases mem_insert.mp hA with rfl | ha
    · rcases mem_insert.mp hD with rfl | hd
      · exact le_rfl
      · rw [agree hd]
        simpa only [u,ite_true,w0] using hmin D hd
    · rcases mem_insert.mp hD with rfl | hd
      · exact (hmemold ha (subset_empty.mp hAD)).elim
      · rw [agree ha,agree hd]
        exact hi ha hd hAD
  obtain ⟨x,hx⟩ := accept u (insert_empty_uc hF) (mem_insert_self _ _)
    ⟨B,mem_insert_of_mem hB,hBn⟩ up ui
  have ht : total (insert ∅ F) u = w0 + total F w := by
    unfold total
    rw [sum_insert he]
    simp only [u,ite_true]
    congr 1
    apply sum_congr rfl
    intro A ha
    simp [hmemold ha]
  have ho : occurs (insert ∅ F) u x = occurs F w x := by
    unfold occurs
    rw [sum_insert he]
    simp only [notMem_empty,ite_false,zero_add]
    apply sum_congr rfl
    intro A ha
    rw [agree ha]
  rw [ht,ho] at hx
  exact ⟨x,by linarith⟩

/-- Strict weighted majority of an empty-free family, with the rank gap after adding empty. -/
theorem weighted_intersection_rank_gap_nonempty_only
    {F : Fam α} {w : Finset α → ℝ}
    (hF : UC F) (he : ∅ ∉ F) (hne : ∃ A ∈ F, A.Nonempty)
    (hp : PositiveOn F w) (hi : IsotoneOn F w) (hG : Gap (insert ∅ F)) :
    ∃ x, total F w < 2 * occurs F w x :=
  strict_of_augmented hF he hne hp hi
    (fun _ hu hem hn p i => weighted_intersection_rank_gap hu hem hn p i hG)

/-- Strict empty-free majority under the stronger single-atom condition. -/
theorem weighted_intersection_atom_gap_nonempty_only
    {F : Fam α} {E : Finset α} {w : Finset α → ℝ}
    (hF : UC F) (he : ∅ ∉ F) (hne : ∃ A ∈ F, A.Nonempty)
    (hp : PositiveOn F w) (hi : IsotoneOn F w)
    (hE : IsAtom (insert ∅ F) E) (hG : AtomGap (insert ∅ F) E) :
    ∃ x, total F w < 2 * occurs F w x :=
  strict_of_augmented hF he hne hp hi
    (fun _ hu hem _ p i => weighted_intersection_atom_gap hu hem p i hE hG)

/-- Strict empty-free majority, with the hypothesis in actual finite intersection form. -/
theorem weighted_rank_gap_of_finite_intersections_nonempty_only
    {F : Fam α} {w : Finset α → ℝ}
    (hF : UC F) (he : ∅ ∉ F) (hne : ∃ A ∈ F, A.Nonempty)
    (hp : PositiveOn F w) (hi : IsotoneOn F w)
    (hG : ∀ S, FiniteMeetOf (insert ∅ F) S → S ∉ insert ∅ F →
       ∀ A ∈ insert ∅ F, A.Nonempty → S.card ≤ A.card) :
    ∃ x, total F w < 2 * occurs F w x :=
  weighted_intersection_rank_gap_nonempty_only hF he hne hp hi
    (fun S hS => hG S (meetGen_iff_finiteMeetOf.mp hS))

#print axioms meetGen_iff_finiteMeetOf
#print axioms weighted_rank_gap_of_finite_intersections
#print axioms weighted_intersection_rank_gap_nonempty_only
#print axioms weighted_intersection_atom_gap_nonempty_only
#print axioms weighted_rank_gap_of_finite_intersections_nonempty_only
end RankGap

namespace RankGap
variable {α : Type*} [DecidableEq α]

/-- The atom alone controls which missing finite intersections can obstruct the reduction. -/
theorem weighted_intersection_local_atom_gap {F : Fam α} {E : Finset α}
    {w : Finset α → ℝ} (hF : UC F) (he : ∅ ∈ F)
    (hp : PositiveOn F w) (hi : IsotoneOn F w)
    (hE : IsAtom F E) (hAG : LocalAtomGap F E) : Majority F w := by
  apply majority_of_not_bad
  intro hbad
  obtain ⟨R⟩ := recover_bare hF hE he hp hi hAG hbad
  obtain ⟨x,hx⟩ := weighted_intersection_rank_gap R.uc R.empty R.nonemptyRow
    R.positive R.isotone R.gap
  exact (not_lt_of_ge hx) (R.bad x)

/-- Fully extensional atom: minimal nonempty among actual finite intersections. -/
def IsFiniteMeetAtom (F : Fam α) (E : Finset α) : Prop :=
  FiniteMeetOf F E ∧ E.Nonempty ∧
    ∀ S, FiniteMeetOf F S → S.Nonempty → S ⊆ E → S = E

theorem isAtom_iff_isFiniteMeetAtom {F : Fam α} {E : Finset α} :
    IsAtom F E ↔ IsFiniteMeetAtom F E := by
  simp only [IsAtom, IsFiniteMeetAtom, meetGen_iff_finiteMeetOf]

/-- Localized weak theorem stated entirely in terms of true finite intersections. -/
theorem weighted_local_atom_gap_of_finite_intersections
    {F : Fam α} {E : Finset α} {w : Finset α → ℝ}
    (hF : UC F) (he : ∅ ∈ F) (hp : PositiveOn F w) (hi : IsotoneOn F w)
    (hE : IsFiniteMeetAtom F E)
    (hG : ∀ S, FiniteMeetOf F S → S ∉ F → E ⊆ S →
       ∀ A ∈ F, Disjoint A E → A.Nonempty → S.card < A.card + E.card) :
    Majority F w :=
  weighted_intersection_local_atom_gap hF he hp hi (isAtom_iff_isFiniteMeetAtom.mpr hE)
    (fun S hS => hG S (meetGen_iff_finiteMeetOf.mp hS))

/-- Localized strict theorem for actual nonempty rows, with true finite-intersection data. -/
theorem weighted_local_atom_gap_of_finite_intersections_nonempty_only
    {F : Fam α} {E : Finset α} {w : Finset α → ℝ}
    (hF : UC F) (he : ∅ ∉ F) (hne : ∃ A ∈ F, A.Nonempty)
    (hp : PositiveOn F w) (hi : IsotoneOn F w)
    (hE : IsFiniteMeetAtom (insert ∅ F) E)
    (hG : ∀ S, FiniteMeetOf (insert ∅ F) S → S ∉ insert ∅ F → E ⊆ S →
       ∀ A ∈ insert ∅ F, Disjoint A E → A.Nonempty → S.card < A.card + E.card) :
    ∃ x, total F w < 2 * occurs F w x :=
  strict_of_augmented hF he hne hp hi
    (fun _ hu hem _ p i => weighted_local_atom_gap_of_finite_intersections hu hem p i hE hG)

#print axioms weighted_intersection_local_atom_gap
#print axioms isAtom_iff_isFiniteMeetAtom
#print axioms weighted_local_atom_gap_of_finite_intersections
#print axioms weighted_local_atom_gap_of_finite_intersections_nonempty_only
#check weighted_local_atom_gap_of_finite_intersections_nonempty_only
end RankGap
