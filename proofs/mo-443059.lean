import OMAStatements.S_mo_443059

-- Problem: Noncommutative condensed sets
-- Upstream: formal-conjectures statements/mo-443059.lean:0 (declaration OMA.S_mo_443059.main)
-- Credit: @thomaskuijv

/-!
Proof outline. The Gelfand functor `S ↦ C(S, ℂ)` is faithful (points of a compact Hausdorff
space are separated by `WeakDual.CharacterSpace.homeoEval`), full (a star-algebra map
`C(S, ℂ) → C(T, ℂ)` is precomposition with the continuous map obtained by pulling back
characters) and essentially surjective (`gelfandStarTransform`), hence an equivalence. By
Mathlib, a presheaf on `CompHaus` is a sheaf for the coherent topology iff it preserves finite
products and satisfies the equalizer condition for effective epimorphisms (= surjections) and
their kernel pairs. The equivalence transports finite products, sends effective epimorphisms
of `CompHaus` to monomorphisms of commutative C*-algebras (and back), and kernel pairs to
pushouts (and back).
-/

namespace OMA.P_mo_443059

open CategoryTheory Limits Opposite OMA.S_mo_443059 WeakDual

universe u

instance gelfand_faithful : gelfand.Faithful where
  map_injective {S T} f g h := by
    apply Quiver.Hom.unop_inj
    ext t
    apply (CharacterSpace.homeoEval S.unop ℂ).injective
    apply CharacterSpace.ext
    intro φ
    have := congrArg (fun F : C(S.unop, ℂ) →⋆ₐ[ℂ] C(T.unop, ℂ) => F φ t) h
    exact this

instance gelfand_full : gelfand.Full where
  map_surjective {S T} φ₀ := by
    let φ : (gelfand.obj S).carrier →⋆ₐ[ℂ] (gelfand.obj T).carrier := φ₀
    let ψ : C(characterSpace ℂ (gelfand.obj T).carrier, characterSpace ℂ (gelfand.obj S).carrier) :=
      CharacterSpace.compContinuousMap φ
    let eS : S.unop ≃ₜ characterSpace ℂ (gelfand.obj S).carrier :=
      CharacterSpace.homeoEval S.unop ℂ
    let eT : T.unop ≃ₜ characterSpace ℂ (gelfand.obj T).carrier :=
      CharacterSpace.homeoEval T.unop ℂ
    let g : C(T.unop, S.unop) :=
      ⟨fun t => eS.symm (ψ (eT t)), eS.symm.continuous.comp (ψ.continuous.comp eT.continuous)⟩
    refine ⟨(ConcreteCategory.ofHom g : T.unop ⟶ S.unop).op, ?_⟩
    apply StarAlgHom.ext
    intro h
    apply ContinuousMap.ext
    intro t
    let h₀ : C(S.unop, ℂ) := h
    let h₁ : C(T.unop, ℂ) := φ h
    change h₀ (g t) = h₁ t
    have k1 : ∀ (x : S.unop) (h : C(S.unop, ℂ)), eS x h = h x := fun _ _ => rfl
    have k2 : ∀ (χ : characterSpace ℂ (gelfand.obj T).carrier) (h : (gelfand.obj S).carrier),
        ψ χ h = χ (φ h) := fun _ _ => rfl
    have k3 : ∀ (t : T.unop) (h' : C(T.unop, ℂ)), eT t h' = h' t := fun _ _ => rfl
    have k4 : eS (g t) = ψ (eT t) := eS.apply_symm_apply _
    calc h₀ (g t) = eS (g t) h₀ := (k1 _ _).symm
      _ = ψ (eT t) h₀ := by rw [k4]
      _ = eT t (φ h) := k2 _ _
      _ = h₁ t := k3 _ _

instance gelfand_essSurj : gelfand.EssSurj where
  mem_essImage A := by
    refine ⟨op (CompHaus.of (characterSpace ℂ A.carrier)), ⟨?_⟩⟩
    exact {
      hom := ((gelfandStarTransform A.carrier).symm :
        C(characterSpace ℂ A.carrier, ℂ) →⋆ₐ[ℂ] A.carrier)
      inv := (gelfandStarTransform A.carrier :
        A.carrier →⋆ₐ[ℂ] C(characterSpace ℂ A.carrier, ℂ))
      hom_inv_id := StarAlgHom.ext fun x => (gelfandStarTransform A.carrier).apply_symm_apply x
      inv_hom_id := StarAlgHom.ext fun x => (gelfandStarTransform A.carrier).symm_apply_apply x }

instance gelfand_isEquivalence : gelfand.IsEquivalence where

lemma pfp_iff (X : CommCStarAlg ⥤ Type u) :
    PreservesFiniteProducts (gelfand ⋙ X) ↔ PreservesFiniteProducts X := by
  constructor
  · intro h
    have e : gelfand.inv ⋙ (gelfand ⋙ X) ≅ X :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight gelfand.asEquivalence.counitIso X ≪≫
        Functor.leftUnitor X
    exact ⟨fun n => preservesLimitsOfShape_of_natIso e⟩
  · intro h
    infer_instance

lemma ec_of_mg (X : CommCStarAlg ⥤ Type u)
    (h : ∀ (A B P : CommCStarAlg) (f : A ⟶ B) (i₀ i₁ : B ⟶ P), Mono f → IsPushout f f i₀ i₁ →
      Function.Injective (X.map f) ∧
        Set.range (X.map f) = {b : X.obj B | X.map i₀ b = X.map i₁ b}) :
    regularTopology.EqualizerCondition (gelfand ⋙ X) := by
  apply regularTopology.EqualizerCondition.mk'
  intro T S π _ c hc
  have hmono : Mono (gelfand.map π.op) := inferInstance
  have hpo : IsPushout (gelfand.map π.op) (gelfand.map π.op) (gelfand.map c.fst.op)
      (gelfand.map c.snd.op) :=
    ((IsPullback.of_isLimit hc).op.flip).map gelfand
  obtain ⟨hinj, hrange⟩ := h _ _ _ _ _ _ hmono hpo
  constructor
  · intro a b hab
    apply hinj
    exact congrArg Subtype.val hab
  · rintro ⟨b, hb⟩
    have hb' : b ∈ Set.range (X.map (gelfand.map π.op)) := by
      rw [hrange]
      exact hb
    obtain ⟨a, rfl⟩ := hb'
    exact ⟨a, rfl⟩

lemma gelfand_map_inv_map {A B : CommCStarAlg} (g : A ⟶ B) :
    gelfand.map (gelfand.inv.map g) =
      (gelfand.objObjPreimageIso A).hom ≫ g ≫ (gelfand.objObjPreimageIso B).inv :=
  gelfand.map_preimage _

lemma mg_of_ec (X : CommCStarAlg ⥤ Type u) (h : regularTopology.EqualizerCondition (gelfand ⋙ X))
    (A B P : CommCStarAlg) (f : A ⟶ B) (i₀ i₁ : B ⟶ P) (hf : Mono f)
    (hpo : IsPushout f f i₀ i₁) :
    Function.Injective (X.map f) ∧
      Set.range (X.map f) = {b : X.obj B | X.map i₀ b = X.map i₁ b} := by
  have hmono : Mono (gelfand.inv.map f) := inferInstance
  have hepi : Epi (gelfand.inv.map f).unop := inferInstance
  have heff : EffectiveEpi (gelfand.inv.map f).unop :=
    ((CompHaus.effectiveEpi_tfae _).out 1 0).mp hepi
  have hpb : IsPullback (gelfand.inv.map i₀).unop (gelfand.inv.map i₁).unop
      (gelfand.inv.map f).unop (gelfand.inv.map f).unop :=
    (hpo.map gelfand.inv).unop.flip
  have hbij := regularTopology.EqualizerCondition.bijective_mapToEqualizer_pullback' h
    hpb.cone hpb.isLimit
  let iA := gelfand.objObjPreimageIso A
  let iB := gelfand.objObjPreimageIso B
  let iP := gelfand.objObjPreimageIso P
  have hF : ∀ x, X.map (gelfand.map (gelfand.inv.map f)) x = X.map iB.inv (X.map f (X.map iA.hom x)) := by
    intro x
    rw [gelfand_map_inv_map, Functor.map_comp_apply, Functor.map_comp_apply]
  have h0 : ∀ y, X.map (gelfand.map (gelfand.inv.map i₀)) y = X.map iP.inv (X.map i₀ (X.map iB.hom y)) := by
    intro y
    rw [gelfand_map_inv_map, Functor.map_comp_apply, Functor.map_comp_apply]
  have h1 : ∀ y, X.map (gelfand.map (gelfand.inv.map i₁)) y = X.map iP.inv (X.map i₁ (X.map iB.hom y)) := by
    intro y
    rw [gelfand_map_inv_map, Functor.map_comp_apply, Functor.map_comp_apply]
  have cA : ∀ x, X.map iA.hom (X.map iA.inv x) = x := fun x => (X.mapIso iA).inv_hom_id_apply x
  have cB : ∀ x, X.map iB.hom (X.map iB.inv x) = x := fun x => (X.mapIso iB).inv_hom_id_apply x
  have hmid : Function.Injective (X.map (gelfand.map (gelfand.inv.map f))) := by
    intro a b hab
    apply hbij.1
    apply Subtype.ext
    exact hab
  refine ⟨?_, ?_⟩
  · intro a b hab
    have h2 : X.map (gelfand.map (gelfand.inv.map f)) (X.map iA.inv a) =
        X.map (gelfand.map (gelfand.inv.map f)) (X.map iA.inv b) := by
      rw [hF, hF, cA, cA, hab]
    have h3 := congrArg (X.map iA.hom) (hmid h2)
    rwa [cA, cA] at h3
  · ext b
    constructor
    · rintro ⟨a, rfl⟩
      show X.map i₀ (X.map f a) = X.map i₁ (X.map f a)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hpo.w]
    · intro hb
      have hb : X.map i₀ b = X.map i₁ b := hb
      let b₀ := X.map iB.inv b
      have hb₀ : X.map (gelfand.map (gelfand.inv.map i₀)) b₀ =
          X.map (gelfand.map (gelfand.inv.map i₁)) b₀ := by
        rw [h0, h1]
        simp only [b₀, cB, hb]
      obtain ⟨a₀, ha₀⟩ := hbij.2 ⟨b₀, hb₀⟩
      have ha₀' : X.map (gelfand.map (gelfand.inv.map f)) a₀ = b₀ := congrArg Subtype.val ha₀
      refine ⟨X.map iA.hom a₀, ?_⟩
      have h4 := congrArg (X.map iB.hom) ha₀'
      rw [hF, cB] at h4
      rw [h4]
      exact cB b

end OMA.P_mo_443059

theorem OMA.solution : type_of% @OMA.S_mo_443059.main := by
  intro X
  rw [CategoryTheory.Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition]
  exact and_congr (OMA.P_mo_443059.pfp_iff X)
    ⟨fun h A B P f i₀ i₁ hf hpo => OMA.P_mo_443059.mg_of_ec X h A B P f i₀ i₁ hf hpo,
     fun h => OMA.P_mo_443059.ec_of_mg X h⟩
