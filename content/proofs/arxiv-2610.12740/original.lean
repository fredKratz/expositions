import OMAStatements.S_arxiv_2610_12740
section
open Measurable renaming aemeasurable→𝖑,aestronglyMeasurable→𝖒,ennreal_ofReal→𝖓,pow_const→𝖔,prodMk→𝖕
open HasSum renaming summable→𝖖,congr_fun→𝖙
open Nat renaming factorial→𝖗
open MeasureTheory.MeasurePreserving renaming lintegral_comp→𝖘
open LE.le renaming trans_eq→𝖚
open _root_.MeasurableSet renaming inter→𝖛
open ENNReal renaming toReal→𝖜
open scoped ENNReal
abbrev Z:=ℝ≥0∞
abbrev W:=ℝ
lemma À:Measurable Real.sqrt:=Real.continuous_sqrt.measurable
lemma Á:Measurable (abs:W → W):=continuous_abs.measurable
open ENNReal renaming ofReal→Â,ofReal_zero→Ā,ofReal_one→Ą,ofReal_mul→į,ofReal_le_ofReal→Ļ,ofReal_add→ŀ,ofReal_pos→Ń,ofReal_ne_top→œ,one_ne_top→Ε,ofReal_rpow_of_nonneg→ϓ,toReal_ofReal→Ϛ,ofReal_toReal→Ϧ,rpow_le_rpow→ϱ,mul_ne_top→ϴ,zero_rpow_of_pos→ἄ
open Real renaming sqrt→Ã,pi→Ä,log→Ì,rpow_nonneg→ê,exp→ü,sqrt_nonneg→Č,zero_rpow→Ď,cos→Ġ,sq_sqrt→Ĩ,sqrt_le_sqrt→ľ,sqrt_mul→Ł,rpow_mul→Ņ,rpow_one→ņ,sqrt_pos→ő,rpow_pos_of_pos→Ŝ,pi_pos→ŝ,enorm_eq_ofReal→ů,sqrt_sq→Ų,rpow_le_rpow→Ŵ,rpow_natCast→ź,norm_eq_abs→Ζ,mul_rpow→Υ,log_nonneg→ι,sqrt_div→υ,mul_self_sqrt→ό,exp_add→ϐ,exp_pos→ϕ,log_le_log→Ϙ,sqrt_eq_rpow→Ϡ,log_exp→ϡ,exp_le_exp→Ϥ,norm_of_nonneg→ϲ,log_lt_log→ϵ,rpow_def_of_pos→ϻ,exp_one_lt_d9→ἀ,log_le_sub_one_of_pos→ἇ,rpow_le_rpow_of_exponent_le→Ἀ
open Bool renaming true→Å,false→Æ,false_eq_true→ϧ
open _root_ renaming Fin→Ç,Bool→È,min→Ê,mul_le_mul_of_nonneg_left→Ñ,measurable_const→Ó,mul_nonneg→Ô,continuous_const→Ö,zero_lt_one→Ø,reduceIte→Ù,measurable_snd→Ü,Fintype→Ý,Measurable→ß,measurable_fst→â,congrArg→ã,abs_nonneg→ë,iInf_le_of_le→î,div_eq_mul_inv→ð,DecidableEq→ñ,zpow_natCast→ò,le_of_eq→ó,mul_sub→õ,Summable→ú,continuous_subtype_val→û,le_div_iff₀→ą,true_and→Ć,one_div_mul_cancel→Ĉ,if_neg→Ċ,one_pow→ċ,pow_succ→č,mul_add→ď,sq_pos_of_pos→Đ,continuous_id→đ,if_pos→Ĕ,lt_of_not_ge→Ę,mul_le_mul_of_nonneg_right→ě,pow_le_pow_right₀→ĝ,isLittleO_log_rpow_atTop→ġ,abs_of_neg→Ģ,abs_of_nonneg→ģ,le_trans→Ĥ,mul_pow→ĥ,abs_le→ħ,continuous_fst→ī,continuous_snd→Ĭ,zero_le_two→ĭ,Set→Į,one_mul→İ,not_and_or→ı,lt_trichotomy→Ĳ,sq_nonneg→ĵ,measurable_id→ķ,mul_one→ĸ,le_rfl→Ĺ,one_div→ļ,sub_self→ł,le_of_lt→Ŋ,mul_comm→ŋ,absurd→Ō,one_div_le_one_div_of_le→Ő,zero_sub→Ŕ,div_nonneg→Ŗ,add_le_add→ŗ,abs_mul→Ř,not_lt→ř,mul_assoc→Ş,abs_sub→ş,two_pos→Š,abs_pow→š,iSup_le→Ţ,funext_iff→ţ,add_zero→ť,MeasurableSet→Ũ,sub_nonneg→ũ,mul_le_mul→Ū,pow_mul→Ŭ,inv_mul_le_iff₀→ŭ,lt_of_lt_of_le→ű,sq_abs→ų,add_nonneg→ŵ,abs_zero→Ŷ,zero_add→ŷ,pow_add→Ÿ,div_div→Ź,min_eq_right→ż,abs_of_pos→Ž,sub_zero→ſ,pow_le_pow_left₀→Α,le_abs_self→Η,min_eq_left→Θ,smul_eq_mul→Ι,div_pos→Κ,abs_add_le→Ξ,measurable_swap→Ρ,le_antisymm→κ,pow_nonneg→ξ,mul_pos→ο,div_le_div_of_nonneg_right→ς,abs_neg→χ,abs_sub_comm→ϑ,div_le_iff₀→ϒ,MeasurableSpace→ϔ,div_pow→ϖ,div_le_div_iff₀→ϗ,nsmul_eq_mul→ϙ,add_comm→Ϟ,neg_le_abs→Ϣ,one_smul→ϥ,div_le_one→ϫ,pow_le_one₀→Ϭ,div_mul_eq_mul_div→ἁ,inv_mul_cancel₀→ἂ,mul_div_assoc'→ἃ,mem_sphere_zero_iff_norm→Ἁ
open OMA.S_arxiv_2610_12740 renaming transportPower→É,Point→Í,project→Î,directionLaw→Ú,rate→ä,slicedPower→æ,minimaxRisk→ć,sampleLaw→Ğ,Sample→Ľ,Direction→ž
open MeasureTheory renaming volume→Ë,Measure→Õ,lintegral_map→à,IsProbabilityMeasure→é,lintegral_const_mul→ę,lintegral_mono→ŕ,lintegral_mono_ae→Ť,lintegral_congr→Ŧ,lintegral_add_left→ύ,ProbabilityMeasure→ϟ,lintegral_const→Ϻ,setLIntegral_const→ἅ
open Complex renaming exp→Ï,ofReal_cos→í,ofReal_sin→ā,cos→ĉ,ofReal_mul→Ħ
open Set renaming univ→Ð,Ioi→Ò,indicator_of_notMem→ϊ,indicator_of_mem→ϋ,mem_ofPred_eq→ϣ,mem_univ_pi→ϩ
open Finset renaming sum_congr→Û,univ→Þ,range→á,mul_prod_erase→å,mul_sum→ø,sum_eq_zero→Ē,sum_eq_single→ē,sum_le_sum→Ĝ,prod_eq_zero→ğ,sum_insert→ĳ,mem_univ→Ĵ,sum_nonneg→Ķ,prod_const→ń,sum_mul→ŉ,sum_add_distrib→Ů,sum_comm→Ű,prod_congr→Ż,sum_sub_distrib→Β,prod_nonneg→Μ,mem_filter→Ο,mem_range→Χ,card_univ→ζ,sum_const→ώ,single_le_sum→Ϝ,ne_of_mem_erase→ϭ,prod_mul_distrib→ϯ,measurable_sum→ϰ,abs_sum_le_sum_abs→Ϸ,sum_range_succ→ϸ
open MeasureTheory.Measure renaming pi→ç,fst→ï,snd→ô,smul_apply→ö,pi_eq→Ė,map_map→ŧ,map_apply→Ν,prod_prod→Ϩ,isProbabilityMeasure_map→ἆ
open Summable renaming of_nonneg_of_le→è
open Filter renaming Tendsto→ì,eventually_ge_atTop→þ,eventually_atTop→ă,atTop→ė
open Prod renaming swap→ù,fst→ý,snd→Ă
open Function renaming comp_apply→ÿ
open Fin renaming consEquiv_apply→ĕ,cons_zero→ĩ,cons_succ→Ī,ext→Œ,prod_univ_succ→ϳ
open Ne renaming symm→Ě
open MeasurableSet renaming univ→ĺ,univ_pi→ϛ
open Nat renaming factorial→Ŀ,cast_sub→Ň,floor_le→ň,zero_le→ŏ,floor→Ś,lt_succ_iff→Ϫ,factorial_succ→Ϲ
open Measurable renaming ite→ō
open MulZeroClass renaming mul_zero→Ŏ,zero_mul→ū
open Fintype renaming sum_prod_type→ś,prod_sum→Γ,card_fin→η,sum_bool→Ϗ
open Equiv renaming sum_comp→Τ,coe_fn_mk→Ϯ
open MeasureTheory.IsProbabilityMeasure renaming measure_univ→ϝ
namespace 𝖊
open OMA.S_arxiv_2610_12740 MeasureTheory Finset
open Real hiding pi
open MeasureTheory.Measure (dirac)
open ENNReal (ofReal ofReal_sum_of_nonneg ofReal_pos ofReal_one ofReal_zero toReal_pos one_ne_top add_le_add_iff_left)
open scoped ENNReal BigOperators Classical
noncomputable section
open ENNReal renaming measurable_ofReal→Ἂ,ofReal_sum_of_nonneg→Ἃ,rpow_mul→ἴ,mul_rpow_of_nonneg→Ἵ
open _root_ renaming HasSum→Ἄ,continuous_abs→Ἓ,hasSum_sum→ἥ,le_of_mul_le_mul_left→ἧ,tsum_congr→Ἢ,lt_of_mul_lt_mul_left→Ἥ,pow_le_pow_of_le_one→Ἦ,inv_pow→Ἧ,add_assoc→ἰ,tsum_mul_left→ἱ,sub_eq_zero→ἳ
open Real renaming sin→Ἅ,sin_pos_of_pos_of_lt_pi→Ἒ,sin_sq_add_cos_sq→Ἔ
open Complex renaming exp_nat_mul→Ἆ,normSq→Ἐ,ofReal_injective→Ἕ
open MeasureTheory.Measure renaming dirac→Ἇ,coe_finsetSum→Ἑ,map_smul→ἠ,map_add→ἤ,map_dirac'→Ἰ,dirac_apply'→Ἴ
open Fin renaming castLE→ἐ,sum_univ_castSucc→ἒ,revPerm→ἓ,sum_univ_eq_sum_range→ἣ,last→Ἠ
open MeasureTheory renaming lintegral_smul_measure→ἑ,lintegral_dirac'→ἕ,lintegral_finsetSum_measure→ἡ
open OMA.S_arxiv_2610_12740 renaming criticalMoment→ἔ
open Finset renaming sum_apply→ἢ
open Equiv renaming tsum_eq→ἦ,apply_symm_apply→Ἣ,hasSum_iff→Ἤ
open _root_.Nat renaming log→Ἡ,zero_lt_one→Ἱ
open Prod renaming ext→ἲ
open Fintype renaming prod_option→ἵ,prod_prod_type→ἶ,prod_bool→ἷ
open Function renaming update_self→Ἲ,update_of_ne→Ἳ
abbrev Ὥ:=Complex.I
abbrev Ὃ (L:ℕ):=Option (Ç L×È)
def ί (d:ℕ) (b:0 < d):Í d:=EuclideanSpace.single ⟨0,b⟩ 1
lemma ὠ (d:ℕ) (b:0 < d):‖ί d b‖=1:=by simp[ί]
lemma ᾇ (d:ℕ) (b:0 < d) (θ:ž d) (x:W):Î θ (x • ί d b)=x*Î θ (ί d b):=real_inner_smul_right _ _ _
lemma ᾖ (d:ℕ) (b:0 < d):0 < (Ë:Õ (Í d)).toSphere Ð:=by
 rw[Measure.toSphere_apply_univ,show Module.finrank W (Í d)=d by simp[Í]]
 exact ENNReal.mul_pos (Nat.cast_pos.mpr b).ne' (Metric.isOpen_ball.measure_pos Ë (Metric.nonempty_ball.mpr Ø)).ne'
lemma ὒ (d:ℕ):(Ë:Õ (Í d)).toSphere Ð≠⊤:=by rw[Measure.toSphere_apply_univ];exact ϴ (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
lemma ᾦ (d:ℕ) (b:0 < d):é (Ú d):=⟨by unfold Ú;simp only[ö,Ι];exact ENNReal.inv_mul_cancel (ᾖ d b).ne' (ὒ d)⟩
def ᾅ (d:ℕ) (b:0 < d) (p:W):Z:=∫⁻ θ,(Â |Î θ (ί d b)|)^p ∂Ú d
lemma ὲ (d:ℕ) (b:0 < d) (p:W) (e:0 < p):ᾅ d b p ≤ 1:=by
 have:=ᾦ d b
 refine (𝖚 (ŕ (g:=λ _↦1) λ θ↦?_)) (by simp)
 have h:|Î θ (ί d b)| ≤ 1:=(abs_real_inner_le_norm (θ:Í d) (ί d b)).trans (by rw[Ἁ.mp θ.2,ὠ,ĸ])
 exact (𝖚 (ϱ (Ą ▸ Ļ h) e.le)) (ENNReal.one_rpow p)
lemma Ά (d:ℕ) (b:0 < d) (p:W) (u:0 < p):0 < ᾅ d b p:=by
 let U:Į (ž d):={θ | (1/2:W) < |Î θ (ί d b)|}
 let V:Į (Ò (0:W)):={r | (1/2:W) < (r:W) ∧ (r:W) < 1}
 have e:IsOpen U:=isOpen_lt Ö (Ἓ.comp (û.inner Ö))
 have o:IsOpen V:=(isOpen_lt Ö û).inter (isOpen_lt û Ö)
 have h:(⟨ί d b,by simp[ὠ]⟩:ž d)∈U:=by change (1/2:W) < |inner W (ί d b) (ί d b)|;rw[real_inner_self_eq_norm_sq,ὠ];norm_num
 let φ:=homeomorphUnitSphereProd (Í d)
 let S:=φ ⁻¹' (U×ˢ V)
 have q:IsOpen S:=(e.prod o).preimage φ.continuous
 have i:0 < (Ë:Õ (Í d)) (Subtype.val '' S):=(isOpen_compl_singleton.isOpenMap_subtype_val S q).measure_pos Ë ⟨_,⟨φ.symm (⟨ί d b,by simp[ὠ]⟩,⟨3/4,by norm_num⟩),by change _∈U×ˢ V;rw[Homeomorph.apply_symm_apply];exact⟨h,by show (1/2:W) < 3/4 ∧ (3/4:W) < 1;norm_num⟩,rfl⟩⟩
 have c:(Ë:Õ (Í d)) (Subtype.val '' S)=(Ë:Õ (Í d)).toSphere U*Measure.volumeIoiPow (Module.finrank W (Í d)-1) V:=by
  rw[← Measure.comap_apply Subtype.val Subtype.val_injective (λ s w↦isOpen_compl_singleton.measurableSet.subtype_image w) Ë q.measurableSet,(Measure.measurePreserving_homeomorphUnitSphereProd (Ë:Õ (Í d))).measure_preimage (e.prod o).measurableSet.nullMeasurableSet,Ϩ]
 have j:0 < (Ë:Õ (Í d)).toSphere U:=by by_contra h0;rw[κ (ř.mp h0) zero_le,ū] at c;exact i.ne' c
 have k:0 < Ú d U:=by unfold Ú;simp only[ö,Ι];exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ὒ d)) j.ne'
 have a:0 < (Â (1/2:W))^p*Ú d U:=ENNReal.mul_pos (ENNReal.rpow_pos (Ń.mpr (by norm_num)) œ).ne' k.ne'
 rw[← ἅ] at a;exact a.trans_le ((setLIntegral_mono' e.measurableSet λ θ l↦ϱ (Ļ l.le) u.le).trans (setLIntegral_le_lintegral U _))
lemma ᾳ (p:W) (μ b:Õ W):É p μ b=É p b μ:=by
 have e:ß (λ z:W×W↦(Â |z.1-z.2|)^p):=(𝖔 (Ἂ.comp (Ἓ.comp (ī.sub Ĭ)).measurable)) p
 have h:∀ μ b:Õ W,É p μ b ≤ É p b μ:=λ μ b↦le_iInf λ d↦
  î ⟨d.1.map ù,by rw[ï,ŧ â Ρ];exact d.2.2,by rw[ô,ŧ Ü Ρ];exact d.2.1⟩
   (by rw[à e Ρ];exact ó (Ŧ λ z↦by simp[ù,ϑ]))
 exact κ (h μ b) (h b μ)
lemma ᾣ (d n m:ℕ) (p b:W):ć d n m p b=ć d m n p b:=by
 have h:∀ n m,ć d n m p b ≤ ć d m n p b:=λ n m↦le_iInf λ T↦
  î ⟨λ z↦T.1 (z.2,z.1),T.2.comp Ρ⟩ <| Ţ λ μ↦Ţ λ c↦le_iSup_of_le c <| le_iSup_of_le μ <| by
   have i:ß (λ z:Ľ d m n↦Â |T.1 z-(𝖜 (æ p c.1 μ.1))|):=Ἂ.comp (Á.comp (T.2.sub Ó))
   rw[show Ğ m n c.1 μ.1=(Ğ n m μ.1 c.1).map ù from Measure.prod_swap.symm,à i Ρ]
   exact ó (Ŧ λ z↦by simp[ù,æ,ᾳ])
 exact κ (h n m) (h m n)
lemma ᾶ (p:W) (j:0 < p) (P Q:Õ W) [é P] [é Q] (c:W):É p (P.map (c*·)) (Q.map (c*·))=(Â |c|)^p*É p P Q:=by
 have e:∀ a:W,ß (λ x:W↦a*x):=λ a↦Ó.mul ķ
 have b:ß (λ z:W×W↦(Â |z.1-z.2|)^p):=(𝖔 (Ἂ.comp (Ἓ.comp (ī.sub Ĭ)).measurable)) p
 by_cases k:c=0
 · subst k
   have q:∀ R:Õ W,[é R] → R.map ((0:W)*·)=Ἇ 0:=λ R _↦by rw[show ((0:W)*·)=λ _↦(0:W) by ext;simp,Measure.map_const,ϝ,ϥ]
   rw[q P,q Q,Ŷ,Ā,ἄ j,ū]
   exact κ (î ⟨Ἇ (0,0),by rw[ï,Ἰ â],by rw[ô,Ἰ Ü]⟩ (by rw[ἕ _ b];simp[ἄ j])) zero_le
 · have d:∀ (a:W),a≠0 → ∀ (A B:Õ W),É p (A.map (a*·)) (B.map (a*·)) ≤ (Â |a|)^p*É p A B:=λ a v A B↦by
    unfold É;rw[ENNReal.mul_iInf_of_ne (ENNReal.rpow_pos (Ń.mpr (abs_pos.mpr v)) œ).ne' (ENNReal.rpow_ne_top_of_nonneg j.le œ)]
    refine le_iInf λ o↦î ⟨o.1.map (Prod.map (a*·) (a*·)),
     by rw[ï,ŧ â ((e a).prodMap (e a))];change o.1.map ((a*·)∘ý)=_;rw[← ŧ (e a) â,← ï,o.2.1],
     by rw[ô,ŧ Ü ((e a).prodMap (e a))];change o.1.map ((a*·)∘Ă)=_;rw[← ŧ (e a) Ü,← ô,o.2.2]⟩ ?_
    rw[à b ((e a).prodMap (e a)),← ę _ b]
    exact ó (Ŧ λ z↦by simp only[Prod.map];rw[← õ,Ř,į (ë a),Ἵ _ _ j.le])
   refine κ (d c k P Q) ?_
   have i:=d c⁻¹ (inv_ne_zero k) (P.map (c*·)) (Q.map (c*·))
   have l:∀ R:Õ W,(R.map (c*·)).map (c⁻¹*·)=R:=λ R↦by rw[ŧ (e c⁻¹) (e c),show (c⁻¹*·)∘(c*·)=id by ext x;simp[k],Measure.map_id]
   rw[l P,l Q] at i
   exact (𝖚 (Ñ i zero_le)) (by rw[← Ş,← Ἵ _ _ j.le,← į (ë c),abs_inv,mul_inv_cancel₀ (abs_ne_zero.mpr k),Ą,ENNReal.one_rpow,İ])
def ὸ (d:ℕ) (b:0 < d) (x:W):Í d:=x • ί d b
lemma ὄ (d:ℕ) (b:0 < d):ß (ὸ d b):=ķ.smul_const _
def ᾕ (d:ℕ) (b:0 < d) (P:ϟ W):ϟ (Í d):=⟨(P:Õ W).map (ὸ d b),ἆ (𝖑 (ὄ d b))⟩
lemma ὼ (d:ℕ) (b:0 < d) (p:W):ß (λ θ:ž d↦(Â |Î θ (ί d b)|)^p):=(𝖔 (Ἂ.comp (Ἓ.comp (û.inner Ö)).measurable)) p
lemma ᾀ (d:ℕ) (b:0 < d) (p:W) (a:0 < p) (P:ϟ W):ἔ p (ᾕ d b P)=ᾅ d b p*(∫⁻ x,(Â |x|)^(2*p) ∂(P:Õ W))^(1/2:W):=by
 unfold ἔ ᾅ;rw[← lintegral_mul_const _ (ὼ d b p)];refine Ŧ λ θ↦?_
 have c:ß (λ y:Í d↦(Â |Î θ y|)^(2*p)):=(𝖔 (Ἂ.comp (Ἓ.comp (Ö.inner đ)).measurable)) (2*p)
 change (∫⁻ y,(Â |Î θ y|)^(2*p) ∂((P:Õ W).map (ὸ d b)))^(1/2:W)=_
 rw[à c (ὄ d b),show (λ x:W↦(Â |Î θ (ὸ d b x)|)^(2*p))=λ x↦(Â |Î θ (ί d b)|)^(2*p)*(Â |x|)^(2*p) by ext x;unfold ὸ;rw[ᾇ,Ř,ŋ |x|,į (ë _),Ἵ _ _ (by linarith)],ę _ (show ß (λ x:W↦(Â |x|)^(2*p)) from (𝖔 (Ἂ.comp Á)) (2*p)),Ἵ _ _ (by norm_num),← ἴ,show 2*p*(1/2:W)=p by ring]
lemma ᾥ (d:ℕ) (b:0 < d) (p:W) (e:0 < p) (P Q:ϟ W):æ p (ᾕ d b P) (ᾕ d b Q)=ᾅ d b p*É p (P:Õ W) (Q:Õ W):=by
 unfold æ ᾅ;rw[← lintegral_mul_const _ (ὼ d b p)];refine Ŧ λ θ↦?_
 have c:ß (Î θ):=(Ö.inner đ).measurable
 change É p (((P:Õ W).map (ὸ d b)).map (Î θ)) (((Q:Õ W).map (ὸ d b)).map (Î θ))=_
 rw[ŧ c (ὄ d b),ŧ c (ὄ d b),show Î θ∘ὸ d b=(Î θ (ί d b)*·) by ext x;simp[ὸ,ᾇ,ŋ]];exact ᾶ p e _ _ _
lemma ὖ {α b c:Type*} [ϔ α] [ϔ b] (s:Finset c) (μ:c → Õ α) {g:α → b} (d:ß g):(∑ i∈s,μ i).map g=∑ i∈s,(μ i).map g:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>rw[ĳ ha,ἤ _ _ d,ih,ĳ ha]
def Ὢ {α b:Type*} [ϔ α] [Ý b] (w:b → W) (c:b → α):Õ α:=∑ i:b,Â (w i) • Ἇ (c i)
lemma Ᾰ {α b:Type*} [ϔ α] [Ý b] (w:b → W) (c:b → α) (d:∀ i,0 ≤ w i) (e:∑ i,w i=1):é (Ὢ w c):=⟨by unfold Ὢ;simp only[Ἑ,ἢ,ö,Ι,ϝ,ĸ];rw[← Ἃ λ i _↦d i,e,Ą]⟩
lemma ᾄ {α c:Type*} [ϔ α] [Ý c] (w:c → W) (b:c → α) {f:α → Z} (d:ß f):∫⁻ x,f x ∂Ὢ w b=∑ i:c,Â (w i)*f (b i):=by
 unfold Ὢ;rw[ἡ];exact Û rfl λ i _↦by rw[ἑ,ἕ _ d,Ι]
lemma ᾧ {α d c:Type*} [ϔ α] [ϔ d] [Ý c] (w:c → W) (b:c → α) {g:α → d} (e:ß g):(Ὢ w b).map g=Ὢ w (g∘b):=by
 unfold Ὢ;rw[ὖ _ _ e];exact Û rfl λ i _↦by rw[ἠ,Ἰ e];rfl
lemma ᾔ {α c:Type*} [ϔ α] [Ý c] (n:ℕ) (w:c → W) (b:c → α) (l:∀ i,0 ≤ w i) (d:∑ i,w i=1) {g:(Ç n → α) → Z} (o:ß g):∫⁻ x,g x ∂ç (λ _:Ç n↦Ὢ w b)=∑ f:Ç n → c,Â (∏ j:Ç n,w (f j))*g (λ j↦b (f j)):=by
 have:∀ _:Ç n,é (Ὢ w b):=λ _↦Ᾰ w b l d
 have k:ç (λ _:Ç n↦Ὢ w b)=∑ f:Ç n → c,Â (∏ j:Ç n,w (f j)) • Ἇ (λ j↦b (f j)):=Ė λ s d↦by
  simp only[Ἑ,ἢ,ö,Ι]
  have e:∀ f:Ç n → c,Ἇ (λ j↦b (f j)) (Ð.pi s)=∏ j:Ç n,Ἇ (b (f j)) (s j):=λ f↦by
   rw[Ἴ _ (ϛ d)]
   by_cases h:(λ j↦b (f j))∈Ð.pi s
   · rw[ϋ h,Pi.one_apply];exact (prod_eq_one λ j _↦by rw[Ἴ _ (d j),ϋ (h j (Set.mem_univ j)),Pi.one_apply]).symm
   · rw[ϊ h];simp only[ϩ,not_forall] at h;rcases h with ⟨m,a⟩
     exact (ğ (Ĵ m) (by rw[Ἴ _ (d m),ϊ a])).symm
  rw[show (∑ f:Ç n → c,Â (∏ j,w (f j))*Ἇ (λ j↦b (f j)) (Ð.pi s))=∑ f:Ç n → c,∏ j,(Â (w (f j))*Ἇ (b (f j)) (s j)) from Û rfl λ f _↦by rw[e f,ENNReal.ofReal_prod_of_nonneg (λ j _↦l (f j)),← ϯ],← Γ (λ j i↦Â (w i)*Ἇ (b i) (s j))]
  exact Ż rfl λ j _↦by unfold Ὢ;simp[Ἑ,ἢ]
 rw[k,ἡ];exact Û rfl λ f _↦by rw[ἑ,ἕ _ o,Ι]
lemma ᾢ {d n m:ℕ} {p b:W} {A:Type*} [Ý A] (c:{μ:ϟ (Í d) // ἔ p μ ≤ Â b}) (e:A → {μ:ϟ (Í d) // ἔ p μ ≤ Â b}) (i:A → W) (k:∀ α,0 ≤ i α) (l:∑ α:A,i α=1) (h:Z) (o:∀ S:(Ç n → Í d) → W,ß S → h ≤ ∑ α:A,Â (i α)*∫⁻ x,Â |S x-(𝖜 (æ p (e α).1 c.1))| ∂ç (λ _:Ç n↦((e α).1:Õ (Í d)))):h ≤ ć d n m p b:=le_iInf λ T↦by
 set R:=⨆ μ:{μ:ϟ (Í d) // ἔ p μ ≤ Â b},⨆ ν:{μ:ϟ (Í d) // ἔ p μ ≤ Â b},∫⁻ z,Â |T.1 z-(𝖜 (æ p μ.1 ν.1))| ∂Ğ n m μ.1 ν.1
 let μm:=ç (λ _:Ç m↦(c.1:Õ (Í d)))
 let μn:=λ α↦ç (λ _:Ç n↦((e α).1:Õ (Í d)))
 have j:∀ α,ß (λ z:Ľ d n m↦Â |T.1 z-(𝖜 (æ p (e α).1 c.1))|):=λ _↦Ἂ.comp (Á.comp (T.2.sub Ó))
 have a:h ≤ ∫⁻ y,(∑ α:A,Â (i α)*∫⁻ x,Â |T.1 (x,y)-(𝖜 (æ p (e α).1 c.1))| ∂μn α) ∂μm:=(by simp:h=∫⁻ _,h ∂μm).trans_le (ŕ λ y↦o (λ x↦T.1 (x,y)) (T.2.comp ((𝖕 ķ) Ó)))
 have f:∀ α,ß (λ y:Ç m → Í d↦Â (i α)*∫⁻ x,Â |T.1 (x,y)-(𝖜 (æ p (e α).1 c.1))| ∂μn α):=λ α↦Ó.mul (j α).lintegral_prod_left'
 rw[lintegral_finsetSum _ λ α _↦f α] at a
 refine a.trans ((𝖚 (Ĝ λ α _↦?_)) (by rw[← ŉ,← Ἃ λ α _↦k α,l,Ą,İ]))
 rw[ę _ (j α).lintegral_prod_left',← lintegral_prod_symm _ (𝖑 (j α))]
 gcongr;exact le_iSup_of_le (e α) (le_iSup_of_le c Ĺ)
def ή (p B:W) (L:ℕ) (k:Ç L):W:=(B^2/(L:W))^(1/(2*p))*(4:W)^(k:ℕ)
def ύ (p B:W) (L:ℕ) (k:Ç L):W:=(3/4:W)*ή p B L k
def Ὣ (p:W) (L:ℕ) (k:Ç L):W:=(1/4:W)*(((16:W)^p)⁻¹)^(k:ℕ)
def ὓ (p B:W) (L:ℕ):Ὃ L → W
 | none=>0 | some (k,Æ)=>ύ p B L k | some (k,Å)=>ή p B L k
def Ὑ {L:ℕ} (ω γ θ:Ç L → W):Ὃ L → W
 | none=>1-∑ k:Ç L,ω k | some (k,Æ)=>ω k/2+γ k*θ k | some (k,Å)=>ω k/2-γ k*θ k
lemma ὂ {p B:W} (b:0 < B) {L:ℕ} (c:1 ≤ L) (k:Ç L):0 < ή p B L k:=by
 have:(0:W) < L:=by exact_mod_cast (ű Ἱ c)
 exact ο (Ŝ (Κ (Đ b) this) _) (by positivity)
lemma ὣ {p B:W} (d:0 < B) {L:ℕ} (e:1 ≤ L) {j k:Ç L} (b:j < k):ή p B L j ≤ ή p B L k/4:=by
 have c:(0:W) < L:=by exact_mod_cast (ű Ἱ e)
 have f:0 < (B^2/(L:W))^(1/(2*p)):=Ŝ (Κ (Đ d) c) _
 have a:(4:W)^j.1*4 ≤ (4:W)^k.1:=by rw[← č];exact ĝ (by norm_num) b
 unfold ή;nlinarith
lemma ᾷ {p B:W} (c:0 < B) {L:ℕ} (d:1 ≤ L):Function.Injective (ὓ p B L):=by
 intro i j b;rcases i with _ | ⟨k1,b1⟩ <;> rcases j with _ | ⟨k2,b2⟩
 · rfl
 · cases b2 <;> simp[ὓ,ύ] at b <;> linarith[ὂ (p:=p) c d k2]
 · cases b1 <;> simp[ὓ,ύ] at b <;> linarith[ὂ (p:=p) c d k1]
 · by_cases e:k1=k2
   · subst e;cases b1 <;> cases b2 <;> simp[ὓ,ύ] at b ⊢ <;> linarith[ὂ (p:=p) c d k1]
   · rcases lt_or_gt_of_ne e with h | h <;> cases b1 <;> cases b2 <;> simp[ὓ,ύ] at b <;> linarith[ὣ (p:=p) c d h,ὂ (p:=p) c d k2,ὂ (p:=p) c d k1]
lemma ᾲ (p:W) (L:ℕ) (k:Ç L):0 < Ὣ p L k:=by have:=Ŝ (by norm_num:(0:W) < 16) p;unfold Ὣ;positivity
lemma ᾗ {p:W} (e:1 ≤ p) (L:ℕ):∑ k:Ç L,Ὣ p L k ≤ 1/2:=by
 have c:(16:W) ≤ (16:W)^p:=by simpa using Ἀ (by norm_num:(1:W) ≤ 16) e
 set r:=((16:W)^p)⁻¹;have d:0 ≤ r:=inv_nonneg.mpr (by linarith)
 have a:r ≤ 1/16:=by rw[ļ];exact inv_anti₀ (by norm_num) c
 unfold Ὣ;rw[← ø,ἣ (λ k↦r^k),geom_sum_eq (by linarith),show (r^L-1)/(r-1)=(1-r^L)/(1-r) by field_simp[show r-1≠0 by linarith,show 1-r≠0 by linarith];ring]
 have b:(1-r^L)/(1-r) ≤ 2:=(ϒ (by linarith)).mpr (by linarith[ξ d L]);linarith
lemma Ὅ {p B:W} (a:1 ≤ p) (h:0 < B) {L:ℕ} (i:1 ≤ L) (k:Ç L):Ὣ p L k*(ή p B L k)^(2*p)=B^2/(4*(L:W)):=by
 have d:(0:W) < L:=by exact_mod_cast (ű Ἱ i)
 have b:0 < B^2/(L:W):=Κ (Đ h) d
 unfold Ὣ ή;rw[Υ (ê b.le _) (by positivity),← Ņ b.le,Ĉ (by linarith),ņ]
 have e:((4:W)^(k:ℕ))^(2*p)=((16:W)^p)^(k:ℕ):=by rw[← ź (4:W),← Ņ (by norm_num),show (16:W)^p=(4:W)^(2*p) by rw[show (16:W)=(4:W)^(2:W) by norm_num,← Ņ (by norm_num)],← ź ((4:W)^(2*p)),← Ņ (by norm_num)];ring_nf
 have c:(((16:W)^p)⁻¹)^(k:ℕ)*((16:W)^p)^(k:ℕ)=1:=by rw[← ĥ,ἂ (Ŝ (by norm_num) p).ne',ċ]
 rw[e];linear_combination (1/4:W)*(B^2/(L:W))*c
lemma Ὠ {L:ℕ} {d e θ:Ç L → W} (hs:∑ k,d k ≤ 1) (c:∀ k,0 ≤ e k) (h:∀ k,2*e k ≤ d k) (j:∀ k,|θ k| ≤ 1) (i:Ὃ L):0 ≤ Ὑ d e θ i:=by
 rcases i with _ | ⟨k,b⟩
 · simp only[Ὑ];linarith
 · have ⟨hlo,hhi⟩:=ħ.mp (j k);have f:=Ñ hhi (c k);have a:=Ñ hlo (c k)
   cases b <;> simp only[Ὑ] <;> linarith[h k]
lemma ᾃ {L:ℕ} {M:Type*} [AddCommMonoid M] (f:Ὃ L → M):∑ i:Ὃ L,f i=f none+∑ k:Ç L,(f (some (k,Æ))+f (some (k,Å))):=by
 rw[Fintype.sum_option,ś];congr 1;exact Û rfl λ k _↦by rw[Ϗ,Ϟ]
lemma Ὕ {L:ℕ} (b c θ:Ç L → W):∑ i:Ὃ L,Ὑ b c θ i=1:=by
 rw[ᾃ];simp only[Ὑ];rw[Û rfl λ k _↦show (b k/2+c k*θ k)+(b k/2-c k*θ k)=b k by ring];ring
lemma ᾤ {p B:W} (r:1 ≤ p) (u:0 < B) {L:ℕ} (h:1 ≤ L) (b θ:Ç L → W) (e:∀ k,0 ≤ b k) (j:∀ k,2*b k ≤ Ὣ p L k) (l:∀ k,|θ k| ≤ 1):∫⁻ x,(Â |x|)^(2*p) ∂Ὢ (Ὑ (Ὣ p L) b θ) (ὓ p B L) ≤ Â (B^2):=by
 have c:0 < 2*p:=by linarith
 have o:=Ὠ ((ᾗ r L).trans (by norm_num)) e j l
 rw[ᾄ _ _ (show ß (λ x:W↦(Â |x|)^(2*p)) from (𝖔 (Ἂ.comp Á)) (2*p))]
 simp_rw[λ i↦show Â (Ὑ (Ὣ p L) b θ i)*Â |ὓ p B L i|^(2*p)=Â (Ὑ (Ὣ p L) b θ i*|ὓ p B L i|^(2*p)) by rw[į (o i),ϓ (ë _) c.le]]
 rw[← Ἃ λ i _↦Ô (o i) (ê (ë _) _)];apply Ļ;rw[ᾃ];simp only[ὓ,Ŷ,Ď c.ne',Ŏ,ŷ]
 have a:(0:W) < L:=by exact_mod_cast (ű Ἱ h)
 refine (Ĝ λ k _↦?_).trans ((Û rfl λ k _↦Ὅ r u h k).trans_le (by simp;rw[show (L:W)*(B^2/(4*(L:W)))=B^2/4 by field_simp];nlinarith[ĵ B]))
 have y:=ὂ (p:=p) u h k;have v:0 < ύ p B L k:=by unfold ύ;linarith
 have z:=Ñ (Ŵ v.le (show ύ p B L k ≤ ή p B L k by unfold ύ;linarith) c.le) (o (some (k,Æ)))
 rw[Ž v,Ž y];simp only[Ὑ] at z ⊢;linarith
lemma ᾱ {p B:W} (hp:1 ≤ p) (𝖏:0 < B) {L:ℕ} (𝖎:1 ≤ L) (e d θ:Ç L → W) (hs:∑ k,e k ≤ 1) (c:∀ k,0 ≤ d k) (U:∀ k,2*d k ≤ e k) (jf:∀ k,|θ k| ≤ 1):É p (Ὢ (Ὑ e d θ) (ὓ p B L)) (Ὢ (Ὑ e d 0) (ὓ p B L))=Â (∑ k:Ç L,|θ k| *d k*(ή p B L k/4)^p):=by
 have q:0 < p:=by linarith
 have h7:ß (λ z:W×W↦(Â |z.1-z.2|)^p):=(𝖔 (Ἂ.comp (Ἓ.comp (ī.sub Ĭ)).measurable)) p
 have R:=Ὠ hs c U jf;have j1:=Ὠ hs c U (θ:=0) (λ _↦by simp)
 let x:=ὓ p B L;let a:=ύ p B L;let b:=ή p B L;let A (k:Ç L):=(b k/4)^p
 have N:∀ k,0 < b k:=ὂ 𝖏 𝖎;have F:∀ k,0 ≤ b k/4:=λ k↦(by linarith[N k]);have n:∀ k,0 ≤ A k:=λ k↦ê (F k) p
 refine κ ?_ ?_
 · let V (k:Ç L):Õ (W×W):=if 0 ≤ θ k then Â (e k/2) • Ἇ (a k,a k)+Â (d k*θ k) • Ἇ (a k,b k)+Â (e k/2-d k*θ k) • Ἇ (b k,b k)
     else Â (e k/2+d k*θ k) • Ἇ (a k,a k)+Â (d k*-θ k) • Ἇ (b k,a k)+Â (e k/2) • Ἇ (b k,b k)
   let h4:=Â (1-∑ k,e k) • Ἇ ((0:W),(0:W))+∑ k,V k
   have hq:∀ θ',Ὢ (Ὑ e d θ') x=Â (1-∑ k,e k) • Ἇ 0+∑ k,(Â (e k/2+d k*θ' k) • Ἇ (a k)+Â (e k/2-d k*θ' k) • Ἇ (b k)):=λ θ'↦by unfold Ὢ;rw[ᾃ];rfl
   have T:∀ {f:W×W → W} (_:ß f) (u v w:W) (r s t:W×W),(Â u • Ἇ r+Â v • Ἇ s+Â w • Ἇ t).map f=Â u • Ἇ (f r)+Â v • Ἇ (f s)+Â w • Ἇ (f t):=λ K u v w r s t↦by simp only[ἤ _ _ K,ἠ,Ἰ K]
   have j3:h4.fst=Ὢ (Ὑ e d θ) x:=by
    rw[hq θ,ï,ἤ _ _ â,ἠ,Ἰ â,ὖ _ _ â];congr 1;refine Û rfl λ k _↦?_;dsimp[V];split_ifs with G
    · rw[T â,← add_smul,← ŀ (by linarith[c k,U k]) (Ô (c k) G)]
    · rw[T â,ἰ,← add_smul,← ŀ (Ô (c k) (by linarith)) (by linarith[c k,U k])];congr 2;ring_nf
   have Q:h4.snd=Ὢ (Ὑ e d 0) x:=by
    rw[hq 0,ô,ἤ _ _ Ü,ἠ,Ἰ Ü,ὖ _ _ Ü];congr 1;refine Û rfl λ k _↦?_;dsimp[V];simp only[Ŏ,ť,ſ];split_ifs with G
    · rw[T Ü,ἰ,← add_smul,← ŀ (Ô (c k) G) (by simpa[Ὑ] using R (some (k,Å)))];congr 2;ring_nf
    · rw[T Ü,← add_smul,← ŀ (by simpa[Ὑ] using R (some (k,Æ))) (Ô (c k) (by linarith))];congr 2;ring_nf
   refine î ⟨h4,j3,Q⟩ ?_
   have h8:∀ y:W,∫⁻ z,(Â |z.1-z.2|)^p ∂Ἇ (y,y)=0:=λ y↦by rw[ἕ _ h7];simp[ἄ q]
   rw[lintegral_add_measure,ἑ,h8 0,smul_zero,ŷ,ἡ,Ἃ λ k _↦Ô (Ô (ë _) (c k)) (n k)]
   exact ó (Û rfl λ k _↦by
    have j4:|b k-a k|=b k/4:=by rw[show b k-a k=b k/4 by unfold a b ύ;ring,ģ (F k)]
    dsimp[V];split_ifs with G
    · simp only[lintegral_add_measure,ἑ,h8,ἕ _ h7,Ι,Ŏ,ŷ,ť,ϑ (a k),j4];rw[ģ G,ŋ (θ k),į (Ô (c k) G),ϓ (F k) q.le]
    · simp only[lintegral_add_measure,ἑ,h8,ἕ _ h7,Ι,Ŏ,ŷ,ť,j4];rw[Ģ (Ę G),ŋ (-θ k),į (Ô (c k) (by linarith)),ϓ (F k) q.le])
 · let l:Ὃ L → W
    | none=>0
    | some (k,Æ)=>(if 0 ≤ θ k then 1 else -1)*(A k/2)
    | some (k,Å)=>(if 0 ≤ θ k then -1 else 1)*(A k/2)
   have S:∀ k s,|l (some (k,s))|=A k/2:=λ k s↦by cases s <;> dsimp[l] <;> split_ifs <;> simp[ģ (Ŗ (n k) ĭ)]
   have j5:∀ k s,|l none-l (some (k,s))| ≤ |x none-x (some (k,s))|^p:=λ k s↦by
    simp only[l,Ŕ,χ,S]
    exact (by linarith[n k]:A k/2 ≤ A k).trans (Ŵ (F k) (by cases s <;> simp only[x,ὓ,ύ,Ŕ,χ] <;> [rw[Ž (by linarith[N k])];rw[Ž (N k)]] <;> linarith[N k]) q.le)
   have j7:∀ {g D:Ç L} (_:g < D) (J H:È),|l (some (g,J))-l (some (D,H))| ≤ |x (some (g,J))-x (some (D,H))|^p:=λ {g D} hk J H↦by
    have hle:=ὣ (p:=p) 𝖏 𝖎 hk
    have hd:b D/4 ≤ |x (some (g,J))-x (some (D,H))|:=by rw[ϑ];refine Ĥ ?_ (Η _);cases J <;> cases H <;> simp only[x,ὓ,ύ] <;> linarith[N g,N D]
    exact ((𝖚 (ş _ _)) (by rw[S,S])).trans ((by linarith[Ŵ (F g) (by linarith[N D]:b g/4 ≤ b D/4) q.le]:A g/2+A D/2 ≤ A D).trans (Ŵ (F D) hd q.le))
   have j8:∀ i j:Ὃ L,l i-l j ≤ |x i-x j|^p:=λ i j↦(Η _).trans <| by
    rcases i with _ | ⟨g,J⟩ <;> rcases j with _ | ⟨D,H⟩
    · simp[l,x,ὓ,Ď q.ne']
    · exact j5 D H
    · rw[ϑ,ϑ (x _)];exact j5 g J
    · rcases Ĳ g D with h | rfl | h
      · exact j7 h J H
      · have P:|l (some (g,Æ))-l (some (g,Å))| ≤ |x (some (g,Æ))-x (some (g,Å))|^p:=by
         rw[show |x (some (g,Æ))-x (some (g,Å))|=b g/4 by simp[x,ὓ,ύ];rw[Ģ (by linarith[N g])];ring]
         dsimp[l];split_ifs <;> [rw[show (1:W)*(A g/2)-(-1)*(A g/2)=A g by ring,ģ (n g)];rw[show (-1:W)*(A g/2)-1*(A g/2)=-A g by ring,χ,ģ (n g)]]
        cases J <;> cases H <;> [simp[Ď q.ne'];exact P;(rw[ϑ,ϑ (x _)];exact P);simp[Ď q.ne']]
      · rw[ϑ,ϑ (x _)];exact j7 h H J
   let M:=∑ k:Ç L,A k;have ji:0 ≤ M:=Ķ λ k _↦n k
   have hr:∀ i,|l i| ≤ M:=λ | none=>by simpa[l] using ji | some (k,s)=>by rw[S];linarith[n k,Ϝ (λ j _↦n j) (Ĵ k)]
   let φ (y:W):=∑ i:Ὃ L,if y=x i then l i else 0
   have hv:ß φ:=ϰ Þ λ _ _↦ō (measurableSet_eq_fun ķ Ó) Ó Ó
   have o:∀ i,φ (x i)=l i:=λ i↦by dsimp[φ];rw[ē i (λ j _ 𝖌↦Ċ λ h↦𝖌 (ᾷ 𝖏 𝖎 h).symm) (λ 𝖍↦Ō (Ĵ i) 𝖍)];simp
   let r (y:W):=φ y+M;let O (y:W):=M-φ y
   have 𝖐:ß (λ y↦Â (r y)):=Ἂ.comp (hv.add Ó)
   have hg:ß (λ y↦Â (O y)):=Ἂ.comp (Ó.sub hv)
   have hh:∀ i,0 ≤ r (x i):=λ i↦by dsimp[r];rw[o];linarith[(ħ.mp (hr i)).1]
   have hl:∀ i,0 ≤ O (x i):=λ i↦by dsimp[O];rw[o];linarith[(ħ.mp (hr i)).2]
   have ja:(∫⁻ y,Â (r y) ∂Ὢ (Ὑ e d θ) x)+(∫⁻ y,Â (O y) ∂Ὢ (Ὑ e d 0) x)=Â (2*M)+Â (∑ k:Ç L,|θ k| *d k*A k):=by
    rw[ᾄ _ _ 𝖐,ᾄ _ _ hg]
    simp_rw[λ i↦show Â (Ὑ e d θ i)*Â (r (x i))=Â (Ὑ e d θ i*(l i+M)) by rw[← į (R i)];simp[r,o],λ i↦show Â (Ὑ e d 0 i)*Â (O (x i))=Â (Ὑ e d 0 i*(M-l i)) by rw[← į (j1 i)];simp[O,o]]
    have hw:∀ i,0 ≤ Ὑ e d θ i*(l i+M):=λ i↦Ô (R i) (by simpa[r,o] using hh i)
    have hx:∀ i,0 ≤ Ὑ e d 0 i*(M-l i):=λ i↦Ô (j1 i) (by simpa[O,o] using hl i)
    rw[← Ἃ (λ i _↦hw i),← Ἃ (λ i _↦hx i),← ŀ (Ķ λ i _↦hw i) (Ķ λ i _↦hx i),← ŀ (by linarith) (Ķ λ k _↦Ô (Ô (ë _) (c k)) (n k))]
    congr 1
    have h1:∑ i,Ὑ e d θ i*(l i+M)=(∑ i,Ὑ e d θ i*l i)+M:=by simp_rw[ď,Ů,← ŉ,Ὕ,İ]
    have h2:∑ i,Ὑ e d 0 i*(M-l i)=M-∑ i,Ὑ e d 0 i*l i:=by simp_rw[õ,Β,← ŉ,Ὕ,İ]
    have hd:(∑ i,Ὑ e d θ i*l i)-(∑ i,Ὑ e d 0 i*l i)=∑ k:Ç L,|θ k| *d k*A k:=by
     rw[← Β,ᾃ];simp only[l,Ŏ,ł,ŷ];refine Û rfl λ k _↦?_;simp only[Ὑ,Pi.zero_apply,Ŏ,ť,ſ]
     split_ifs with G <;> [rw[ģ G];rw[Ģ (Ę G)]] <;> ring
    linarith
   refine le_iInf λ ⟨γm,K,Q⟩↦?_;refine (add_le_add_iff_left (a:=Â (2*M)) œ).mp ?_;dsimp only
   let E:=Set.range x;have Y:Ũ E:=(Set.finite_range _).measurableSet
   have jb:∀ w,Ὢ w x Eᶜ=0:=λ w↦by unfold Ὢ;simp only[Ἑ,ἢ,ö,Ι];exact Ē λ i _↦by rw[Ἴ _ Y.compl,ϊ (by simp[E]),Ŏ]
   have jj:∀ᵐ z ∂γm,z∈E×ˢ E:=by
    rw[ae_iff]
    exact measure_mono_null (t:=(ý ⁻¹' Eᶜ)∪(Ă ⁻¹' Eᶜ)) (λ z hz↦by simp only[ϣ,Set.mem_prod,ı] at hz;exact hz)
     (measure_union_null (by rw[← Ν â Y.compl];rw[ï] at K;rw[K];exact jb _) (by rw[← Ν Ü Y.compl];rw[ô] at Q;rw[Q];exact jb _))
   have hu:γm Ð=1:=by have:=Ᾰ _ x R (Ὕ e d θ);have h2:γm (ý ⁻¹' Ð)=Ὢ (Ὑ e d θ) x Ð:=(by rw[← Ν â ĺ];rw[ï] at K;rw[K]);simpa using h2
   have jc:ß λ z:W×W↦Â (r z.1):=𝖐.comp â
   rw[← ja,← K,← Q,ï,ô,à 𝖐 â,à hg Ü,← ύ jc,show Â (2*M)=∫⁻ _,Â (2*M) ∂γm by rw[Ϻ,hu,ĸ],← ύ Ó]
   refine Ť (jj.mono λ z ⟨⟨i,𝖍⟩,⟨j,hj⟩⟩↦?_)
   rw[← 𝖍,← hj,← ŀ (hh i) (hl j),ϓ (ë _) q.le,← ŀ (by linarith) (ê (ë _) p)]
   apply Ļ;dsimp[r,O];rw[o,o];linarith[j8 i j]
lemma Ᾱ:(1/2:W) < Ì 2:=by
 have c:ü (1/2:W) < 2:=by have:(ü (1/2:W))^2 < 2^2:=(by rw[← exp_nat_mul];norm_num;exact lt_trans ἀ (by norm_num));nlinarith[ϕ (1/2:W)]
 rw[← ϡ (1/2:W)];exact ϵ (ϕ _) c
lemma ὕ (c:W) (b:0 < c):∀ᶠ x:W in ė,Ì x ≤ c*Ã x:=by
 filter_upwards [(ġ (by norm_num:(0:W) < 1/2)).bound b,þ (1:W)] with x hx hx1
 rwa[Ζ,Ζ,ģ (ι hx1),← Ϡ,ģ (Č x)] at hx
lemma ὥ (p:W) (U:1 ≤ p):∃ c_rate:W,0 < c_rate ∧ ∃ B:ℕ,∀ n:ℕ,B ≤ n → ∃ L a:ℕ,16 ≤ n ∧ 1 ≤ L ∧ 1 ≤ a ∧ 4*(L:W) ≤ (2:W)^(2*a) ∧ 128 ≤ (L:W)*(1/(48*(a:W)))^2 ∧ ((16:W)^p)^L*((4*a+1:ℕ):W) ≤ 4*(n:W) ∧ c_rate*Ã (Ì (n:W)/((n:W)*Ì (Ì (n:W)))) ≤ Ã ((L:W)*((4*a+1:ℕ):W)/(n:W))*(1/(48*(a:W))):=by
 have E:(2:W) < Ì 16:=by rw[show (16:W)=(2:W)^(4:ℕ) by norm_num,log_pow];norm_num;linarith[Ᾱ]
 let A:=2*p*Ì 16;have b:0 < A:=by dsimp[A];positivity
 let z:=1/(24*Ã (4*A));refine⟨z,by positivity,?_⟩
 have h:ì (λ n:ℕ↦Ì (n:W)) ė ė:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have d:0 < (1:W)/(128*96^2*(2*A)):=by positivity
 have c:∀ᶠ x:W in ė,(Ì x)^2 ≤ (1/(128*96^2*(2*A)))*x:=by
  filter_upwards [ὕ (Ã _) (ő.mpr d),þ (1:W)] with x hx hx1
  have o:=Α (ι hx1) hx 2;rwa[ĥ,Ĩ d.le,Ĩ (by linarith)] at o
 have e:=(þ 16).and <| (h.eventually_ge_atTop (2*A)).and <| ((tendsto_log_atTop.comp h).eventually_ge_atTop 1).and <| (tendsto_natCast_atTop_atTop.eventually (ὕ (2/5) (by norm_num))).and (h.eventually c)
 rw[ă] at e;rcases e with ⟨B,t⟩;refine⟨B,λ n H↦?_⟩
 rcases t n H with ⟨f,M,m,K,s⟩;dsimp[ÿ] at m
 have i:(0:W) < n:=by exact_mod_cast (ű (by norm_num) f)
 have T:0 < Ì n:=by linarith
 have D:0 < Ì (Ì n):=by linarith
 let u:=Ì n/A;let L:=Ś u;let a:=Ἡ 2 (4*L)/2+1
 have G:2 ≤ u:=(ą b).mpr (by linarith)
 have F:(L:W) ≤ u:=ň (by linarith);have P:u/2 ≤ L:=by linarith[Nat.sub_one_lt_floor u]
 have S:1 ≤ L:=by exact_mod_cast (show (1:W) ≤ L by linarith)
 have j:1 ≤ a:=by omega
 have O:(0:W) < a:=by exact_mod_cast (ű Ἱ j)
 have q:4*(L:W) ≤ (2:W)^(2*a):=by exact_mod_cast (Ŋ (Nat.lt_pow_succ_log_self (by norm_num:1 < 2) (4*L))).trans (Nat.pow_le_pow_right (by norm_num) (by dsimp[a];omega))
 have r:4*(L:W) ≤ Ì n:=by have:(4:W) ≤ A:=(by dsimp[A];nlinarith);have:4*u ≤ Ì n:=(by dsimp[u];rw[ἃ,ϒ b];nlinarith);linarith
 have k:(a:W) ≤ 2*Ì (Ì n):=by
  have R:=Ϙ (by positivity) ((by exact_mod_cast Nat.pow_log_le_self 2 (by omega:4*L≠0):(2:W)^(Ἡ 2 (4*L)) ≤ 4*L).trans r);rw[log_pow] at R
  have:(2:W)*((Ἡ 2 (4*L)/2:ℕ):W) ≤ Ἡ 2 (4*L):=by exact_mod_cast Nat.mul_div_le _ 2
  have N:(a:W)=((Ἡ 2 (4*L)/2:ℕ):W)+1:=by dsimp[a];push_cast;rfl
  nlinarith[Ᾱ]
 have v:Ì n/(2*A) ≤ L:=by linarith[show u/2=Ì n/(2*A) by dsimp[u];ring]
 refine⟨L,a,f,S,j,q,?_,?_,?_⟩
 · rw[ļ,Ἧ,← ð,ą (by positivity)]
   have o:=Α (by positivity:(0:W) ≤ 48*a) (by linarith:48*(a:W) ≤ 96*Ì (Ì n)) 2
   have Q:128*(96*Ì (Ì n))^2 ≤ Ì n/(2*A):=by rw[ą (by positivity)];have J:=Ñ s (by positivity:0 ≤ 128*96^2*(2*A));field_simp at J;nlinarith
   nlinarith
 · have w:((16:W)^p)^L ≤ Ã n:=by
    rw[ϻ (by norm_num:(0:W) < 16),ŋ (Ì 16),← exp_nat_mul]
    exact (𝖚 (Ϥ.mpr (show (L:W)*(p*Ì 16) ≤ Ì n/2 by dsimp[A] at b F;linarith[(ą b).mp F]))) (by rw[← Ų (ϕ _).le,← exp_nat_mul,show ((2:ℕ):W)*(Ì n/2)=Ì n by push_cast;ring,exp_log i])
   have y:((4*a+1:ℕ):W) ≤ 4*Ã n:=by have:Ì (Ì n) ≤ Ì n:=(by linarith[ἇ T]);have:(1:W) ≤ a:=(by exact_mod_cast j);push_cast;linarith
   exact (𝖚 (Ū w y (by positivity) (Č _))) (by rw[show Ã n*(4*Ã n)=4*(Ã n*Ã n) by ring,ό i.le])
 · have g:Ì n/(n*Ì (Ì n))/(4*A) ≤ L/(n*a):=by rw[Ź,ϗ (by positivity) (by positivity)];have V:=Ū ((ϒ (by positivity)).mp v) (Ñ k i.le) (by positivity) (by positivity);linarith
   have l:Ã (L*(4*(a:W))/n)*(1/(48*a))=(1/24:W)*Ã (L/(n*a)):=by rw[show (L:W)*(4*a)/n=(2*a)^2*(L/(n*a)) by field_simp;ring,Ł (by positivity),Ų (by positivity)];field_simp;ring
   exact (show z*Ã (Ì n/(n*Ì (Ì n)))=(1/24:W)*Ã (Ì n/(n*Ì (Ì n))/(4*A)) by dsimp[z];rw[υ (by positivity) (4*A)];ring).trans_le ((Ñ (ľ g) (by norm_num)).trans (l.symm.trans_le (ě (ľ (ς (Ñ (by push_cast;linarith:4*(a:W) ≤ ((4*a+1:ℕ):W)) (by positivity)) i.le)) (by positivity))))
def Ὂ (b c:ℕ):W:=-Ä/2+Ä*(c:W)/(8*(b:W))
def ὡ (b:ℕ) (c:W):W:=(1/(2*(b:W)))*((∑ a:Ç (2*b),Ġ (2*(a:W)*c))^2+(∑ a:Ç (2*b),Ἅ (2*(a:W)*c))^2)
def Ὀ (b:ℕ) (s:È) (j:Ç (4*b)):W:=ὡ b (Ὂ b (2*j.1+if s then 1 else 0))/(4*(b:W))
def ὃ (b:ℕ) (s:È) (j:Ç (4*b)):W:=Ἅ (Ὂ b (2*j.1+if s then 1 else 0))
lemma ὤ (b:ℕ) (a:1 ≤ b) (s:È) (j:Ç (4*b)):0 ≤ Ὀ b s j:=by unfold Ὀ ὡ;positivity
lemma ὢ (b:ℕ) (s:È) (j:Ç (4*b)):|ὃ b s j| ≤ 1:=abs_sin_le_one _
lemma ᾁ {b c:ℕ} (a:1 ≤ b) (d:c ≤ 8*b):Ὂ b (8*b-c)=-Ὂ b c:=by
 have:(b:W)≠0:=by positivity
 unfold Ὂ;rw[Ň d,Nat.cast_mul,Nat.cast_ofNat];field_simp;ring
lemma Ὓ (b:ℕ) (c:W):ὡ b (-c)=ὡ b c:=by
 unfold ὡ
 simp_rw[show ∀ a:Ç (2*b),Ġ (2*(a:W)*-c)=Ġ (2*(a:W)*c) from λ a↦by rw[show 2*(a:W)*(-c)=-(2*(a:W)*c) by ring,cos_neg],show ∀ a:Ç (2*b),Ἅ (2*(a:W)*-c)=-Ἅ (2*(a:W)*c) from λ a↦by rw[show 2*(a:W)*(-c)=-(2*(a:W)*c) by ring,sin_neg],sum_neg_distrib,neg_sq]
lemma ὰ (b:ℕ) (c:W):(∑ a:Ç (2*b),Ġ (2*(a:W)*c))^2+(∑ a:Ç (2*b),Ἅ (2*(a:W)*c))^2=Ἐ (∑ a:Ç (2*b),(Ï (↑(2*c)*Ὥ))^a.1):=by
 simp_rw[show ∀ a:Ç (2*b),(Ï (↑(2*c)*Ὥ))^a.1=Ï (↑(2*(a:W)*c)*Ὥ) from λ a↦by rw[← Ἆ];congr 1;push_cast;ring]
 rw[Complex.normSq_apply,Complex.re_sum,Complex.im_sum,sq,sq];simp_rw[Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
lemma ᾂ (θ:W):Ἐ (Ï (↑(2*θ)*Ὥ)-1)=4*Ἅ θ^2:=by
 rw[Complex.normSq_apply];simp only[Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,ſ,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
 rw[show Ġ (2*θ)=1-2*Ἅ θ^2 by rw[cos_two_mul'];linarith[Ἔ θ],sin_two_mul];nlinarith[Ἔ θ]
lemma ὐ {b:ℕ} (f:1 ≤ b) (c:W):ὡ b c*Ἅ c^2=Ἅ (2*(b:W)*c)^2/(2*(b:W)):=by
 set z:ℂ:=Ï (↑(2*c)*Ὥ);set S:ℂ:=∑ a:Ç (2*b),z^a.1
 have d:Ἐ S*Ἐ (z-1)=Ἐ (z^(2*b)-1):=by rw[← map_mul];congr 1;change (∑ a:Ç (2*b),z^a.1)*(z-1)=_;rw[ἣ (λ a↦z^a)];exact geom_sum_mul z (2*b)
 have e:z^(2*b)=Ï (↑(2*(2*(b:W)*c))*Ὥ):=by change (Ï _)^_=_;rw[← Ἆ];congr 1;push_cast;ring
 rw[e,ᾂ c,ᾂ (2*(b:W)*c)] at d;have:(b:W)≠0:=by positivity
 unfold ὡ;rw[ὰ];field_simp;linarith
def Ὁ (b:ℕ):ℂ:=Ï (↑(Ä/(8*(b:W)))*Ὥ)
lemma ὶ (b:ℕ) (m:ℤ):(Ὁ b)^m=Ï (↑((m:W)*Ä/(8*(b:W)))*Ὥ):=by unfold Ὁ;rw[← Complex.exp_int_mul];congr 1;push_cast;ring
lemma Ὄ {b:ℕ} (f:1 ≤ b) {c:ℤ} (l:¬((8*(b:ℤ)) ∣ c)):∑ ℓ:Ç (8*b),((Ὁ b)^(2*c))^ℓ.1=0:=by
 set w:ℂ:=(Ὁ b)^(2*c);have e:(b:W)≠0:=by positivity
 have h:w^(8*b)=1:=by
  change ((Ὁ b)^(2*c))^(8*b)=1;rw[ὶ,← Ἆ]
  have o:(8*(b:W))*((2*(c:W))*Ä/(8*(b:W)))=(c:W)*(2*Ä):=by field_simp
  rw[show (↑(8*b):ℂ)*(↑((↑(2*c):W)*Ä/(8*(b:W)))*Ὥ)=(c:ℂ)*(2*↑Ä*Ὥ) by push_cast;rw[show 8*(b:ℂ)*(2*(c:ℂ)*↑Ä/(8*(b:ℂ))*Ὥ)=(8*(b:ℂ)*(2*(c:ℂ)*↑Ä/(8*(b:ℂ))))*Ὥ by ring,show (8*(b:ℂ)*(2*(c:ℂ)*↑Ä/(8*(b:ℂ))))=(c:ℂ)*(2*↑Ä) by exact_mod_cast o];ring,Complex.exp_int_mul_two_pi_mul_I]
 have d:w≠1:=λ i↦by
  change (Ὁ b)^(2*c)=1 at i;rw[ὶ,Complex.exp_eq_one_iff] at i;rcases i with ⟨n,a⟩
  have j:(↑(2*c):W)*Ä/(8*(b:W))=(n:W)*(2*Ä):=Ἕ (mul_right_cancel₀ Complex.I_ne_zero (by rw[a];push_cast;ring))
  push_cast at j;field_simp[e] at j
  exact l ⟨n,by exact_mod_cast (show (c:W)=(8*(b:W))*(n:W) by nlinarith[pi_ne_zero])⟩
 have k:(∑ ℓ:Ç (8*b),w^ℓ.1)*(w-1)=w^(8*b)-1:=by rw[ἣ (λ ℓ↦w^ℓ)];exact geom_sum_mul w (8*b)
 rw[h,ł] at k;exact (mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr d)
lemma ὺ (c ℓ:ℕ):(ὡ c (Ὂ c ℓ):ℂ)=(1/(2*(c:ℂ)))*∑ a:Ç (2*c),∑ b:Ç (2*c),(-1:ℂ)^((a:ℤ)-(b:ℤ))*((Ὁ c)^(2*((a:ℤ)-(b:ℤ))))^ℓ:=by
 set z:ℂ:=Ï (↑(2*Ὂ c ℓ)*Ὥ);have e:z≠0:=Complex.exp_ne_zero _
 have d:z=-(Ὁ c)^(2*ℓ):=by unfold z Ὂ Ὁ;rw[← Ἆ,show ↑(2*(-Ä/2+Ä*(ℓ:W)/(8*(c:W))))*Ὥ=-(↑Ä*Ὥ)+↑(2*ℓ)*(↑(Ä/(8*(c:W)))*Ὥ) by push_cast;ring,Complex.exp_add,Complex.exp_neg,Complex.exp_pi_mul_I];ring
 have h:starRingEnd ℂ z=z⁻¹:=by change starRingEnd ℂ (Ï _)=(Ï _)⁻¹;rw[← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.exp_neg]
 unfold ὡ;rw[ὰ,Ħ,Complex.ofReal_div,Complex.ofReal_one,Ħ,Complex.ofReal_ofNat,Complex.ofReal_natCast]
 change (1/(2*(c:ℂ)))*((Ἐ (∑ a:Ç (2*c),z^a.1):W):ℂ)=_
 rw[← Complex.mul_conj,map_sum];simp_rw[map_pow,h];rw[sum_mul_sum];congr 1
 refine Û rfl λ a _↦Û rfl λ b _↦?_
 rw[Ἧ,← ò z a.1,← ò z b.1,← zpow_neg,← zpow_add₀ e,sub_eq_add_neg,d,show -((Ὁ c)^(2*ℓ))=(-1:ℂ)*(Ὁ c)^(2*ℓ) by ring,mul_zpow,← ò (Ὁ c) (2*ℓ),← zpow_mul,← ò _ ℓ,← zpow_mul];congr 2;push_cast;ring
lemma ὑ {M:Type*} [AddCommMonoid M] (n:ℕ) (f:ℕ → M):∑ i:Ç (2*n),f i.1=∑ j:Ç n,(f (2*j.1)+f (2*j.1+1)):=by
 induction n with
 | zero=>simp
 | succ m ih=>rw[show 2*(m+1)=(2*m+1)+1 by omega,ἒ,ἒ];change (∑ i:Ç (2*m),f i.1)+f (2*m)+f (2*m+1)=_;rw[ih,ἒ,ἰ];rfl
lemma ᾓ {M:Type*} [AddCommMonoid M] (n:ℕ) (f:ℕ → M):∑ i:Ç (4*n),f i.1=∑ j:Ç (2*n),(f j.1+f (2*n+j.1)):=by rw[show 4*n=2*n+2*n by omega,Fin.sum_univ_add,Ů];rfl
lemma ᾐ (c:ℕ) (p:1 ≤ c) (r:ℕ) (F:r ≤ 4*c+1):∑ j:Ç (4*c),Ὀ c Å j*(ὃ c Å j)^r=∑ j:Ç (4*c),Ὀ c Æ j*(ὃ c Æ j)^r:=by
 have z:(c:W)≠0:=by positivity
 rcases Nat.even_or_odd r with ⟨m,rfl⟩ | hodd
 · rw[show m+m=2*m by omega];have G:m ≤ 2*c:=by omega
   have e:∑ ℓ:Ç (8*c),(-1:W)^ℓ.1*ὡ c (Ὂ c ℓ.1)*(Ἅ (Ὂ c ℓ.1))^(2*m)=0:=by
    apply Ἕ;push_cast;set ω:=Ὁ c;have h:ω≠0:=Complex.exp_ne_zero _
    have v:ω^(8*c)=-1:=by
     unfold ω Ὁ;rw[← Ἆ];have E:(8*(c:W))*(Ä/(8*(c:W)))=Ä:=by field_simp
     rw[show (↑(8*c):ℂ)*(↑(Ä/(8*(c:W)))*Ὥ)=↑Ä*Ὥ by push_cast;rw[← Ş];exact ã (·*Ὥ) (by exact_mod_cast E),Complex.exp_pi_mul_I]
    have l:∀ ℓ:ℕ,(Ἅ (Ὂ c ℓ):ℂ)=(-1/2:ℂ)*(ω^ℓ+(ω⁻¹)^ℓ):=λ ℓ↦by
     unfold Ὂ;rw[show -Ä/2+Ä*(ℓ:W)/(8*(c:W))=-(Ä/2-Ä*(ℓ:W)/(8*(c:W))) by ring,sin_neg,sin_pi_div_two_sub,Complex.ofReal_neg,í,ĉ]
     unfold ω Ὁ;rw[← Ἆ,← Complex.exp_neg,← Ἆ,show (↑(Ä*(ℓ:W)/(8*(c:W))):ℂ)*Ὥ=↑ℓ*(↑(Ä/(8*(c:W)))*Ὥ) by push_cast;ring,show -(↑(Ä*(ℓ:W)/(8*(c:W))):ℂ)*Ὥ=↑ℓ*-(↑(Ä/(8*(c:W)))*Ὥ) by push_cast;ring];ring
    have o:∀ ℓ:Ç (8*c),(-1:ℂ)^ℓ.1*(ὡ c (Ὂ c ℓ.1):ℂ)*(Ἅ (Ὂ c ℓ.1):ℂ)^(2*m)=(1/(2*(c:ℂ)))*(-1/2:ℂ)^(2*m)*∑ a:Ç (2*c),∑ b:Ç (2*c),∑ s∈á (2*m+1),((-1:ℂ)^((a:ℤ)-(b:ℤ))*((2*m).choose s:ℂ))*(ω^(2*(4*(c:ℤ)+(a:ℤ)-(b:ℤ)+(s:ℤ)-(m:ℤ))))^ℓ.1:=λ ℓ↦by
     rw[ὺ,l,ĥ,add_pow,show (-1:ℂ)^ℓ.1=(ω^(8*(c:ℤ)))^ℓ.1 by rw[← v,show (8*(c:ℤ))=((8*c:ℕ):ℤ) by push_cast;ring,ò]]
     have k:∀ s∈á (2*m+1),(ω^ℓ.1)^s*((ω⁻¹)^ℓ.1)^(2*m-s)*((2*m).choose s:ℂ)=((2*m).choose s:ℂ)*(ω^(2*(s:ℤ)-2*(m:ℤ)))^ℓ.1:=λ s k↦by
      have D:s ≤ 2*m:=Ϫ.mp (Χ.mp k);have n:((2*m-s:ℕ):ℤ)=2*(m:ℤ)-(s:ℤ):=by omega
      rw[ŋ _ ((2*m).choose s:ℂ),← Ŭ,← Ŭ,Ἧ,← ò ω (ℓ.1*s),← ò ω (ℓ.1*(2*m-s)),← zpow_neg,← zpow_add₀ h,← ò _ ℓ.1,← zpow_mul];congr 2;push_cast;rw[n];ring
     rw[Û rfl k,show ∀ x y:ℂ,(ω^(8*(c:ℤ)))^ℓ.1*((1/(2*(c:ℂ)))*x)*((-1/2:ℂ)^(2*m)*y)=(1/(2*(c:ℂ)))*(-1/2:ℂ)^(2*m)*(x*((ω^(8*(c:ℤ)))^ℓ.1*y)) by intros;ring]
     congr 1;simp_rw[ŉ,ø];refine Û rfl λ a _↦Û rfl λ b _↦Û rfl λ s _↦?_
     have d:(ω^(2*((a:ℤ)-(b:ℤ))))^ℓ.1*((ω^(8*(c:ℤ)))^ℓ.1*(ω^(2*(s:ℤ)-2*(m:ℤ)))^ℓ.1)=(ω^(2*(4*(c:ℤ)+(a:ℤ)-(b:ℤ)+(s:ℤ)-(m:ℤ))))^ℓ.1:=by rw[← ĥ,← ĥ,← zpow_add₀ h,← zpow_add₀ h];congr 2;ring
     rw[← d];ring
    simp_rw[← ā];rw[Û rfl λ ℓ _↦o ℓ,← ø,Ű]
    refine mul_eq_zero_of_right _ (Ē λ a _↦?_)
    rw[Ű];refine Ē λ b _↦?_;rw[Ű];refine Ē λ s k↦?_
    rw[← ø];have D:s ≤ 2*m:=Ϫ.mp (Χ.mp k)
    have B:¬((8*(c:ℤ)) ∣ (4*(c:ℤ)+(a:ℤ)-(b:ℤ)+(s:ℤ)-(m:ℤ))):=by rintro ⟨q,hq⟩;rcases (show q ≤ 0 ∨ 1 ≤ q by omega) with hq | hq <;> nlinarith[a.isLt,b.isLt]
    rw[Ὄ p B,Ŏ]
   rw[show 8*c=2*(4*c) by omega] at e;rw[ὑ (4*c) (λ ℓ↦(-1:W)^ℓ*ὡ c (Ὂ c ℓ)*(Ἅ (Ὂ c ℓ))^(2*m))] at e
   have d:∑ j:Ç (4*c),(ὡ c (Ὂ c (2*j.1))*(Ἅ (Ὂ c (2*j.1)))^(2*m)-ὡ c (Ὂ c (2*j.1+1))*(Ἅ (Ὂ c (2*j.1+1)))^(2*m))=0:=
    (Û rfl λ j _↦by rw[č,show (-1:W)^(2*j.1)=1 by rw[Ŭ,neg_one_sq,ċ]];ring).symm.trans e
   rw[Β,ἳ] at d;unfold Ὀ ὃ;simp only[↓Ù,ϧ,ť];simp_rw[ἁ,← sum_div];rw[d]
 · have g:∀ (f:Ç (4*c) → W) (e:Ç (4*c) ≃ Ç (4*c)),(∀ j,f (e j)=-f j) → ∑ j,f j=0:=λ f e A↦by have k:=(Τ e f).symm;simp only[A,sum_neg_distrib] at k;linarith
   have i:∀ s:È,∑ j:Ç (4*c),Ὀ c s j*(ὃ c s j)^r=0:=λ s↦by
    cases s
    · exact g _ (Equiv.neg _) λ j↦by
       dsimp[Ὀ,ὃ];rw[Equiv.neg_apply]
       by_cases w:j.1=0
       · have u:(-j).1=0:=by rw[Fin.val_neg',w];simp
         rw[u,w,Ŏ];have t:=ὐ p (-Ä/2);rw[show -Ä/2=-(Ä/2) by ring,sin_neg,sin_pi_div_two,show 2*(c:W)*-(Ä/2)=-((c:W)*Ä) by ring,sin_neg,sin_nat_mul_pi] at t
         rw[show Ὂ c 0=-(Ä/2) by unfold Ὂ;simp;ring,show ὡ c (-(Ä/2))=0 by norm_num at t;exact t];ring
       · have u:(-j).1=4*c-j.1:=by rw[Fin.val_neg'];exact Nat.mod_eq_of_lt (by omega)
         rw[show 2*(-j).1=8*c-2*j.1 by rw[u];omega,ᾁ p (by omega),Ὓ,sin_neg,hodd.neg_pow];ring
    · exact g _ ἓ λ j↦by
       dsimp[Ὀ,ὃ];rw[show 2*(ἓ j).1+1=8*c-(2*j.1+1) by rw[Fin.revPerm_apply,Fin.val_rev];omega,ᾁ p (by omega),Ὓ,sin_neg,hodd.neg_pow];ring
   rw[i Å,i Æ]
lemma ᾆ (c:ℕ) (u:1 ≤ c) (s:È):∑ j:Ç (4*c),Ὀ c s j=1:=by
 have g:∑ j:Ç (4*c),Ὀ c Å j=∑ j:Ç (4*c),Ὀ c Æ j:=by simpa only[pow_zero,ĸ] using ᾐ c u 0 (by omega)
 have d:∑ ℓ:Ç (8*c),ὡ c (Ὂ c ℓ.1)=8*(c:W):=by
  apply Ἕ;push_cast;simp_rw[ὺ,← ø];rw[Ű]
  have k:∀ a:Ç (2*c),∑ ℓ:Ç (8*c),∑ b:Ç (2*c),(-1:ℂ)^((a:ℤ)-(b:ℤ))*((Ὁ c)^(2*((a:ℤ)-(b:ℤ))))^ℓ.1=8*(c:ℂ):=λ a↦by
   rw[Ű,ē a];· simp
   · intro b _ r;rw[← ø]
     have l:¬((8*(c:ℤ)) ∣ ((a:ℤ)-(b:ℤ))):=by rintro ⟨q,hq⟩;have o:(a:ℤ)-(b:ℤ)≠0:=λ h↦r (Œ (by omega));rcases (show q ≤ -1 ∨ q=0 ∨ 1 ≤ q by omega) with hq | rfl | hq <;> [nlinarith[a.isLt,b.isLt];exact o (by simpa using hq);nlinarith[a.isLt,b.isLt]]
     rw[Ὄ u l,Ŏ]
   · exact λ w↦Ō (Ĵ a) w
  simp_rw[k];simp only[ώ,ζ,η,ϙ];have e:(c:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);push_cast;field_simp[e]
 have f:(∑ j:Ç (4*c),Ὀ c Æ j)+(∑ j:Ç (4*c),Ὀ c Å j)=2:=by
  rw[show 8*c=2*(4*c) by omega,ὑ (4*c) (λ ℓ↦ὡ c (Ὂ c ℓ)),Ů] at d
  unfold Ὀ;simp only[ϧ,↓Ù,ť];simp_rw[← sum_div];have e:(c:W)≠0:=by positivity
  rw[← add_div,d];field_simp[e];ring
 cases s <;> linarith
lemma Ὰ (b:ℕ) (t:1 ≤ b):1/(48*(b:W)) ≤ (∑ j:Ç (4*b),Ὀ b Å j*|ὃ b Å j|)-(∑ j:Ç (4*b),Ὀ b Æ j*|ὃ b Æ j|):=by
 let g (e:ℕ):=ὡ b (Ὂ b e)*|Ἅ (Ὂ b e)|;set h:=Ä/(8*(b:W));have k:(b:W)≠0:=by positivity
 have l:0 < h:=by positivity
 have L:h ≤ Ä/8:=(ϗ (by positivity) (by positivity)).mpr (by nlinarith[ŝ,show (1:W) ≤ b by exact_mod_cast t])
 have o:∀ e ≤ 8*b,g (8*b-e)=g e:=λ e M↦by dsimp[g];rw[ᾁ t M,Ὓ,sin_neg,χ]
 have z:∀ q:ℕ,g (4*q)=0:=λ q↦by
  dsimp[g];by_cases v:Ἅ (Ὂ b (4*q))=0;· rw[v,Ŷ,Ŏ]
  · have s:=ὐ t (Ὂ b (4*q));rw[show 2*(b:W)*Ὂ b (4*q)=(((q:ℤ)-(b:ℤ):ℤ):W)*Ä by unfold Ὂ;push_cast;field_simp;ring,sin_int_mul_pi,zero_pow two_ne_zero,zero_div] at s
    rw[(mul_eq_zero.mp s).resolve_right (pow_ne_zero 2 v),ū]
 let G (q:Ç b):=g (4*b+(4*q.1+1))+g (4*b+(4*q.1+3))-g (4*b+(4*q.1+2))
 have f:∑ j:Ç (4*b),(g (2*j.1+1)-g (2*j.1))=2*∑ q:Ç b,G q:=by
  rw[ᾓ b (λ j↦g (2*j+1)-g (2*j)),Ů,ὑ b (λ j↦g (2*j+1)-g (2*j)),ὑ b (λ j↦g (2*(2*b+j)+1)-g (2*(2*b+j))),two_mul (∑ q:Ç b,G q)]
  refine congrArg₂ (·+·) ?_ ?_
  · rw[← Τ ἓ];refine Û rfl λ q _↦?_;have w:(ἓ q).1=b-(q.1+1):=Fin.val_rev q
    rw[show 2*(2*(ἓ q).1)+1=8*b-(4*b+(4*q.1+3)) by rw[w];omega,show 2*(2*(ἓ q).1)=4*(ἓ q).1 by omega,z,show 2*(2*(ἓ q).1+1)+1=8*b-(4*b+(4*q.1+1)) by rw[w];omega,show 2*(2*(ἓ q).1+1)=8*b-(4*b+(4*q.1+2)) by rw[w];omega,o _ (by omega),o _ (by omega),o _ (by omega)];dsimp[G];ring
  · exact Û rfl λ q _↦by rw[show 2*(2*b+2*q.1)+1=4*b+(4*q.1+1) by omega,show 2*(2*b+2*q.1)=4*(b+q.1) by omega,z,show 2*(2*b+(2*q.1+1))+1=4*b+(4*q.1+3) by omega,show 2*(2*b+(2*q.1+1))=4*b+(4*q.1+2) by omega];dsimp[G];ring
 have c:∀ r:ℕ,1 ≤ r → r < 4*b → 0 < Ἅ ((r:W)*h):=λ r p a↦Ἒ (ο (by exact_mod_cast (by omega:0 < r)) l) (by rw[show (r:W)*h=(r:W)*Ä/(8*b) by dsimp[h];ring,div_lt_iff₀ (by positivity)];nlinarith[ŝ,show (r:W) < 4*b by exact_mod_cast a])
 have d:∀ r:ℕ,1 ≤ r → r < 4*b → g (4*b+r)=Ἅ ((r:W)*(Ä/4))^2/(2*(b:W)*Ἅ ((r:W)*h)):=λ r p a↦by
  have v:=c r p a;have s:=ὐ t ((r:W)*h);rw[show 2*(b:W)*((r:W)*h)=(r:W)*(Ä/4) by dsimp[h];field_simp;ring] at s
  dsimp[g];rw[show Ὂ b (4*b+r)=(r:W)*h by unfold Ὂ;dsimp[h];push_cast;field_simp;ring,Ž v,eq_div_iff (by positivity),show ὡ b ((r:W)*h)*Ἅ ((r:W)*h)*(2*(b:W)*Ἅ ((r:W)*h))=2*(b:W)*(ὡ b ((r:W)*h)*Ἅ ((r:W)*h)^2) by ring,s];field_simp[k]
 have u:∀ (q:ℕ) (α:W),Ἅ ((q:W)*Ä+α)^2=Ἅ α^2:=λ q α↦by rw[Ϟ,sin_add_nat_mul_pi,ĥ,← Ŭ,ŋ q 2,Ŭ,neg_one_sq,ċ,İ]
 let T (q:Ç b):=(1/2:W)*(1/Ἅ (((4*q.1+1:ℕ):W)*h)+1/Ἅ (((4*q.1+3:ℕ):W)*h))-1/Ἅ (((4*q.1+2:ℕ):W)*h)
 have P:(∑ j:Ç (4*b),Ὀ b Å j*|ὃ b Å j|)-(∑ j:Ç (4*b),Ὀ b Æ j*|ὃ b Æ j|)=(1/(4*(b:W)^2))*∑ q:Ç b,T q:=by
  rw[show (∑ j:Ç (4*b),Ὀ b Å j*|ὃ b Å j|)-(∑ j:Ç (4*b),Ὀ b Æ j*|ὃ b Æ j|)=(∑ j:Ç (4*b),(g (2*j.1+1)-g (2*j.1)))/(4*(b:W)) by unfold Ὀ ὃ;simp only[↓Ù,ϧ,ť,ἁ,← sum_div,← sub_div,← Β];rfl,f]
  have w:∀ q:Ç b,G q=(1/(2*(b:W)))*T q:=λ q↦by
   dsimp[G,T];rw[d _ (by omega) (by omega),d _ (by omega) (by omega),d _ (by omega) (by omega),show ((4*q.1+1:ℕ):W)*(Ä/4)=(q.1:W)*Ä+Ä/4 by push_cast;ring,u,sin_pi_div_four,show ((4*q.1+2:ℕ):W)*(Ä/4)=(q.1:W)*Ä+Ä/2 by push_cast;ring,u,sin_pi_div_two,show ((4*q.1+3:ℕ):W)*(Ä/4)=(q.1:W)*Ä+(Ä-Ä/4) by push_cast;ring,u,sin_pi_sub,sin_pi_div_four,ϖ,Ĩ ĭ];ring
  simp_rw[w,← ø];field_simp[k]
 have i:∀ x:W,Ἅ (x-h)≠0 → Ἅ x≠0 → Ἅ (x+h)≠0 → (1/2:W)*(1/Ἅ (x-h)+1/Ἅ (x+h))-1/Ἅ x=(1-Ġ h)*(Ġ h+Ġ x^2)/(Ἅ (x-h)*Ἅ x*Ἅ (x+h)):=λ x y n m↦by
  field_simp[y,n,m];rw[sin_add,sin_sub]
  linear_combination (2*Ġ h-2*Ġ h^2)*Ἔ x+2*Ġ x^2*Ἔ h
 have O:∀ q:Ç b,0 ≤ T q:=λ q↦by
  let x:=((4*q.1+2:ℕ):W)*h;have E:x-h=((4*q.1+1:ℕ):W)*h:=by dsimp[x];push_cast;ring
  have D:x+h=((4*q.1+3:ℕ):W)*h:=by dsimp[x];push_cast;ring
  have y:0 < Ἅ (x-h):=by rw[E];exact c _ (by omega) (by omega)
  have n:0 < Ἅ x:=c _ (by omega) (by omega);have m:0 < Ἅ (x+h):=by rw[D];exact c _ (by omega) (by omega)
  have K:0 ≤ (1/2:W)*(1/Ἅ (x-h)+1/Ἅ (x+h))-1/Ἅ x:=by rw[i x y.ne' n.ne' m.ne'];exact Ŗ (Ô (ũ.mpr (cos_le_one h)) (ŵ (cos_nonneg_of_mem_Icc ⟨by linarith[ŝ],by linarith[ŝ]⟩) (ĵ _))) (by positivity)
  simpa only[T,E,D] using K
 have J:(b:W)/12 ≤ T ⟨0,by omega⟩:=by
  have y:0 < Ἅ h:=Ἒ l (by linarith[ŝ])
  have n:0 < Ἅ (2*h):=Ἒ (by linarith) (by linarith[ŝ])
  have m:0 < Ἅ (3*h):=Ἒ (by linarith) (by linarith[ŝ])
  have H:T ⟨0,by omega⟩=(1-Ġ h)*(Ġ h+Ġ (2*h)^2)/(Ἅ h*Ἅ (2*h)*Ἅ (3*h)):=by
   simpa[T,show 2*h-h=h by ring,show 2*h+h=3*h by ring] using i (2*h) (by simpa[show 2*h-h=h by ring] using y.ne') n.ne' (by simpa[show 2*h+h=3*h by ring] using m.ne')
  have N:(1/2:W) ≤ Ġ h:=by rw[← cos_pi_div_three];exact strictAntiOn_cos.antitoneOn ⟨l.le,by linarith[ŝ]⟩ ⟨by linarith[ŝ],by linarith[ŝ]⟩ (by linarith[ŝ])
  have A:Ἅ h^2/4 ≤ (1-Ġ h)*(Ġ h+Ġ (2*h)^2):=by nlinarith[Ἔ h,cos_le_one h,ĵ (Ġ (2*h)),ĵ (Ἅ h)]
  have B:Ἅ h*Ἅ (2*h)*Ἅ (3*h) ≤ 6*h*Ἅ h^2:=by have:Ἅ (2*h) ≤ 2*Ἅ h:=(by rw[sin_two_mul];nlinarith[cos_le_one h]);have:Ἅ h*Ἅ (2*h) ≤ 2*Ἅ h^2:=(by nlinarith);nlinarith[sin_le (by linarith:0 ≤ 3*h)]
  have F:1/(24*h) ≤ T ⟨0,by omega⟩:=by rw[H,ϗ (by positivity) (by positivity)];nlinarith[Đ y]
  exact (show (b:W)/12 ≤ 1/(24*h) by dsimp[h];rw[ϗ (by positivity) (by positivity),show (b:W)*(24*(Ä/(8*(b:W))))=3*Ä by field_simp;ring];linarith[pi_lt_four]).trans F
 rw[P];exact (show 1/(48*(b:W))=(1/(4*(b:W)^2))*((b:W)/12) by field_simp[k];ring).trans_le (Ñ (J.trans (Ϝ (λ q _↦O q) (Ĵ _))) (by positivity))
def Ἶ (r:W) (k:ℕ):W:=ü (-r)*r^k/((𝖗 k):W)
lemma ὁ {r:W} (a:0 ≤ r) (k:ℕ):0 ≤ Ἶ r k:=by unfold Ἶ;positivity
lemma Ὡ (r:W):Ἄ (λ k:ℕ↦r^k/((𝖗 k):W)) (ü r):=by rw[exp_eq_exp_ℝ];exact NormedSpace.expSeries_div_hasSum_exp r
lemma ὅ (r:W):Ἄ (Ἶ r) 1:=by have h:=(Ὡ r).mul_left (ü (-r));rw[← ϐ,neg_add_cancel,exp_zero] at h;exact (𝖙 h) λ k↦by unfold Ἶ;ring
lemma ᾠ (r:W):Ἄ (λ k:ℕ↦((k:W)-r)^2*Ἶ r k) r:=by
 have i:Ἄ (λ k:ℕ↦(k:W)*Ἶ r k) r:=by
  rw[← hasSum_nat_add_iff' 1];simp only[sum_range_one,Nat.cast_zero,ū,ſ]
  have h:=(ὅ r).mul_left r;rw[ĸ] at h;exact (𝖙 h) λ k↦by
   unfold Ἶ;have b:((k+1:ℕ):W)≠0:=by positivity
   rw[Ϲ,č];push_cast;field_simp[b]
 have j:Ἄ (λ k:ℕ↦(k:W)*((k:W)-1)*Ἶ r k) (r^2):=by
  rw[← hasSum_nat_add_iff' 2];simp only[ϸ,sum_range_zero,Nat.cast_zero,ū,Nat.cast_one,ł,Ŏ,ť,ſ]
  have h:=(ὅ r).mul_left (r^2);rw[ĸ] at h;exact (𝖙 h) λ k↦by
   unfold Ἶ;have c:((k+1:ℕ):W)≠0:=by positivity
   have d:((k+2:ℕ):W)≠0:=by positivity
   rw[Ϲ,Ϲ,Ÿ];push_cast;field_simp[c,d];ring
 have e:=(j.add (i.mul_left (1-2*r))).add ((ὅ r).mul_left (r^2));rw[show r^2+(1-2*r)*r+r^2*1=r by ring] at e;exact (𝖙 e) λ _↦by ring
lemma ὧ {n:ℕ} (i:16 ≤ n):(7/8:W) ≤ ∑' m:ℕ,if n ≤ m then Ἶ (2*(n:W)) m else 0:=by
 set r:W:=2*(n:W);have c:0 ≤ r:=by positivity
 have d:(0:W) < n:=by exact_mod_cast (by omega:0 < n)
 have b:Ἄ (λ m↦if m < n then Ἶ r m else 0) (∑ m∈á n,Ἶ r m):=by rw[← Û rfl λ m j↦Ĕ (Χ.mp j),← hasSum_nat_add_iff' n,ł];exact (𝖙 hasSum_zero) λ m↦by simp[show ¬m+n < n by omega]
 have e:Ἄ (λ m↦if n ≤ m then Ἶ r m else 0) (1-∑ m∈á n,Ἶ r m):=(𝖙 ((ὅ r).sub b)) λ m↦by by_cases h:m < n <;> simp[h,show (¬n ≤ m ↔ m < n) from Nat.not_le]
 rw[e.tsum_eq]
 have f:(n:W)^2*∑ m∈á n,Ἶ r m ≤ r:=by
  refine hasSum_le (λ m↦?_) (b.mul_left ((n:W)^2)) (ᾠ r)
  split_ifs with a
  · have:(m:W) < n:=by exact_mod_cast a
    exact ě (by nlinarith) (ὁ c m)
  · rw[Ŏ];exact Ô (ĵ _) (ὁ c m)
 have g:(16:W) ≤ n:=by exact_mod_cast i
 have k:∑ m∈á n,Ἶ r m ≤ 1/8:=ἧ (by nlinarith) (Đ d);linarith
def ό (α:Type*) [Ý α] [ñ α] (m:ℕ):Finset (α → ℕ):=(Fintype.piFinset λ _:α↦á (m+1)).filter λ C↦∑ x:α,C x=m
lemma ᾰ {α:Type*} [Ý α] [ñ α] {m:ℕ} {C:α → ℕ}:C∈ό α m ↔ ∑ x:α,C x=m:=by
 unfold ό;simp only[Ο,Fintype.mem_piFinset,Χ,and_iff_right_iff_imp];exact λ a x↦by have:=Ϝ (f:=C) (λ _ _↦ŏ _) (Ĵ x);omega
def ὀ {α:Type*} [Ý α] [ñ α] (m:ℕ) (C:α → ℕ):Finset (Ç m → α):=Þ.filter λ g↦∀ x:α,(Þ.filter λ i:Ç m↦g i=x).card=C x
lemma ᾑ {α:Type*} [Ý α] [ñ α] {m:ℕ} {C:α → ℕ} {g:Ç m → α} (b:g∈ὀ m C) (q:α → W):∏ i:Ç m,q (g i)=∏ x:α,(q x)^(C x):=by
 simp only[ὀ,Ο,Ĵ,Ć] at b;rw[← prod_fiberwise_of_maps_to (t:=Þ) (g:=g) (λ _ _↦Ĵ _)]
 exact Ż rfl λ x _↦by rw[Ż rfl λ i c↦by rw[(Ο.mp c).2],ń,b x]
lemma Ἷ {α:Type*} [Ý α] [ñ α]:∀ (m:ℕ) (C:α → ℕ),(∑ x:α,C x=m) → (ὀ m C).card*∏ x:α,(𝖗 (C x))=𝖗 m
 | 0,C,hs=>by
  have w:∀ x,C x=0:=λ x↦(sum_eq_zero_iff.mp hs) x (Ĵ x)
  have k:ὀ 0 C=Þ:=by ext g;simp only[ὀ,Ο,Ĵ,Ć,iff_true];exact λ x↦by rw[w x,card_eq_zero];exact eq_empty_of_isEmpty _
  rw[prod_eq_one λ x _↦by rw[w x,Nat.factorial_zero],k,ζ,Fintype.card_unique,ĸ,Nat.factorial_zero]
 | m+1,C,hs=>by
  rw[card_eq_sum_card_fiberwise (t:=Þ) (f:=λ g:Ç (m+1) → α↦g (Ἠ m)) (λ _ _↦Ĵ _),ŉ]
  have v:∀ a:α,((ὀ (m+1) C).filter λ g↦g (Ἠ m)=a).card*∏ x:α,(𝖗 (C x))=C a*(𝖗 m):=λ a↦by
   by_cases l:C a=0
   · rw[show ((ὀ (m+1) C).filter λ g↦g (Ἠ m)=a)=∅ from eq_empty_iff_forall_notMem.mpr λ g e↦by simp only[Ο,ὀ,Ĵ,Ć] at e;have r:0 < (Þ.filter λ i:Ç (m+1)↦g i=a).card:=card_pos.mpr ⟨Ἠ m,by simp[e.2]⟩;rw[e.1 a,l] at r;exact Nat.lt_irrefl 0 r,card_empty,ū,l,ū]
   · let b:=Function.update C a (C a-1)
     have o:∑ x:α,b x=m:=by have D:=(add_sum_erase Þ b (Ĵ a)).symm;have B:=(add_sum_erase Þ C (Ĵ a)).symm;have A:∑ x∈Þ.erase a,b x=∑ x∈Þ.erase a,C x:=Û rfl λ x d↦Ἳ (ϭ d) _ _;have z:b a=C a-1:=Ἲ _ _ _;omega
     have q:∏ x:α,(𝖗 (C x))=C a*∏ x:α,(𝖗 (b x)):=by rw[← å Þ (λ x↦𝖗 (C x)) (Ĵ a),← å Þ (λ x↦𝖗 (b x)) (Ĵ a),Ż rfl λ x d↦ã Ŀ (Ἳ (ϭ d) _ _).symm,← Ş];congr 1;rw[show b a=C a-1 from Ἲ _ _ _];exact (Nat.mul_factorial_pred l).symm
     have y:((ὀ (m+1) C).filter λ g↦g (Ἠ m)=a).card=(ὀ m b).card:=card_bij (λ g _ j↦g j.castSucc)
      (λ g e↦by
       simp only[Ο,ὀ,Ĵ,Ć] at e ⊢;intro x;have c:=e.1 x;rw[card_filter,ἒ,e.2] at c;rw[card_filter]
       by_cases d:x=a
       · subst d;simp only[↓Ù] at c;simp only[b,Ἲ];omega
       · simp only[Ě d,↓Ù,ť] at c;simp only[b,Ἳ d];exact c)
      (λ F p E n s↦funext <| Fin.lastCases (by simp only[Ο] at p n;rw[p.2,n.2]) (congrFun s))
      (λ u h↦by
       simp only[ὀ,Ο,Ĵ,Ć] at h;refine⟨Fin.snoc (α:=λ _↦α) u a,?_,funext (Fin.snoc_castSucc (α:=λ _↦α) _ _)⟩
       simp only[Ο,ὀ,Ĵ,Ć];refine⟨λ x↦?_,Fin.snoc_last (α:=λ _↦α) _ _⟩
       rw[card_filter,ἒ,Fin.snoc_last (α:=λ _↦α),show ∑ j:Ç m,(if (Fin.snoc (α:=λ _↦α) u a) j.castSucc=x then 1 else 0)=b x by have:=h x;rw[card_filter] at this;simpa[Fin.snoc_castSucc] using this]
       by_cases d:x=a
       · subst d;simp only[↓Ù,b,Ἲ];omega
       · simp only[Ě d,↓Ù,ť,b,Ἳ d])
     rw[y,q,← Ş,ŋ (ὀ m b).card (C a),Ş,Ἷ m b o]
  rw[Û rfl λ a _↦v a,← ŉ,hs,← Ϲ]
lemma ὔ {α:Type*} [Ý α] [ñ α] {m:ℕ} {C:α → ℕ} (b:∑ x,C x=m):0 < (ὀ m C).card:=Nat.pos_of_ne_zero λ h↦by have:=Ἷ m C b;rw[h,ū] at this;have:=Nat.factorial_pos m;omega
lemma ά {α:Type*} [Ý α] [ñ α] (m:ℕ) (F:(Ç m → α) → W):∑ C∈ό α m,∑ g∈ὀ m C,F g=∑ g:Ç m → α,F g:=by
 let b:(Ç m → α) → (α → ℕ):=λ g x↦(Þ.filter λ i:Ç m↦g i=x).card
 rw[← sum_fiberwise_of_maps_to (s:=Þ) (t:=ό α m) (g:=b) (λ g _↦ᾰ.mpr (by change ∑ x,(Þ.filter λ i:Ç m↦g i=x).card=m;rw[← card_eq_sum_card_fiberwise (s:=Þ) (t:=Þ) (f:=g) (λ _ _↦Ĵ _)];simp)) F]
 exact Û rfl λ C _↦Û (by ext g;simp only[ὀ,Ο,Ĵ,Ć,b,ţ]) λ _ _↦rfl
lemma ᾡ {α:Type*} [Ý α] [ñ α] {b:W} {q:α → W} (i:∑ x,q x=1) {m:ℕ} {C:α → ℕ} (h:∑ x,C x=m):∏ x:α,Ἶ (b*q x) (C x)=Ἶ b m*((ὀ m C).card:W)*∏ x:α,(q x)^(C x):=by
 have d:((ὀ m C).card:W)*∏ x:α,((𝖗 (C x)):W)=((𝖗 m):W):=by exact_mod_cast Ἷ m C h
 have c:(∏ x:α,((𝖗 (C x)):W))≠0:=prod_ne_zero_iff.mpr λ _ _↦Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
 have e:((𝖗 m):W)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
 unfold Ἶ;rw[prod_div_distrib,ϯ,← exp_sum,show ∑ x:α,-(b*q x)=-b by rw[show ∑ x:α,-(b*q x)=-b*∑ x,q x by rw[ø];exact Û rfl λ _ _↦by ring,i,ĸ],show ∏ x:α,(b*q x)^(C x)=b^m*∏ x:α,(q x)^(C x) by rw[Ż rfl λ _ _↦ĥ _ _ _,ϯ,prod_pow_eq_pow_sum,h],eq_div_of_mul_eq c d];field_simp[e,c]
lemma ὴ {α:Type*} [Ý α] {n m:ℕ} (d:n ≤ m) {q:α → W} (h:∑ x,q x=1) (e:(Ç n → α) → W):∑ g:Ç m → α,(∏ i:Ç m,q (g i))*e (λ i↦g (ἐ d i))=∑ f:Ç n → α,(∏ i:Ç n,q (f i))*e f:=by
 let c:Ç n ⊕ Ç (m-n) ≃ Ç m:=finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le d))
 let b:(Ç n → α)×(Ç (m-n) → α) ≃ (Ç m → α):=(Equiv.sumArrowEquivProdArrow (Ç n) (Ç (m-n)) α).symm.trans (Equiv.arrowCongr c (Equiv.refl α))
 rw[← Τ b,ś]
 simp_rw[λ k a↦show (∏ i:Ç m,q (b (k,a) i))*e (λ i↦b (k,a) (ἐ d i))=((∏ i,q (k i))*e k)*∏ j,q (a j) by rw[show (λ i:Ç n↦b (k,a) (ἐ d i))=k from funext λ i↦by rw[show ἐ d i=c (Sum.inl i) by ext;simp[c]];simp[b],show ∏ i:Ç m,q (b (k,a) i)=(∏ i,q (k i))*∏ j,q (a j) by rw[← Equiv.prod_comp c,Fintype.prod_sum_type];simp[b]];ring,← ø]
 simp[show ∑ a:Ç (m-n) → α,∏ j,q (a j)=1 by rw[← Γ];simp[h]]
lemma Ὤ {j c:Type*} {f:j → W} {g:c → W} {a b:W} (h:∀ x,0 ≤ f x) (i:∀ y,0 ≤ g y) (k:Ἄ f a) (l:Ἄ g b):Ἄ (λ z:j×c↦f z.1*g z.2) (a*b):=by
 have d:ú (λ x↦‖f x‖):=by simpa[ϲ (h _)] using (𝖖 k)
 have e:ú (λ y↦‖g y‖):=by simpa[ϲ (i _)] using (𝖖 l)
 rw[← k.tsum_eq,← l.tsum_eq,tsum_mul_tsum_of_summable_norm d e];exact (summable_mul_of_summable_norm d e).hasSum
lemma ὦ {α:Type*}:∀ {L:ℕ} {f:Ç L → α → W} {a:Ç L → W},(∀ k x,0 ≤ f k x) → (∀ k,Ἄ (f k) (a k)) → Ἄ (λ y:Ç L → α↦∏ k,f k (y k)) (∏ k,a k)
 | 0,_,_,_,_=>by simp only[univ_eq_empty,prod_empty];exact hasSum_unique _
 | L+1,f,a,hf0,hf=>by rw[← Ἤ (Fin.consEquiv (λ _:Ç (L+1)↦α)),ϳ];exact (𝖙 (Ὤ (hf0 0) (λ y↦Μ λ k _↦hf0 k.succ (y k)) (hf 0) (ὦ (λ k↦hf0 k.succ) (λ k↦hf k.succ)))) λ z↦by simp only[ÿ,ϳ,ĕ,ĩ,Ī]
lemma ὗ {α:Type*}:∀ {L:ℕ} {f a:Ç L → α → W},(∀ k x,0 ≤ f k x) → (∀ k x,0 ≤ a k x) → (∀ k,Ἄ (f k) 1) → (∀ k,Ἄ (a k) 1) → ú (λ y:Ç L → α↦|∏ k,a k (y k)-∏ k,f k (y k)|) ∧ (∑' y:Ç L → α,|∏ k,a k (y k)-∏ k,f k (y k)|) ≤ ∑ k:Ç L,∑' x:α,|a k x-f k x|
 | 0,_,_,_,_,_,_=>by simp only[univ_eq_empty,prod_empty,ł,Ŷ,sum_empty];exact⟨summable_zero,by simp⟩
 | L+1,f,a,h0,h1,hs0,hs1=>by
  have g:ú (λ y:Ç (L+1) → α↦|∏ k,a k (y k)-∏ k,f k (y k)|):=è (λ _↦ë _) (λ y↦(𝖚 (ş _ _)) (by rw[ģ (Μ λ k _↦h1 k (y k)),ģ (Μ λ k _↦h0 k (y k))])) ((𝖖 (ὦ h1 hs1)).add (𝖖 (ὦ h0 hs0)))
  obtain⟨l,o⟩:=ὗ (λ k↦h0 k.succ) (λ k↦h1 k.succ) (λ k↦hs0 k.succ) (λ k↦hs1 k.succ)
  have i:ú (λ x:α↦|a 0 x-f 0 x|):=è (λ _↦ë _) (λ x↦(𝖚 (ş _ _)) (by rw[ģ (h1 0 x),ģ (h0 0 x)])) ((𝖖 (hs1 0)).add (𝖖 (hs0 0)))
  have j:Ἄ (λ y:Ç L → α↦∏ k,a k.succ (y k)) 1:=by simpa using ὦ (λ k↦h1 k.succ) (λ k↦hs1 k.succ)
  have q:=Ὤ (λ _↦ë _) (λ y↦Μ λ k _↦h1 k.succ (y k)) i.hasSum j
  have r:=Ὤ (h0 0) (λ _↦ë _) (hs0 0) l.hasSum;refine⟨g,?_⟩
  let e:=Fin.consEquiv (λ _:Ç (L+1)↦α);rw[← ἦ e]
  have m:=( ((Equiv.summable_iff e).mpr g).tsum_le_tsum (λ z↦by
   simp only[e,ϳ];set d:=a 0 z.1;set b:=f 0 z.1;set c:=∏ k,a k.succ (z.2 k);set h:=∏ k,f k.succ (z.2 k)
   exact (show |d*c-b*h|=|(d-b)*c+b*(c-h)| by ring_nf).trans_le (((𝖚 (Ξ _ _)) (by rw[Ř,Ř,ģ (Μ λ k _↦h1 k.succ (z.2 k)),ģ (h0 0 z.1)])))) ((𝖖 q).add (𝖖 r))).trans_eq (q.add r).tsum_eq
  simp only[ÿ,ĸ,İ] at m;rw[Fin.sum_univ_succ];linarith
lemma Ὦ {α:Type*} [Ý α] [ñ α] {f:(α → ℕ) → W} (h:ú f):∑' C:α → ℕ,f C=∑' m:ℕ,∑ C∈ό α m,f C:=by
 let e:=Equiv.sigmaFiberEquiv (λ C:α → ℕ↦∑ x:α,C x);rw[← ἦ e]
 have b:∀ m,ú (λ C:{C:α → ℕ // ∑ x,C x=m}↦(f∘e) ⟨m,C⟩):=λ m↦haveI:Ý {C:α → ℕ // ∑ x,C x=m}:=Fintype.ofEquiv (ό α m) (Equiv.subtypeEquivRight λ _↦ᾰ);Summable.of_finite
 change ∑' c,(f∘e) c=_;rw[((Equiv.summable_iff e).mpr h).tsum_sigma' b]
 exact Ἢ λ m↦by change ∑' C:{C:α → ℕ // ∑ x,C x=m},f C.1=_;rw[← ἦ (Equiv.subtypeEquivRight λ _↦ᾰ),tsum_fintype];exact sum_coe_sort _ _
lemma Ὗ {D:ℕ} {J:Type} [Ý J] (w θ:È → J → W) (G:∀ s j,0 ≤ w s j) (S:∀ s,∑ j,w s j=1) (Q:∀ s j,|θ s j| ≤ 1) (h9:∀ r ≤ D,∑ j,w Å j*(θ Å j)^r=∑ j,w Æ j*(θ Æ j)^r) {c e:W} (q:0 < c) (h1:0 ≤ e) (B:e ≤ 1) (hd:c*e^2 ≤ (D:W)/8):(∑' f:ℕ×ℕ,|(∑ j,w Å j*Ἶ (c/2*(1+e*θ Å j)) f.1*Ἶ (c/2*(1-e*θ Å j)) f.2)-(∑ j,w Æ j*Ἶ (c/2*(1+e*θ Æ j)) f.1*Ἶ (c/2*(1-e*θ Æ j)) f.2)|) ≤ (1/2:W)^(D/2):=by
 let i (f:ℕ×ℕ):=Ἶ (c/2) f.1*Ἶ (c/2) f.2
 let R (s:È) (f:ℕ×ℕ):=∑ j,w s j*(1+e*θ s j)^f.1*(1-e*θ s j)^f.2
 let P (s:È) (f:ℕ×ℕ):=∑ j,w s j*Ἶ (c/2*(1+e*θ s j)) f.1*Ἶ (c/2*(1-e*θ s j)) f.2
 have l:∀ f,0 ≤ i f:=λ f↦Ô (ὁ (by positivity) f.1) (ὁ (by positivity) f.2)
 have o:Ἄ i 1:=by simpa[i] using Ὤ (ὁ (by positivity)) (ὁ (by positivity)) (ὅ (c/2)) (ὅ (c/2))
 have k:∀ s j,0 ≤ 1+e*θ s j ∧ 0 ≤ 1-e*θ s j:=λ s j↦by
  have:|e*θ s j| ≤ 1:=by rw[Ř,ģ h1];nlinarith[Q s j]
  exact⟨by linarith[(ħ.mp this).1],by linarith[(ħ.mp this).2]⟩
 have O:∀ s f,P s f=i f*R s f:=λ s f↦by
  simp only[P,R,i,ø];refine Û rfl λ j _↦?_;unfold Ἶ;rw[ĥ,ĥ]
  have 𝖐:ü (-(c/2*(1+e*θ s j)))*ü (-(c/2*(1-e*θ s j)))=ü (-(c/2))*ü (-(c/2)):=by rw[← ϐ,← ϐ];congr 1;ring
  linear_combination (w s j*((c/2)^f.1*(c/2)^f.2)/((f.1.factorial:W)*(f.2.factorial:W))*((1+e*θ s j)^f.1*(1-e*θ s j)^f.2))*𝖐
 have N:∀ s f,0 ≤ P s f:=λ s f↦Ķ λ j _↦Ô (Ô (G s j) (ὁ (Ô (by positivity) (k s j).1) f.1)) (ὁ (Ô (by positivity) (k s j).2) f.2)
 have L:∀ s,Ἄ (P s) 1:=λ s↦by simpa only[P,S s,ĸ] using ἥ λ j (_:j∈Þ)↦(𝖙 ((Ὤ (ὁ (Ô (Ŗ q.le ĭ) (k s j).1)) (ὁ (Ô (Ŗ q.le ĭ) (k s j).2)) (ὅ _) (ὅ _)).mul_left (w s j))) λ _↦Ş _ _ _
 have y:∀ f,|P Å f-P Æ f|=i f*|R Å f-R Æ f|:=λ f↦by rw[O Å,O Æ,← õ,Ř,ģ (l f)]
 have 𝖏:ú (λ f↦i f*|R Å f-R Æ f|):=è (λ f↦Ô (l f) (ë _)) (λ f↦by rw[← y];exact (𝖚 (ş _ _)) (by rw[ģ (N Å f),ģ (N Æ f)])) ((𝖖 (L Å)).add (𝖖 (L Æ)))
 set x:=c*e^2;let I (d h:È):=∑ g,∑ m,w d g*w h m*ü (x*θ d g*θ h m)
 have F:∀ d h,Ἄ (λ f:ℕ×ℕ↦i f*(R d f*R h f)) (I d h):=λ d h↦by
  have p:∀ a:W,Ἄ (λ u↦Ἶ (c/2) u*a^u) (ü (-(c/2))*ü ((c/2)*a)):=λ a↦(𝖙 ((Ὡ ((c/2)*a)).mul_left (ü (-(c/2))))) λ u↦by unfold Ἶ;rw[ĥ (c/2) a u];ring
  have 𝖎:∀ g m,Ἄ (λ f:ℕ×ℕ↦i f*((1+e*θ d g)*(1+e*θ h m))^f.1*((1-e*θ d g)*(1-e*θ h m))^f.2) (ü (x*θ d g*θ h m)):=λ g m↦by
   set a:=(1+e*θ d g)*(1+e*θ h m);set b:=(1-e*θ d g)*(1-e*θ h m)
   have H:=Ὤ (λ u↦Ô (ὁ (by positivity) u) (ξ (Ô (k d g).1 (k h m).1) u)) (λ v↦Ô (ὁ (by positivity) v) (ξ (Ô (k d g).2 (k h m).2) v)) (p a) (p b)
   rw[show (ü (-(c/2))*ü ((c/2)*a))*(ü (-(c/2))*ü ((c/2)*b))=ü (x*θ d g*θ h m) by rw[← ϐ,← ϐ,← ϐ];congr 1;simp only[a,b,x];ring] at H
   exact (𝖙 H) λ f↦by simp only[i];ring
  exact (𝖙 (ἥ λ g _↦ἥ λ m _↦(𝖎 g m).mul_left (w d g*w h m))) λ f↦by simp only[R];rw[sum_mul_sum,ø];refine Û rfl λ g _↦?_;rw[ø];exact Û rfl λ m _↦by rw[ĥ (1+e*θ d g),ĥ (1-e*θ d g)];ring
 have h3:Ἄ (λ f:ℕ×ℕ↦i f*(R Å f-R Æ f)^2) (I Å Å-2*I Å Æ+I Æ Æ):=(𝖙 (((F Å Å).sub ((F Å Æ).mul_left 2)).add (F Æ Æ))) λ _↦by ring
 let M (s:È) (r:ℕ):=∑ j,w s j*(θ s j)^r
 have E:∀ d h,Ἄ (λ r:ℕ↦(x^r/((𝖗 r):W))*(M d r*M h r)) (I d h):=λ d h↦(𝖙 (ἥ λ g _↦ἥ λ m _↦(Ὡ (x*θ d g*θ h m)).mul_left (w d g*w h m))) λ r↦by simp only[M];rw[sum_mul_sum,ø];refine Û rfl λ g _↦?_;rw[ø];exact Û rfl λ m _↦by rw[ĥ (x*θ d g),ĥ x];ring
 have K:∀ s r,|M s r| ≤ 1:=λ s r↦(Ϸ _ _).trans ((𝖚 (Ĝ λ j _↦by rw[Ř,ģ (G s j),š];nlinarith[G s j,Ϭ (ë (θ s j)) (Q s j) (n:=r)])) (S s))
 have z:I Å Å-2*I Å Æ+I Æ Æ ≤ (1/4:W)^D*ü (4*x):=by
  rw[show (1/4:W)^D=4*(1/4:W)^(D+1) by rw[č];ring]
  have h6:Ἄ (λ r:ℕ↦(x^r/((𝖗 r):W))*(M Å r-M Æ r)^2) (I Å Å-2*I Å Æ+I Æ Æ):=(𝖙 (((E Å Å).sub ((E Å Æ).mul_left 2)).add (E Æ Æ))) λ _↦by ring
  refine hasSum_le (λ r↦?_) h6 ((Ὡ (4*x)).mul_left (4*(1/4:W)^(D+1)))
  by_cases 𝖌:r ≤ D
  · dsimp[M];rw[ἳ.mpr (h9 r 𝖌),zero_pow two_ne_zero,Ŏ];positivity
  · have Y:(M Å r-M Æ r)^2 ≤ 4:=by have:|M Å r-M Æ r| ≤ 2:=(ş _ _).trans (by linarith[K Å r,K Æ r]);rw[← ų];nlinarith[ë (M Å r-M Æ r)]
    have hp:(1/4:W)^r ≤ (1/4:W)^(D+1):=Ἦ (by norm_num) (by norm_num) (by omega)
    have V:x^r=(1/4:W)^r*(4*x)^r:=by rw[ĥ (4:W),← Ş,← ĥ];norm_num
    refine (Ñ Y (by positivity)).trans ?_;rw[V];exact (show (1/4:W)^r*(4*x)^r/((𝖗 r):W)*4=4*(1/4:W)^r*((4*x)^r/((𝖗 r):W)) by ring).trans_le (ě (by linarith) (by positivity))
 have U:ü (1/2) ≤ 2:=(𝖚 (Ϥ.mpr Ᾱ.le)) (exp_log Š)
 have A:I Å Å-2*I Å Æ+I Æ Æ ≤ ((1/2:W)^(D/2))^2:=
  z.trans ((Ñ ((Ϥ.mpr (show 4*x ≤ (D:W)*(1/2) by dsimp[x];linarith[hd])).trans (by rw[exp_nat_mul];exact Α (ϕ _).le U D)) (by positivity)).trans ((show (1/4:W)^D*(2:W)^D=(1/2:W)^D by rw[← ĥ];norm_num).trans_le (by rw[← Ŭ,ŋ (D/2) 2];exact Ἦ (by norm_num) (by norm_num) (Nat.mul_div_le D 2))))
 set t:=∑' f,i f*|R Å f-R Æ f|
 have 𝖍:0 ≤ (I Å Å-2*I Å Æ+I Æ Æ)-2*t*t+t^2*1:=by
  rw[← ((h3.sub (𝖏.hasSum.mul_left (2*t))).add (o.mul_left (t^2))).tsum_eq]
  exact tsum_nonneg λ f↦by rw[show i f*(R Å f-R Æ f)^2-2*t*(i f*|R Å f-R Æ f|)+t^2*i f=i f*(|R Å f-R Æ f|-t)^2 by rw[← ų (R Å f-R Æ f)];ring];exact Ô (l f) (ĵ _)
 rw[Ἢ y];change t ≤ _;have T:0 ≤ t:=tsum_nonneg λ f↦Ô (l f) (ë _);nlinarith[T,show (0:W) ≤ (1/2:W)^(D/2) by positivity]
lemma ᾴ {L:ℕ} {J:Type} [Ý J] (p f:J → W) (e:∑ j,p j=1) (h:∑ j,p j*f j=0):∑ α:Ç L → J,(∏ k,p (α k))*(∑ k,f (α k))^2=(L:W)*∑ j,p j*(f j)^2:=by
 simp_rw[show ∀ α:Ç L → J,(∏ k,p (α k))*(∑ k,f (α k))^2=∑ a,∑ l,(∏ k,p (α k))*(f (α a)*f (α l)) from λ α↦by rw[sq,sum_mul_sum,ø];exact Û rfl λ _ _↦ø ..]
 rw[Ű];simp_rw[Ű (s:=Þ (α:=Ç L → J))]
 have i:∀ a l:Ç L,∑ α:Ç L → J,(∏ k,p (α k))*(f (α a)*f (α l))=if a=l then ∑ j,p j*(f j)^2 else 0:=λ a l↦by
  by_cases b:a=l
  · subst b;simp only[↓Ù];let g (k:Ç L) (j:J):=if k=a then p j*(f j)^2 else p j
    simp_rw[show ∀ α:Ç L → J,(∏ k,p (α k))*(f (α a)*f (α a))=∏ k,g k (α k) from λ α↦by rw[← å Þ (λ k↦p (α k)) (Ĵ a),← å Þ (λ k↦g k (α k)) (Ĵ a),Ż rfl λ k c↦Ċ (ϭ c)];simp only[g,↓Ù];ring]
    rw[← Γ,← å Þ _ (Ĵ a),prod_eq_one λ k c↦by simp only[g,Ċ (ϭ c),e],ĸ];simp[g]
  · simp only[Ċ b];let g (k:Ç L) (j:J):=if k=a then p j*f j else if k=l then p j*f j else p j
    simp_rw[show ∀ α:Ç L → J,(∏ k,p (α k))*(f (α a)*f (α l))=∏ k,g k (α k) from λ α↦by
     have d:l∈Þ.erase a:=mem_erase.mpr ⟨Ě b,Ĵ l⟩
     rw[← å Þ (λ k↦p (α k)) (Ĵ a),← å _ (λ k↦p (α k)) d,← å Þ (λ k↦g k (α k)) (Ĵ a),← å _ (λ k↦g k (α k)) d,Ż rfl λ k c↦(show g k (α k)=p (α k) by simp only[g,Ċ (ϭ (mem_of_mem_erase c)),Ċ (ϭ c)]).symm];simp only[g,↓Ù,Ċ (Ě b)];ring]
    rw[← Γ];exact ğ (Ĵ a) (by simp[g,h])
 simp_rw[i];simp
def Ὧ {L n:ℕ} {J:Type} [Ý J] (w θ:J → W) (c γ:Ç L → W) (a:W) (h:(Ç n → Ὃ L) → W):W:=
 ∑ α:Ç L → J,(∏ k,w (α k))*∑ f:Ç n → Ὃ L,(∏ i,Ὑ c γ (λ k↦θ (α k)) (f i))*|h f-(a*∑ k,|θ (α k)|)|
set_option maxHeartbeats 400000 in
lemma ᾒ {L n D:ℕ} {J:Type} [Ý J] [ñ J] (hL:1 ≤ L) (hn:16 ≤ n) (w θ:È → J → W) (R:∀ s j,0 ≤ w s j) (Q:∀ s,∑ j,w s j=1) (Y:∀ s j,|θ s j| ≤ 1) (jf:∀ r ≤ D,∑ j,w Å j*(θ Å j)^r=∑ j,w Æ j*(θ Æ j)^r) (g:W) (hg0:0 < g) (jg:g ≤ (∑ j,w Å j*|θ Å j|)-(∑ j,w Æ j*|θ Æ j|)) (j5:128 ≤ (L:W)*g^2) (k3:4*(L:W) ≤ (2:W)^(D/2)) (c γ:Ç L → W) (𝖌:∀ k,0 < c k) (jh:∑ k,c k ≤ 1) (hj:∀ k,0 ≤ γ k) (𝖐:∀ k,2*γ k ≤ c k) (ji:∀ k,8*(n:W)*(γ k)^2/c k ≤ (D:W)/8) (B:W) (j6:0 < B) (h:(Ç n → Ὃ L) → W):(1/16:W)*(B*(L:W)*g) ≤ (1/2:W)*Ὧ (w Æ) (θ Æ) c γ B h+(1/2:W)*Ὧ (w Å) (θ Å) c γ B h:=by
 have j7:(0:W) < L:=by exact_mod_cast (by omega:0 < L)
 have hn0:(0:W) < n:=by exact_mod_cast (by omega:0 < n)
 let q (s:È) (α:Ç L → J):=Ὑ c γ (λ k↦θ s (α k))
 have jj:∀ s α x,0 ≤ q s α x:=λ s α↦Ὠ jh hj 𝖐 (λ k↦Y s (α k))
 have j8:∀ s α,∑ x,q s α x=1:=λ s α↦Ὕ _ _ _
 have jk:∀ s,∑ α:Ç L → J,∏ k,w s (α k)=1:=λ s↦by rw[← Γ];simp[Q s]
 have ht:∀ s α,∑ f:Ç n → Ὃ L,∏ i,q s α (f i)=1:=λ s α↦by rw[← Γ];simp[j8 s α]
 let t (s:È) (G:(Ç L → J) → W):=∑ α:Ç L → J,(∏ k,w s (α k))*G α
 let K (s:È) (F:(Ç L → J) → (Ç n → Ὃ L) → W):=t s λ α↦∑ f:Ç n → Ὃ L,(∏ i,q s α (f i))*F α f
 let μ (s:È):=∑ j,w s j*|θ s j|;let T (s:È) (α:Ç L → J):=B*∑ k,|θ s (α k)|
 let d:=B*((L:W)*μ Æ+(L:W)*g/4);let e:=B*((L:W)*μ Å-(L:W)*g/4);let j9:=(d+e)/2;let Δ:=(e-d)/2
 have hy:B*(L:W)*g/4 ≤ Δ:=by
  have S:(L:W)*g/2 ≤ (L:W)*(μ Å-μ Æ)-(L:W)*g/2:=by nlinarith[jg,j7]
  have h2:e-d=B*((L:W)*(μ Å-μ Æ)-(L:W)*g/2):=by simp only[d,e];ring
  dsimp[Δ];nlinarith[S,h2,j6]
 have jn:0 < Δ:=ű (by positivity) hy
 let φ (f:Ç n → Ὃ L):W:=if j9 ≤ h f then 1 else 0
 let l (s:È):=K s λ _ f↦φ f;let E (s:È):=Ὧ (w s) (θ s) c γ B h
 have h8:∀ (s:È) (P:(Ç L → J) → Prop),(∀ α,P α → (L:W)*g/4 < |(∑ k,|θ s (α k)|)-(L:W)*μ s|) → t s (λ α↦if P α then 1 else 0) ≤ 1/8:=λ s P hP↦by
  have O:∑ j,w s j*(|θ s j|-μ s)=0:=by simp_rw[õ];rw[Β,← ŉ,Q s,İ,ł]
  have jo:0 ≤ μ s:=Ķ λ j _↦Ô (R s j) (ë _)
  have jp:μ s ≤ 1:=(𝖚 (Ĝ λ j _↦Ñ (Y s j) (R s j))) (by simp[Q s])
  have hv1:∑ j,w s j*(|θ s j|-μ s)^2 ≤ 1:=(Ĝ λ j _↦(𝖚 (Ñ (show (|θ s j|-μ s)^2 ≤ 1 by nlinarith[Y s j,ë (θ s j),jo,jp]) (R s j))) (ĸ _)).trans_eq (Q s)
  have jq:t s (λ α↦(∑ k,(|θ s (α k)|-μ s))^2) ≤ L:=by dsimp[t];rw[ᾴ (w s) _ (Q s) O];nlinarith
  have S:((L:W)*g/4)^2*t s (λ α↦if P α then 1 else 0) ≤ L:=by
   dsimp[t];rw[ø];refine (Ĝ λ α _↦?_).trans jq
   rw[show ((L:W)*g/4)^2*((∏ k,w s (α k))*(if P α then 1 else 0))=(∏ k,w s (α k))*((if P α then 1 else 0)*((L:W)*g/4)^2) by ring]
   refine Ñ ?_ (Μ λ k _↦R s (α k));dsimp;split_ifs with hp
   · rw[İ,show ∑ k,(|θ s (α k)|-μ s)=(∑ k,|θ s (α k)|)-(L:W)*μ s by rw[Β,ώ,ζ,η,ϙ],← ų ((∑ k,|θ s (α k)|)-(L:W)*μ s)];exact Α (by positivity) (hP α hp).le 2
   · rw[ū];exact ĵ _
  exact ἧ (by nlinarith[j5,j7]) (by positivity:0 < ((L:W)*g/4)^2)
 let he:=t Æ λ α↦if d < T Æ α then 1 else 0
 let hi:=t Å λ α↦if T Å α < e then 1 else 0
 have jr:he ≤ 1/8:=h8 Æ _ λ α ha↦ű (by linarith[Ἥ ha j6.le]) (Η _)
 have js:hi ≤ 1/8:=h8 Å _ λ α ha↦ű (by linarith[Ἥ ha j6.le]) (Ϣ _)
 have A:∀ (s:È) (ψ:(Ç n → Ὃ L) → W) (P:(Ç L → J) → Prop),(∀ α f,Δ*(ψ f-if P α then 1 else 0) ≤ |h f-T s α|) → Δ*(K s (λ _ f↦ψ f)-t s (λ α↦if P α then 1 else 0)) ≤ E s:=λ s ψ P hpt↦by
  have 𝖍:t s (λ α↦if P α then 1 else 0)=K s (λ α _↦if P α then 1 else 0):=Û rfl λ α _↦by dsimp;rw[← ŉ,ht s α,İ]
  rw[𝖍];dsimp[K,t,E,Ὧ];rw[← Β,ø];refine (ó (Û rfl λ α _↦by rw[← õ,← Ş,ŋ Δ,Ş,← Β,ø];congr 1;exact Û rfl λ _ _↦by ring)).trans (Ĝ λ α _↦Ñ (Ĝ λ f _↦Ñ (hpt α f) (Μ λ i _↦jj s α (f i))) (Μ λ k _↦R s (α k)))
 have k4:Δ*(l Æ-he) ≤ E Æ:=A Æ φ (λ α↦d < T Æ α) λ α f↦by
  dsimp[φ];by_cases 𝖍:d < T Æ α <;> simp only[𝖍,↓Ù,ſ] <;> split_ifs with hf <;> try simp
  · nlinarith[ë (h f-T Æ α)]
  · exact (show Δ ≤ h f-T Æ α by dsimp[Δ,j9] at hf ⊢;linarith).trans (Η _)
 have k5:Δ*(1-l Å-hi) ≤ E Å:=by
  have h1l:1-l Å=K Å (λ _ f↦1-φ f):=by
   have S:(1:W)=K Å (λ _ _↦1):=by simp[K,t,ht Å,jk Å]
   conv_lhs=>rw[S]
   dsimp[l,K,t];rw[← Β];exact Û rfl λ α _↦by rw[← õ,← Β];congr 1;exact Û rfl λ _ _↦by ring
  rw[h1l];exact A Å (λ f↦1-φ f) (λ α↦T Å α < e) λ α f↦by
   dsimp[φ];by_cases 𝖍:T Å α < e <;> simp only[𝖍,↓Ù,ſ] <;> split_ifs with hf <;> try simp
   · nlinarith[ë (h f-T Å α)]
   · exact (show Δ ≤ T Å α-h f by dsimp[Δ,j9] at hf ⊢;linarith).trans (by rw[ϑ];exact Η _)
 have k6:l Å-l Æ ≤ 1/7:=by
  let Λ:W:=2*(n:W);let ψ (C:Ὃ L → ℕ):W:=let m:=∑ x,C x;if a:n ≤ m then (1/((ὀ m C).card:W))*∑ g∈ὀ m C,φ (λ i↦g (ἐ a i)) else 0
  have H:∀ C,0 ≤ ψ C ∧ ψ C ≤ 1:=λ C↦by
   dsimp[ψ];split_ifs with a
   · set m:=∑ x,C x;have k7:(0:W) < (ὀ m C).card:=by exact_mod_cast ὔ (C:=C) (m:=m) rfl
     refine⟨Ô (by positivity) (Ķ λ _ _↦by dsimp[φ];split_ifs <;> norm_num),?_⟩
     rw[ļ,ŭ k7,ĸ];exact (𝖚 (Ĝ λ g _↦show φ (λ i↦g (ἐ a i)) ≤ 1 by dsimp[φ];split_ifs <;> norm_num)) (by simp[m])
   · norm_num
  let pN:=Ἶ (Λ*(1-∑ k,c k))
  let V (s:È) (k:Ç L) (j:J):=(2*(n:W)*c k)/2*(1+(2*γ k/c k)*θ s j)
  let U (s:È) (k:Ç L) (j:J):=(2*(n:W)*c k)/2*(1-(2*γ k/c k)*θ s j)
  let M (s:È) (k:Ç L) (N:ℕ×ℕ):=∑ j,w s j*Ἶ (V s k j) N.1*Ἶ (U s k j) N.2
  let b (s:È) (C:Ὃ L → ℕ):=t s λ α↦∏ x:Ὃ L,Ἶ (Λ*q s α x) (C x)
  have jt:∀ s k j,Λ*(c k/2+γ k*θ s j)=V s k j:=λ s k j↦by simp only[Λ,V];field_simp[(𝖌 k).ne']
  have ju:∀ s k j,Λ*(c k/2-γ k*θ s j)=U s k j:=λ s k j↦by simp only[Λ,U];field_simp[(𝖌 k).ne']
  have j2:∀ s k j,0 ≤ V s k j:=λ s k j↦by rw[← jt];exact Ô (by positivity) (by nlinarith[(ħ.mp (Y s j)).1,hj k,𝖐 k])
  have j3:∀ s k j,0 ≤ U s k j:=λ s k j↦by rw[← ju];exact Ô (by positivity) (by nlinarith[(ħ.mp (Y s j)).2,hj k,𝖐 k])
  have hk:∀ u,0 ≤ pN u:=ὁ (Ô (by positivity) (by linarith))
  have 𝖎:∀ s k N,0 ≤ M s k N:=λ s k N↦Ķ λ j _↦Ô (Ô (R s j) (ὁ (j2 s k j) N.1)) (ὁ (j3 s k j) N.2)
  have hv:∀ s k,Ἄ (M s k) 1:=λ s k↦by simpa[M,Q s] using ἥ λ j (_:j∈Þ)↦(𝖙 ((Ὤ (ὁ (j2 s k j)) (ὁ (j3 s k j)) (ὅ _) (ὅ _)).mul_left (w s j))) λ _↦Ş _ _ _
  let 𝖏:(Ὃ L → ℕ) ≃ ℕ×(Ç L → ℕ×ℕ):=⟨λ C↦(C none,λ k↦(C (some (k,Æ)),C (some (k,Å)))),λ p↦λ | none=>p.1 | some (k,b)=>if b then (p.2 k).2 else (p.2 k).1,λ C↦by funext x;rcases x with _ | ⟨k,_ | _⟩ <;> rfl,λ ⟨_,_⟩↦ἲ rfl (funext λ _↦ἲ rfl rfl)⟩
  have jd:∀ s C,b s C=pN (𝖏 C).1*∏ k,M s k ((𝖏 C).2 k):=λ s C↦by
   simp only[b,t,pN,M,𝖏,Ϯ]
   simp_rw[show ∀ α:Ç L → J,(∏ k,w s (α k))*∏ x:Ὃ L,Ἶ (Λ*q s α x) (C x)=Ἶ (Λ*(1-∑ k,c k)) (C none)*∏ k,(w s (α k)*Ἶ (V s k (α k)) (C (some (k,Æ)))*Ἶ (U s k (α k)) (C (some (k,Å)))) from λ α↦by rw[ἵ,ἶ];simp only[ἷ,q,Ὑ,jt,ju];rw[← Ş,ŋ (∏ k,w s (α k)),Ş,← ϯ];congr 1;exact Ż rfl λ _ _↦by ring,← ø]
   congr 1;exact (Γ (λ (k:Ç L) (j:J)↦w s j*Ἶ (V s k j) (C (some (k,Æ)))*Ἶ (U s k j) (C (some (k,Å))))).symm
  have o:∀ s,Ἄ (b s) 1:=λ s↦by
   rw[← Ἤ 𝖏.symm]
   have k9:Ἄ (λ y:Ç L → ℕ×ℕ↦∏ k,M s k (y k)) 1:=by simpa using ὦ (𝖎 s) (hv s)
   have O:=Ὤ hk (λ y↦Μ λ k _↦𝖎 s k (y k)) (ὅ _) k9;rw[ĸ] at O
   exact (𝖙 O) λ z↦by simp only[ÿ,jd,Ἣ]
  have hl:∀ s C,0 ≤ b s C:=λ s C↦by rw[jd];exact Ô (hk _) (Μ λ k _↦𝖎 s k _)
  have v:∀ s,ú (λ C↦b s C*ψ C):=λ s↦è (λ C↦Ô (hl s C) (H C).1) (λ C↦by nlinarith[hl s C,(H C).2]) (𝖖 (o s))
  let tP:=∑' m:ℕ,if n ≤ m then Ἶ Λ m else 0
  have j4:∀ s,∑' C,b s C*ψ C=tP*l s:=λ s↦by
   rw[Ὦ (v s)]
   have jw:∀ m,∑ C∈ό (Ὃ L) m,b s C*ψ C=(if n ≤ m then Ἶ Λ m else 0)*l s:=λ m↦by
    by_cases a:n ≤ m
    · simp only[a,↓Ù]
      have kb:∀ C∈ό (Ὃ L) m,b s C*ψ C=t s λ α↦Ἶ Λ m*∑ g∈ὀ m C,(∏ i,q s α (g i))*φ (λ i↦g (ἐ a i)):=λ C hC↦by
       have hx:=ᾰ.mp hC;have kc:((ὀ m C).card:W)≠0:=by exact_mod_cast (ὔ hx).ne'
       have jx:ψ C=(1/((ὀ m C).card:W))*∑ g∈ὀ m C,φ (λ i↦g (ἐ a i)):=by
        dsimp[ψ];generalize hmx:∑ x,C x=m';rw[hx] at hmx;subst hmx;rw[dif_pos a]
       rw[jx];simp only[b,t,ŉ];refine Û rfl λ α _↦?_;rw[ᾡ (j8 s α) hx]
       refine (show (∏ k,w s (α k))*(Ἶ Λ m*((ὀ m C).card:W)*∏ x,(q s α x)^(C x))*((1/((ὀ m C).card:W))*∑ g∈ὀ m C,φ (λ i↦g (ἐ a i)))=(∏ k,w s (α k))*(Ἶ Λ m*∑ g∈ὀ m C,(∏ x,(q s α x)^(C x))*φ (λ i↦g (ἐ a i))) by rw[← ø];field_simp[kc]).trans ?_
       congr 2;exact Û rfl λ g hg↦by rw[ᾑ hg]
      rw[Û rfl kb];dsimp[l,K,t];rw[Ű,ø];exact Û rfl λ α _↦by rw[← ø,← ø,ά,ὴ a (j8 s α)];ring
    · simp only[a,↓Ù,ū];exact Ē λ C hC↦by rw[show ψ C=0 by simp only[ψ,ᾰ.mp hC,a,↓reduceDIte],Ŏ]
   simp_rw[jw,tsum_mul_right];rfl
  have jy:ú (λ C↦|b Å C-b Æ C|):=è (λ _↦ë _) (λ C↦(𝖚 (ş _ _)) (by rw[ģ (hl Å C),ģ (hl Æ C)])) ((𝖖 (o Å)).add (𝖖 (o Æ)))
  have jz:tP*(l Å-l Æ) ≤ (1/2:W)*∑' C,|b Å C-b Æ C|:=by
   have S:ú (λ C↦(b Å C-b Æ C)*ψ C):=((v Å).sub (v Æ)).congr λ _↦by ring
   have h2:ú (λ C↦(1/2:W)*(b Å C-b Æ C)):=((𝖖 (o Å)).sub (𝖖 (o Æ))).mul_left (1/2)
   have hz:∑' C,(1/2:W)*(b Å C-b Æ C)=0:=by rw[ἱ,((o Å).sub (o Æ)).tsum_eq];ring
   rw[õ,← j4 Å,← j4 Æ,← (v Å).tsum_sub (v Æ),show (∑' C,(b Å C*ψ C-b Æ C*ψ C))=∑' C,((b Å C-b Æ C)*ψ C-(1/2:W)*(b Å C-b Æ C)) by rw[S.tsum_sub h2,hz,ſ];exact Ἢ λ _↦by ring,← ἱ]
   exact (S.sub h2).tsum_le_tsum (λ C↦by
    have hh:|ψ C-1/2| ≤ 1/2:=ħ.mpr ⟨by linarith[(H C).1],by linarith[(H C).2]⟩
    exact (show (b Å C-b Æ C)*ψ C-(1/2:W)*(b Å C-b Æ C)=(b Å C-b Æ C)*(ψ C-1/2) by ring).trans_le (((𝖚 (Η _)) (Ř _ _)).trans (by nlinarith[ë (b Å C-b Æ C)]))) (jy.mul_left (1/2))
  have kd:(∑' C,|b Å C-b Æ C|) ≤ 1/4:=by
   obtain⟨kf,kg⟩:=ὗ (𝖎 Æ) (𝖎 Å) (hv Æ) (hv Å)
   rw[show (∑' C,|b Å C-b Æ C|)=∑' y:Ç L → ℕ×ℕ,|∏ k,M Å k (y k)-∏ k,M Æ k (y k)| by rw[← ἦ 𝖏.symm];have O:=Ὤ hk (λ _↦ë _) (ὅ _) kf.hasSum;rw[İ] at O;rw[← O.tsum_eq];exact Ἢ λ z↦by simp only[jd,Ἣ];rw[← õ,Ř,ģ (hk z.1)]]
   exact kg.trans ((𝖚 (Ĝ (g:=λ _↦1/(4*(L:W))) λ k _↦(Ὗ w θ R Q Y jf (by have:=𝖌 k;positivity) (Ŗ (by linarith[hj k]) (𝖌 k).le) ((ϫ (𝖌 k)).mpr (𝖐 k)) (by rw[show (2*(n:W)*c k)*(2*γ k/c k)^2=8*(n:W)*(γ k)^2/c k by field_simp[(𝖌 k).ne'];ring];exact ji k)).trans (by rw[show (1/2:W)^(D/2)=1/(2:W)^(D/2) by rw[ļ,Ἧ,ļ]];exact Ő (by positivity) k3))) (by simp;field_simp[j7.ne']))
  by_cases hp:0 ≤ l Å-l Æ
  · have:(7/8:W)*(l Å-l Æ) ≤ 1/8:=(ě (ὧ hn) hp).trans (jz.trans (by linarith[kd]));linarith
  · linarith
 have h3:Δ*(17/28:W) ≤ E Æ+E Å:=(Ñ (by linarith[jr,js,k6]) jn.le).trans ((show Δ*(1-he-hi-(l Å-l Æ))=Δ*(l Æ-he)+Δ*(1-l Å-hi) by ring).trans_le (ŗ k4 k5))
 change (1/16:W)*(B*(L:W)*g) ≤ (1/2:W)*E Æ+(1/2:W)*E Å;nlinarith[show 0 < B*(L:W)*g by positivity]
lemma ώ {p:W} (K:1 ≤ p) {N:W} {d n m L c:ℕ} (g:0 < d) (𝖐:16 ≤ n) (F:1 ≤ L) (e:1 ≤ c) (h4Lp:4*(L:W) ≤ (2:W)^(2*c)) (hc:128 ≤ (L:W)*(1/(48*(c:W)))^2) (ho:((16:W)^p)^L*((4*c+1:ℕ):W) ≤ 4*(n:W)) (E:N*ä n ≤ Ã ((L:W)*((4*c+1:ℕ):W)/(n:W))*(1/(48*(c:W)))) {b:W} (hb:0 < b):Â ((N/(256*(4:W)^p))*b*ä n) ≤ ć d n m p b:=by
 have H:0 < p:=by linarith
 have U:(0:W) < n:=by exact_mod_cast (ű (by norm_num) 𝖐)
 have T:(0:W) < L:=by exact_mod_cast (ű Ἱ F)
 have hk0:(0:W) < c:=by exact_mod_cast (ű Ἱ e)
 let D:=4*c+1;have hy:(0:W) < D:=by exact_mod_cast (show 0 < D by omega)
 let κ:=ᾅ d g p;have 𝖏:κ≠⊤:=ne_top_of_le_ne_top Ε (ὲ d g p H)
 let u:=𝖜 κ;have j:0 < u:=toReal_pos (Ά d g p H).ne' 𝖏;have 𝖎:Â u=κ:=Ϧ 𝖏
 let B:=b/u;have G:0 < B:=Κ hb j;let q:=Ὣ p L;have v:∀ k,0 < q k:=ᾲ p L;have w:∑ k,q k ≤ 1:=(ᾗ K L).trans (by norm_num)
 let r (k:Ç L):=Ã (q k*(D:W)/(64*(n:W)));have l:∀ k,0 ≤ r k:=λ _↦Č _
 have V:∀ k,(r k)^2=q k*(D:W)/(64*(n:W)):=λ k↦Ĩ (by have:=v k;positivity)
 have hq:∀ k,8*(n:W)*(r k)^2/q k ≤ (D:W)/8:=λ k↦by rw[V k];apply ó;field_simp[(v k).ne',U.ne'];ring
 have o:∀ k,2*r k ≤ q k:=λ k↦by
  have hz:(1:W) ≤ (16:W)^p:=one_le_rpow (by norm_num) H.le;have 𝖍:(0:W) < (16:W)^p:=by linarith
  have j0:((16:W)^p)^k.1*(D:W) ≤ 4*n:=(ě (ĝ hz (Ŋ k.isLt)) hy.le).trans ho
  have hr:((16:W)^p)^k.1*(((16:W)^p)⁻¹)^k.1=1:=by rw[← ĥ,mul_inv_cancel₀ 𝖍.ne',ċ]
  have hs:(D:W) ≤ 16*n*q k:=ἧ (by rw[show ((16:W)^p)^k.1*(16*n*q k)=4*n by dsimp[q,Ὣ];linear_combination 4*(n:W)*hr];exact j0) (pow_pos 𝖍 k.1)
  have hsq:(2*r k)^2 ≤ (q k)^2:=by have ht:(D:W)/(16*(n:W)) ≤ q k:=(ϒ (by positivity)).mpr (by linarith[hs]);rw[ĥ,V k,show (2:W)^2*(q k*(D:W)/(64*n))=q k*((D:W)/(16*n)) by ring,sq];exact Ñ ht (v k).le
  nlinarith[l k,v k]
 let y:=(b/(16*(4:W)^p))*Ã ((D:W)/((L:W)*(n:W)));have j1:(0:W) < (4:W)^p:=Ŝ (by norm_num) p;have Y:0 < y:=by dsimp[y];positivity
 have hv:∀ k,u*(r k*(ή p B L k/4)^p)=y:=λ k↦by
  have R:=ὂ (p:=p) G F k;refine (sq_eq_sq₀ (Ô j.le (Ô (l k) (ê (Ŗ R.le (by norm_num)) p))) Y.le).mp ?_
  have g:((ή p B L k/4)^p)^2=(ή p B L k)^(2*p)/((4:W)^p)^2:=by rw[div_rpow R.le (by norm_num),ϖ,← ź ((ή p B L k)^p) 2,← Ņ R.le];congr 2;push_cast;ring
  rw[ĥ,ĥ,V k,g,show u^2*(q k*(D:W)/(64*(n:W))*((ή p B L k)^(2*p)/((4:W)^p)^2))=u^2*(q k*(ή p B L k)^(2*p))*((D:W)/(64*n*((4:W)^p)^2)) by ring,Ὅ K G F k]
  dsimp[B,y];rw[ĥ,Ĩ (by positivity)];field_simp[j.ne',j1.ne',T.ne',U.ne'];ring
 let 𝖌 (θ:Ç L → W) (J:∀ k,|θ k| ≤ 1):ϟ W:=⟨Ὢ (Ὑ q r θ) (ὓ p B L),Ᾰ _ _ (Ὠ w l o J) (Ὕ _ _ _)⟩
 let Q (θ:Ç L → W) (J:∀ k,|θ k| ≤ 1):{μ:ϟ (Í d) // ἔ p μ ≤ Â b}:=⟨ᾕ d g (𝖌 θ J),by
  rw[ᾀ d g p H (𝖌 θ J)]
  have j2:(Â (B^2))^(1/2:W)=Â B:=by rw[ϓ (ĵ B) (by norm_num),← ź B 2,← Ņ G.le];norm_num
  exact (𝖚 (Ñ (ϱ (ᾤ K G F r θ l o J) (by norm_num)) zero_le)) (by change κ*(Â (B^2))^(1/2:W)=Â b;rw[j2,← 𝖎,← į j.le];dsimp[B];rw[mul_div_cancel₀ b j.ne'])⟩
 let M:=Q 0 (λ _↦by simp)
 let z (a:È×(Ç L → Ç (4*c))):=Q (λ k↦ὃ c a.1 (a.2 k)) (λ k↦ὢ c a.1 (a.2 k))
 let A (a:È×(Ç L → Ç (4*c))):W:=(1/2:W)*∏ k,Ὀ c a.1 (a.2 k)
 have P:∀ a,0 ≤ A a:=λ ⟨s,α⟩↦Ô (by norm_num) (Μ λ k _↦ὤ c e s (α k))
 have j3:∑ a:È×(Ç L → Ç (4*c)),A a=1:=by rw[ś];simp_rw[λ s↦show ∑ α:Ç L → Ç (4*c),A (s,α)=1/2 by dsimp[A];rw[← ø,← Γ];simp[ᾆ c e s]];rw[Ϗ];norm_num
 let t (s:È) (α:Ç L → Ç (4*c)):=Ὑ q r (λ k↦ὃ c s (α k))
 let ů (s:È) (α:Ç L → Ç (4*c)):=y*∑ k,|ὃ c s (α k)|
 have j5:∀ s α,(𝖜 (æ p (z (s,α)).1 M.1))=ů s α:=λ s α↦by
  dsimp[z,M,Q,ů];rw[ᾥ d g p H]
  change (𝖜 (κ*É p (Ὢ (t s α) (ὓ p B L)) (Ὢ (Ὑ q r 0) (ὓ p B L))))=_
  rw[ᾱ K G F q r _ w l o (λ k↦ὢ c s (α k)),← 𝖎,← į j.le,Ϛ (Ô j.le (Ķ λ k _↦Ô (Ô (ë _) (l k)) (ê (Ŗ (ὂ G F k).le (by norm_num)) p))),ø,ø]
  exact Û rfl λ k _↦by linear_combination |ὃ c s (α k)| *hv k
 refine ᾢ M z A P j3 _ λ S hS↦?_
 let h (f:Ç n → Ὃ L):=S (λ i↦ὸ d g (ὓ p B L (f i)))
 have j6:∀ s α,∫⁻ x,Â |S x-(𝖜 (æ p (z (s,α)).1 M.1))| ∂ç (λ _:Ç n↦((z (s,α)).1:Õ (Í d)))=Â (∑ f:Ç n → Ὃ L,(∏ i,t s α (f i))*|h f-ů s α|):=λ s α↦by
  have O:∀ x,0 ≤ t s α x:=Ὠ w l o (λ k↦ὢ c s (α k))
  have j7:((z (s,α)).1:Õ (Í d))=Ὢ (t s α) (ὸ d g∘ὓ p B L):=ᾧ _ _ (ὄ d g)
  have j8:ß (λ x:Ç n → Í d↦Â |S x-ů s α|):=Ἂ.comp (Á.comp (hS.sub Ó))
  rw[j5 s α,j7,ᾔ n _ _ O (Ὕ _ _ _) j8]
  simp_rw[λ f↦show Â (∏ i,t s α (f i))*Â |S (λ i↦(ὸ d g∘ὓ p B L) (f i))-ů s α|=Â ((∏ i,t s α (f i))*|h f-ů s α|) by rw[← į (Μ λ i _↦O (f i))];rfl]
  rw[← Ἃ λ f _↦Ô (Μ λ i _↦O (f i)) (ë _)]
 rw[Û rfl λ a _↦by rw[j6 a.1 a.2,← į (P a)],← Ἃ λ ⟨s,α⟩ _↦Ô (P (s,α)) (Ķ λ f _↦Ô (Μ λ i _↦Ὠ w l o (λ k↦ὢ c s (α k)) (f i)) (ë _))]
 apply Ļ;rw[ś,Ϗ,Ϟ]
 rw[show (∑ α,A (Æ,α)*∑ f,(∏ i,t Æ α (f i))*|h f-ů Æ α|)+(∑ α,A (Å,α)*∑ f,(∏ i,t Å α (f i))*|h f-ů Å α|)=(1/2:W)*Ὧ (Ὀ c Æ) (ὃ c Æ) q r y h+(1/2:W)*Ὧ (Ὀ c Å) (ὃ c Å) q r y h by congr 1 <;> (dsimp[A,Ὧ,t,ů];rw[ø];exact Û rfl λ _ _↦by ring)]
 have j9:=ᾒ F 𝖐 (Ὀ c) (ὃ c) (ὤ c e) (ᾆ c e) (ὢ c) (ᾐ c e) (1/(48*(c:W))) (by positivity) (Ὰ c e) hc (by rwa[show D/2=2*c by dsimp[D];omega]) q r v w l o hq y Y h
 have jb:Ã ((D:W)/((L:W)*n))*L=Ã ((L:W)*(D:W)/n):=by rw[show (L:W)*(D:W)/n=(L:W)^2*((D:W)/(L*n)) by field_simp[T.ne',U.ne'],Ł (ĵ _),Ų T.le];ring
 exact ((show (N/(256*(4:W)^p))*b*ä n=(b/(256*(4:W)^p))*(N*ä n) by ring).trans_le (Ñ E (by positivity))).trans ((show (b/(256*(4:W)^p))*(Ã ((L:W)*(D:W)/n)*(1/(48*c)))=(1/16:W)*(y*(L:W)*(1/(48*c))) by dsimp[y];rw[← jb];ring).trans_le j9)
lemma έ (p:W) (r:1 ≤ p):∃ c:W,0 < c ∧ ∃ t:ℕ,∀ d n m:ℕ,0 < d → 3 ≤ Ê n m → t ≤ Ê n m → ∀ b:W,0 < b → Â (c*b*ä (Ê n m)) ≤ ć d n m p b:=by
 rcases ὥ p r with ⟨y,x,t,q⟩
 have:(0:W) < (4:W)^p:=Ŝ (by norm_num) p
 refine⟨y/(256*(4:W)^p),by positivity,t,λ d n m u _ i b v↦?_⟩
 by_cases e:n ≤ m
 · rw[Θ e] at i ⊢;rcases q n i with ⟨L,w,l,s,j,k,f,g,a⟩;exact ώ r u l s j k f g a v
 · have h:m ≤ n:=le_of_not_ge e;rw[ż h] at i ⊢;rw[ᾣ d n m p b];rcases q m i with ⟨L,w,o,s,j,k,f,g,a⟩;exact ώ r u o s j k f g a v
end
end 𝖊
namespace 𝖋
open OMA.S_arxiv_2610_12740 MeasureTheory Finset Polynomial
open Real (sqrt log exp cos sin)
open ENNReal (ofReal)
open Set (Ioi Ioo Ico Iic Ioc indicator)
open Nat (choose factorial)
open scoped ENNReal BigOperators
noncomputable section
open ENNReal renaming toReal_nonneg→Ἂ,ofReal_lt_top→ἑ,toReal_sub_of_le→Ἡ,measurable_toReal→ὤ,toReal_mono→ι,add_lt_top→Ὴ,toReal_one→ῐ,top_rpow_of_pos→Ῐ,mul_lt_top→ΰ,toReal_prod→ῤ,toReal_zero→ῥ,one_lt_top→ⅇ,ofReal_toReal_le→ⅉ,rpow_one→ⅎ
open intervalIntegral renaming intervalIntegrable_rpow'→Ἃ,integral_of_le→Ἇ,integral_comp_sub_right→ή,integral_eq_sub_of_hasDerivAt→Ω
open _root_ renaming mul_div_assoc→Ἄ,le_min→Ἅ,le_max_right→ἒ,measurableSet_le→ἓ,le_total→ἔ,max_eq_left→ἕ,not_le→Ἐ,max_eq_right→Ἑ,zero_le_one→Ἒ,ne_of_gt→Ἓ,min_le_right→ἠ,bot_le→ἡ,max_le→ἢ,min_le_left→ἤ,measurableSet_Ioi→ἥ,measurableSet_lt→Ἠ,lt_of_le_of_lt→Ἣ,and_comm→Ἤ,sub_pos→Ἥ,abs_of_nonpos→Ἧ,measurableSet_Iic→ἱ,le_max_left→ἲ,measurable_pi_apply→ἴ,eq_or_lt_of_le→ἷ,measurable_pi_lambda→Ὁ,measurableSet_Ioc→Ὃ,measure_Ioo_lt_top→ὔ,measurableSet_Ico→ὕ,decide_eq_true_eq→ὖ,sub_add_cancel→Ὑ,measurableSet_Ioo→Ὗ,le_max_of_le_left→ὥ,measurable_of_countable→Ὦ,mul_le_of_le_one_right→Ὧ,intervalIntegrable_iff_integrableOn_Ioc_of_le→ύ,max→ᾂ,AddCircle→ᾃ,decide_eq_false_iff_not→ᾅ,fourierCoeff→ᾑ,le_add_of_nonneg_right→ᾗ,sub_nonpos→ᾤ,abs_lt→ᾳ,abs_div→ᾷ,le_add_of_nonneg_left→Ᾱ,sub_sub_cancel→Ὰ,le_or_gt→Ή,div_le_self→Ῑ,fourier→ῠ,measurable_to_countable'→Ύ,HasDerivAt→ℏ,one_le_two→ℐ,sub_add_sub_cancel→ℒ,abs_one→ℱ,zero_lt_two→ℽ,lt_div_iff₀→ℾ,one_le_pow₀→ℿ
open MeasureTheory renaming integrableOn_const→Ἆ,lintegral_prod→Ἕ,lintegral_indicator→Ἦ,integral_add→ἰ,measure_ne_top→Ἰ,MeasurePreserving→Ἳ,integral_const_mul→Ἶ,integral_sub→ὁ,ae_restrict_mem→Ὀ,lintegral_const_mul'→Ὂ,integrable_const→Ὄ,setLIntegral_mono_ae'→ὐ,lintegral_zero→ὑ,probReal_univ→ὒ,setIntegral_const→ὗ,integral_congr_ae→ὠ,integral_finsetSum→ὣ,setLIntegral_congr_fun→Ὡ,setIntegral_mono_on→Ὢ,lintegral_lintegral_swap→Ὣ,lintegral_mul_const'→Ὤ,integral_indicator→Ὥ,integral_integral_swap→ὴ,ofReal_integral_eq_lintegral_ofReal→ί,hasFiniteIntegral_iff_enorm→ὸ,enorm_integral_le_lintegral_enorm→ὺ,IntegrableOn→ὼ,Integrable→ώ,measure_mono→ᾆ,lintegral_withDensity_eq_lintegral_mul→ᾓ,withDensity_apply→ᾱ,setIntegral_mono_set→ῄ,prob_le_one→Ὶ,integral_const→ῦ,lintegral_indicator_const→Ῡ,integral_indicator_const→Ῥ,lintegral_indicator_one→ῷ,integral_map→Ὸ,prob_compl_eq_one_sub→ℌ,lintegral_union_le→ℓ,lintegral_mono_set→ℛ,integral_prod_mul→ℨ,ae_lt_top→K,integral_zero→Ⅎ,measure_empty→ℳ,measure_sdiff→ℴ,integral_prod→ℹ
open Filter.Eventually renaming of_forall→ἐ
open Real renaming volume_Ico→Ἔ,rpow_add→ἦ,rpow_neg→ὀ,volume_Ioo→ὃ,add_one_le_exp→Ὕ,enorm_eq_ofReal_abs→ὡ,volume_singleton→ὢ,rpow_le_one_of_one_le_of_nonpos→ό,cos_arccos→ᾒ,tendsto_log_atTop→ᾲ,sqrt_sq_eq_abs→Ᾰ,le_sqrt→ῂ,cos_neg→ῆ,rpow_add_one→ῇ,sqrt_eq_iff_mul_self_eq→ῒ,rpow_add'→ῗ,sqrt_one→ῡ,sqrt_le_left→Ὼ,pi_gt_three→ℊ,one_le_rpow→ℋ,sin_neg→ℭ
open Function renaming uncurry→ἣ
open MeasureTheory.Integrable renaming of_bound→ἧ
open Finset renaming mem_Icc→Ἢ,mem_powersetCard→ἳ,subset_univ→Ἲ,card_insert_of_notMem→ά,mem_powerset→ᾕ,powersetCard→ᾣ,Icc→ᾧ,prod_ite_mem→ᾴ,sum_mul_sq_le_sq_mul_sq→ᾶ,card_powersetCard→ΐ,sum_Icc_succ_top→Ί,sum_const_zero→Ῠ,sum_ite_eq→ῴ,sum_image→Ό,sum_div→ℍ,sum_union→ℬ,prod_insert→ⅅ,sum_filter→ⅈ
open Set renaming mem_Ioi→ἵ,mem_Iic→Ἱ,mem_preimage→Ἴ,Iic_subset_Iic→ὅ,mem_singleton_iff→Ὓ,inter_union_distrib_left→ὶ,indicator→ᾀ,Iic→ᾄ,Ioo→ᾇ,Ico→ᾠ,mem_inter_iff→ᾥ,Ioi_subset_Ioi→ᾦ,Ioo_subset_Ioo→Ά,Ioc_subset_Ioi_self→Ὲ,Ioc→ῧ,sdiff_eq_empty→Ώ,uIcc_of_le→ℜ,Icc→Å
open MeasureTheory.Measure renaming real_def→ἶ,volume_eq_prod→Ὅ,measurePreserving_neg→ὧ,restrict_congr_set→Ὠ,measurePreserving_swap→ὲ,pi_pi→ᾔ,restrict_apply→ᾰ,fst_apply→Ὺ,fst_prod→ῲ,snd_prod→ῳ,snd_apply→𝒜,restrict_apply_univ→𝒞
open _root_.MeasurableSet renaming singleton→Ἵ,empty→ℰ
open _root_.Nat renaming choose_pos→Ἷ,choose→ᾁ,min_le_right→ῑ,min_le_left→ῖ,lt_floor_add_one→ῶ,eq_zero_or_pos→ℇ,lt_succ_of_le→ℎ,div_le_self→ℑ
open MeasureTheory.StronglyMeasurable renaming measurable→ὂ,integral_prod_right→ὦ
open MeasurableNeg renaming measurable_neg→ὄ
open _root_.Measurable renaming lintegral_prod_right'→ὓ,lintegral_prod_left'→ὰ
open MeasurableSingletonClass renaming measurableSet_singleton→έ
open Or renaming inl→ᾐ,inr→ῃ
open Fin renaming castAdd→ᾖ,natAdd→ᾡ,prod_univ_add→Έ,val→ⅆ
open Polynomial renaming coeff_eq_zero_of_natDegree_lt→ᾢ,eval_eq_sum_range'→ℼ
open Complex renaming sin→ῢ,ofReal_add→𝒟
open _root_.Pi renaming sub_apply→ℯ
abbrev 𝒢 (h:ℕ):=Ç h → È
abbrev 𝓇 (h:ℕ):=Ç h → ℝ
abbrev 𝒿 (h:ℕ):=𝓇 h×𝓇 h
abbrev 𝔑 {α:Type*} [MeasurableSpace α] (h:ℕ) (P:Measure α):=ç λ _:Ç h↦P
abbrev 𝓋 {α:Type*} [MeasurableSpace α] (h:ℕ) (P Q:Measure α):=(𝔑 h P).prod (𝔑 h Q)
def 𝓙:ℕ → Polynomial W | 0=>1 | 1=>X | n+2=>2*X*𝓙 (n+1)-𝓙 n
lemma 𝖃 (n:ℕ) (θ:W):(𝓙 n).eval (Ġ θ)=Ġ ((n:W)*θ):=by
 induction n using Nat.strongRecOn with | ind n ih => match n with
 | 0 | 1 => simp[𝓙]
 | m+2 =>
  simp only[𝓙,eval_sub,eval_mul,eval_ofNat,eval_X,ih (m+1) (by omega),ih m (by omega)]
  have:=Real.cos_add (((m+1:ℕ):W)*θ) θ;have:=Real.cos_sub (((m+1:ℕ):W)*θ) θ
  rw[show ((m+2:ℕ):W)*θ=((m+1:ℕ):W)*θ+θ by push_cast;ring,show (m:W)*θ=((m+1:ℕ):W)*θ-θ by push_cast;ring];linarith
lemma 𝕚 (n:ℕ):(𝓙 n).natDegree ≤ n:=by
 induction n using Nat.strongRecOn with | ind n ih => match n with
 | 0 | 1 => simp[𝓙]
 | m+2 =>
  simp only[𝓙];refine Ĥ (natDegree_sub_le _ _) (ἢ ?_ (Ĥ (ih m (by omega)) (by omega)))
  have:(2*X:Polynomial W).natDegree ≤ 1:=Ĥ natDegree_mul_le (by simp)
  have:=ih (m+1) (by omega);have:=natDegree_mul_le (p:=2*X) (q:=𝓙 (m+1));omega
lemma Vt (n:ℕ):∑ j∈á (n+1),|(𝓙 n).coeff j| ≤ (3:W)^n:=by
 induction n using Nat.strongRecOn with | ind n ih => match n with
 | 0 => simp[𝓙]
 | 1 => rw[ϸ,sum_range_one];simp[𝓙]
 | m+2 =>
  have c:∀ j,|(𝓙 (m+2)).coeff j| ≤ 2*(if j=0 then 0 else |(𝓙 (m+1)).coeff (j-1)|)+|(𝓙 m).coeff j|:=λ j↦by
   simp only[𝓙,coeff_sub,Ş,coeff_ofNat_mul];refine Ĥ (ş _ _) ?_;cases j <;> simp
  refine (Ĝ λ j _↦c j).trans ?_;rw[Ů,← ø]
  have b:∑ j∈á (m+3),(if j=0 then (0:W) else |(𝓙 (m+1)).coeff (j-1)|)=∑ j∈á (m+2),|(𝓙 (m+1)).coeff j|:=by rw[sum_range_succ'];simp
  have a:∑ j∈á (m+3),|(𝓙 m).coeff j|=∑ j∈á (m+1),|(𝓙 m).coeff j|:=by
   rw[ϸ,ϸ,ᾢ (Ἣ (𝕚 m) (by omega)),ᾢ (Ἣ (𝕚 m) (by omega))];simp
  rw[b,a];have:=ih (m+1) (by omega);have:=ih m (by omega)
  have:(0:W) ≤ (3:W)^m:=by positivity
  ring_nf at *;linarith
def 𝓞 (K:ℕ):Polynomial W:=C (2/Ä)+∑ k∈ᾧ 1 K,C ((4/Ä)*(-1:W)^(k-1)/(4*(k:W)^2-1))*𝓙 (2*k)
lemma XY (K:ℕ):(𝓞 K).natDegree ≤ 2*K:=by
 unfold 𝓞;refine Ĥ (natDegree_add_le _ _) (ἢ (by simp) (Ĥ (natDegree_sum_le _ _) ?_))
 rw[fold_max_le];exact⟨ŏ _,λ k c↦Ĥ (natDegree_C_mul_le _ _) (Ĥ (𝕚 (2*k)) (by have:=(Ἢ.mp c).2;omega))⟩
lemma 𝔳 (n:ℕ):∑ k∈ᾧ 1 n,(2:W)/(4*(k:W)^2-1)=1-1/(2*(n:W)+1):=by
 induction n with
 | zero => simp
 | succ n ih =>
  rw[Ί (by omega),ih,show 4*((n+1:ℕ):W)^2-1=(2*(n:W)+1)*(2*((n+1:ℕ):W)+1) by push_cast;ring]
  have b:(2*(n:W)+1)≠0:=by positivity
  have a:(2*((n+1:ℕ):W)+1)≠0:=by positivity
  field_simp;push_cast;ring
lemma WK (K:ℕ):∑ m∈á (2*K+1),|(𝓞 K).coeff m| ≤ 2*(3:W)^(2*K):=by
 have i:∀ m∈á (2*K+1),|(𝓞 K).coeff m| ≤ (if m=0 then 2/Ä else 0)+∑ k∈ᾧ 1 K,((4/Ä)/(4*(k:W)^2-1))*|(𝓙 (2*k)).coeff m|:=λ m _↦by
  unfold 𝓞;rw[coeff_add,coeff_C,finsetSum_coeff];refine Ĥ (Ξ _ _) (ŗ (by split_ifs <;> simp[ģ (Ŋ (Κ Š ŝ))]) ?_)
  refine Ĥ (Ϸ _ _) (Ĝ λ k e↦?_);have q:(1:W) ≤ k:=by exact_mod_cast (Ἢ.mp e).1
  rw[coeff_C_mul,Ř,ᾷ,Ř,š,χ,ℱ,ċ,ĸ,Ž (Κ (by norm_num) ŝ),Ž (by nlinarith)]
 refine (Ĝ i).trans ?_;rw[Ů,Finset.sum_ite_eq' (á (2*K+1)) 0 (λ _↦2/Ä),Ĕ (Χ.mpr (Nat.succ_pos _)),Ű]
 have g:∑ k∈ᾧ 1 K,∑ m∈á (2*K+1),((4/Ä)/(4*(k:W)^2-1))*|(𝓙 (2*k)).coeff m| ≤ (2/Ä)*(3:W)^(2*K):=by
  have d:∑ k∈ᾧ 1 K,((4/Ä)/(4*(k:W)^2-1)) ≤ 2/Ä:=by
   rw[show ∑ k∈ᾧ 1 K,(4/Ä)/(4*(k:W)^2-1)=(2/Ä)*∑ k∈ᾧ 1 K,(2:W)/(4*(k:W)^2-1) by rw[ø];exact Û rfl λ _ _↦by ring,𝔳]
   nlinarith[Κ Š ŝ,show (0:W) ≤ 1/(2*(K:W)+1) by positivity]
  refine (Ĝ λ k e↦?_).trans (by rw[← ŉ];exact ě d (by positivity))
  have q:(1:W) ≤ k:=by exact_mod_cast (Ἢ.mp e).1
  have f:k ≤ K:=(Ἢ.mp e).2
  rw[← ø];refine Ñ ((?_:(∑ m∈á (2*K+1),|(𝓙 (2*k)).coeff m|) ≤ (3:W)^(2*k)).trans (ĝ (by norm_num) (by omega))) (Ŗ (by positivity) (by nlinarith))
  rw[show ∑ m∈á (2*K+1),|(𝓙 (2*k)).coeff m|=∑ m∈á (2*k+1),|(𝓙 (2*k)).coeff m| from (sum_subset (range_mono (by omega)) λ m _ c↦by rw[Χ,ř] at c;rw[ᾢ (Ἣ (𝕚 (2*k)) (by omega)),Ŷ]).symm]
  exact Vt (2*k)
 have a:(1:W) ≤ (3:W)^(2*K):=ℿ (by norm_num)
 have b:2/Ä ≤ 1:=(ϫ ŝ).mpr (by linarith[ℊ])
 nlinarith
lemma WF (K:ℕ) (u:W) (d:u∈Å (-1:W) 1):|(𝓞 K).eval u-abs u| ≤ 3/(2*(K:W)+1):=by
 open Complex (I) in
 have:Fact (0 < Ä):=⟨ŝ⟩
 have L:(Ä:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ŝ.ne'
 let f:C(ᾃ Ä,ℂ):=⟨ᾃ.liftIco Ä (-Ä/2) (λ t↦(Ġ t:ℂ)),
  ᾃ.liftIco_continuous (by rw[show -Ä/2+Ä=Ä/2 by ring,neg_div,ῆ]) (Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn⟩
 have e:∀ t∈Å (-Ä/2) (Ä/2),f (t:ᾃ Ä)=(Ġ t:ℂ):=λ t m↦by
  dsimp[f,ContinuousMap.coe_mk]
  rcases lt_or_eq_of_le m.2 with h | rfl
  · exact ᾃ.liftIco_coe_apply (p:=Ä) (a:=-Ä/2) ⟨m.1,by linarith⟩
  · rw[show (Ä/2:W)=(-Ä/2:W)+Ä by ring,show (((-Ä/2:W)+Ä:W):ᾃ Ä)=((-Ä/2:W):ᾃ Ä) by simp]
    exact (ᾃ.liftIco_coe_apply (p:=Ä) (a:=-Ä/2) ⟨Ĺ,by linarith[ŝ]⟩).trans (by rw[neg_div,ῆ];congr 1;ring)
 have i:∀ n:ℤ,ᾑ f n=((2/Ä*(-1:W)^n/(1-4*(n:W)^2):W):ℂ):=λ n↦by
  rw[fourierCoeff_eq_intervalIntegral f n (-Ä/2),show -Ä/2+Ä=Ä/2 by ring]
  let c:ℂ:=1-4*(n:ℂ)^2
  have Q:c≠0:=by dsimp[c];exact_mod_cast show (1-4*n^2:ℤ)≠0 by rcases Ĳ n 0 with h | rfl | h <;> nlinarith
  let G (t:W):ℂ:=Ï (-2*I*(n:ℂ)*(t:ℂ))*(ῢ t-2*I*(n:ℂ)*ĉ t)/c
  have P:∀ t∈Set.uIcc (-Ä/2) (Ä/2),ℏ G (@ῠ Ä (-n) t • f t) t:=λ t m↦by
   rw[ℜ (by linarith[ŝ])] at m
   have D:ℏ (λ x:W↦Ï (-2*I*(n:ℂ)*(x:ℂ))) (Ï (-2*I*(n:ℂ)*(t:ℂ))*(-2*I*(n:ℂ))) t:=
    (Complex.hasDerivAt_exp _).comp t (by simpa using ((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (-2*I*(n:ℂ))))
   have Y:ℏ (λ x:W↦ῢ x-2*I*(n:ℂ)*ĉ x) (ĉ t-2*I*(n:ℂ)*-ῢ t) t:=
    ((Complex.hasDerivAt_sin (t:ℂ)).comp_ofReal).sub (((Complex.hasDerivAt_cos (t:ℂ)).comp_ofReal).const_mul (2*I*(n:ℂ)))
   refine ((D.mul Y).div_const c).congr_deriv ?_
   rw[e t m,fourier_coe_apply,smul_eq_mul,í,show 2*(Ä:ℂ)*I*((-n:ℤ):ℂ)*(t:ℂ)/(Ä:ℂ)=-2*I*(n:ℂ)*(t:ℂ) by push_cast;field_simp,div_eq_iff Q]
   dsimp[c];linear_combination (Ï (-2*I*(n:ℂ)*(t:ℂ))*ĉ t*4*(n:ℂ)^2)*Complex.I_sq
  have O:=Ω P ((((ῠ (-n)).continuous.comp (ᾃ.continuous_mk' Ä)).smul (f.continuous.comp (ᾃ.continuous_mk' Ä))).intervalIntegrable _ _)
  have H:∀ s:W,s=Ä/2 ∨ s=-Ä/2 → Ï (-2*I*(n:ℂ)*(s:ℂ))=((-1:W)^n:W):=λ s J↦by
   rcases J with rfl | rfl
   · rw[show -2*I*(n:ℂ)*((Ä/2:W):ℂ)=((-((n:W)*Ä):W):ℂ)*I by push_cast;ring,Complex.exp_mul_I,← í,← ā,ῆ,ℭ];simp[Real.cos_int_mul_pi,Real.sin_int_mul_pi]
   · rw[show -2*I*(n:ℂ)*((-Ä/2:W):ℂ)=(((n:W)*Ä:W):ℂ)*I by push_cast;ring,Complex.exp_mul_I,← í,← ā];simp[Real.cos_int_mul_pi,Real.sin_int_mul_pi]
  rw[O,show G (Ä/2)-G (-Ä/2)=2*((-1:W)^n:W)/c by
   dsimp[G];rw[H _ (ᾐ rfl),H _ (ῃ rfl),← í,← í,← ā,← ā,neg_div,ῆ,ℭ,Real.cos_pi_div_two,Real.sin_pi_div_two];simp;ring]
  rw[Complex.real_smul];dsimp[c];push_cast;field_simp
 have j:∀ n:ℤ,ᾑ f (-n)=ᾑ f n:=λ n↦by simp[i,← inv_zpow]
 have b:ú (λ k:ℕ↦‖ᾑ f (k:ℤ)‖):=by
  rw[← summable_nat_add_iff 1]
  refine è (λ _↦norm_nonneg _) (λ k↦?_) (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective (add_left_injective 1)).mul_left (2/Ä))
  have F:(1:W) ≤ (k:W)+1:=by linarith[Nat.cast_nonneg (α:=W) k]
  rw[i,Complex.norm_real,Real.norm_eq_abs,ò,ᾷ,Ř,š,χ,ℱ,ċ,ĸ,Ž (Κ Š ŝ),
   show |1-4*(((k+1:ℕ):ℤ):W)^2|=4*((k:W)+1)^2-1 by push_cast;rw[Ģ (by nlinarith)];ring]
  dsimp[ÿ];push_cast;rw[show (2/Ä)*(1/((k:W)+1)^2)=(2/Ä)/((k:W)+1)^2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
 let θ:=Real.arccos u
 have hθ:θ∈Å (0:W) Ä:=⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
 have hfθ:f (θ:ᾃ Ä)=((abs u:W):ℂ):=by
  rcases Ή θ (Ä/2) with h | h
  · rw[e θ ⟨by linarith[hθ.1,ŝ],h⟩,ᾒ d.1 d.2,ģ (by rw[← ᾒ d.1 d.2];exact Real.cos_nonneg_of_mem_Icc ⟨by linarith[hθ.1,ŝ],h⟩)]
  · rw[show (θ:ᾃ Ä)=((θ-Ä:W):ᾃ Ä) by rw[QuotientAddGroup.mk_sub,ᾃ.coe_period,ſ],e (θ-Ä) ⟨by linarith,by linarith[hθ.2]⟩,Real.cos_sub_pi,ᾒ d.1 d.2,
     Ἧ (by rw[← ᾒ d.1 d.2];exact Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith[hθ.2]))]
 have o:∀ N:ℕ,∑ n∈ᾧ (-(N:ℤ)) (N:ℤ),ᾑ f n • ῠ n (θ:ᾃ Ä)=(((𝓞 N).eval u:W):ℂ):=λ N↦by
  rw[← ᾒ d.1 d.2];unfold 𝓞;simp only[eval_add,eval_C,eval_finsetSum,eval_mul,𝒟,Complex.ofReal_sum,Ħ]
  induction N with
  | zero => simp[i 0]
  | succ N ih =>
   have D:ᾧ (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ)=insert ((N+1:ℕ):ℤ) (insert (-((N+1:ℕ):ℤ)) (ᾧ (-(N:ℤ)) (N:ℤ))):=by ext x;simp;omega
   rw[D,ĳ (by simp;omega),ĳ (by simp),ih,Ί (by omega)]
   suffices m:ᾑ f ((N+1:ℕ):ℤ) • ῠ ((N+1:ℕ):ℤ) (θ:ᾃ Ä)+ᾑ f (-((N+1:ℕ):ℤ)) • ῠ (-((N+1:ℕ):ℤ)) (θ:ᾃ Ä)=(((4/Ä*(-1:W)^(N+1-1)/(4*((N+1:ℕ):W)^2-1):W):ℂ)*((𝓙 (2*(N+1))).eval (Ġ θ):W)) by linear_combination m
   rw[j,fourier_coe_apply,fourier_coe_apply,i ((N+1:ℕ):ℤ),𝖃 (2*(N+1))]
   have w:Ï (2*(Ä:ℂ)*I*((N+1:ℕ):ℂ)*(θ:ℂ)/(Ä:ℂ))+Ï (2*(Ä:ℂ)*I*(-((N+1:ℕ):ℂ))*(θ:ℂ)/(Ä:ℂ))=2*ĉ (2*((N+1:ℕ):ℂ)*(θ:ℂ)):=by
    rw[ĉ,show 2*(Ä:ℂ)*I*((N+1:ℕ):ℂ)*(θ:ℂ)/(Ä:ℂ)=2*((N+1:ℕ):ℂ)*(θ:ℂ)*I by field_simp,
     show 2*(Ä:ℂ)*I*(-((N+1:ℕ):ℂ))*(θ:ℂ)/(Ä:ℂ)=-(2*((N+1:ℕ):ℂ)*(θ:ℂ)*I) by field_simp];ring
   simp only[Int.cast_neg,Int.cast_natCast,smul_eq_mul,ò];rw[← ď,w,í,Nat.add_sub_cancel,show (-1:W)^(N+1)=-(-1:W)^N by rw[č];ring];push_cast
   have v:(4*((N:ℂ)+1)^2-1)≠0:=by exact_mod_cast show (4*((N:W)+1)^2-1)≠0 by nlinarith[Nat.cast_nonneg (α:=W) N]
   field_simp[v,show (1-4*((N:ℂ)+1)^2)≠0 by intro h;exact v (by linear_combination -h)];ring
 have A:=has_pointwise_sum_fourier_series_of_summable (Summable.of_norm (summable_int_iff_summable_nat_and_neg.mpr ⟨b,b.congr λ k↦by rw[j]⟩)) (θ:ᾃ Ä)
 have l:ì (λ N:ℕ↦|(𝓞 K).eval u-(𝓞 N).eval u|) ė (nhds |(𝓞 K).eval u-abs u|):=by
  have U:ì (λ N:ℕ↦ᾧ (-(N:ℤ)) (N:ℤ)) ė ė:=
   Filter.tendsto_atTop.mpr λ s↦ă.mpr ⟨s.sup Int.natAbs,λ N S x r↦Ἢ.mpr (by have:=le_sup (f:=Int.natAbs) r;omega)⟩
  have V:ì (λ N:ℕ↦(((𝓞 N).eval u:W):ℂ)) ė (nhds ((abs u:W):ℂ)):=by
   rw[show (λ N:ℕ↦(((𝓞 N).eval u:W):ℂ))=(λ s↦∑ n∈s,ᾑ f n • ῠ n (θ:ᾃ Ä))∘(λ N:ℕ↦ᾧ (-(N:ℤ)) (N:ℤ)) from funext λ N↦(o N).symm,← hfθ]
   exact A.comp U
  simpa[Function.comp_def] using (((Ö (y:=(𝓞 K).eval u)).sub Complex.continuous_re).abs).continuousAt.tendsto.comp V
 refine le_of_tendsto l (ă.mpr ⟨K,λ N S↦?_⟩)
 have q:(𝓞 N).eval u-(𝓞 K).eval u=∑ k∈Finset.Ioc K N,(4/Ä)*(-1:W)^(k-1)/(4*(k:W)^2-1)*(𝓙 (2*k)).eval u:=by
  unfold 𝓞;simp only[eval_add,eval_C,eval_finsetSum,eval_mul]
  rw[show ᾧ 1 N=ᾧ 1 K ∪ Finset.Ioc K N by ext x;simp;omega,ℬ (Finset.disjoint_left.mpr λ x r z↦by simp at r z;omega)];ring
 rw[abs_sub_comm,q]
 refine (Ϸ _ _).trans ((Ĝ (s:=Finset.Ioc K N) (g:=λ k:ℕ↦(2/Ä)*((2:W)/(4*(k:W)^2-1))) λ k F↦?_).trans ?_)
 · have M:(1:W) ≤ k:=by exact_mod_cast (show 1 ≤ k by have:=Finset.mem_Ioc.mp F;omega)
   have R:|(𝓙 (2*k)).eval u| ≤ 1:=by rw[← ᾒ d.1 d.2,𝖃];exact Real.abs_cos_le_one _
   rw[Ř,ᾷ,Ř,š,χ,ℱ,ċ,ĸ,Ž (Κ (by norm_num) ŝ),Ž (by nlinarith)]
   exact (𝖚 (Ὧ (Ŗ (by positivity) (by nlinarith)) R)) (by ring)
 · rw[← ø,show ∑ k∈Finset.Ioc K N,(2:W)/(4*(k:W)^2-1)=1/(2*(K:W)+1)-1/(2*(N:W)+1) by
    have B:=𝔳 N;have T:=𝔳 K
    rw[show ᾧ 1 N=ᾧ 1 K ∪ Finset.Ioc K N by ext x;simp;omega,ℬ (Finset.disjoint_left.mpr λ x r z↦by simp at r z;omega)] at B;linarith]
   have E:=ℊ
   have:(2/Ä)*(1/(2*(K:W)+1)-1/(2*(N:W)+1)) ≤ (2/Ä)*(1/(2*(K:W)+1)):=Ñ (by linarith[show (0:W) ≤ 1/(2*(N:W)+1) by positivity]) (by positivity)
   exact this.trans (by rw[show 2/Ä*(1/(2*(K:W)+1))=2/(Ä*(2*(K:W)+1)) by field_simp,ϗ (by positivity) (by positivity)];nlinarith[show (0:W)<2*(K:W)+1 by positivity])
def 𝒮 (p:W) (b:È):W:=if b then p else 1-p
def 𝒥 {h:ℕ} (p:W) (a:𝒢 h):W:=∏ i:Ç h,𝒮 p (a i)
lemma 𝔓 {p:W} (c:0 ≤ p) (a:p ≤ 1) (b:È):0 ≤ 𝒮 p b:=by cases b <;> simp[𝒮] <;> linarith
lemma 𝓈 {h:ℕ} {p:W} (c:0 ≤ p) (d:p ≤ 1) (a:𝒢 h):0 ≤ 𝒥 p a:=Μ λ i _↦𝔓 c d (a i)
lemma 𝓹 {h:ℕ} (p:W) (f:Ç h → È → W):∑ a:𝒢 h,𝒥 p a*(∏ i:Ç h,f i (a i))=∏ i:Ç h,∑ b:È,𝒮 p b*f i b:=by
 simp_rw[show ∀ a:𝒢 h,𝒥 p a*(∏ i:Ç h,f i (a i))=∏ i:Ç h,(𝒮 p (a i)*f i (a i)) from λ a↦by simp[𝒥,ϯ]]
 exact (Γ λ i b↦𝒮 p b*f i b).symm
lemma 𝔥 {h:ℕ} (p:W):∑ a:𝒢 h,𝒥 p a=1:=by simpa[𝒮] using 𝓹 (h:=h) p (λ _ _↦1)
def 𝓤 {h:ℕ} (a b:𝒢 h):𝓇 h:=λ i↦(if a i then (1:W) else 0)-(if b i then (1:W) else 0)
def 𝓏 {h:ℕ} (p q:W) (a b:𝒢 h):𝓇 h:=λ i↦𝓤 a b i-(p-q)
def 𝓛 (h m:ℕ) (z:𝓇 h):W:=((ᾁ h m:W)⁻¹)*∑ S∈ᾣ m (Þ:Finset (Ç h)),∏ i∈S,z i
lemma 𝓁 {α β γ:Type*} [Ý α] [Ý β] (S:Finset γ) (f:α → β → γ → W):∑ a:α,∑ b:β,∑ s∈S,f a b s=∑ s∈S,∑ a:α,∑ b:β,f a b s:=(Û rfl λ _ _↦Ű).trans Ű
lemma 𝖄 {h:ℕ} (p q:W) (f:Ç h → È → È → W):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(∏ i:Ç h,f i (a i) (b i))=∏ i:Ç h,∑ b1:È,∑ b2:È,𝒮 p b1*𝒮 q b2*f i b1 b2:=by
 let e:(Ç h → È×È) ≃ (𝒢 h)×(𝒢 h):=⟨λ c↦(λ i↦(c i).1,λ i↦(c i).2),λ d i↦(d.1 i,d.2 i),λ _↦rfl,λ _↦rfl⟩
 rw[← ś (f:=λ d:(𝒢 h)×(𝒢 h)↦𝒥 p d.1*𝒥 q d.2*(∏ i,f i (d.1 i) (d.2 i))),← Τ e,Û rfl λ c _↦show 𝒥 p (e c).1*𝒥 q (e c).2*(∏ i,f i ((e c).1 i) ((e c).2 i))=∏ i,(𝒮 p (c i).1*𝒮 q (c i).2*f i (c i).1 (c i).2) by simp only[e,Ϯ,𝒥];rw[← ϯ,← ϯ],← Γ λ i (r:È×È)↦𝒮 p r.1*𝒮 q r.2*f i r.1 r.2]
 exact Ż rfl λ _ _↦ś ..
lemma 𝓨 (p q:W):∑ b1:È,∑ b2:È,𝒮 p b1*𝒮 q b2*((if b1 then (1:W) else 0)-(if b2 then (1:W) else 0))=p-q:=by simp[𝒮];ring
lemma 𝕹 (p q:W):∑ b1:È,∑ b2:È,𝒮 p b1*𝒮 q b2*(((if b1 then (1:W) else 0)-(if b2 then (1:W) else 0))-(p-q))=0:=by simp[𝒮];ring
lemma WL (p q:W):∑ b1:È,∑ b2:È,𝒮 p b1*𝒮 q b2*(((if b1 then (1:W) else 0)-(if b2 then (1:W) else 0))-(p-q))^2=p*(1-p)+q*(1-q):=by simp[𝒮];ring
lemma WV {h:ℕ} (p q:W) (S:Finset (Ç h)):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(∏ i∈S,𝓤 a b i)=(p-q)^S.card:=by
 simp_rw[show ∀ a b:𝒢 h,∏ i∈S,𝓤 a b i=∏ i:Ç h,(if i∈S then (if a i then (1:W) else 0)-(if b i then (1:W) else 0) else 1) from λ a b↦by simp only[𝓤];rw[ᾴ,univ_inter]]
 rw[𝖄 p q (λ i d c↦if i∈S then (if d then (1:W) else 0)-(if c then (1:W) else 0) else 1)]
 have e:∀ i:Ç h,(∑ d:È,∑ c:È,𝒮 p d*𝒮 q c*(if i∈S then (if d then (1:W) else 0)-(if c then (1:W) else 0) else 1))=if i∈S then p-q else 1:=λ i↦by
  split_ifs
  · exact 𝓨 p q
  · simp[𝒮];ring
 simp_rw[e];rw[ᾴ,univ_inter,ń]
lemma Vn {h m:ℕ} (g:m ≤ h) (p q:W):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*𝓛 h m (𝓤 a b)=(p-q)^m:=by
 unfold 𝓛;have c:(0:W) < (ᾁ h m:W):=by exact_mod_cast Ἷ g
 rw[show (∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*((ᾁ h m:W)⁻¹*∑ S∈ᾣ m (Þ:Finset (Ç h)),∏ i∈S,𝓤 a b i))=(ᾁ h m:W)⁻¹*∑ S∈ᾣ m (Þ:Finset (Ç h)),∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(∏ i∈S,𝓤 a b i) by
  rw[← 𝓁,ø];exact Û rfl λ a _↦by rw[ø];exact Û rfl λ b _↦by rw[ø,ø,ø];exact Û rfl λ _ _↦by ring]
 rw[Û rfl λ S j↦by rw[WV p q S,(ἳ.mp j).2],ώ,ΐ,ζ,η,ϙ];field_simp[Ἓ c]
lemma Wh {h:ℕ} (p q:W) (A B:Finset (Ç h)):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*((∏ i∈A,𝓏 p q a b i)*(∏ j∈B,𝓏 p q a b j))=if A=B then (p*(1-p)+q*(1-q))^A.card else 0:=by
 simp_rw[show ∀ a b:𝒢 h,(∏ i∈A,𝓏 p q a b i)*(∏ j∈B,𝓏 p q a b j)=∏ i:Ç h,((if i∈A then ((if a i then (1:W) else 0)-(if b i then (1:W) else 0))-(p-q) else 1)*(if i∈B then ((if a i then (1:W) else 0)-(if b i then (1:W) else 0))-(p-q) else 1)) from λ a b↦by simp only[𝓏,𝓤];rw[ϯ,ᾴ,ᾴ,univ_inter,univ_inter]]
 rw[𝖄 p q (λ i g f↦(if i∈A then ((if g then (1:W) else 0)-(if f then (1:W) else 0))-(p-q) else 1)*(if i∈B then ((if g then (1:W) else 0)-(if f then (1:W) else 0))-(p-q) else 1))];by_cases e:A=B
 · subst e;rw[Ĕ rfl]
   have k:∀ i:Ç h,(∑ g:È,∑ f:È,𝒮 p g*𝒮 q f*((if i∈A then ((if g then (1:W) else 0)-(if f then (1:W) else 0))-(p-q) else 1)*(if i∈A then ((if g then (1:W) else 0)-(if f then (1:W) else 0))-(p-q) else 1)))=if i∈A then p*(1-p)+q*(1-q) else 1:=λ i↦by
    split_ifs
    · simpa[sq] using WL p q
    · simp[𝒮];ring
   simp_rw[k];rw[ᾴ,univ_inter,ń]
 · rw[Ċ e]
   have l:∃ i:Ç h,(i∈A ∧ i∉B) ∨ (i∉A ∧ i∈B):=by by_contra hno;push Not at hno;exact e (Finset.ext λ i↦⟨λ c↦(hno i).1 c,λ d↦by by_contra c;exact (hno i).2 c d⟩)
   rcases l with ⟨i₀,⟨c,d⟩ | ⟨c,d⟩⟩
   · exact ğ (Ĵ i₀) (by simp only[c,d,↓Ù,ĸ];exact 𝕹 p q)
   · exact ğ (Ĵ i₀) (by simp only[c,d,↓Ù,İ];exact 𝕹 p q)
lemma Vb {k:Type*} [ñ k] (S:Finset k) (c:W) (g:k → W):∏ i∈S,(c+g i)=∑ A∈S.powerset,c^(S.card-A.card)*(∏ i∈A,g i):=by
 induction S using Finset.induction_on with
 | empty => simp
 | insert a S ha ih =>
  rw[ⅅ ha,ih,Finset.powerset_insert,ℬ,Ό,add_mul,ø,ø]
  · congr 1
    · exact Û rfl λ A e↦by rw[ά ha,Nat.succ_sub (Finset.card_le_card (ᾕ.mp e)),č];ring
    · exact Û rfl λ A e↦by have d:a∉A:=λ h↦ha (ᾕ.mp e h);rw[ά ha,ά d,Nat.succ_sub_succ_eq_sub,ⅅ d];ring
  · intro A e B q o;have d:a∉A:=λ h↦ha (ᾕ.mp e h);have n:a∉B:=λ h↦ha (ᾕ.mp q h);simpa[Finset.erase_insert d,Finset.erase_insert n] using ã (λ T↦T.erase a) o
  · rw[Finset.disjoint_left];intro A e j;rcases Finset.mem_image.mp j with ⟨B,_,rfl⟩;exact ha (ᾕ.mp e (Finset.mem_insert_self a B))
lemma W9 {h m:ℕ} (r:m ≤ h) (p q:W) (a b:𝒢 h):𝓛 h m (𝓤 a b)-(p-q)^m=∑ k∈ᾧ 1 m,(ᾁ m k:W)*(p-q)^(m-k)*𝓛 h k (𝓏 p q a b):=by
 let c:W:=p-q;let P:=λ k↦ᾣ k (Þ:Finset (Ç h));have g:(0:W) < (ᾁ h m:W):=by exact_mod_cast Ἷ r
 have w:∑ S∈P m,∏ i∈S,𝓤 a b i=∑ k∈á (m+1),∑ A∈P k,(ᾁ (h-k) (m-k):W)*c^(m-k)*(∏ i∈A,𝓏 p q a b i):=by
  have J:∑ S∈P m,∏ i∈S,𝓤 a b i=∑ A∈(Þ:Finset (Ç h)).powerset,∑ S∈(P m).filter (λ S↦A ⊆ S),c^(m-A.card)*(∏ i∈A,𝓏 p q a b i):=by
   rw[Û rfl λ S d↦by simp_rw[show ∀ i,𝓤 a b i=c+𝓏 p q a b i from λ i↦by simp[c,𝓏]];rw[Vb S c (𝓏 p q a b),(ἳ.mp d).2,show ∑ A∈S.powerset,c^(m-A.card)*(∏ i∈A,𝓏 p q a b i)=∑ A∈(Þ:Finset (Ç h)).powerset,if A ⊆ S then c^(m-A.card)*(∏ i∈A,𝓏 p q a b i) else 0 by rw[← ⅈ];exact Û (by ext;simp) λ _ _↦rfl],Ű]
   exact Û rfl λ _ _↦by rw[ⅈ]
  have s:∀ A:Finset (Ç h),A.card ≤ m → ((P m).filter (λ S↦A ⊆ S)).card=ᾁ (h-A.card) (m-A.card):=λ A M↦by
   have E:((P m).filter (λ S↦A ⊆ S)).card=(ᾣ (m-A.card) (Þ \ A)).card:=
    Finset.card_bij (λ S _↦S \ A)
     (λ S d↦by simp only[Ο,P,ἳ,Ἲ,Ć] at d;rw[ἳ];exact⟨Finset.sdiff_subset_sdiff (Ἲ _) (Subset.refl A),by rw[Finset.card_sdiff,Finset.inter_eq_left.mpr d.2,d.1]⟩)
     (λ O u N t G↦by simp only[Ο] at u t;rw[← Finset.sdiff_union_of_subset u.2,← Finset.sdiff_union_of_subset t.2,G])
     (λ T l↦by rw[ἳ] at l;have e:Disjoint T A:=Finset.disjoint_of_subset_left l.1 Finset.sdiff_disjoint;exact⟨T ∪ A,by simp only[Ο,P,ἳ,Ἲ,Ć];exact⟨by rw[Finset.card_union_of_disjoint e,l.2];omega,Finset.subset_union_right⟩,Finset.union_sdiff_cancel_right e⟩)
   rw[E,ΐ,Finset.card_sdiff,Finset.inter_eq_left.mpr (Ἲ A),ζ,η]
  rw[J,← Finset.sum_subset (Finset.filter_subset (λ A:Finset (Ç h)↦A.card ≤ m) (Þ:Finset (Ç h)).powerset) λ A _ j↦by simp only[Ο,ᾕ,Ἲ,Ć,Ἐ] at j;rw[Finset.filter_eq_empty_iff.mpr λ S d n↦by have:=(ἳ.mp d).2;have:=Finset.card_le_card n;omega,Finset.sum_empty],
    show ((Þ:Finset (Ç h)).powerset).filter (λ A↦A.card ≤ m)=(á (m+1)).biUnion P by ext A;simp only[Ο,ᾕ,Ἲ,Ć,Finset.mem_biUnion,Χ,P,ἳ];exact⟨λ D↦⟨A.card,ℎ D,rfl⟩,λ ⟨k,f,heq⟩↦by omega⟩,
    Finset.sum_biUnion λ L _ K _ z↦Finset.disjoint_left.mpr λ A y H↦z ((ἳ.mp y).2.symm.trans (ἳ.mp H).2)]
  exact Û rfl λ k f↦Û rfl λ A j↦by rw[ώ,s A (by have:=(ἳ.mp j).2;have:=Ϫ.mp (Χ.mp f);omega),(ἳ.mp j).2,ϙ,Ş]
 have F:𝓛 h m (𝓤 a b)=∑ k∈á (m+1),(ᾁ m k:W)*c^(m-k)*𝓛 h k (𝓏 p q a b):=by
  unfold 𝓛;rw[w,ø];refine Û rfl λ k f↦?_;have v:k ≤ m:=Ϫ.mp (Χ.mp f)
  have B:(0:W) < (ᾁ h k:W):=by exact_mod_cast Ἷ (Ĥ v r)
  have o:(ᾁ h m:W)*(ᾁ m k:W)=(ᾁ h k:W)*(ᾁ (h-k) (m-k):W):=by exact_mod_cast Nat.choose_mul (n:=h) v
  have x:(ᾁ h m:W)⁻¹*(ᾁ (h-k) (m-k):W)=(ᾁ m k:W)*(ᾁ h k:W)⁻¹:=by field_simp[Ἓ g,Ἓ B];linarith
  rw[ø,ø,ø];exact Û rfl λ _ _↦by rw[← Ş,← Ş,x];ring
 rw[F,show á (m+1)=insert 0 (ᾧ 1 m) by ext k;simp only[Χ,Finset.mem_insert,Ἢ];omega,ĳ (by simp),show (ᾁ m 0:W)*c^(m-0)*𝓛 h 0 (𝓏 p q a b)=c^m by simp[𝓛,Finset.powersetCard_zero]];ring
lemma XU {h m:ℕ} (n:m ≤ h) (p q:W):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(𝓛 h m (𝓤 a b)-(p-q)^m)^2=∑ k∈ᾧ 1 m,(ᾁ m k:W)^2*(p-q)^(2*(m-k))*(p*(1-p)+q*(1-q))^k/(ᾁ h k:W):=by
 let v:W:=p*(1-p)+q*(1-q);let c:W:=p-q;let P:=λ k↦ᾣ k (Þ:Finset (Ç h))
 have l:∀ d e:ℕ,d ≤ h → e ≤ h → ∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(𝓛 h d (𝓏 p q a b)*𝓛 h e (𝓏 p q a b))=if d=e then v^d/(ᾁ h d:W) else 0:=λ d e t z↦by
  have s:(0:W) < (ᾁ h d:W):=by exact_mod_cast Ἷ t
  unfold 𝓛
  rw[show (∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(((ᾁ h d:W)⁻¹*∑ A∈P d,∏ i∈A,𝓏 p q a b i)*((ᾁ h e:W)⁻¹*∑ B∈P e,∏ j∈B,𝓏 p q a b j)))=((ᾁ h d:W)⁻¹*(ᾁ h e:W)⁻¹)*∑ A∈P d,∑ B∈P e,∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*((∏ i∈A,𝓏 p q a b i)*(∏ j∈B,𝓏 p q a b j)) by
   trans ((ᾁ h d:W)⁻¹*(ᾁ h e:W)⁻¹)*∑ A∈P d,∑ a:𝒢 h,∑ b:𝒢 h,∑ B∈P e,𝒥 p a*𝒥 q b*((∏ i∈A,𝓏 p q a b i)*(∏ j∈B,𝓏 p q a b j))
   · rw[← 𝓁,ø];exact Û rfl λ a _↦by rw[ø];exact Û rfl λ b _↦by rw[show 𝒥 p a*𝒥 q b*(((ᾁ h d:W)⁻¹*∑ A∈P d,∏ i∈A,𝓏 p q a b i)*((ᾁ h e:W)⁻¹*∑ B∈P e,∏ j∈B,𝓏 p q a b j))=((ᾁ h d:W)⁻¹*(ᾁ h e:W)⁻¹)*(𝒥 p a*𝒥 q b*((∑ A∈P d,∏ i∈A,𝓏 p q a b i)*(∑ B∈P e,∏ j∈B,𝓏 p q a b j))) by ring];congr 1;rw[ŉ,ø];exact Û rfl λ A _↦by rw[ø,ø]
   · exact ã _ (Û rfl λ A _↦𝓁 (P e) _)]
  simp_rw[Wh p q];by_cases g:d=e
  · subst g;rw[Ĕ rfl,Û rfl λ A f↦by rw[ῴ,Ĕ f,(ἳ.mp f).2],ώ,ΐ,ζ,η,ϙ];field_simp[Ἓ s];rfl
  · rw[Ċ g,Ē λ A f↦Ē λ B r↦Ċ λ h↦g ((ἳ.mp f).2.symm.trans (h ▸ (ἳ.mp r).2)),Ŏ]
 rw[show (∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(𝓛 h m (𝓤 a b)-(p-q)^m)^2)=∑ d∈ᾧ 1 m,∑ e∈ᾧ 1 m,((ᾁ m d:W)*c^(m-d))*((ᾁ m e:W)*c^(m-e))*∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(𝓛 h d (𝓏 p q a b)*𝓛 h e (𝓏 p q a b)) by
  trans ∑ d∈ᾧ 1 m,∑ a:𝒢 h,∑ b:𝒢 h,∑ e∈ᾧ 1 m,((ᾁ m d:W)*c^(m-d))*((ᾁ m e:W)*c^(m-e))*(𝒥 p a*𝒥 q b*(𝓛 h d (𝓏 p q a b)*𝓛 h e (𝓏 p q a b)))
  · rw[← 𝓁];exact Û rfl λ a _↦Û rfl λ b _↦by rw[W9 n p q a b,sq,ŉ,ø];refine Û rfl λ d _↦?_;rw[ø,ø];exact Û rfl λ e _↦by ring
  · refine Û rfl λ d _↦by rw[𝓁];exact Û rfl λ e _↦by rw[ø];exact Û rfl λ _ _↦by rw[ø]]
 refine Û rfl λ d t↦?_
 have o:∀ e∈ᾧ 1 m,((ᾁ m d:W)*c^(m-d))*((ᾁ m e:W)*c^(m-e))*∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(𝓛 h d (𝓏 p q a b)*𝓛 h e (𝓏 p q a b))=if d=e then (ᾁ m d:W)^2*c^(2*(m-d))*v^d/(ᾁ h d:W) else 0:=λ e z↦by
  rw[l d e (Ĥ (Ἢ.mp t).2 n) (Ĥ (Ἢ.mp z).2 n)];split_ifs with g
  · subst g;rw[Ŭ];ring
  · ring
 rw[Û rfl o,ῴ,Ĕ t]
lemma WM {h m k:ℕ} (q:k ≤ m) (f:2*m ≤ h):((ᾁ h k:W)⁻¹) ≤ (2*(m:W)/(h:W))^k:=by
 rcases ℇ k with rfl | hk_pos;· simp
 have n:k ≤ h:=by omega
 have c:(0:W) < (ᾁ h k:W):=by exact_mod_cast Ἷ n
 have g:(0:W) < (h:W):=by exact_mod_cast (show 0 < h by omega)
 have d:∀ j,j ≤ m → (Ŀ j:W) ≤ (m:W)^j:=λ j↦by
  induction j with
  | zero => intro _;simp
  | succ j ih =>
   intro s;rw[Ϲ,č];push_cast
   have:((j:W)+1) ≤ (m:W):=by exact_mod_cast s
   nlinarith[ih (by omega),show (0:W) ≤ (Ŀ j:W) by positivity]
 have e:∀ j,j ≤ m → ((h:W)/2)^j ≤ (Nat.descFactorial h j:W):=λ j↦by
  induction j with
  | zero => intro _;simp
  | succ j ih =>
   intro s;rw[Nat.descFactorial_succ,č];push_cast
   have b:(h:W)/2 ≤ ((h-j:ℕ):W):=by
    rw[Ň (by omega)]
    have:(2*j:W) ≤ (h:W):=by exact_mod_cast (show 2*j ≤ h by omega)
    linarith
   nlinarith[ih (by omega),show (0:W) ≤ ((h:W)/2)^j by positivity]
 have a:(Nat.descFactorial h k:W)=(Ŀ k:W)*(ᾁ h k:W):=by exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose h k
 rw[inv_le_iff_one_le_mul₀' c,show (2*(m:W)/(h:W))^k=(m:W)^k/((h:W)/2)^k by rw[← ϖ];congr 1;field_simp[Ἓ g],ἃ,one_le_div (by positivity)]
 nlinarith[e k q,d k q,Ŋ c]
lemma WN {h m:ℕ} (y:2*m ≤ h) {p q M:W} (w:0 ≤ p) (u:p ≤ 1) (s:0 ≤ q) (r:q ≤ 1) (B:0 < M) (z:|p-q| ≤ M) (f:4*(m:W)*(p*(1-p)+q*(1-q)) ≤ (h:W)*M^2):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(𝓛 h m (𝓤 a b)-(p-q)^m)^2 ≤ (4:W)^m*M^(2*m):=by
 rw[XU (by omega) p q];let v:W:=p*(1-p)+q*(1-q);have i:0 ≤ v:=by nlinarith
 have l:∀ k∈ᾧ 1 m,(ᾁ m k:W)^2*(p-q)^(2*(m-k))*v^k/(ᾁ h k:W) ≤ (4:W)^m*M^(2*m)*((1/2:W)^k):=λ k e↦by
  have A:k ≤ m:=(Ἢ.mp e).2
  have c:(ᾁ m k:W) ≤ (2:W)^m:=by exact_mod_cast (𝖚 (Ϝ (λ _ _↦ŏ _) (Χ.mpr (by omega)):ᾁ m k ≤ ∑ j∈á (m+1),ᾁ m j)) (Nat.sum_range_choose m)
  have d:(ᾁ m k:W)^2 ≤ (4:W)^m:=(𝖚 (Α (by positivity) c 2)) (by rw[← Ŭ,ŋ,Ŭ];norm_num)
  have g:(p-q)^(2*(m-k)) ≤ M^(2*(m-k)):=by rw[Ŭ,Ŭ,← ų (p-q)];exact Α (ĵ _) (Α (ë _) z 2) (m-k)
  have o:v^k/(ᾁ h k:W) ≤ ((1/2:W)*M^2)^k:=by rw[ð];exact (Ñ (WM A y) (by positivity)).trans ((show v^k*(2*(m:W)/(h:W))^k=((2*(m:W)/(h:W))*v)^k by rw[← ĥ,ŋ]).trans_le (Α (by positivity) (by rw[ἁ,ϒ (by exact_mod_cast (show 0 < h by have:=(Ἢ.mp e).1;omega))];linarith) k))
  exact (show (ᾁ m k:W)^2*(p-q)^(2*(m-k))*v^k/(ᾁ h k:W)=(ᾁ m k:W)^2*(p-q)^(2*(m-k))*(v^k/(ᾁ h k:W)) by ring).trans_le ((𝖚 (Ū (Ū d g (by rw[Ŭ];positivity) (by positivity)) o (by positivity) (by positivity))) (by rw[ĥ,show (4:W)^m*M^(2*(m-k))*((1/2:W)^k*(M^2)^k)=(4:W)^m*(M^(2*(m-k))*(M^2)^k)*(1/2:W)^k by ring,show M^(2*(m-k))*(M^2)^k=M^(2*m) by rw[← Ŭ,← Ÿ];congr 1;omega]))
 have t:∑ k∈ᾧ 1 m,(1/2:W)^k ≤ 1:=by
  have x:∀ n:ℕ,∑ k∈ᾧ 1 n,(1/2:W)^k=1-(1/2:W)^n:=λ n↦by induction n with | zero => simp | succ n ih => rw[Ί (by omega),ih,č];ring
  rw[x m];linarith[show (0:W) ≤ (1/2:W)^m by positivity]
 exact (Ĝ l).trans (by rw[← ø];exact (𝖚 (Ñ t (by positivity))) (ĸ _))
def 𝓥 (D h:ℕ) (c:ℕ → W) (M:W) (a b:𝒢 h):W:=M*∑ m∈á (D+1),c m*M⁻¹^m*𝓛 h m (𝓤 a b)
lemma Wq {D h:ℕ} (e:D ≤ h) (c:ℕ → W) (M:W) (p q:W):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*𝓥 D h c M a b=M*∑ m∈á (D+1),c m*((p-q)/M)^m:=by
 unfold 𝓥
 rw[show (∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(M*∑ m∈á (D+1),c m*M⁻¹^m*𝓛 h m (𝓤 a b)))=M*∑ m∈á (D+1),c m*M⁻¹^m*∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*𝓛 h m (𝓤 a b) by
  trans M*∑ m∈á (D+1),∑ a:𝒢 h,∑ b:𝒢 h,c m*M⁻¹^m*(𝒥 p a*𝒥 q b*𝓛 h m (𝓤 a b))
  · rw[← 𝓁,ø];exact Û rfl λ a _↦by rw[ø];exact Û rfl λ b _↦by rw[ø,ø,ø];exact Û rfl λ _ _↦by ring
  · exact ã _ (Û rfl λ m _↦by rw[ø];exact Û rfl λ _ _↦by rw[ø])]
 congr 1;exact Û rfl λ m j↦by rw[Vn (Ĥ (Ϫ.mp (Χ.mp j)) e) p q,ð,ĥ];ring
lemma WG {c n:Type*} [Ý c] (S:Finset n) (w:c → W) (o:∀ x,0 ≤ w x) (f:n → c → W) (B:n → W) (s:∀ k∈S,0 ≤ B k) (t:∀ k∈S,∑ x:c,w x*(f k x)^2 ≤ (B k)^2):∑ x:c,w x*(∑ k∈S,f k x)^2 ≤ (∑ k∈S,B k)^2:=by
 rw[show ∑ x:c,w x*(∑ k∈S,f k x)^2=∑ b∈S,∑ a∈S,∑ x:c,w x*f b x*f a x by simp_rw[sq,ŉ,ø];rw[Ű];refine Û rfl λ b _↦by rw[Ű];exact Û rfl λ a _↦Û rfl λ _ _↦by ring,sq,ŉ]
 refine Ĝ λ b j↦?_;rw[ø];refine Ĝ λ a l↦?_
 have q:(∑ x:c,w x*f b x*f a x)^2 ≤ (∑ x:c,w x*(f b x)^2)*(∑ x:c,w x*(f a x)^2):=by
  have d:∀ k,∑ x:c,(Ã (w x)*f k x)^2=∑ x:c,w x*(f k x)^2:=λ k↦Û rfl λ x _↦by rw[ĥ,Ĩ (o x)]
  rw[show ∑ x:c,w x*f b x*f a x=∑ x:c,(Ã (w x)*f b x)*(Ã (w x)*f a x) from Û rfl λ x _↦by rw[show (Ã (w x)*f b x)*(Ã (w x)*f a x)=(Ã (w x)*Ã (w x))*f b x*f a x by ring,ό (o x)],← d b,← d a]
  exact ᾶ Þ _ _
 have e:(∑ x:c,w x*f b x*f a x)^2 ≤ (B b*B a)^2:=q.trans (by rw[ĥ];exact Ū (t b j) (t a l) (Ķ λ x _↦Ô (o x) (ĵ _)) (ĵ _))
 nlinarith[Ô (s b j) (s a l),ų (∑ x:c,w x*f b x*f a x),Η (∑ x:c,w x*f b x*f a x)]
lemma XQ {D h:ℕ} (k:2*D ≤ h) (c:ℕ → W) {p q M:W} (n:0 ≤ p) (o:p ≤ 1) (s:0 ≤ q) (t:q ≤ 1) (e:0 < M) (l:|p-q| ≤ M) (g:4*(D:W)*(p*(1-p)+q*(1-q)) ≤ (h:W)*M^2):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(𝓥 D h c M a b-M*∑ m∈á (D+1),c m*((p-q)/M)^m)^2 ≤ (M*(2:W)^D*∑ m∈á (D+1),|c m|)^2:=by
 let w:(𝒢 h)×(𝒢 h) → W:=λ d↦𝒥 p d.1*𝒥 q d.2;let f:ℕ → (𝒢 h)×(𝒢 h) → W:=λ m d↦M*(c m*M⁻¹^m*(𝓛 h m (𝓤 d.1 d.2)-(p-q)^m));let B:ℕ → W:=λ m↦M*|c m| *(2:W)^D
 rw[show (∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(𝓥 D h c M a b-M*∑ m∈á (D+1),c m*((p-q)/M)^m)^2)=∑ d:(𝒢 h)×(𝒢 h),w d*(∑ m∈á (D+1),f m d)^2 by
  rw[ś];exact Û rfl λ a _↦Û rfl λ b _↦by congr 2;unfold 𝓥;rw[← õ,← Β,ø];exact Û rfl λ _ _↦by simp only[f,ð,ĥ];ring,
  ← show ∑ m∈á (D+1),B m=M*(2:W)^D*∑ m∈á (D+1),|c m| by rw[ø];exact Û rfl λ _ _↦by simp only[B];ring]
 refine WG (á (D+1)) w (λ d↦Ô (𝓈 n o d.1) (𝓈 s t d.2)) f B (λ m _↦by simp only[B];positivity) λ m i↦?_
 have v:m ≤ D:=Ϫ.mp (Χ.mp i)
 have y:=WN (h:=h) (m:=m) (by omega) n o s t e l (by
  have:(m:W) ≤ D:=by exact_mod_cast v
  have:0 ≤ p*(1-p)+q*(1-q):=by nlinarith
  nlinarith)
 rw[show ∑ d:(𝒢 h)×(𝒢 h),w d*(f m d)^2=(M*c m*M⁻¹^m)^2*∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(𝓛 h m (𝓤 a b)-(p-q)^m)^2 by rw[ś,ø];exact Û rfl λ _ _↦by rw[ø];exact Û rfl λ _ _↦by simp only[w,f];ring]
 have j:(M⁻¹^m)^2*M^(2*m)=1:=by rw[← Ŭ,ŋ m 2,← ĥ,ἂ (Ἓ e),ċ]
 refine (Ñ y (ĵ _)).trans ?_
 calc (M*c m*M⁻¹^m)^2*((4:W)^m*M^(2*m)) = M^2*(c m)^2*(4:W)^m := by linear_combination M^2*(c m)^2*(4:W)^m*j
  _ ≤ M^2*(c m)^2*(4:W)^D := Ñ (ĝ (by norm_num) v) (by positivity)
  _ = (B m)^2 := by simp only[B];rw[ĥ,ĥ,ų,show ((2:W)^D)^2=(4:W)^D by rw[← Ŭ,ŋ,Ŭ];norm_num]
def 𝓦 (R x:W):W:=ᾂ (-R) (Ê R x)
lemma Wr {R:W} (a:0 ≤ R) (x:W):|𝓦 R x| ≤ R:=ħ.mpr ⟨ἲ (-R) _,ἢ (by linarith) (ἤ R x)⟩
lemma WO {R:W} (x y:W):|𝓦 R x-𝓦 R y| ≤ |x-y|:=by
 unfold 𝓦;have d:∀ a b c:W,|Ê c a-Ê c b| ≤ |a-b|:=λ a b c↦by rcases ἔ c a with ha | ha <;> rcases ἔ c b with hb | hb <;> [rw[Θ ha,Θ hb,ł,Ŷ];rw[Θ ha,ż hb,ģ (by linarith),ģ (by linarith)];rw[ż ha,Θ hb,Ἧ (by linarith),Ἧ (by linarith)];rw[ż ha,ż hb]] <;> first | exact ë _ | linarith
 have e:∀ a b c:W,|ᾂ c a-ᾂ c b| ≤ |a-b|:=λ a b c↦by rcases ἔ c a with ha | ha <;> rcases ἔ c b with hb | hb <;> [rw[Ἑ ha,Ἑ hb];rw[Ἑ ha,ἕ hb,ģ (by linarith),ģ (by linarith)];rw[ἕ ha,Ἑ hb,Ἧ (by linarith),Ἧ (by linarith)];rw[ἕ ha,ἕ hb,ł,Ŷ]] <;> first | exact ë _ | linarith
 exact (e _ _ (-R)).trans (d x y R)
lemma Wu {R μ:W} (b:0 < R) (e:|μ| ≤ R/2) (x:W):|𝓦 R x-x| ≤ (2/R)*(x-μ)^2:=by
 by_cases d:|x| ≤ R
 · rw[show 𝓦 R x=x by unfold 𝓦;rw[ħ] at d;rw[ż d.2,Ἑ d.1],ł,Ŷ];positivity
 · push Not at d;have g:R/2 ≤ |x-μ|:=by linarith[show |x| ≤ |x-μ|+|μ| by simpa[Ὑ] using Ξ (x-μ) μ]
   have a:|𝓦 R x-x| ≤ |x-μ|:=by
    unfold 𝓦;rcases ἔ 0 x with hx0 | hx0
    · rw[ģ hx0] at d;rw[Θ (Ŋ d),Ἑ (by linarith),Ἧ (by linarith)];linarith[(ħ.mp e).2,Η (x-μ)]
    · rw[Ἧ hx0] at d;rw[ż (by linarith),ἕ (by linarith),ģ (by linarith)];linarith[(ħ.mp e).1,Ϣ (x-μ)]
   have l:|x-μ| ≤ (2/R)*|x-μ|^2:=by have:=Ñ (ě g (ë (x-μ))) (by positivity:0 ≤ 2/R);rw[← sq] at this;linarith[show (2/R)*(R/2*|x-μ|)=|x-μ| by field_simp]
   rw[ų] at l;exact a.trans l
lemma Wv {c:Type*} [Ý c] (w:c → W) (k:∀ x,0 ≤ w x) (e:∑ x:c,w x=1) (R:W) (f:c → W):∑ x:c,w x*(𝓦 R (f x)-∑ y:c,w y*𝓦 R (f y))^2 ≤ ∑ x:c,w x*(f x-∑ y:c,w y*f y)^2:=by
 have d:∀ g:c → W,∑ x:c,w x*(g x-∑ y:c,w y*g y)^2=(1/2:W)*∑ x:c,∑ y:c,w x*w y*(g x-g y)^2:=λ g↦by
  set μ:=∑ y:c,w y*g y
  have l:∑ x:c,w x*(g x-μ)^2=(∑ x:c,w x*(g x)^2)-μ^2:=by simp_rw[show ∀ x,w x*(g x-μ)^2=w x*(g x)^2-2*μ*(w x*g x)+μ^2*w x from λ x↦by ring,Ů,Β,← ø,e];ring
  have j:∑ x:c,∑ y:c,w x*w y*(g x-g y)^2=2*((∑ x:c,w x*(g x)^2)-μ^2):=by
   simp_rw[show ∀ x y,w x*w y*(g x-g y)^2=(w x*(g x)^2)*w y+w x*(w y*(g y)^2)-2*(w x*g x)*(w y*g y) from λ x y↦by ring,Β,Ů]
   have n:∑ x:c,∑ y:c,(w x*(g x)^2)*w y=∑ x:c,w x*(g x)^2:=Û rfl λ x _↦by rw[← ø,e,ĸ]
   have o:∑ x:c,∑ y:c,w x*(w y*(g y)^2)=∑ y:c,w y*(g y)^2:=by simp_rw[← ø,← ŉ,e,İ]
   have q:∑ x:c,∑ y:c,2*(w x*g x)*(w y*g y)=2*μ^2:=by simp_rw[show ∀ x,∑ y:c,2*(w x*g x)*(w y*g y)=2*(w x*g x)*μ from λ x↦by rw[← ø],← ŉ,← ø];ring
   rw[n,o,q];ring
  linarith
 rw[d (λ x↦𝓦 R (f x)),d f];exact Ñ (Ĝ λ x _↦Ĝ λ y _↦Ñ (by rw[← ų (𝓦 R (f x)-𝓦 R (f y)),← ų (f x-f y)];exact Α (ë _) (WO (f x) (f y)) 2) (Ô (k x) (k y))) (by norm_num)
lemma V5 {c:Type*} [Ý c] (w:c → W) (e:∀ x,0 ≤ w x) {R:W} (g:0 < R) (f:c → W) (d:|∑ x:c,w x*f x| ≤ R/2):|∑ x:c,w x*𝓦 R (f x)-∑ x:c,w x*f x| ≤ (2/R)*∑ x:c,w x*(f x-∑ y:c,w y*f y)^2:=by
 set μ:=∑ x:c,w x*f x
 have a:|∑ x,w x*𝓦 R (f x)-μ|=|∑ x,w x*(𝓦 R (f x)-f x)|:=by rw[← Β];congr 1;exact Û rfl λ _ _↦by ring
 rw[a];exact (Ϸ _ _).trans ((𝖚 (Ĝ λ x _↦show |w x*(𝓦 R (f x)-f x)| ≤ w x*((2/R)*(f x-μ)^2) by rw[Ř,ģ (e x)];exact Ñ (Wu g d (f x)) (e x))) (by rw[ø];exact Û rfl λ _ _↦by ring))
def 𝒬 {h:ℕ} (a:𝒢 h):W:=(h:W)⁻¹*∑ i:Ç h,(if a i then (1:W) else 0)
lemma Wi {x:W} (d:|x| ≤ 1):ü x ≤ 1+x+x^2:=by
 have c:=Real.exp_bound d (show 0 < 2 by norm_num);rw[ϸ,Finset.sum_range_one] at c;simp only[pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one,Nat.factorial_one,Nat.factorial_two,Nat.cast_ofNat] at c
 linarith[Η (ü x-(1+x)),show |x|^2*((2+1:W)/(2*2)) ≤ x^2 by rw[ų];nlinarith[ĵ x]]
lemma WW {p c:W} (e:0 ≤ p) (g:p ≤ 1) (a:|c| ≤ 1):∑ b:È,𝒮 p b*ü (c*((if b then (1:W) else 0)-p)) ≤ ü (c^2*(p*(1-p))):=by
 refine (Ĝ λ b _↦Ñ (Wi (by
  rw[Ř]
  have:|(if b then (1:W) else 0)-p| ≤ 1:=by cases b <;> simp only[↓Ù,ϧ,ħ] <;> constructor <;> linarith
  nlinarith[ë c,ë ((if b then (1:W) else 0)-p)])) (𝔓 e g b)).trans ?_
 rw[show ∑ b:È,𝒮 p b*(1+c*((if b then (1:W) else 0)-p)+(c*((if b then (1:W) else 0)-p))^2)=1+c^2*(p*(1-p)) by simp[𝒮];ring];linarith[Ὕ (c^2*(p*(1-p)))]
lemma 𝓫 {h:ℕ} (D:0 < h) {p d:W} (q:0 ≤ p) (s:p ≤ 1) (z:0 < d):∑ a:𝒢 h,(if d ≤ |𝒬 a-p| then 𝒥 p a else 0) ≤ 2*ü (-(h:W)*d^2/(4*(p*(1-p))+2*d)):=by
 let v:W:=p*(1-p);have x:0 ≤ v:=by nlinarith
 have j:0 < 2*v+d:=by linarith
 let c:W:=d/(2*v+d);have k:0 < c:=Κ z j;have l:c ≤ 1:=(ϫ j).mpr (by linarith)
 have r:(h:W)*d^2/(4*v+2*d) ≤ (h:W)*(c*d-c^2*v):=by
  have m:d^2/(4*v+2*d) ≤ c*d-c^2*v:=by simp only[c];rw[ϒ (by linarith),show d/(2*v+d)*d-(d/(2*v+d))^2*v=d^2*(v+d)/(2*v+d)^2 by field_simp[Ἓ j];ring,ἁ,ą (Đ j)];nlinarith[show 0 ≤ d^2*(2*v*d+d^2) by positivity]
  rw[Ἄ];exact Ñ m (by positivity)
 have e:∀ f:W,|f|=1 → ∑ a:𝒢 h,(if d ≤ f*(𝒬 a-p) then 𝒥 p a else 0) ≤ ü (-(h:W)*(c*d-c^2*v)):=λ f t↦by
  have y:|f*c| ≤ 1:=by rw[Ř,t,İ,Ž k];exact l
  refine (Ĝ λ a _↦show (if d ≤ f*(𝒬 a-p) then 𝒥 p a else 0) ≤ ü (-(h:W)*c*d)*(𝒥 p a*∏ i:Ç h,ü ((f*c)*((if a i then (1:W) else 0)-p))) by
   have w:=𝓈 q s a;split_ifs with u
   · have n:∑ i:Ç h,f*c*((if a i then (1:W) else 0)-p)=(h:W)*c*(f*(𝒬 a-p)):=by
      unfold 𝒬;have A:(h:W)≠0:=by positivity
      rw[← ø,Β,ώ,ζ,η,ϙ];field_simp[A]
     rw[← Real.exp_sum,n]
     have o:1 ≤ ü (-(h:W)*c*d)*ü ((h:W)*c*(f*(𝒬 a-p))):=by rw[← ϐ];exact Real.one_le_exp (by nlinarith[show (0:W) ≤ (h:W)*c by positivity])
     linarith[ě o w]
   · positivity).trans ?_
  rw[← ø,𝓹 p (λ _ b↦ü ((f*c)*((if b then (1:W) else 0)-p)))];refine (𝖚 (Ñ (Finset.prod_le_prod (λ _ _↦Ķ λ b _↦Ô (𝔓 q s b) (Ŋ (ϕ _))) λ _ _↦WW q s y) (Ŋ (ϕ _)))) ?_
  rw[ń,ζ,η,← Real.exp_nat_mul,← ϐ];congr 1;rw[ĥ,show f^2=1 by rw[← ų,t,ċ],İ];ring
 have g:(∑ a:𝒢 h,(if d ≤ |𝒬 a-p| then 𝒥 p a else 0)) ≤ (∑ a:𝒢 h,(if d ≤ (1:W)*(𝒬 a-p) then 𝒥 p a else 0))+(∑ a:𝒢 h,(if d ≤ (-1:W)*(𝒬 a-p) then 𝒥 p a else 0)):=by
  rw[← Ů];refine Ĝ λ a _↦?_;have w:=𝓈 q s a;split_ifs with m F E <;> try linarith
  exfalso;rcases ἔ 0 (𝒬 a-p) with hge | hle <;> [rw[ģ hge] at m;rw[Ἧ hle] at m] <;> linarith
 have B:ü (-(h:W)*(c*d-c^2*v)) ≤ ü (-(h:W)*d^2/(4*v+2*d)):=Ϥ.mpr (by linarith[show -(h:W)*d^2/(4*v+2*d)=-((h:W)*d^2/(4*v+2*d)) by ring])
 linarith[e 1 (by norm_num),e (-1) (by norm_num)]
lemma 𝕲 {h:ℕ} (n:0 < h) {p t c:W} (k:0 ≤ p) (l:p ≤ 1) (i:0 < t) (g:Ã (8*p*(1-p)*t/(h:W))+4*t/(h:W) ≤ c):∑ a:𝒢 h,(if c ≤ |𝒬 a-p| then 𝒥 p a else 0) ≤ 2*ü (-t):=by
 have d:(0:W) < (h:W):=by exact_mod_cast n
 have e:0 < c:=ű (by positivity) g;have f:0 ≤ p*(1-p):=by nlinarith
 have m:4*(p*(1-p))*t ≤ (1/2:W)*(h:W)*c^2:=by have:=Α (Č _) (Ĥ (ᾗ (by positivity)) g) 2;rw[Ĩ (by positivity),ϒ d] at this;linarith
 have j:2*c*t ≤ (1/2:W)*(h:W)*c^2:=by have:=Ĥ (Ᾱ (Č _)) g;rw[ϒ d] at this;nlinarith
 have b:t ≤ (h:W)*c^2/(4*(p*(1-p))+2*c):=by rw[ą (by linarith)];linarith
 exact (𝓫 n k l e).trans (Ñ (Ϥ.mpr (by linarith[show -(h:W)*c^2/(4*(p*(1-p))+2*c)=-((h:W)*c^2/(4*(p*(1-p))+2*c)) by ring])) (by norm_num))
def 𝓒 (μ:È×È → W) (b:È):W:=∑ b2:È,μ (b,b2)
def 𝓗 (μ:È×È → W) (b:È):W:=∑ b1:È,μ (b1,b)
def 𝓅 (μ:È×È → W):W:=let c:=𝓒 μ Å;let d:=𝓗 μ Å;if 0 < c*(1-c) ∧ 0 < d*(1-d) then (μ (Å,Å)-c*d)/Ã (c*(1-c)*(d*(1-d))) else 0
lemma 𝔞 {μ:È×È → W} (c:∀ x,0 ≤ μ x) (k:∑ x,μ x=1):|𝓅 μ| ≤ 1:=by
 dsimp[𝓅];split_ifs with a
 · have e:=c (Æ,Æ);have g:=c (Æ,Å);have i:=c (Å,Æ);have j:=c (Å,Å)
   have l:𝓒 μ Å=μ (Å,Å)+μ (Å,Æ):=by simp[𝓒]
   have n:𝓗 μ Å=μ (Å,Å)+μ (Æ,Å):=by simp[𝓗]
   have b:μ (Å,Å)+μ (Å,Æ)+μ (Æ,Å)+μ (Æ,Æ)=1:=by rw[← k,ś];simp;ring
   have d:(μ (Å,Å)-𝓒 μ Å*𝓗 μ Å)^2 ≤ 𝓒 μ Å*(1-𝓒 μ Å)*(𝓗 μ Å*(1-𝓗 μ Å)):=by
    rw[show 1-𝓒 μ Å=μ (Æ,Å)+μ (Æ,Æ) by linarith,show 1-𝓗 μ Å=μ (Å,Æ)+μ (Æ,Æ) by linarith,show μ (Å,Å)-𝓒 μ Å*𝓗 μ Å=μ (Å,Å)*μ (Æ,Æ)-μ (Å,Æ)*μ (Æ,Å) by rw[l,n];nlinarith,l,n]
    nlinarith[ĵ (μ (Å,Å)*μ (Æ,Å)-μ (Å,Æ)*μ (Æ,Æ)),Ô e j,Ô g i,Ô e g,Ô e i,Ô j g,Ô j i]
   rw[ᾷ,Ž (ő.mpr (ο a.1 a.2)),ϫ (ő.mpr (ο a.1 a.2)),← Ᾰ];exact ľ d
 · norm_num
lemma 𝔹 {μ:È×È → W} (i:∀ x,0 ≤ μ x) (k:∑ x,μ x=1) (f g:È → W) (m:∑ b,𝒮 (𝓒 μ Å) b*f b=0) (t:∑ b,𝒮 (𝓗 μ Å) b*g b=0):|∑ b1:È,∑ b2:È,μ (b1,b2)*f b1*g b2| ≤ |𝓅 μ| *Ã (∑ b1:È,𝒮 (𝓒 μ Å) b1*(f b1)^2)*Ã (∑ b2:È,𝒮 (𝓗 μ Å) b2*(g b2)^2):=by
 set c:=𝓒 μ Å;set d:=𝓗 μ Å
 have D:μ (Å,Å)+μ (Å,Æ)+μ (Æ,Å)+μ (Æ,Æ)=1:=by rw[← k,ś];simp;ring
 have F:c=μ (Å,Å)+μ (Å,Æ):=by simp[c,𝓒]
 have E:d=μ (Å,Å)+μ (Æ,Å):=by simp[d,𝓗]
 have B:=i (Æ,Æ);have A:=i (Æ,Å);have z:=i (Å,Æ);have y:=i (Å,Å)
 simp only[Ϗ,𝒮,↓Ù,ϧ] at m t
 have l:∑ b1:È,𝒮 c b1*(f b1)^2=c*(1-c)*(f Å-f Æ)^2:=by simp only[Ϗ,𝒮,↓Ù,ϧ];linear_combination (c*f Å+(1-c)*f Æ)*m
 have j:∑ b2:È,𝒮 d b2*(g b2)^2=d*(1-d)*(g Å-g Æ)^2:=by simp only[Ϗ,𝒮,↓Ù,ϧ];linear_combination (d*g Å+(1-d)*g Æ)*t
 have a:∑ b1:È,∑ b2:È,μ (b1,b2)*f b1*g b2=(μ (Å,Å)-c*d)*(f Å-f Æ)*(g Å-g Æ):=by
  simp only[Ϗ];rw[show μ (Å,Æ)=c-μ (Å,Å) by linarith,show μ (Æ,Å)=d-μ (Å,Å) by linarith,show μ (Æ,Æ)=1-c-d+μ (Å,Å) by linarith]
  linear_combination (d*g Å+(1-d)*g Æ)*m
 rw[a,l,j];change _ ≤ |if 0 < c*(1-c) ∧ 0 < d*(1-d) then (μ (Å,Å)-c*d)/Ã (c*(1-c)*(d*(1-d))) else 0| * _ * _;split_ifs with e
 · rw[ᾷ,Ž (ő.mpr (ο e.1 e.2)),Ł (Ŋ e.1),Ł (Ŋ e.1),Ł (Ŋ e.2),Ᾰ,Ᾰ,Ř,Ř]
   have v:Ã (c*(1-c))≠0:=Ἓ (ő.mpr e.1);have u:Ã (d*(1-d))≠0:=Ἓ (ő.mpr e.2)
   exact ó (by field_simp[v,u])
 · have s:0 ≤ c:=by linarith
   have r:0 ≤ 1-c:=by linarith
   have p:0 ≤ d:=by linarith
   have o:0 ≤ 1-d:=by linarith
   have w:μ (Å,Å)-c*d=0:=by
    rw[ı,ř,ř] at e
    rcases e with h1 | h2
    · rcases mul_eq_zero.mp (κ h1 (Ô s r)) with h | h
      · have:μ (Å,Å)=0:=by linarith
        rw[h,this];ring
      · have q:c=1:=by linarith
        have:μ (Æ,Å)=0:=by linarith
        rw[q];linarith
    · rcases mul_eq_zero.mp (κ h2 (Ô p o)) with h | h
      · have:μ (Å,Å)=0:=by linarith
        rw[h,this];ring
      · have n:d=1:=by linarith
        have:μ (Å,Æ)=0:=by linarith
        rw[n];linarith
   rw[w,ū,ū,Ŷ];positivity
lemma 𝕌:∀ {N:ℕ} (d:Ç N → È×È → W), (∀ k x,0 ≤ d k x) → (∀ k,∑ x,d k x=1) → ∀ {ρ:W}, 0 ≤ ρ → (∀ k,|𝓅 (d k)| ≤ ρ) → ∀ (f g:𝒢 N → W), (∑ u, (∏ k,𝒮 (𝓒 (d k) Å) (u k))*f u=0) → (∑ v, (∏ k,𝒮 (𝓗 (d k) Å) (v k))*g v=0) → |∑ u:𝒢 N,∑ v:𝒢 N,(∏ k:Ç N,d k (u k,v k))*f u*g v| ≤ ρ*Ã (∑ u,(∏ k,𝒮 (𝓒 (d k) Å) (u k))*(f u)^2)*Ã (∑ v,(∏ k,𝒮 (𝓗 (d k) Å) (v k))*(g v)^2)
 | 0,d,_,_,ρ,hρ,_,f,g,hf,hg => by simp only[Finset.univ_unique,Finset.sum_singleton,Fin.prod_univ_zero,İ] at hf hg ⊢;rw[hf,ū,Ŷ];positivity
 | n+1,d,w,y,ρ,hρ,he,f,g,hf,hg => by
  let e:=Fin.consEquiv (λ _:Ç (n+1)↦È)
  let l:=λ k:Ç n↦d k.succ
  let o:=𝓒 (d 0) Å;let m:=𝓗 (d 0) Å
  let A:=λ a:𝒢 n↦∏ k,𝒮 (𝓒 (l k) Å) (a k)
  let t:=λ c:𝒢 n↦∏ k,𝒮 (𝓗 (l k) Å) (c k)
  have S:∀ k b,𝓒 (d k) b=𝒮 (𝓒 (d k) Å) b:=λ k b↦by
   cases b
   · have:𝓒 (d k) Å+𝓒 (d k) Æ=1:=by simp only[𝓒,Ϗ];rw[← y k,ś];simp
     simp[𝒮];linarith
   · simp[𝒮]
  have R:∀ k b,𝓗 (d k) b=𝒮 (𝓗 (d k) Å) b:=λ k b↦by
   cases b
   · have:𝓗 (d k) Å+𝓗 (d k) Æ=1:=by simp only[𝓗,Ϗ];rw[← y k,ś];simp;ring
     simp[𝒮];linarith
   · simp[𝒮]
  have K:∀ k b,0 ≤ 𝒮 (𝓒 (d k) Å) b:=λ k b↦by rw[← S];exact Ķ λ _ _↦w k _
  have J:∀ k b,0 ≤ 𝒮 (𝓗 (d k) Å) b:=λ k b↦by rw[← R];exact Ķ λ _ _↦w k _
  have Q:∑ a:𝒢 n,A a=1:=by simpa[A,𝒮] using (Γ λ k b↦𝒮 (𝓒 (l k) Å) b).symm
  have V:∑ c:𝒢 n,t c=1:=by simpa[t,𝒮] using (Γ λ k b↦𝒮 (𝓗 (l k) Å) b).symm
  let s:È → W:=λ b↦∑ a,A a*f (e (b,a))
  let q:È → W:=λ b↦∑ c,t c*g (e (b,c))
  let r:È → 𝒢 n → W:=λ b a↦f (e (b,a))-s b
  let p:È → 𝒢 n → W:=λ b c↦g (e (b,c))-q b
  have D:∀ b,∑ a,A a*r b a=0:=λ b↦by simp_rw[r,õ,Β,← ŉ,Q,İ];exact ł _
  have B:∀ b,∑ c,t c*p b c=0:=λ b↦by simp_rw[p,õ,Β,← ŉ,V,İ];exact ł _
  have 𝖏:∀ F:𝒢 (n+1) → W,∑ u,(∏ k,𝒮 (𝓒 (d k) Å) (u k))*F u=∑ b,𝒮 o b*∑ a,A a*F (e (b,a)):=λ F↦by rw[← Τ e,ś];exact Û rfl λ b _↦by rw[ø];exact Û rfl λ a _↦by simp only[e,ĕ,ϳ,ĩ,Ī,o,A,l];ring
  have 𝖍:∀ G:𝒢 (n+1) → W,∑ v,(∏ k,𝒮 (𝓗 (d k) Å) (v k))*G v=∑ b,𝒮 m b*∑ c,t c*G (e (b,c)):=λ G↦by rw[← Τ e,ś];exact Û rfl λ b _↦by rw[ø];exact Û rfl λ c _↦by simp only[e,ĕ,ϳ,ĩ,Ī,m,t,l];ring
  have 𝖐:∑ b,𝒮 o b*s b=0:=by rw[← 𝖏 f];exact hf
  have 𝖎:∑ b,𝒮 m b*q b=0:=by rw[← 𝖍 g];exact hg
  let 𝓨:È → W:=λ b↦∑ a,A a*(r b a)^2
  let 𝓫:È → W:=λ b↦∑ c,t c*(p b c)^2
  have H:∀ b,0 ≤ 𝓨 b:=λ b↦Ķ λ _ _↦Ô (Μ λ k _↦K k.succ _) (ĵ _)
  have E:∀ b,0 ≤ 𝓫 b:=λ b↦Ķ λ _ _↦Ô (Μ λ k _↦J k.succ _) (ĵ _)
  have hvf:∑ u,(∏ k,𝒮 (𝓒 (d k) Å) (u k))*(f u)^2=(∑ b,𝒮 o b*𝓨 b)+(∑ b,𝒮 o b*(s b)^2):=by
   rw[𝖏 (λ u↦(f u)^2),← Ů];refine Û rfl λ b _↦?_;rw[← ď];congr 1
   have P:∀ a,A a*(f (e (b,a)))^2=A a*(r b a)^2+2*s b*(A a*r b a)+A a*(s b)^2:=λ a↦by simp only[r];ring
   simp_rw[P,Ů,← ø,D b,Ŏ,ť,← ŉ,Q,İ];rfl
  have hvg:∑ v,(∏ k,𝒮 (𝓗 (d k) Å) (v k))*(g v)^2=(∑ b,𝒮 m b*𝓫 b)+(∑ b,𝒮 m b*(q b)^2):=by
   rw[𝖍 (λ v↦(g v)^2),← Ů];refine Û rfl λ b _↦?_;rw[← ď];congr 1
   have P:∀ c,t c*(g (e (b,c)))^2=t c*(p b c)^2+2*q b*(t c*p b c)+t c*(q b)^2:=λ c↦by simp only[p];ring
   simp_rw[P,Ů,← ø,B b,Ŏ,ť,← ŉ,V,İ];rfl
  have M:∀ a:𝒢 n,∑ c:𝒢 n,∏ k,l k (a k,c k)=A a:=λ a↦by rw[← Γ λ k j↦l k (a k,j)];exact Ż rfl λ k _↦S k.succ (a k)
  have 𝖌:∀ c:𝒢 n,∑ a:𝒢 n,∏ k,l k (a k,c k)=t c:=λ c↦by rw[← Γ λ k i↦l k (i,c k)];exact Ż rfl λ k _↦R k.succ (c k)
  have hcov:∑ u,∑ v,(∏ k,d k (u k,v k))*f u*g v=(∑ i,∑ j,d 0 (i,j)*∑ a,∑ c,(∏ k,l k (a k,c k))*r i a*p j c)+(∑ i,∑ j,d 0 (i,j)*s i*q j):=by
   rw[← Τ e,ś]
   have hsp:∀ (i:È) (a:𝒢 n),∑ v,(∏ k,d k (e (i,a) k,v k))*f (e (i,a))*g v=∑ j,d 0 (i,j)*∑ c:𝒢 n,(∏ k,l k (a k,c k))*f (e (i,a))*g (e (j,c)):=λ i a↦by rw[← Τ e,ś];exact Û rfl λ j _↦by rw[ø];exact Û rfl λ c _↦by simp only[e,ĕ,ϳ,ĩ,Ī,l];ring
   simp_rw[hsp]
   refine (Û rfl λ i _↦Ű.trans (Û rfl λ j _↦(ø _ _ _).symm)).trans ?_;rw[← Ů];refine Û rfl λ i _↦?_;rw[← Ů];refine Û rfl λ j _↦?_;rw[Ş,← ď];congr 1
   have hexp:∀ (a c:𝒢 n),(∏ k,l k (a k,c k))*f (e (i,a))*g (e (j,c))=(∏ k,l k (a k,c k))*r i a*p j c+q j*((∏ k,l k (a k,c k))*r i a)+s i*((∏ k,l k (a k,c k))*p j c)+s i*q j*(∏ k,l k (a k,c k)):=λ _ _↦by simp only[r,p];ring
   simp_rw[hexp,Ů];simp_rw[← ø]
   have h1:∑ a:𝒢 n,∑ c:𝒢 n,(∏ k,l k (a k,c k))*r i a=0:=by simp_rw[← ŉ,M];exact D i
   have h2:∑ a:𝒢 n,∑ c:𝒢 n,(∏ k,l k (a k,c k))*p j c=0:=by rw[Ű];simp_rw[← ŉ,𝖌];exact B j
   have h3:∑ a:𝒢 n,∑ c:𝒢 n,∏ k,l k (a k,c k)=1:=by simp_rw[M];exact Q
   rw[h1,h2,h3];ring
  have hT1:|∑ i,∑ j,d 0 (i,j)*∑ a,∑ c,(∏ k,l k (a k,c k))*r i a*p j c| ≤ ρ*Ã (∑ b,𝒮 o b*𝓨 b)*Ã (∑ b,𝒮 m b*𝓫 b):=by
   have O:|∑ i,∑ j,d 0 (i,j)*∑ a,∑ c,(∏ k,l k (a k,c k))*r i a*p j c| ≤ ρ*∑ i,∑ j,d 0 (i,j)*(Ã (𝓨 i)*Ã (𝓫 j)):=
    (Ϸ _ _).trans ((Ĝ λ i _↦(Ϸ _ _).trans (Ĝ λ j _↦show |d 0 (i,j)*∑ a,∑ c,(∏ k,l k (a k,c k))*r i a*p j c| ≤ ρ*(d 0 (i,j)*(Ã (𝓨 i)*Ã (𝓫 j))) by rw[Ř,ģ (w 0 (i,j))];exact (𝖚 (Ñ (𝕌 l (λ k↦w k.succ) (λ k↦y k.succ) hρ (λ k↦he k.succ) (r i) (p j) (D i) (B j)) (w 0 _))) (by ring))).trans_eq (by simp_rw[← ø]))
   have hcs:(∑ i,∑ j,d 0 (i,j)*(Ã (𝓨 i)*Ã (𝓫 j)))^2 ≤ (∑ b,𝒮 o b*𝓨 b)*(∑ b,𝒮 m b*𝓫 b):=by
    have hq:=ᾶ (Þ:Finset (È×È)) (λ z↦Ã (d 0 z)*Ã (𝓨 z.1)) (λ z↦Ã (d 0 z)*Ã (𝓫 z.2))
    rw[show ∑ z:È×È,(Ã (d 0 z)*Ã (𝓨 z.1))*(Ã (d 0 z)*Ã (𝓫 z.2))=∑ i,∑ j,d 0 (i,j)*(Ã (𝓨 i)*Ã (𝓫 j)) by rw[ś];exact Û rfl λ _ _↦Û rfl λ _ _↦by rw[show (Ã (d 0 _)*Ã (𝓨 _))*(Ã (d 0 _)*Ã (𝓫 _))=(Ã (d 0 _)*Ã (d 0 _))*(Ã (𝓨 _)*Ã (𝓫 _)) by ring,ό (w 0 _)],
      show ∑ z:È×È,(Ã (d 0 z)*Ã (𝓨 z.1))^2=∑ b,𝒮 o b*𝓨 b by rw[ś];exact Û rfl λ i _↦by simp_rw[ĥ,Ĩ (w 0 _),Ĩ (H i),← ŉ];rw[← S 0 i];rfl,
      show ∑ z:È×È,(Ã (d 0 z)*Ã (𝓫 z.2))^2=∑ b,𝒮 m b*𝓫 b by rw[ś,Ű];exact Û rfl λ j _↦by simp_rw[ĥ,Ĩ (w 0 _),Ĩ (E j),← ŉ];rw[← R 0 j];rfl] at hq
    exact hq
   have L:0 ≤ ∑ b,𝒮 o b*𝓨 b:=Ķ λ b _↦Ô (K 0 b) (H b)
   have Y:0 ≤ ∑ b,𝒮 m b*𝓫 b:=Ķ λ b _↦Ô (J 0 b) (E b)
   have hcs2:∑ i,∑ j,d 0 (i,j)*(Ã (𝓨 i)*Ã (𝓫 j)) ≤ Ã (∑ b,𝒮 o b*𝓨 b)*Ã (∑ b,𝒮 m b*𝓫 b):=by rw[← Ł L];exact (ῂ (Ķ λ _ _↦Ķ λ _ _↦Ô (w 0 _) (Ô (Č _) (Č _))) (Ô L Y)).mpr hcs
   exact O.trans ((𝖚 (Ñ hcs2 hρ)) (by ring))
  have hT2:|∑ i,∑ j,d 0 (i,j)*s i*q j| ≤ ρ*Ã (∑ b,𝒮 o b*(s b)^2)*Ã (∑ b,𝒮 m b*(q b)^2):=
   (𝔹 (w 0) (y 0) s q 𝖐 𝖎).trans (ě (ě (he 0) (Č _)) (Č _))
  rw[hcov,hvf,hvg]
  have U:0 ≤ ∑ b,𝒮 o b*𝓨 b:=Ķ λ b _↦Ô (K 0 b) (H b)
  have T:0 ≤ ∑ b,𝒮 o b*(s b)^2:=Ķ λ b _↦Ô (K 0 b) (ĵ _)
  have hB1:0 ≤ ∑ b,𝒮 m b*𝓫 b:=Ķ λ b _↦Ô (J 0 b) (E b)
  have hB2:0 ≤ ∑ b,𝒮 m b*(q b)^2:=Ķ λ b _↦Ô (J 0 b) (ĵ _)
  have h2cs:Ã (∑ b,𝒮 o b*𝓨 b)*Ã (∑ b,𝒮 m b*𝓫 b)+Ã (∑ b,𝒮 o b*(s b)^2)*Ã (∑ b,𝒮 m b*(q b)^2) ≤ Ã ((∑ b,𝒮 o b*𝓨 b)+(∑ b,𝒮 o b*(s b)^2))*Ã ((∑ b,𝒮 m b*𝓫 b)+(∑ b,𝒮 m b*(q b)^2)):=by
   rw[← Ł (ŵ U T)];refine (ῂ (ŵ (Ô (Č _) (Č _)) (Ô (Č _) (Č _))) (Ô (ŵ U T) (ŵ hB1 hB2))).mpr ?_
   nlinarith[ĵ (Ã (∑ b,𝒮 o b*𝓨 b)*Ã (∑ b,𝒮 m b*(q b)^2)-Ã (∑ b,𝒮 o b*(s b)^2)*Ã (∑ b,𝒮 m b*𝓫 b)),Ĩ U,Ĩ T,Ĩ hB1,Ĩ hB2]
  exact ((Ξ _ _).trans (ŗ hT1 hT2)).trans (by linarith[Ñ h2cs hρ])
lemma Ww {N:ℕ} (d:Ç N → È×È → W) (w:∀ k x,0 ≤ d k x) (y:∀ k,∑ x,d k x=1) {ρ:W} (h:0 ≤ ρ) (_hc:ρ ≤ 1) (e:∀ k,|𝓅 (d k)| ≤ ρ) (f g:(𝒢 N) → W):
 let a:=λ k↦𝓒 (d k) Å;let c:=λ k↦𝓗 (d k) Å;let n:=λ u:𝒢 N↦∏ k:Ç N,𝒮 (a k) (u k);let o:=λ v:𝒢 N↦∏ k:Ç N,𝒮 (c k) (v k);let q:=∑ u,n u*f u;let s:=∑ v,o v*g v
 |∑ u:𝒢 N,∑ v:𝒢 N,(∏ k:Ç N,d k (u k,v k))*(f u-q)*(g v-s)| ≤ ρ*Ã (∑ u,n u*(f u-q)^2)*Ã (∑ v,o v*(g v-s)^2):=by
 intro a c n o q s
 have j:∑ u:𝒢 N,n u=1:=by simpa[n,𝒮] using (Γ λ k b↦𝒮 (a k) b).symm
 have i:∑ v:𝒢 N,o v=1:=by simpa[o,𝒮] using (Γ λ k b↦𝒮 (c k) b).symm
 exact 𝕌 d w y h e (λ u↦f u-q) (λ v↦g v-s) (by simp_rw[õ,Β,← ŉ];change q-(∑ u,n u)*q=0;rw[j,İ,ł]) (by simp_rw[õ,Β,← ŉ];change s-(∑ v,o v)*s=0;rw[i,İ,ł])
def 𝓂 (b a:W):È×È → W
 | (Å,Å) => Ê b a | (Å,Æ) => b-Ê b a | (Æ,Å) => a-Ê b a | (Æ,Æ) => 1-ᾂ b a
lemma 𝔨 {c d:W} (e:0 ≤ c) (g:c ≤ 1) (i:0 ≤ d) (j:d ≤ 1) (x:È×È):0 ≤ 𝓂 c d x:=by rcases x with ⟨_ | _,_ | _⟩ <;> simp only[𝓂] <;> [linarith[ἢ g j];linarith[ἠ c d];linarith[ἤ c d];exact Ἅ e i]
lemma 𝔠 (c d:W):∑ x:È×È,𝓂 c d x=1:=by rw[ś];simp only[Ϗ,𝓂];linarith[min_add_max c d]
lemma 𝔙 (c d:W):𝓒 (𝓂 c d) Å=c:=by simp[𝓒,𝓂]
lemma 𝓿 (d c:W):𝓗 (𝓂 d c) Å=c:=by simp[𝓗,𝓂]
lemma 𝓣 (d c:W):𝓅 (𝓂 (1-d) (1-c))=𝓅 (𝓂 d c):=by
 dsimp[𝓅];rw[𝔙,𝓿,𝔙,𝓿];simp only[𝓂,Ὰ]
 have a:Ê (1-d) (1-c)-(1-d)*(1-c)=Ê d c-d*c:=by rcases ἔ d c with h | h <;> [rw[Θ h,ż (by linarith)];rw[ż h,Θ (by linarith)]] <;> ring
 have b:(1-d)*d*((1-c)*c)=d*(1-d)*(c*(1-c)):=by ring
 rw[show (1-d)*d=d*(1-d) by ring,show (1-c)*c=c*(1-c) by ring,a]
lemma W2 {d c:W} (s:0 ≤ d) (f:d ≤ 1) (t:0 ≤ c) (b:c ≤ 1):|𝓅 (𝓂 d c)| *Ã d*Ã c ≤ Ê d c:=by
 dsimp[𝓅];rw[𝔙,𝓿];split_ifs with a
 · simp only[𝓂]
   have k:0 ≤ Ê d c-d*c:=by rcases ἔ d c with h | h <;> [rw[Θ h];rw[ż h]] <;> nlinarith
   have e:0 < d:=by nlinarith
   have l:0 < c:=by nlinarith
   have g:0 < 1-d:=by nlinarith
   have i:0 < 1-c:=by nlinarith
   rw[ᾷ,ģ k,Ž (ő.mpr (ο a.1 a.2)),show Ã (d*(1-d)*(c*(1-c)))=Ã ((1-d)*(1-c))*(Ã d*Ã c) by rw[show d*(1-d)*(c*(1-c))=((1-d)*(1-c))*(d*c) by ring,Ł (by positivity),Ł (Ŋ e)],
     show (Ê d c-d*c)/(Ã ((1-d)*(1-c))*(Ã d*Ã c))*Ã d*Ã c=(Ê d c-d*c)/Ã ((1-d)*(1-c)) by field_simp[mul_ne_zero (Ἓ (ő.mpr e)) (Ἓ (ő.mpr l))],ϒ (ő.mpr (ο g i))]
   rcases ἔ d c with h | h
   · rw[Θ h];have:(1-c) ≤ Ã ((1-d)*(1-c)):=(Ų (Ŋ i)).symm.trans_le (ľ (by nlinarith));nlinarith
   · rw[ż h];have:(1-d) ≤ Ã ((1-d)*(1-c)):=(Ų (Ŋ g)).symm.trans_le (ľ (by nlinarith));nlinarith
 · simp only[Ŷ,ū];exact Ἅ s t
lemma XZ {d c:W} (f:0 ≤ d) (e:d ≤ 1) (b:0 ≤ c) (a:c ≤ 1):|𝓅 (𝓂 d c)| *Ã (1-d)*Ã (1-c) ≤ Ê (1-d) (1-c):=by
 rw[← 𝓣];exact W2 (by linarith) (by linarith) (by linarith) (by linarith)
lemma Wx {h q:W} (i:0 < h) (j:0 ≤ q):Ê 1 (h*q)*Ã q ≤ Ã h*q:=by
 rcases ἔ (h*q) 1 with hle | hge
 · rw[ż hle,show h*q*Ã q=Ã h*q*Ã (h*q) by rw[Ł (Ŋ i)];linear_combination q*Ã q*(ό (Ŋ i)).symm]
   nlinarith[show Ã (h*q) ≤ 1 by rw[← ῡ];exact ľ hle,Ô (Č h) j]
 · rw[Θ hge,İ];have d:1 ≤ Ã h*Ã q:=by rw[← Ł (Ŋ i),← ῡ];exact ľ hge
   have c:=ě d (Č q);rwa[İ,Ş,ό j] at c
lemma 𝕧 {d c:W} (g:0 ≤ d) (i:d ≤ 1) (e:0 ≤ c) (j:c ≤ 1):|𝓅 (𝓂 d c)| *Ã d ≤ Ã c:=by
 rcases ἷ e with rfl | hpos
 · simp[𝓅,𝓿]
 · exact le_of_mul_le_mul_right ((𝖚 (Ĥ (W2 g i e j) (ἠ d c))) (ό (Ŋ hpos)).symm) (ő.mpr hpos)
lemma Yz {d c:W} (e:0 ≤ d) (g:d ≤ 1) (i:0 ≤ c) (j:c ≤ 1):|𝓅 (𝓂 d c)| *Ã (1-d) ≤ Ã (1-c):=by
 rw[← 𝓣];exact 𝕧 (by linarith) (by linarith) (by linarith) (by linarith)
lemma XE {h L C2 r1 r2 q2 ρ:W} (t:0 < h) (F:1 ≤ L) (p:1 ≤ C2) (e:0 ≤ r1) (b:0 ≤ r2) (v:0 ≤ q2) (u:0 ≤ ρ) (o:ρ ≤ 1) (q:ρ*Ã r1 ≤ Ã r2) (s:r2 ≤ 2*q2+C2*(L/h)):Ê 1 (h*q2)*ρ*(Ã (r1*L/h)+L/h)*(Ã (r2*L/h)+L/h) ≤ (3*C2+7)*(L^2/h)*q2:=by
 have w:0 < L:=by linarith
 have c:0 < L/h:=Κ w t;have x:Ê 1 (h*q2) ≤ 1:=ἤ _ _;have g:Ê 1 (h*q2) ≤ h*q2:=ἠ _ _;have d:0 ≤ Ê 1 (h*q2):=Ἅ Ἒ (by positivity)
 have k:L ≤ L^2:=by nlinarith
 have i:Ã L ≤ L:=by nlinarith[Ĩ (Ŋ w),Č L]
 have y:Ã r2 ≤ 2*Ã q2+C2*Ã (L/h):=(𝖚 (ľ (s.trans (show 2*q2+C2*(L/h) ≤ (2*Ã q2+C2*Ã (L/h))^2 by rw[show (2*Ã q2+C2*Ã (L/h))^2=4*(Ã q2)^2+4*C2*Ã q2*Ã (L/h)+C2^2*(Ã (L/h))^2 by ring,Ĩ v,Ĩ (Ŋ c)];nlinarith[show C2 ≤ C2^2 by nlinarith,show 0 ≤ 4*C2*Ã q2*Ã (L/h) by positivity])))) (Ų (by positivity))
 have J:Ê 1 (h*q2)*Ã r2*Ã (L/h)*(L/h) ≤ (C2+2)*(L^2/h)*q2:=by
  have z:Ê 1 (h*q2)*Ã r2*Ã (L/h)*(L/h) ≤ 2*(Ê 1 (h*q2)*Ã q2)*Ã (L/h)*(L/h)+C2*Ê 1 (h*q2)*(L/h)*(L/h):=by have E:=ě (Ñ y d) (Ô (Č (L/h)) (Ŋ c));have a:=Ĩ (Ŋ c);linarith[show Ê 1 (h*q2)*(2*Ã q2+C2*Ã (L/h))*(Ã (L/h)*(L/h))=2*(Ê 1 (h*q2)*Ã q2)*Ã (L/h)*(L/h)+C2*Ê 1 (h*q2)*(Ã (L/h))^2*(L/h) by ring,show Ê 1 (h*q2)*Ã r2*(Ã (L/h)*(L/h))=Ê 1 (h*q2)*Ã r2*Ã (L/h)*(L/h) by ring,show C2*Ê 1 (h*q2)*(Ã (L/h))^2*(L/h)=C2*Ê 1 (h*q2)*(L/h)*(L/h) by rw[a]]
  have H:2*(Ê 1 (h*q2)*Ã q2)*Ã (L/h)*(L/h) ≤ 2*(L^2/h)*q2:=by
   have D:=ě (Wx t v) (by positivity:0 ≤ 2*(Ã (L/h)*(L/h)))
   have j:Ã h*Ã (L/h)=Ã L:=by rw[υ (Ŋ w),mul_div_cancel₀ _ (Ἓ (ő.mpr t))]
   have B:=ě i (by positivity:0 ≤ (L/h)*q2)
   have b:2*(Ã h*q2)*Ã (L/h)*(L/h)=2*Ã L*(L/h)*q2:=by rw[← j];ring
   linarith[show 2*L*(L/h)*q2=2*(L^2/h)*q2 by ring]
  have G:C2*Ê 1 (h*q2)*(L/h)*(L/h) ≤ C2*(L^2/h)*q2:=by linarith[ě g (by positivity:0 ≤ C2*((L/h)*(L/h))),show C2*(h*q2)*(L/h)*(L/h)=C2*(L^2/h)*q2 by field_simp[Ἓ t]]
  linarith
 have n:Ê 1 (h*q2)*ρ*(Ã r1*Ã (L/h))*(Ã r2*Ã (L/h)) ≤ (C2+2)*(L^2/h)*q2:=by
  have D:Ê 1 (h*q2)*ρ*(Ã r1*Ã (L/h))*(Ã r2*Ã (L/h)) ≤ Ê 1 (h*q2)*(2*q2+C2*(L/h))*(L/h):=by
   rw[show Ê 1 (h*q2)*ρ*(Ã r1*Ã (L/h))*(Ã r2*Ã (L/h))=Ê 1 (h*q2)*(ρ*Ã r1)*Ã r2*(Ã (L/h))^2 by ring,Ĩ (Ŋ c)]
   exact (ě (ě (Ñ q d) (Č _)) (Ŋ c)).trans ((show Ê 1 (h*q2)*Ã r2*Ã r2*(L/h)=Ê 1 (h*q2)*r2*(L/h) by rw[Ş (Ê 1 (h*q2)),ό b]).trans_le (ě (Ñ s d) (Ŋ c)))
  have B:=ě x (by positivity:0 ≤ 2*((L/h)*q2));have A:=ě g (by positivity:0 ≤ C2*(L/h)^2);have r:=ě (ς k (Ŋ t)) v
  linarith[show C2*(h*q2)*(L/h)^2=C2*(L^2/h)*q2 by field_simp[Ἓ t]]
 have m:Ê 1 (h*q2)*ρ*(Ã r1*Ã (L/h))*(L/h) ≤ (C2+2)*(L^2/h)*q2:=by linarith[ě (Ñ q d) (Ô (Č (L/h)) (Ŋ c))]
 have l:Ê 1 (h*q2)*ρ*(L/h)*(Ã r2*Ã (L/h)) ≤ (C2+2)*(L^2/h)*q2:=by linarith[ě o (by positivity:0 ≤ Ê 1 (h*q2)*((L/h)*(Ã r2*Ã (L/h))))]
 have f:Ê 1 (h*q2)*ρ*(L/h)*(L/h) ≤ (L^2/h)*q2:=by linarith[ě (Ū g o u (by positivity)) (Ô (Ŋ c) (Ŋ c)),show (h*q2)*1*(L/h)*(L/h)=(L^2/h)*q2 by field_simp[Ἓ t]]
 rw[Ἄ,Ł e,Ἄ,Ł b]
 linarith[show Ê 1 (h*q2)*ρ*(Ã r1*Ã (L/h)+L/h)*(Ã r2*Ã (L/h)+L/h)=Ê 1 (h*q2)*ρ*(Ã r1*Ã (L/h))*(Ã r2*Ã (L/h))+Ê 1 (h*q2)*ρ*(Ã r1*Ã (L/h))*(L/h)+Ê 1 (h*q2)*ρ*(L/h)*(Ã r2*Ã (L/h))+Ê 1 (h*q2)*ρ*(L/h)*(L/h) by ring]
def 𝒩 (P:Õ W) (t:W):W:=𝖜 (P (ᾄ t))
def 𝓔 (P:Õ W) (t:W):W:=𝖜 (P (Ò t))
def 𝒲 (P:Õ W) (u:W):W:=sInf {x:W | u ≤ 𝒩 P x}
def 𝒰 (p:W) (P:Õ W):W:=𝖜 ((∫⁻ x,(Â |x|)^(2*p) ∂P)^(1/2:W))
section
open Set (Iic Ioi Ioo Ioc Ico Iio indicator EqOn Ioo_subset_Ioo Ioi_subset_Ioi Ioc_subset_Ioi_self Ioc_union_Ioi_eq_Ioi Ioc_disjoint_Ioi_same Ico_union_Ico_eq_Ico Iic_subset_Iic Ioi_subset_Ici_self compl_Iic)
open ENNReal (ofReal ofReal_sub ofReal_zero ofReal_one ofReal_pos ofReal_eq_zero ofReal_lt_top ofReal_ne_top toReal_nonneg toReal_mul toReal_inv toReal_rpow toReal_mono toReal_one toReal_sub_of_le one_ne_top mul_lt_top add_lt_top one_lt_top inv_lt_top inv_mul_cancel)
open Real (one_rpow zero_rpow div_rpow one_lt_rpow rpow_lt_rpow rpow_add sqrt_le_one log_rpow volume_Ioc rpow_one volume_Ico enorm_eq_ofReal)
open intervalIntegral (integral_of_le intervalIntegrable_rpow')
abbrev 𝓢:Į (W×W):={z | z.1 < z.2}
abbrev 𝔄 (x y:W):Į (W×W):={w | w.1 < w.2 ∧ x ≤ w.1 ∧ w.2 < y}
abbrev 𝔐 (s t:W):Į (W×W):={z | z.1 ≤ s ∧ t < z.2}
abbrev 𝒶 (p:W) (w:W×W):W:=p*(p-1)*(w.2-w.1)^(p-2)
abbrev 𝓬 (p:W) (w:W×W):Z:=Â (𝒶 p w)
lemma 𝓷:Ũ 𝓢:=Ἠ â Ü
lemma 𝕗 (s t:W):Ũ (𝔐 s t):=(𝖛 (ἓ â Ó)) (Ἠ Ó Ü)
lemma VY (x y:W):Ũ (𝔄 x y):=(𝖛 𝓷) ((𝖛 (ἓ Ó â)) (Ἠ Ü Ó))
lemma 𝔲 (p:W):ß (𝓬 p):=𝖓 (Ó.mul ((𝖔 (Ü.sub â)) _))
lemma 𝕋 (P:Õ W) [é P] (t:W):𝒩 P t=ProbabilityTheory.cdf P t:=by rw[ProbabilityTheory.cdf_eq_real,measureReal_def,𝒩]
lemma 𝒵 (P:Õ W) (t:W):0 ≤ 𝒩 P t:=Ἂ
lemma 𝓉 (P:Õ W) [é P] (t:W):𝒩 P t ≤ 1:=by rw[𝕋];exact ProbabilityTheory.cdf_le_one P t
lemma 𝕟 (P:Õ W) [é P] (t:W):Â (𝒩 P t)=P (ᾄ t):=by rw[𝒩,Ϧ (Ἰ P _)]
lemma 𝓽 (P:Õ W) [é P] (t:W):𝓔 P t=1-𝒩 P t:=by unfold 𝓔 𝒩;rw[compl_Iic.symm,measure_compl ἱ (Ἰ P _),ϝ,Ἡ (by simpa using Ὶ) Ε,ῐ]
lemma 𝔬 (P:Õ W) (t:W):0 ≤ 𝓔 P t:=Ἂ
lemma WP (P:Õ W) [é P] (t:W):𝓔 P t ≤ 1:=by rw[𝓽];linarith[𝒵 P t]
lemma VZ (P:Õ W) [é P] (t:W):Â (𝓔 P t)=P (Ò t):=by rw[𝓔,Ϧ (Ἰ P _)]
lemma 𝕸 (P:Õ W) [é P]:Monotone (𝒩 P):=λ _ _ h↦ι (Ἰ P _) (ᾆ (Iic_subset_Iic.mpr h))
lemma 𝓚 (P:Õ W) [é P]:ß (𝒩 P):=(𝕸 P).measurable
lemma 𝔾 (P:Õ W) [é P]:ß (𝓔 P):=(show Antitone (𝓔 P) from λ _ _ h↦by rw[𝓽,𝓽];linarith[𝕸 P h]).measurable
lemma U0 (P:Õ W) [é P] {u:W} (c:u < 1):{x:W | u ≤ 𝒩 P x}.Nonempty:=by rcases ((ProbabilityTheory.tendsto_cdf_atTop P).eventually (Ioi_mem_nhds c)).exists with ⟨x,a⟩;exact⟨x,by change u ≤ 𝒩 P x;rw[𝕋];exact a.le⟩
lemma VW (P:Õ W) [é P] {u:W} (d:0 < u):BddBelow {x:W | u ≤ 𝒩 P x}:=by
 rcases Filter.eventually_atBot.mp ((ProbabilityTheory.tendsto_cdf_atBot P).eventually (Iio_mem_nhds d)) with ⟨M,a⟩
 exact⟨M,λ x e↦by by_contra h;push Not at h;have c:=a x h.le;rw[← 𝕋] at c;exact not_lt_of_ge e c⟩
lemma 𝔊 (P:Õ W) [é P] {u:W} (i:u∈ᾇ (0:W) 1) (t:W):𝒲 P u ≤ t ↔ u ≤ 𝒩 P t:=by
 have d:=U0 P i.2;have c:=VW P i.1;refine⟨λ g↦?_,λ h↦csInf_le c h⟩
 have e:ì (𝒩 P) (nhdsWithin t (Ò t)) (nhds (𝒩 P t)):=by rw[𝕋];exact (((ProbabilityTheory.cdf P).right_continuous t).mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)).congr λ x↦(𝕋 P x).symm
 refine ge_of_tendsto e ?_;filter_upwards [self_mem_nhdsWithin] with y hy
 rcases (csInf_lt_iff c d).mp (g.trans_lt hy) with ⟨x,b,a⟩;exact b.trans (𝕸 P a.le)
lemma 𝔱 (P:Õ W) [é P]:MonotoneOn (𝒲 P) (ᾇ (0:W) 1):=λ _ hu _ hv h↦csInf_le_csInf (VW P hu.1) (U0 P hv.2) λ _ c↦h.trans c
lemma 𝓶 (P:Õ W) [é P]:ß (𝒲 P):=measurable_of_Iic λ t↦by
 have e:∀ (s:Į W) (c:W),Ũ s → (∀ u∈s,𝒲 P u=c) → Ũ ((𝒲 P) ⁻¹' ᾄ t ∩ s):=λ s c a h↦by
  by_cases j:c ≤ t <;> [convert a;convert ℰ] <;> (ext u;by_cases d:u∈s <;> simp[d,h,j])
 have g:∀ u∈ᾄ (0:W),𝒲 P u=0:=λ u d↦by rw[𝒲,show {x:W | u ≤ 𝒩 P x}=Ð from Set.eq_univ_iff_forall.mpr λ x↦d.trans (𝒵 P x),Real.sInf_univ]
 have i:∀ u∈Ò (1:W),𝒲 P u=0:=λ u d↦by rw[𝒲,show {x:W | u ≤ 𝒩 P x}=∅ from Set.eq_empty_iff_forall_notMem.mpr λ x l↦not_le_of_gt ((𝓉 P x).trans_lt d) l,Real.sInf_empty]
 have k:ᾄ (0:W) ∪ ᾇ (0:W) 1 ∪ {1} ∪ Ò 1=Ð:=by
  ext u;simp only[Set.mem_union,Ἱ,Set.mem_Ioo,Ὓ,ἵ,Set.mem_univ,iff_true]
  rcases Ή u 0 with h | h
  · exact ᾐ (ᾐ (ᾐ h))
  · rcases Ĳ u 1 with h1 | h1 | h1
    · exact ᾐ (ᾐ (ῃ ⟨h,h1⟩))
    · exact ᾐ (ῃ h1)
    · exact ῃ h1
 rw[show (𝒲 P) ⁻¹' ᾄ t=((𝒲 P) ⁻¹' ᾄ t ∩ ᾄ 0) ∪ ((𝒲 P) ⁻¹' ᾄ t ∩ ᾇ (0:W) 1) ∪ ((𝒲 P) ⁻¹' ᾄ t ∩ {1}) ∪ ((𝒲 P) ⁻¹' ᾄ t ∩ Ò 1) by rw[← ὶ,← ὶ,← ὶ,k,Set.inter_univ]]
 refine (((e _ 0 ἱ g).union ?_).union (e _ (𝒲 P 1) (έ 1) λ _ d↦by rw[Ὓ.mp d])).union (e _ 0 ἥ i)
 rw[show (𝒲 P) ⁻¹' ᾄ t ∩ ᾇ (0:W) 1=ᾄ (𝒩 P t) ∩ ᾇ (0:W) 1 by ext u;simp only[ᾥ,Ἴ,Ἱ];exact and_congr_left λ d↦𝔊 P d t];exact (𝖛 ἱ) Ὗ
lemma 𝕡 (x:W):Â (ᾂ x 0)=Â x:=by rcases ἔ x 0 with h | h <;> [rw[Ἑ h,Ā,ofReal_eq_zero.mpr h];rw[ἕ h]]
lemma 𝖁 {a b:W} (d:0 ≤ a) (e:b ≤ 1):Ë (ᾇ (0:W) 1 ∩ {u:W | a < u ∧ u ≤ b})=Â (ᾂ (b-a) 0):=by
 have c:ῧ a b \ {(1:W)} ⊆ ᾇ (0:W) 1 ∩ ῧ a b:=λ u ⟨⟨h1,h2⟩,hne⟩↦⟨⟨d.trans_lt h1,lt_of_le_of_ne (h2.trans e) (mt Ὓ.mpr hne)⟩,h1,h2⟩
 change Ë (ᾇ (0:W) 1 ∩ ῧ a b)=_;rw[κ (ᾆ Set.inter_subset_right) ((measure_sdiff_null ὢ).symm.le.trans (ᾆ c)),volume_Ioc,𝕡]
lemma 𝕏 (P:Õ W) [é P]:(Ë.restrict (ᾇ (0:W) 1)).map (𝒲 P)=P:=by
 have:é (Ë.restrict (ᾇ (0:W) 1)):=⟨by rw[𝒞,ὃ,ſ,Ą]⟩
 have:é ((Ë.restrict (ᾇ (0:W) 1)).map (𝒲 P)):=ἆ (𝖑 (𝓶 P))
 refine Measure.ext_of_Iic _ P λ t↦?_;rw[Ν (𝓶 P) ἱ,ᾰ ((𝓶 P) ἱ),Set.inter_comm]
 rw[show ᾇ (0:W) 1 ∩ (𝒲 P) ⁻¹' ᾄ t=ᾇ (0:W) 1 ∩ {u:W | 0 < u ∧ u ≤ 𝒩 P t} by ext u;simp only[ᾥ,Set.mem_Ioo,Ἴ,Ἱ,ϣ];exact⟨λ ⟨hu,hl⟩↦⟨hu,hu.1,(𝔊 P hu t).mp hl⟩,λ ⟨hu,_,hl⟩↦⟨hu,(𝔊 P hu t).mpr hl⟩⟩,𝖁 Ĺ (𝓉 P t),ſ,𝕡,𝕟]
def 𝔇 (P Q:Õ W):Õ (W×W):=(Ë.restrict (ᾇ (0:W) 1)).map (λ u↦(𝒲 P u,𝒲 Q u))
lemma 𝕝 (P Q:Õ W) [é P] [é Q]:(𝔇 P Q).fst=P:=by unfold 𝔇 ï;rw[ŧ â ((𝖕 (𝓶 P)) (𝓶 Q))];exact 𝕏 P
lemma Vu (P Q:Õ W) [é P] [é Q]:(𝔇 P Q).snd=Q:=by unfold 𝔇 ô;rw[ŧ Ü ((𝖕 (𝓶 P)) (𝓶 Q))];exact 𝕏 Q
lemma Vj (P Q:Õ W) [é P] [é Q]:(𝔇 P Q).map ù=𝔇 Q P:=by unfold 𝔇;rw[ŧ Ρ ((𝖕 (𝓶 P)) (𝓶 Q))];rfl
lemma 𝕢 (P Q:Õ W) [é P] [é Q] (s t:W):𝔇 P Q (𝔐 s t)=Â (ᾂ (𝒩 P s-𝒩 Q t) 0):=by
 have c:=(𝖕 (𝓶 P)) (𝓶 Q);rw[𝔇,Ν c (𝕗 s t),ᾰ (c (𝕗 s t)),Set.inter_comm]
 rw[show ᾇ (0:W) 1 ∩ (λ u↦(𝒲 P u,𝒲 Q u)) ⁻¹' 𝔐 s t=ᾇ (0:W) 1 ∩ {u:W | 𝒩 Q t < u ∧ u ≤ 𝒩 P s} by
   ext u;simp only[ᾥ,Ἴ,ϣ];refine and_congr_right λ d↦?_
   have:=𝔊 P d s
   have:t < 𝒲 Q u ↔ 𝒩 Q t < u:=by rw[← Ἐ,← Ἐ,𝔊 Q d t]
   tauto,
  𝖁 (𝒵 Q t) (𝓉 P s)]
lemma 𝕖 {P:Õ W} [é P] {d:Õ (W×W)} (c:d.fst=P):é d:=⟨by
 have e:d.fst Ð=P Ð:=by rw[c]
 rw[Ὺ ĺ,Set.preimage_univ] at e;rw[e,ϝ]⟩
lemma 𝕛 {P Q:Õ W} [é P] [é Q] {c:Õ (W×W)} (d:c.fst=P) (e:c.snd=Q) (s t:W):Â (ᾂ (𝒩 P s-𝒩 Q t) 0) ≤ c (𝔐 s t):=by
 rcases Ή (𝒩 P s) (𝒩 Q t) with h | h
 · rw[Ἑ (ᾤ.mpr h),Ā];exact zero_le
 · rw[ἕ (ũ.mpr h.le),ofReal_sub _ (𝒵 Q t),𝕟,𝕟,tsub_le_iff_right,← d,← e,Ὺ ἱ,𝒜 ἱ]
   exact (ᾆ λ z g↦(Ή z.2 t).elim ῃ λ i↦ᾐ ⟨g,i⟩).trans (measure_union_le _ _)
lemma 𝕱 (a b:W):|a-b|=ᾂ (a-b) 0+ᾂ (b-a) 0:=by rcases ἔ a b with h | h <;> [rw[Ἑ (ᾤ.mpr h),ἕ (ũ.mpr h),ŷ,ϑ,ģ (ũ.mpr h)];rw[ἕ (ũ.mpr h),Ἑ (ᾤ.mpr h),ť,ģ (ũ.mpr h)]]
lemma Vk {c:Õ (W×W)} [é c]:∫⁻ z,Â (ᾂ (z.2-z.1) 0) ∂c=∫⁻ t:W,c (𝔐 t t):=by
 simp_rw[show ∀ z:W×W,Â (ᾂ (z.2-z.1) 0)=∫⁻ t:W,ᾀ (ᾠ z.1 z.2) (1:W → Z) t from λ z↦by rw[ῷ ὕ,Ἔ,𝕡]]
 have g:ß (λ p:(W×W)×W↦ᾀ (ᾠ p.1.1 p.1.2) (1:W → Z) p.2):=by rw[show (λ p:(W×W)×W↦ᾀ (ᾠ p.1.1 p.1.2) (1:W → Z) p.2)=ᾀ {p:(W×W)×W | p.1.1 ≤ p.2 ∧ p.2 < p.1.2} 1 by ext ⟨z,t⟩;simp[ᾀ]];exact measurable_one.indicator ((𝖛 (ἓ (â.comp â) Ü)) (Ἠ Ü (Ü.comp â)))
 rw[Ὣ (𝖑 g)];exact Ŧ λ t↦by rw[show (λ z:W×W↦ᾀ (ᾠ z.1 z.2) (1:W → Z) t)=ᾀ (𝔐 t t) 1 by ext z;simp[ᾀ],ῷ (𝕗 t t)]
lemma Vx {c:Õ (W×W)} [é c]:∫⁻ z,(Â |z.1-z.2|)^(1:W) ∂c=(∫⁻ t:W,c (𝔐 t t))+∫⁻ t:W,(c.map ù) (𝔐 t t):=by
 have d:ß (λ z:W×W↦Â (ᾂ (z.2-z.1) 0)):=𝖓 ((Ü.sub â).max Ó);have:é (c.map ù):=ἆ (𝖑 Ρ)
 rw[Ŧ λ z↦by rw[ⅎ,ϑ,𝕱,ŀ (ἒ _ _) (ἒ _ _)],ύ d,show (∫⁻ z,Â (ᾂ (z.1-z.2) 0) ∂c)=∫⁻ z,Â (ᾂ (z.2-z.1) 0) ∂(c.map ù) by rw[à d Ρ];rfl,Vk,Vk]
lemma Yn (P Q:Õ W) [é P] [é Q]:É 1 P Q=∫⁻ t:W,Â |𝒩 P t-𝒩 Q t|:=by
 have d:ß (λ t:W↦Â (ᾂ (𝒩 P t-𝒩 Q t) 0)):=𝖓 (((𝓚 P).sub (𝓚 Q)).max Ó)
 rw[show ∫⁻ t:W,Â |𝒩 P t-𝒩 Q t|=(∫⁻ t:W,Â (ᾂ (𝒩 P t-𝒩 Q t) 0))+∫⁻ t:W,Â (ᾂ (𝒩 Q t-𝒩 P t) 0) by rw[← ύ d];exact Ŧ λ t↦by rw[𝕱,ŀ (ἒ _ _) (ἒ _ _)]]
 refine κ (î ⟨𝔇 P Q,𝕝 P Q,Vu P Q⟩ (by have:é (𝔇 P Q):=𝕖 (𝕝 P Q);rw[Vx,Vj];exact ó (congrArg₂ (·+·) (Ŧ λ t↦𝕢 _ _ t t) (Ŧ λ t↦𝕢 _ _ t t)))) (le_iInf λ ⟨γ,hfst,hsnd⟩↦?_)
 have:é γ:=𝕖 hfst;rw[Vx];exact ŗ (ŕ λ t↦𝕛 hfst hsnd t t) (ŕ λ t↦𝕛 (by rw[ï,ŧ â Ρ];exact hsnd) (by rw[ô,ŧ Ü Ρ];exact hfst) t t)
lemma VE {r a b:W} (d:-1 < r) (c:a ≤ b):∫⁻ t in ᾇ a b,Â ((t-a)^r)=Â ((b-a)^(r+1)/(r+1)):=by
 have e:ὼ (λ t:W↦(t-a)^r) (ῧ a b):=(ύ c).mp (by simpa[ł] using (Ἃ (a:=0) (b:=b-a) d).comp_sub_right a)
 rw[Ὠ Ioo_ae_eq_Ioc,← ί e (by filter_upwards [Ὀ Ὃ] with t ht;exact ê (ũ.mpr ht.1.le) _),← Ἇ c,ή (f:=λ u:W↦u^r) a,ł,integral_rpow (ᾐ d),Ď (by linarith),ſ]
lemma 𝕩 {r a b:W} (d:-1 < r) (c:a ≤ b):∫⁻ s in ᾠ a b,Â ((b-s)^r)=Â ((b-a)^(r+1)/(r+1)):=by
 have e:ὼ (λ s:W↦(b-s)^r) (ῧ a b):=(ύ c).mp (by simpa[ł] using ((Ἃ (a:=0) (b:=b-a) d).symm).comp_sub_left b)
 rw[Ὠ Ico_ae_eq_Ioc,← ί e (by filter_upwards [Ὀ Ὃ] with s hs;exact ê (ũ.mpr hs.2) _),← Ἇ c,intervalIntegral.integral_comp_sub_left (f:=λ u:W↦u^r) b,ł,integral_rpow (ᾐ d),Ď (by linarith),ſ]
lemma Vy {p:W} (n:1 < p) (x y:W):∫⁻ w:W×W,ᾀ (𝔄 x y) (𝓬 p) w ∂(Ë.prod Ë)=Â ((ᾂ (y-x) 0)^p):=by
 have c:0 < p:=Ø.trans n;have e:0 < p-1:=Ἥ.mpr n;rw[Ἕ _ (𝖑 ((𝔲 p).indicator (VY x y)))]
 by_cases d:x < y
 · rw[ἕ (ũ.mpr d.le)]
   have j:∀ s:W,∫⁻ t:W,ᾀ (𝔄 x y) (𝓬 p) (s,t)=ᾀ (ᾠ x y) (λ s↦Â (p*(y-s)^(p-1))) s:=λ s↦by
    by_cases a:s∈ᾠ x y
    · rw[ϋ a,show (λ t:W↦ᾀ (𝔄 x y) (𝓬 p) (s,t))=ᾀ (ᾇ s y) (λ t↦Â (p*(p-1))*Â ((t-s)^(p-2))) by
        ext t;by_cases g:t∈ᾇ s y
        · rw[ϋ g,ϋ (show (s,t)∈𝔄 x y from ⟨g.1,a.1,g.2⟩),𝓬,𝒶,į (Ô c.le e.le)]
        · rw[ϊ g,ϊ (show (s,t)∉𝔄 x y from λ h↦g ⟨h.1,h.2.2⟩)],
       Ἦ Ὗ,Ὂ _ _ œ,VE (by linarith) a.2.le,← į (Ô c.le e.le)]
      congr 1;rw[show p-2+1=p-1 by ring];field_simp[e.ne']
    · rw[ϊ a];simp[λ t↦ϊ (show (s,t)∉𝔄 x y from λ h↦a ⟨h.2.1,h.1.trans h.2.2⟩) (𝓬 p)]
   simp_rw[j];rw[Ἦ ὕ,show ∫⁻ s in ᾠ x y,Â (p*(y-s)^(p-1))=Â p*∫⁻ s in ᾠ x y,Â ((y-s)^(p-1)) by rw[← Ὂ _ _ œ];exact Ὡ ὕ λ _ _↦į c.le,𝕩 (by linarith) d.le,← į c.le];congr 1;rw[show p-1+1=p by ring];field_simp[c.ne']
 · rw[Ἑ (ᾤ.mpr (ř.mp d)),Ď c.ne',Ā];simp[λ s t↦ϊ (show (s,t)∉𝔄 x y from λ h↦d (h.2.1.trans_lt (h.1.trans h.2.2))) (𝓬 p)]
lemma 𝖅 {p:W} (e:1 < p) {d:Õ (W×W)} [é d]:∫⁻ z,Â ((ᾂ (z.2-z.1) 0)^p) ∂d=∫⁻ w in 𝓢,𝓬 p w*d (𝔐 w.1 w.2) ∂(Ë.prod Ë):=by
 simp_rw[← Vy e]
 have i:ß (λ q:(W×W)×(W×W)↦ᾀ (𝔄 q.1.1 q.1.2) (𝓬 p) q.2):=by rw[show (λ q:(W×W)×(W×W)↦ᾀ (𝔄 q.1.1 q.1.2) (𝓬 p) q.2)=ᾀ {q:(W×W)×(W×W) | q.2.1 < q.2.2 ∧ q.1.1 ≤ q.2.1 ∧ q.2.2 < q.1.2} (λ q↦𝓬 p q.2) by ext ⟨z,w⟩;simp[ᾀ]];exact ((𝔲 p).comp Ü).indicator ((𝖛 (Ἠ (â.comp Ü) (Ü.comp Ü))) ((𝖛 (ἓ (â.comp â) (â.comp Ü))) (Ἠ (Ü.comp Ü) (Ü.comp â))))
 rw[Ὣ (𝖑 i),← Ἦ 𝓷];refine Ŧ λ w↦?_;by_cases c:w.1 < w.2
 · rw[ϋ (show w∈𝓢 from c),show (λ z:W×W↦ᾀ (𝔄 z.1 z.2) (𝓬 p) w)=ᾀ (𝔐 w.1 w.2) (λ _↦𝓬 p w) by ext z;simp[ᾀ,c],Ῡ (𝕗 w.1 w.2)]
 · rw[ϊ (show w∉𝓢 from c)];simp[ᾀ,c]
lemma 𝖂 {p:W} (e:1 < p) {d:Õ (W×W)} [é d]:∫⁻ z,(Â |z.1-z.2|)^p ∂d=(∫⁻ w in 𝓢,𝓬 p w*d (𝔐 w.1 w.2) ∂(Ë.prod Ë))+∫⁻ w in 𝓢,𝓬 p w*(d.map ù) (𝔐 w.1 w.2) ∂(Ë.prod Ë):=by
 have c:0 < p:=Ø.trans e;have i:ß (λ z:W×W↦Â ((ᾂ (z.2-z.1) 0)^p)):=𝖓 ((𝖔 ((Ü.sub â).max Ó)) _);have:é (d.map ù):=ἆ (𝖑 Ρ)
 rw[Ŧ (μ:=d) λ z↦show (Â |z.1-z.2|)^p=Â ((ᾂ (z.2-z.1) 0)^p)+Â ((ᾂ (z.1-z.2) 0)^p) by
    rcases z with ⟨x,y⟩;dsimp;rcases Ĳ x y with h | rfl | h
    · rw[ἕ (ũ.mpr h.le),Ἑ (ᾤ.mpr h.le),Ď c.ne',Ā,ť,ϓ (ë _) c.le,ϑ,ģ (ũ.mpr h.le)]
    · rw[ł,Ŷ,max_self,Ď c.ne',Ā,ἄ c,ť]
    · rw[Ἑ (ᾤ.mpr h.le),ἕ (ũ.mpr h.le),Ď c.ne',Ā,ŷ,ϓ (ë _) c.le,ģ (ũ.mpr h.le)],
  ύ i,show (∫⁻ z,Â ((ᾂ (z.1-z.2) 0)^p) ∂d)=∫⁻ z,Â ((ᾂ (z.2-z.1) 0)^p) ∂(d.map ù) by rw[à i Ρ];rfl,𝖅 e,𝖅 e]
lemma VF (P Q:Õ W) [é P] [é Q] {p:W} (c:1 < p):É p P Q=∫⁻ w in 𝓢,Â (𝒶 p w*(ᾂ (𝒩 P w.1-𝒩 Q w.2) 0+ᾂ (𝒩 Q w.1-𝒩 P w.2) 0)):=by
 rw[Ὅ W W];have d:ß (λ w:W×W↦𝓬 p w*Â (ᾂ (𝒩 P w.1-𝒩 Q w.2) 0)):=(𝔲 p).mul (𝖓 ((((𝓚 P).comp â).sub ((𝓚 Q).comp Ü)).max Ó))
 rw[show ∫⁻ w in 𝓢,Â (𝒶 p w*(ᾂ (𝒩 P w.1-𝒩 Q w.2) 0+ᾂ (𝒩 Q w.1-𝒩 P w.2) 0)) ∂(Ë.prod Ë)=(∫⁻ w in 𝓢,𝓬 p w*Â (ᾂ (𝒩 P w.1-𝒩 Q w.2) 0) ∂(Ë.prod Ë))+∫⁻ w in 𝓢,𝓬 p w*Â (ᾂ (𝒩 Q w.1-𝒩 P w.2) 0) ∂(Ë.prod Ë) by rw[← ύ d];exact Ὡ 𝓷 λ w g↦by rw[į (Ô (Ô (Ø.trans c).le (Ἥ.mpr c).le) (ê (ũ.mpr g.le) _)),ŀ (ἒ _ _) (ἒ _ _),ď]]
 refine κ (î ⟨𝔇 P Q,𝕝 P Q,Vu P Q⟩ (by have:é (𝔇 P Q):=𝕖 (𝕝 P Q);rw[𝖂 c,Vj];exact ó (congrArg₂ (·+·) (Ὡ 𝓷 λ w _↦by rw[𝕢]) (Ὡ 𝓷 λ w _↦by rw[𝕢])))) (le_iInf λ ⟨γ,hfst,hsnd⟩↦?_)
 have:é γ:=𝕖 hfst;rw[𝖂 c];exact ŗ (ὐ 𝓷 (ἐ λ w _↦by gcongr;exact 𝕛 hfst hsnd w.1 w.2)) (ὐ 𝓷 (ἐ λ w _↦by gcongr;exact 𝕛 (by rw[ï,ŧ â Ρ];exact hsnd) (by rw[ô,ŧ Ü Ρ];exact hfst) w.1 w.2))
lemma Xe (P Q:Õ W) [é P] [é Q] {p:W} (l:1 ≤ p) (n:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) (o:∫⁻ y,(Â |y|)^(2*p) ∂Q < ⊤):É p P Q < ⊤:=by
 have c:0 < p:=Ø.trans_le l;refine Ἣ (î ⟨P.prod Q,ῲ,ῳ⟩ Ĺ) ?_
 have d:∀ a:W,0 ≤ a → (Â a)^p ≤ 1+(Â a)^(2*p):=λ a i↦by rw[ϓ i c.le,ϓ i (by linarith),← Ą,← ŀ Ἒ (ê i _)];exact Ļ ((ἔ a 1).elim (λ h↦((𝖚 (Ŵ i h c.le)) (one_rpow p)).trans (ᾗ (ê i _))) (λ h↦(Ἀ h (by linarith)).trans (Ᾱ Ἒ)))
 have g:ß (λ z:W×W↦(1:Z)+(Â |z.1|)^(2*p)):=Ó.add ((𝖔 (𝖓 (Á.comp â))) _)
 have k:ß (λ z:W×W↦(1:Z)+(Â |z.2|)^(2*p)):=Ó.add ((𝖔 (𝖓 (Á.comp Ü))) _)
 refine Ἣ (ŕ (g:=λ z↦Â (2^p)*(((1:Z)+(Â |z.1|)^(2*p))+((1:Z)+(Â |z.2|)^(2*p)))) λ ⟨x,y⟩↦?_) ?_
 · have e:|x-y|^p ≤ 2^p*(|x|^p+|y|^p):=(Ŵ (ë _) (by linarith[ş x y,ἲ |x| |y|,ἒ |x| |y|]:|x-y| ≤ 2*ᾂ |x| |y|) c.le).trans (by rw[Υ ĭ (ὥ (ë _))];gcongr;rcases ἔ |x| |y| with h | h <;> [rw[Ἑ h];rw[ἕ h]] <;> [exact Ᾱ (ê (ë _) _);exact ᾗ (ê (ë _) _)])
   exact ((ϓ (ë _) c.le).trans_le ((𝖚 (Ļ e)) (by rw[į (ê ĭ _),ŀ (ê (ë _) _) (ê (ë _) _),← ϓ (ë _) c.le,← ϓ (ë _) c.le]))).trans (Ñ (ŗ (d |x| (ë x)) (d |y| (ë y))) zero_le)
 · dsimp;rw[Ὂ _ _ œ,ύ g,Ἕ _ (𝖑 g),Ἕ _ (𝖑 k)];simp only[Ϻ,ϝ,ĸ,ύ Ó];exact ΰ ἑ (Ὴ.mpr ⟨Ὴ.mpr ⟨ⅇ,n⟩,Ὴ.mpr ⟨ⅇ,o⟩⟩)
lemma 𝓓 (p:W) (P:Õ W):0 ≤ 𝒰 p P:=Ἂ
lemma 𝕰 {p:W} (P:Õ W) (_hP:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤):(𝖜 (∫⁻ x,(Â |x|)^(2*p) ∂P))=𝒰 p P^2:=by unfold 𝒰;rw[← toReal_rpow,sq,← ῗ Ἂ (by norm_num)];norm_num
lemma 𝕓 {p:W} (a:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤):ὼ (λ u↦|𝒲 P u|^(2*p)) (ᾇ (0:W) 1) ∧ ∫ u in ᾇ (0:W) 1,|𝒲 P u|^(2*p)=𝒰 p P^2:=by
 have c:0 ≤ 2*p:=by linarith
 have e:∫⁻ u in ᾇ (0:W) 1,Â (|𝒲 P u|^(2*p))=∫⁻ x,(Â |x|)^(2*p) ∂P:=(Ŧ λ _↦(ϓ (ë _) c).symm).trans ((à ((𝖔 (𝖓 Á)) _) (𝓶 P)).symm.trans (by rw[𝕏 P]))
 have g:ὼ (λ u↦|𝒲 P u|^(2*p)) (ᾇ (0:W) 1):=⟨𝖒 ((𝖔 (Á.comp (𝓶 P))) _),by rw[ὸ];simp_rw[ů (ê (ë _) _)];rwa[e]⟩
 exact⟨g,by rw[← 𝕰 P d,← e,← ί g (ἐ λ _↦ê (ë _) _),Ϛ (integral_nonneg λ _↦ê (ë _) _)]⟩
lemma XG {p:W} (n:1 ≤ p) (P:Õ W) [é P] (o:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤):|𝒲 P (1/2)|^(2*p) ≤ 2*𝒰 p P^2:=by
 have g:0 ≤ 2*p:=by linarith
 obtain⟨l,i⟩:=𝕓 n P o;have j:(1/2:W)∈ᾇ (0:W) 1:=by constructor <;> norm_num
 have c:∀ a b:W,b-a=1/2 → ᾇ a b ⊆ ᾇ (0:W) 1 → (∀ u∈ᾇ a b,|𝒲 P (1/2)| ≤ |𝒲 P u|) → |𝒲 P (1/2)|^(2*p) ≤ 2*𝒰 p P^2:=λ a b h f m↦by
  have k:=Ὢ (Ἆ (hs:=ὔ.ne)) (l.mono_set f) Ὗ λ u e↦Ŵ (ë _) (m u e) g
  have q:=ῄ l (ἐ λ _↦ê (ë _) _) (ἐ f);rw[ὗ,Ι,Measure.real,ὃ,h,Ϛ (by norm_num)] at k;linarith[k.trans ((𝖚 q) i)]
 rcases ἔ 0 (𝒲 P (1/2)) with hm | hm
 · exact c (1/2) 1 (by norm_num) (Ά (by norm_num) Ĺ) λ u e↦by have d:=𝔱 P j (Ά (by norm_num) Ĺ e) e.1.le;rwa[ģ hm,ģ (hm.trans d)]
 · exact c 0 (1/2) (by norm_num) (Ά Ĺ (by norm_num)) λ u e↦by have d:=𝔱 P (Ά Ĺ (by norm_num) e) j e.2.le;rw[Ἧ hm,Ἧ (d.trans hm)];linarith
lemma 𝕽 {p:W} (a:1 ≤ p) (P:Õ W) [é P] (i:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) {t:W} (j:0 < t) {A:Į W} (k:Ũ A) (c:∀ x∈A,t ≤ |x|):(𝖜 (P A)) ≤ 𝒰 p P^2/t^(2*p):=by
 have d:0 ≤ 2*p:=by linarith
 have e:=Ŝ j (2*p);rw[ą e,← 𝕰 P i]
 have g:Â ((𝖜 (P A))*t^(2*p)) ≤ ∫⁻ x,(Â |x|)^(2*p) ∂P:=by rw[į Ἂ,Ϧ (Ἰ P _),ŋ,← ϓ j.le d,← ἅ];exact (ὐ k (ἐ λ x l↦ϱ (Ļ (c x l)) d)).trans (setLIntegral_le_lintegral _ _)
 simpa[Ϛ (Ô Ἂ e.le),Ϛ e.le] using ι i.ne g
lemma 𝕫 {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) {t:W} (e:0 < t):𝓔 P t ≤ 𝒰 p P^2/t^(2*p):=𝕽 c P d e ἥ λ x g↦(Ŋ g).trans (Η x)
lemma 𝕯 {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) {t:W} (e:0 < t):𝒩 P (-t) ≤ 𝒰 p P^2/t^(2*p):=𝕽 c P d e ἱ λ x g↦by have:x ≤ -t:=g;rw[Ἧ (by linarith)];linarith
lemma 𝕿 {p:W} (a:1 ≤ p) (P:Õ W) (s:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) {S g:W → W} {A:W → Į W} (l:ß S) (e:∀ t,0 ≤ S t) (v:∀ x,0 ≤ g x ∧ g x ≤ |x|) (y:∀ t,0 < t → Â (S t)=P (A t)) (n:∫⁻ x,Â (g x^(2*p)) ∂P=Â (2*p)*∫⁻ t in Ò (0:W),P (A t)*Â (t^(2*p-1))):ὼ (λ t↦t^(2*p-1)*S t) (Ò (0:W)) ∧ ∫ t in Ò (0:W),t^(2*p-1)*S t ≤ 𝒰 p P^2/(2*p):=by
 have c:0 < 2*p:=by linarith
 have i:∫⁻ t in Ò (0:W),Â (t^(2*p-1)*S t) ≤ (Â (2*p))⁻¹*∫⁻ x,(Â |x|)^(2*p) ∂P:=by
  rw[Ὡ ἥ λ t d↦by rw[į (ê d.le _),y t d,ŋ],← İ (∫⁻ t in Ò 0,_),← inv_mul_cancel (Ń.mpr c).ne' œ,Ş,← n]
  gcongr with x;rw[ϓ (ë x) c.le];exact Ļ (Ŵ (v x).1 (v x).2 c.le)
 have j:(Â (2*p))⁻¹*∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤:=ΰ (inv_lt_top.mpr (Ń.mpr c)) s
 have k:∀ᵐ t ∂(Ë.restrict (Ò (0:W))),0 ≤ t^(2*p-1)*S t:=by filter_upwards [Ὀ ἥ] with t d;exact Ô (ê d.le _) (e t)
 have w:ὼ (λ t↦t^(2*p-1)*S t) (Ò (0:W)):=⟨𝖒 (((𝖔 ķ) _).mul l),by rw[ὸ];exact Ἣ (ὐ ἥ (ἐ λ t d↦by rw[ů (Ô (ê d.le _) (e t))])) (i.trans_lt j)⟩
 refine⟨w,?_⟩;have q:=ι j.ne i;rwa[← ί w k,Ϛ (integral_nonneg_of_ae k),toReal_mul,toReal_inv,Ϛ c.le,𝕰 P s,inv_mul_eq_div] at q
lemma 𝔴 {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤):ὼ (λ t↦t^(2*p-1)*𝓔 P t) (Ò (0:W)) ∧ ∫ t in Ò (0:W),t^(2*p-1)*𝓔 P t ≤ 𝒰 p P^2/(2*p):=
 𝕿 c P d (𝔾 P) (𝔬 P) (λ x↦⟨ἒ x 0,ἢ (Η x) (ë x)⟩) (λ t e↦by rw[VZ];congr 1;ext a;simp only[ἵ,ϣ,lt_max_iff];exact⟨ᾐ,λ h↦h.resolve_right (ř.mpr e.le)⟩) (lintegral_rpow_eq_lintegral_meas_lt_mul P (ἐ λ x↦ἒ x 0) (𝖑 (ķ.max Ó)) (by linarith))
lemma 𝔷 {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤):ὼ (λ t↦t^(2*p-1)*𝒩 P (-t)) (Ò (0:W)) ∧ ∫ t in Ò (0:W),t^(2*p-1)*𝒩 P (-t) ≤ 𝒰 p P^2/(2*p):=
 𝕿 c P d ((𝓚 P).comp ὄ) (λ t↦𝒵 P (-t)) (λ x↦⟨ἒ (-x) 0,ἢ (Ϣ x) (ë x)⟩) (λ t e↦by rw[𝕟];congr 1;ext a;simp only[Ἱ,ϣ,le_max_iff];exact⟨λ h↦ᾐ (by linarith),λ h↦by linarith[h.resolve_right (Ἐ.mpr e)]⟩) (lintegral_rpow_eq_lintegral_meas_le_mul P (ἐ λ x↦ἒ (-x) 0) (𝖑 (ὄ.max Ó)) (by linarith))
lemma 𝕬 {p R:W} (g:1 ≤ p) (d:0 ≤ R):ὼ (λ t:W↦t^(p-1)) (ῧ 0 R) ∧ ∫ t in ῧ (0:W) R,t^(p-1)=R^p/p:=by
 have c:0 < p:=Ø.trans_le g;have e:-1 < p-1:=by linarith
 exact⟨(ύ d).mp (Ἃ e),by rw[← Ἇ d,integral_rpow (ᾐ e),show p-1+1=p by ring,Ď c.ne',ſ]⟩
lemma 𝕞 {f:W → W} (s:Į W) (hs:Ũ s) (c:EqOn f (λ _↦0) s):ὼ f s ∧ ∫ t in s,f t=0:=⟨(integrableOn_zero (μ:=Ë)).congr_fun c.symm hs,by rw[setIntegral_congr_fun hs c,Ⅎ]⟩
lemma 𝕂 {f g:W → W} {s:Į W} (c:W) (hs:Ũ s) (e:ß f) (i:ὼ g s) (k:∀ t∈s,0 ≤ f t) (d:∀ t∈s,f t ≤ g t) (l:∫ t in s,g t ≤ c):ὼ f s ∧ ∫ t in s,f t ≤ c:=by
 have j:ὼ f s:=i.mono' (𝖒 e) (by filter_upwards [Ὀ hs] with t ht;rw[Ζ,ģ (k t ht)];exact d t ht);exact⟨j,(Ὢ j i hs d).trans l⟩
lemma 𝕤 {f:W → W} {a b u v:W} (c:a ≤ b) (d:ὼ f (ῧ a b) ∧ ∫ t in ῧ a b,f t ≤ u) (e:ὼ f (Ò b) ∧ ∫ t in Ò b,f t ≤ v):ὼ f (Ò a) ∧ ∫ t in Ò a,f t ≤ u+v:=by
 rw[← Ioc_union_Ioi_eq_Ioi c];exact⟨d.1.union e.1,by rw[setIntegral_union Ioc_disjoint_Ioi_same ἥ d.1 e.1];exact ŗ d.2 e.2⟩
lemma VU {p B:W} {S:W → W} {s:Į W} (c:s ⊆ Ò (0:W)) (d:∀ t,0 < t → 0 ≤ S t) (e:ὼ (λ t↦t^(2*p-1)*S t) (Ò 0)) (g:∫ t in Ò (0:W),t^(2*p-1)*S t ≤ B^2/(2*p)):∫ t in s,t^(2*p-1)*S t ≤ B^2/(2*p):=(ῄ e (by filter_upwards [Ὀ ἥ] with t ht;exact Ô (ê ht.le _) (d t ht)) (ἐ c)).trans g
lemma 𝕼 {p B:W} (a:1 ≤ p) (w:0 ≤ B) {S:W → W} (o:ß S) (g:∀ t,0 < t → 0 ≤ S t) (q:∀ t,0 < t → S t ≤ B^2/t^(2*p)) (k:ὼ (λ t↦t^(2*p-1)*S t) (Ò (0:W))) (s:∫ t in Ò (0:W),t^(2*p-1)*S t ≤ B^2/(2*p)) {h:ℕ} (E:2 ≤ h):ὼ (λ t↦t^(p-1)*Ê (S t) (1/(h:W))) (Ò (0:W)) ∧ ∫ t in Ò (0:W),t^(p-1)*Ê (S t) (1/(h:W)) ≤ 2*B/(p*Ã h):=by
 have j:0 < p:=Ø.trans_le a;have i:(0:W) < (h:W):=by positivity
 set f:W → W:=λ t↦t^(p-1)*Ê (S t) (1/(h:W));have l:ß f:=((𝖔 ķ) _).mul (o.min Ó)
 have n:∀ t,0 < t → 0 ≤ f t:=λ t d↦Ô (ê d.le _) (Ἅ (g t d) (by positivity))
 rcases ἷ w with rfl | hBp
 · obtain⟨y,r⟩:=𝕞 (Ò (0:W)) ἥ (f:=f) λ t d↦by simp[f,κ (by simpa using q t d) (g t d)]
   exact⟨y,by simp[r]⟩
 · set R:W:=(B*Ã h)^(1/p);have c:0 < R:=Ŝ (ο hBp (ő.mpr i)) _
   have v:R^p=B*Ã h:=by dsimp[R];rw[← Ņ (by positivity),Ĉ j.ne',ņ]
   obtain⟨z,D⟩:=𝕬 a c.le
   have m:=𝕂 ((1/(h:W))*(R^p/p)) Ὃ l (z.const_mul (1/(h:W))) (λ t d↦n t d.1) (λ t d↦(𝖚 (Ñ (ἠ _ _) (ê d.1.le _))) (ŋ _ _)) (by rw[Ἶ,D])
   have b:=𝕂 ((1/R^p)*(B^2/(2*p))) ἥ l ((k.mono_set (ᾦ c.le)).const_mul (1/R^p)) (λ t d↦n t (c.trans d)) (λ t d↦by
    have e:=c.trans d;exact (Ñ (ἤ _ _) (ê e.le _)).trans ((show t^(p-1)*S t=(1/t^p)*(t^(2*p-1)*S t) by rw[show t^(2*p-1)=t^p*t^(p-1) by rw[← ἦ e];congr 1;ring];field_simp[(Ŝ e p).ne']).trans_le (ě (Ő (Ŝ c p) (Ŵ c.le d.le j.le)) (Ô (ê e.le _) (g t e))))) (by rw[Ἶ];exact Ñ (VU (ᾦ c.le) g k s) (by positivity))
   obtain⟨y,A⟩:=𝕤 c.le m b
   refine⟨y,A.trans ?_⟩
   have u:(1/(h:W))*(R^p/p)+(1/R^p)*(B^2/(2*p))=(3/2:W)*(B/(p*Ã h)):=by rw[v];have x:=ό i.le;field_simp[i.ne',j.ne',hBp.ne',(ő.mpr i).ne'];nlinarith[x]
   rw[u,Ἄ];linarith[show 0 ≤ B/(p*Ã h) by positivity]
lemma XR {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) {h:ℕ} (e:2 ≤ h):ὼ (λ t↦t^(p-1)*Ê (𝓔 P t) (1/(h:W))) (Ò (0:W)) ∧ ∫ t in Ò (0:W),t^(p-1)*Ê (𝓔 P t) (1/(h:W)) ≤ 2*𝒰 p P/(p*Ã h):=𝕼 c (𝓓 p P) (𝔾 P) (λ t _↦𝔬 P t) (λ _ g↦𝕫 c P d g) (𝔴 c P d).1 (𝔴 c P d).2 e
lemma Xw {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) {h:ℕ} (e:2 ≤ h):ὼ (λ t↦t^(p-1)*Ê (𝒩 P (-t)) (1/(h:W))) (Ò (0:W)) ∧ ∫ t in Ò (0:W),t^(p-1)*Ê (𝒩 P (-t)) (1/(h:W)) ≤ 2*𝒰 p P/(p*Ã h):=𝕼 c (𝓓 p P) ((𝓚 P).comp ὄ) (λ t _↦𝒵 P (-t)) (λ _ g↦𝕯 c P d g) (𝔷 c P d).1 (𝔷 c P d).2 e
lemma VV {p B:W} (a:1 ≤ p) (𝖍:0 ≤ B) {S:W → W} (z:ß S) (q:∀ t,0 < t → 0 ≤ S t) (𝖏:∀ t,0 < t → S t ≤ 1) (F:∀ t,0 < t → S t ≤ B^2/t^(2*p)) (s:ὼ (λ t↦t^(2*p-1)*S t) (Ò (0:W))) (𝖎:∫ t in Ò (0:W),t^(2*p-1)*S t ≤ B^2/(2*p)) {h:ℕ} (P:2 ≤ h):ὼ (λ t↦if (1/(h:W)) ≤ S t then t^(p-1)*Ã (S t) else 0) (Ò (0:W)) ∧ ∫ t in Ò (0:W),(if (1/(h:W)) ≤ S t then t^(p-1)*Ã (S t) else 0) ≤ 2*B*Ã (Ì h):=by
 have j:0 < p:=Ø.trans_le a;have m:(2:W) ≤ (h:W):=by exact_mod_cast P
 have k:(0:W) < (h:W):=by linarith
 have 𝖌:(4/9:W) ≤ Ì h:=(by linarith[Real.log_two_gt_d9]:(4/9:W) ≤ Ì 2).trans (Ϙ ℽ m);have v:0 < Ì h:=by linarith
 set f:W → W:=λ t↦if (1/(h:W)) ≤ S t then t^(p-1)*Ã (S t) else 0;have E:ß f:=ō (ἓ Ó z) (((𝖔 ķ) _).mul (À.comp z)) Ó
 have D:∀ t,0 < t → 0 ≤ f t:=λ t e↦by
  dsimp[f];split_ifs
  · exact Ô (ê e.le _) (Č _)
  · exact Ĺ
 rcases ἷ 𝖍 with rfl | hBp
 · obtain⟨b,J⟩:=𝕞 (Ò (0:W)) ἥ (f:=f) λ t e↦by dsimp[f];rw[Ċ (by rw[κ (by simpa using F t e) (q t e)];exact Ἐ.mpr (by positivity))]
   exact⟨b,by simp[J]⟩
 · set l:W:=B^(1/p);set n:W:=l*(h:W)^(1/(2*p));have c:0 < l:=Ŝ hBp _;have o:l^p=B:=by dsimp[l];rw[← Ņ hBp.le,Ĉ j.ne',ņ]
   have i:l < n:=lt_mul_of_one_lt_right c (one_lt_rpow (by linarith) (by positivity));have w:0 < n:=c.trans i
   have 𝖐:n^(2*p)=(h:W)*B^2:=by dsimp[n];rw[Υ c.le (ê k.le _),← Ņ k.le,Ĉ (by positivity:2*p≠0),ņ,show (2:W)*p=p*(2:ℕ) by push_cast;ring,Ņ c.le,o,ź,ŋ]
   obtain⟨O,N⟩:=𝕬 a c.le
   have H:=𝕂 (B/p) Ὃ E O (λ t e↦D t e.1) (λ t e↦by
    dsimp[f];split_ifs
    · exact (𝖚 (Ñ (sqrt_le_one.mpr (𝖏 t e.1)) (ê e.1.le _))) (ĸ _)
    · exact ê e.1.le _) (by rw[N,o])
   set g:W:=B/Ã (Ì h);have Y:0 < g:=Κ hBp (ő.mpr v)
   have A:ὼ (λ t:W↦t⁻¹) (ῧ l n):=(ύ i.le).mp (intervalIntegral.intervalIntegrable_inv (λ x u↦Ἓ (c.trans_le (by rw[ℜ i.le] at u;exact u.1))) continuousOn_id)
   have V:ὼ (λ t:W↦(1/(2*g))*(t^(2*p-1)*S t)+(g/2)*t⁻¹) (ῧ l n):=((s.mono_set (Ὲ.trans (ᾦ c.le))).const_mul _).add (A.const_mul _)
   have G:=𝕂 (B*Ã (Ì h)/(2*p)) Ὃ E V (λ t e↦D t (c.trans e.1)) (λ t e↦by
    have d:=c.trans e.1;have U:=q t d;dsimp[f];split_ifs
    · have h1:t^(p-1)*t=t^p:=by rw[← ῇ d.ne'];congr 1;ring
      have h2:t^(2*p-1)*t=(t^p)^2:=by rw[← ῇ d.ne',show 2*p-1+1=p*(2:ℕ) by push_cast;ring,Ņ d.le,ź]
      have y:=ĵ (t^p*Ã (S t)-g);rw[sub_sq,ĥ,Ĩ U] at y
      rw[show (1/(2*g))*(t^(2*p-1)*S t)+(g/2)*t⁻¹=(t^(2*p-1)*t*S t+g^2)/(2*g*t) by field_simp[Y.ne',d.ne'],le_div_iff₀' (by positivity),h2,show 2*g*t*(t^(p-1)*Ã (S t))=2*g*(t^(p-1)*t)*Ã (S t) by ring,h1];linarith
    · positivity) (by
     have T:∫ t in ῧ l n,t⁻¹=Ì h/(2*p):=by rw[← Ἇ i.le,integral_inv_of_pos c w,show n/l=(h:W)^(1/(2*p)) from mul_div_cancel_left₀ _ c.ne',log_rpow k,one_div_mul_eq_div]
     have R:(1/(2*g))*(B^2/(2*p))+(g/2)*(Ì h/(2*p))=B*Ã (Ì h)/(2*p):=by dsimp[g];have y:=ό v.le;field_simp[hBp.ne',j.ne',(ő.mpr v).ne'];nlinarith[y]
     rw[ἰ ((s.mono_set (Ὲ.trans (ᾦ c.le))).const_mul _) (A.const_mul _),Ἶ,Ἶ,T,← R];gcongr;exact VU (Ὲ.trans (ᾦ c.le)) q s 𝖎)
   have r:=𝕞 (Ò n) ἥ (f:=f) λ t e↦by
    have d:=w.trans e;have L:(h:W)*B^2 < t^(2*p):=by rw[← 𝖐];exact rpow_lt_rpow w.le e (by positivity)
    have Q:S t < 1/(h:W):=(F t d).trans_lt (by rw[div_lt_div_iff₀ (Ŝ d _) k];linarith);dsimp[f];rw[Ċ (Ἐ.mpr Q)]
   obtain⟨b,M⟩:=𝕤 c.le H (𝕤 i.le G ⟨r.1,r.2.le⟩);refine⟨b,M.trans ?_⟩
   have K:(2/3:W) ≤ Ã (Ì h):=by
    have:Ã (4/9:W)=2/3:=by rw[Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num
    linarith[ľ 𝖌]
   rw[ť];exact ((show B/p+B*Ã (Ì h)/(2*p)=(B+B*Ã (Ì h)/2)/p by field_simp[j.ne']).le.trans (ς (by nlinarith) j.le)).trans (Ῑ (by positivity) a)
lemma XH {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) {h:ℕ} (e:2 ≤ h):ὼ (λ t↦if (1/(h:W)) ≤ 𝓔 P t then t^(p-1)*Ã (𝓔 P t) else 0) (Ò (0:W)) ∧ ∫ t in Ò (0:W),(if (1/(h:W)) ≤ 𝓔 P t then t^(p-1)*Ã (𝓔 P t) else 0) ≤ 2*𝒰 p P*Ã (Ì h):=VV c (𝓓 p P) (𝔾 P) (λ t _↦𝔬 P t) (λ t _↦WP P t) (λ _ g↦𝕫 c P d g) (𝔴 c P d).1 (𝔴 c P d).2 e
lemma Xo {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) {h:ℕ} (e:2 ≤ h):ὼ (λ t↦if (1/(h:W)) ≤ 𝒩 P (-t) then t^(p-1)*Ã (𝒩 P (-t)) else 0) (Ò (0:W)) ∧ ∫ t in Ò (0:W),(if (1/(h:W)) ≤ 𝒩 P (-t) then t^(p-1)*Ã (𝒩 P (-t)) else 0) ≤ 2*𝒰 p P*Ã (Ì h):=VV c (𝓓 p P) ((𝓚 P).comp ὄ) (λ t _↦𝒵 P (-t)) (λ t _↦𝓉 P (-t)) (λ _ g↦𝕯 c P d g) (𝔷 c P d).1 (𝔷 c P d).2 e
lemma 𝖉 {p B:W} (a:1 ≤ p) (u:0 ≤ B) {S:W → W} (s:ß S) (i:∀ t,0 < t → 0 ≤ S t) (j:∀ t,0 < t → S t ≤ B^2/t^(2*p)) {h:ℕ} (F:2 ≤ h):ὼ (λ t↦t^(p-1)*(Ê 1 ((h:W)*S t))^((2:W)/3)) (Ò (0:W)) ∧ ∫ t in Ò (0:W),t^(p-1)*(Ê 1 ((h:W)*S t))^((2:W)/3) ≤ 4*B*Ã h/p:=by
 have k:0 < p:=Ø.trans_le a;have c:(0:W) < (h:W):=by positivity
 set f:W → W:=λ t↦t^(p-1)*(Ê 1 ((h:W)*S t))^((2:W)/3);have l:ß f:=((𝖔 ķ) _).mul ((𝖔 (Ó.min (Ó.mul s))) _)
 have n:∀ t,0 < t → 0 ≤ f t:=λ t g↦Ô (ê g.le _) (ê (Ἅ Ἒ (Ô c.le (i t g))) _)
 rcases ἷ u with rfl | hBp
 · obtain⟨x,r⟩:=𝕞 (Ò (0:W)) ἥ (f:=f) λ t g↦by dsimp[f];rw[κ (by simpa using j t g) (i t g),Ŏ,ż Ἒ,Ď (by norm_num),Ŏ]
   exact⟨x,by simp[r]⟩
 · set R:W:=(B*Ã h)^(1/p);have d:0 < R:=Ŝ (ο hBp (ő.mpr c)) _;have o:R^p=B*Ã h:=by dsimp[R];rw[← Ņ (by positivity),Ĉ k.ne',ņ]
   obtain⟨y,z⟩:=𝕬 a d.le
   have m:=𝕂 (B*Ã h/p) Ὃ l y (λ t g↦n t g.1) (λ t g↦(𝖚 (Ñ (Ŵ (Ἅ Ἒ (Ô c.le (i t g.1))) (ἤ _ _) (by norm_num)) (ê g.1.le _))) (by rw[one_rpow,ĸ])) (by rw[z,o])
   have q:-p/3-1 < -1:=by linarith
   have b:=𝕂 (3*B*Ã h/p) ἥ l ((integrableOn_Ioi_rpow_of_lt q d).const_mul (((h:W)*B^2)^((2:W)/3))) (λ t g↦n t (d.trans g)) (λ t g↦by
    have e:=d.trans g;have D:Ê 1 ((h:W)*S t) ≤ (h:W)*B^2/t^(2*p):=(ἠ _ _).trans ((𝖚 (Ñ (j t e) c.le)) (by ring))
    have A:(Ê 1 ((h:W)*S t))^((2:W)/3) ≤ ((h:W)*B^2)^((2:W)/3)*t^(-(4*p/3)):=(𝖚 (Ŵ (Ἅ Ἒ (Ô c.le (i t e))) D (by norm_num))) (by rw[div_rpow (by positivity) (ê e.le _),← Ņ e.le,ð,← ὀ e.le];congr 2;ring)
    exact (𝖚 (Ñ A (ê e.le _))) (by rw[show t^(p-1)*(((h:W)*B^2)^((2:W)/3)*t^(-(4*p/3)))=((h:W)*B^2)^((2:W)/3)*(t^(p-1)*t^(-(4*p/3))) by ring,← ἦ e];congr 2;ring)) (ó <| by
     rw[Ἶ,integral_Ioi_rpow_of_lt q d,show -p/3-1+1=-(p/3) by ring,neg_div_neg_eq,show R^(-(p/3))=(B*Ã h)^(-(1/3:W)) by rw[show -(p/3)=p*(-(1/3:W)) by ring,Ņ d.le,o],Υ c.le (ĵ B),Υ hBp.le (Č _),Ϡ,← ź B 2,← Ņ hBp.le,← Ņ c.le]
     have v:B^((2:ℕ)*((2:W)/3))*B^(-(1/3:W))=B:=by rw[← ἦ hBp];norm_num
     have w:(h:W)^((2:W)/3)*(h:W)^((1/2:W)*-(1/3:W))=(h:W)^(1/2:W):=by rw[← ἦ c];norm_num
     rw[show ((h:W)^((2:W)/3)*B^((2:ℕ)*((2:W)/3)))*(B^(-(1/3:W))*(h:W)^((1/2:W)*-(1/3:W))/(p/3))=3*(B^((2:ℕ)*((2:W)/3))*B^(-(1/3:W)))*((h:W)^((2:W)/3)*(h:W)^((1/2:W)*-(1/3:W)))/p by field_simp[k.ne'],v,w])
   obtain⟨x,E⟩:=𝕤 d.le m b;exact⟨x,(𝖚 E) (by ring)⟩
lemma X5 {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) {h:ℕ} (e:2 ≤ h):ὼ (λ t↦t^(p-1)*(Ê 1 ((h:W)*𝓔 P t))^((2:W)/3)) (Ò (0:W)) ∧ ∫ t in Ò (0:W),t^(p-1)*(Ê 1 ((h:W)*𝓔 P t))^((2:W)/3) ≤ 4*𝒰 p P*Ã h/p:=𝖉 c (𝓓 p P) (𝔾 P) (λ t _↦𝔬 P t) (λ _ g↦𝕫 c P d g) e
lemma YV {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P < ⊤) {h:ℕ} (e:2 ≤ h):ὼ (λ t↦t^(p-1)*(Ê 1 ((h:W)*𝒩 P (-t)))^((2:W)/3)) (Ò (0:W)) ∧ ∫ t in Ò (0:W),t^(p-1)*(Ê 1 ((h:W)*𝒩 P (-t)))^((2:W)/3) ≤ 4*𝒰 p P*Ã h/p:=𝖉 c (𝓓 p P) ((𝓚 P).comp ὄ) (λ t _↦𝒵 P (-t)) (λ _ g↦𝕯 c P d g) e
lemma VA {p:W} (n:1 < p) {g:W → W} (o:ß g):∫⁻ z in {z:W×W | -z.2 ≤ z.1 ∧ z.1 < z.2},Â ((z.2-z.1)^(p-2)*g z.2) ∂(Ë.prod Ë) ≤ Â (1/(p-1)+2^p)*∫⁻ t in Ò (0:W),Â (t^(p-1)*g t):=by
 have i:0 < p-1:=Ἥ.mpr n;set H:Į (W×W):={z | -z.2 ≤ z.1 ∧ z.1 < z.2};have e:Ũ H:=(𝖛 (ἓ Ü.neg â)) 𝓷
 rw[← Ἦ e,lintegral_prod_symm (λ z:W×W↦ᾀ H (λ z↦Â ((z.2-z.1)^(p-2)*g z.2)) z) (𝖑 ((𝖓 (((𝖔 (Ü.sub â)) _).mul (o.comp Ü))).indicator e)),← Ὂ _ _ œ,← Ἦ ἥ]
 refine ŕ λ t↦?_;by_cases c:0 < t
 · rw[ϋ (ἵ.mpr c),show (λ s:W↦ᾀ H (λ z↦Â ((z.2-z.1)^(p-2)*g z.2)) (s,t))=ᾀ (ᾠ (-t) t) (λ s↦Â ((t-s)^(p-2))*Â (g t)) by
     ext s;by_cases a:s∈ᾠ (-t) t
     · rw[ϋ a,ϋ (show (s,t)∈H from a),į (ê (ũ.mpr a.2.le) _)]
     · rw[ϊ a,ϊ (show (s,t)∉H from a)],
    Ἦ ὕ,Ὤ _ _ œ]
   have b:∫⁻ s in ᾠ (-t) t,Â ((t-s)^(p-2)) ≤ Â ((1/(p-1)+2^p)*t^(p-1)):=by
    rw[← Ico_union_Ico_eq_Ico (neg_nonpos.mpr c.le) c.le];refine (ℓ _ _ _).trans ?_
    have v:∫⁻ s in ᾠ (-t) 0,Â ((t-s)^(p-2)) ≤ Â (2^p*t^(p-1)):=
     (ὐ (g:=λ _↦Â (2^p*t^(p-2))) ὕ (ἐ λ s a↦Ļ ((Ή p 2).elim (λ d↦by have:=Real.rpow_le_rpow_of_nonpos c (by linarith[a.2]:t ≤ t-s) (ᾤ.mpr d);have:=ℋ ℐ (Ø.trans n).le;nlinarith[ê c.le (p-2)]) (λ d↦by have l:=Ŵ (by linarith[a.2]) (by linarith[a.1]:t-s ≤ 2*t) (ũ.mpr d.le);rw[Υ ĭ c.le] at l;exact l.trans (ě (Ἀ ℐ (by linarith)) (ê c.le _)))))).trans (by rw[ἅ,Ἔ,Ŕ,neg_neg,← į (Ô (ê ĭ _) (ê c.le _))];exact ó (ã Â (by rw[Ş,← ῇ c.ne'];congr 2;ring)))
    rw[show ∫⁻ s in ᾠ 0 t,Â ((t-s)^(p-2))=Â (t^(p-1)/(p-1)) by rw[𝕩 (by linarith) c.le,ſ,show p-2+1=p-1 by ring]]
    exact (𝖚 (ŗ v Ĺ)) (by rw[← ŀ (Ô (ê ĭ _) (ê c.le _)) (Ŗ (ê c.le _) i.le)];congr 1;ring)
   exact (𝖚 (mul_le_mul_of_nonneg_right b zero_le)) (by rw[← į (Ô (ŵ (by positivity) (ê ĭ _)) (ê c.le _)),← į (ŵ (by positivity) (ê ĭ _))];congr 1;ring)
 · rw[ϊ (show t∉Ò (0:W) from c)];simp[λ s↦ϊ (show (s,t)∉H from λ h↦c (by linarith[h.1,h.2])) (λ z↦Â ((z.2-z.1)^(p-2)*g z.2))]
lemma XS {p:W} (o:1 < p) {f g:W → W} (q:ß f) (s:ß g) (_hf0:∀ x,0 ≤ f x) (_hg0:∀ x,0 ≤ g x):∫⁻ z in {z:W×W | z.1 < z.2},Â ((z.2-z.1)^(p-2)*Ê (f z.1) (g z.2)) ≤ Â (1/(p-1)+2^p)*((∫⁻ u in Ò (0:W),Â (u^(p-1)*f (-u)))+(∫⁻ t in Ò (0:W),Â (t^(p-1)*g t))):=by
 rw[Ὅ W W];set c:Õ (W×W):=Ë.prod Ë;set F:W×W → Z:=λ z↦Â ((z.2-z.1)^(p-2)*Ê (f z.1) (g z.2))
 set k:Į (W×W):={z | -z.2 ≤ z.1 ∧ z.1 < z.2};set j:Į (W×W):={z | z.1 < -z.2 ∧ z.1 < z.2}
 have d:Ũ k:=(𝖛 (ἓ Ü.neg â)) 𝓷;have i:Ũ j:=(𝖛 (Ἠ â Ü.neg)) 𝓷
 have v:∫⁻ z in k,F z ∂c ≤ Â (1/(p-1)+2^p)*∫⁻ t in Ò (0:W),Â (t^(p-1)*g t):=(ὐ d (ἐ λ z l↦Ļ (Ñ (ἠ _ _) (ê (ũ.mpr l.2.le) _)))).trans (VA o s)
 have y:∫⁻ z in j,F z ∂c ≤ Â (1/(p-1)+2^p)*∫⁻ u in Ò (0:W),Â (u^(p-1)*f (-u)):=by
  let e:W×W ≃ᵐ W×W:=(MeasurableEquiv.prodComm).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.neg W) (MeasurableEquiv.neg W))
  have n:Ἳ e c c:=((ὧ (Ë:Õ W)).prod (ὧ (Ë:Õ W))).comp ὲ
  refine (ὐ i (ἐ λ z l↦Ļ (Ñ (ἤ _ _) (ê (ũ.mpr l.2.le) _)))).trans ((?_ : ∫⁻ z in j,Â ((z.2-z.1)^(p-2)*f z.1) ∂c ≤ ∫⁻ w in k,Â ((w.2-w.1)^(p-2)*f (-w.2)) ∂c).trans (VA o (q.comp ὄ)))
  rw[← Ἦ i,← n.lintegral_comp_emb e.measurableEmbedding,← Ἦ d]
  refine ŕ λ ⟨a,b⟩↦?_;change ᾀ j (λ z↦Â ((z.2-z.1)^(p-2)*f z.1)) (-b,-a) ≤ _
  by_cases h:(-b,-a)∈j
  · rw[ϋ h,ϋ (show (a,b)∈k from ⟨by linarith[h.1],by linarith[h.2]⟩),show -a - -b=b-a by ring]
  · rw[ϊ h];exact zero_le
 exact ((ℛ λ z l↦(Ή (-z.2) z.1).elim (λ h↦ᾐ ⟨h,l⟩) λ h↦ῃ ⟨h,l⟩).trans (ℓ _ _ _)).trans ((𝖚 (ŗ v y)) (by rw[← ď,Ϟ (∫⁻ t in Ò 0,_)]))
lemma 𝕣 {d:ℕ} (c:0 < d):é (Ú d):=by
 have:Nontrivial (Í d):=⟨⟨0,(WithLp.equiv 2 (𝓇 d)).symm (λ _↦1),λ h↦by have e:=congrFun (ã (WithLp.equiv 2 (𝓇 d)) h) ⟨0,c⟩;simp at e⟩⟩
 refine⟨?_⟩;unfold Ú;set s:=(Ë:Õ (Í d)).toSphere;simp only[ö,Ι]
 exact inv_mul_cancel (λ h↦Measure.toSphere_ne_zero (μ:=(Ë:Õ (Í d))) (Measure.measure_univ_eq_zero.mp h)) (Ἰ s Ð)
def 𝒳 (p:W):Õ (W×W):=if p ≤ 1 then (Ë:Õ W).map (λ t↦(t,t)) else ((Ë.prod Ë).restrict 𝓢).withDensity (𝓬 p)
lemma 𝓟 {p:W} (d:1 ≤ p) (a b:W):𝒳 p {w | a ≤ w.1 ∧ w.2 < b}=Â ((ᾂ (b-a) 0)^p):=by
 have c:Ũ {w:W×W | a ≤ w.1 ∧ w.2 < b}:=(𝖛 (ἓ Ó â)) (Ἠ Ü Ó)
 have e:ß (λ t:W↦(t,t)):=(𝖕 ķ) ķ
 rcases ἷ d with rfl | hp1
 . rw[𝒳,Ĕ Ĺ,Ν e c,ņ,show (λ t↦(t,t)) ⁻¹' {w | a ≤ w.1 ∧ w.2 < b}=ᾠ a b by rfl,Ἔ,𝕡]
 . rw[𝒳,Ċ (Ἐ.mpr hp1),ᾱ _ c,Measure.restrict_restrict c,show {w:W×W | a ≤ w.1 ∧ w.2 < b}∩𝓢=𝔄 a b by ext ⟨s,t⟩;simp only[ᾥ,ϣ,𝔄,𝓢];tauto,← Ἦ (VY a b),Vy hp1]
lemma 𝓺 {p:W} (g:1 ≤ p) (a b:W):𝒳 p {w | a ≤ w.1 ∧ w.2 ≤ b}=Â ((ᾂ (b-a) 0)^p):=by
 have i:ß (λ t:W↦(t,t)):=(𝖕 ķ) ķ
 have d:𝒳 p {w | w.2=b}=0:=by
  have c:Ũ {w:W×W | w.2=b}:=(έ b).preimage Ü
  rcases ἷ g with rfl | hp1
  . rw[𝒳,Ĕ Ĺ,Ν i c,show (λ t:W↦(t,t)) ⁻¹' {w | w.2=b}={b} by ext;simp,ὢ]
  . rw[𝒳,Ċ (Ἐ.mpr hp1),ᾱ _ c]
    have l:((Ë.prod Ë).restrict 𝓢) {w:W×W | w.2=b}=0:=by
     rw[ᾰ c];exact measure_mono_null Set.inter_subset_left (by rw[show {w:W×W | w.2=b}=Ð×ˢ {b} by ext;simp,Ϩ,ὢ,Ŏ])
    exact setLIntegral_measure_zero _ _ l
 have e:{w:W×W | a ≤ w.1 ∧ w.2 ≤ b}\{w | a ≤ w.1 ∧ w.2 < b} ⊆ {w | w.2=b}:=λ w ⟨⟨c,h2⟩,h3⟩↦by by_contra h;exact h3 ⟨c,lt_of_le_of_ne h2 h⟩
 rw[← 𝓟 g a b];refine κ ?_ (ᾆ λ w ⟨c,h2⟩↦⟨c,h2.le⟩)
 have f:{w:W×W | a ≤ w.1 ∧ w.2 ≤ b} ⊆ {w | a ≤ w.1 ∧ w.2 < b}∪({w | a ≤ w.1 ∧ w.2 ≤ b}\{w | a ≤ w.1 ∧ w.2 < b}):=λ w j↦by
  by_cases h:w∈{w:W×W | a ≤ w.1 ∧ w.2 < b};· exact ᾐ h
  · exact ῃ ⟨j,h⟩
 exact (ᾆ f).trans ((measure_union_le _ _).trans (by rw[measure_mono_null e d,ť]))
instance Kp_sf (p:W):SigmaFinite (𝒳 p):=⟨⟨{
 set:=λ n:ℕ↦{w:W×W | -(n:W) ≤ w.1 ∧ w.2 < (n:W)}
 set_mem:=λ _↦trivial
 finite:=λ n↦by
  by_cases g:p ≤ 1
  · have i:ß (λ t:W↦(t,t)):=(𝖕 ķ) ķ;have k:Ũ {w:W×W | -(n:W) ≤ w.1 ∧ w.2 < (n:W)}:=(𝖛 (ἓ Ó â)) (Ἠ Ü Ó);rw[𝒳,Ĕ g,Ν i k,show (λ t:W↦(t,t)) ⁻¹' {w | -(n:W) ≤ w.1 ∧ w.2 < (n:W)}=ᾠ (-(n:W)) n by rfl,Ἔ];exact ἑ
  · rw[𝓟 (Ę g).le];exact ἑ
 spanning:=Set.eq_univ_iff_forall.mpr λ ⟨x,y⟩↦Set.mem_iUnion.mpr ⟨Ś (ᾂ |x| |y|)+1,by
  have c:=ῶ (ᾂ |x| |y|)
  exact⟨by push_cast;linarith[ἲ |x| |y|,Ϣ x],by push_cast;linarith[ἒ |x| |y|,Η y]⟩⟩}⟩⟩
lemma 𝓻 {p:W} (c:1 ≤ p) (P Q:Õ W) [é P] [é Q]:É p P Q=∫⁻ w,Â (ᾂ (𝒩 P w.1-𝒩 Q w.2) 0+ᾂ (𝒩 Q w.1-𝒩 P w.2) 0) ∂(𝒳 p):=by
 have d:ß (λ t:W↦(t,t)):=(𝖕 ķ) ķ
 have a:ß (λ w:W×W↦Â (ᾂ (𝒩 P w.1-𝒩 Q w.2) 0+ᾂ (𝒩 Q w.1-𝒩 P w.2) 0)):=𝖓 ((((𝓚 P).comp â).sub ((𝓚 Q).comp Ü)).max Ó |>.add ((((𝓚 Q).comp â).sub ((𝓚 P).comp Ü)).max Ó))
 rcases ἷ c with rfl | hp1
 . rw[𝒳,Ĕ Ĺ,à a d,Yn];exact Ŧ λ t↦by rw[𝕱]
 . rw[𝒳,Ċ (Ἐ.mpr hp1),ᾓ _ (𝔲 p) a,VF P Q hp1,Ὅ W W]
   refine Ὡ 𝓷 λ w b↦by change Â _=Â (𝒶 p w)*Â _;rw[← į (Ô (Ô (Ø.trans hp1).le (Ἥ.mpr hp1).le) (ê (ũ.mpr b.le) _))]
lemma 𝔁 {p:W} (b:1 ≤ p) (P Q:Õ W) [é P] [é Q] (i:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (g:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤):ώ (λ w↦ᾂ (𝒩 P w.1-𝒩 Q w.2) 0) (𝒳 p) ∧ (𝖜 (É p P Q))=(∫ w,ᾂ (𝒩 P w.1-𝒩 Q w.2) 0 ∂(𝒳 p))+(∫ w,ᾂ (𝒩 Q w.1-𝒩 P w.2) 0 ∂(𝒳 p)):=by
 have a:∫⁻ w,Â (ᾂ (𝒩 P w.1-𝒩 Q w.2) 0+ᾂ (𝒩 Q w.1-𝒩 P w.2) 0) ∂(𝒳 p)<⊤:=by rw[← 𝓻 b P Q];exact Xe P Q b i g
 have e:∀ (A B:Õ W) [é A] [é B],(∫⁻ w,Â (ᾂ (𝒩 A w.1-𝒩 B w.2) 0+ᾂ (𝒩 B w.1-𝒩 A w.2) 0) ∂(𝒳 p)<⊤)→ώ (λ w↦ᾂ (𝒩 A w.1-𝒩 B w.2) 0) (𝒳 p):=λ A B _ _ h↦
  ⟨𝖒 ((((𝓚 A).comp â).sub ((𝓚 B).comp Ü)).max Ó),by
   rw[ὸ];exact Ἣ (ŕ λ w↦by rw[ů (ἒ _ _)];exact Ļ (ᾗ (ἒ _ _))) h⟩
 have d:=e P Q a;have f:=e Q P (by simpa only[Ϟ] using a)
 have c:ώ (λ w↦ᾂ (𝒩 P w.1-𝒩 Q w.2) 0+ᾂ (𝒩 Q w.1-𝒩 P w.2) 0) (𝒳 p):=d.add f
 refine⟨d,?_⟩
 rw[𝓻 b P Q,← ί c (ἐ λ _↦ŵ (ἒ _ _) (ἒ _ _)),Ϛ (integral_nonneg λ _↦ŵ (ἒ _ _) (ἒ _ _)),ἰ d f]
lemma 𝓡 {p a b C:W} (g:1 ≤ p) {F:W×W → W} (j:ß F) (e:∀ w,|F w| ≤ C) (hs:∀ w,w.1 < a ∨ b ≤ w.2 → F w=0):ώ F (𝒳 p) ∧ |∫ w,F w ∂(𝒳 p)| ≤ C*(ᾂ (b-a) 0)^p:=by
 let S:Į (W×W):={w | a ≤ w.1 ∧ w.2 < b}
 have f:Ũ S:=(𝖛 (ἓ Ó â)) (Ἠ Ü Ó)
 have hμ:𝒳 p S=Â ((ᾂ (b-a) 0)^p):=𝓟 g a b
 have d:ώ (S.indicator λ _↦C) (𝒳 p):=(Ἆ (hs:=by rw[hμ];exact œ)).integrable_indicator f
 have i:ώ F (𝒳 p):=d.mono' (𝖒 j) (ἐ λ w↦by
  rw[Ζ];by_cases c:w∈S;· rw[ϋ c];exact e w
  · rw[ϊ c,hs w (by by_contra h;push Not at h;exact c h),Ŷ])
 refine⟨i,(𝖚 (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ἐ λ _↦ë _) d (ἐ λ w↦by
  dsimp;by_cases c:w∈S;· rw[ϋ c];exact e w
  · rw[ϊ c,hs w (by by_contra h;push Not at h;exact c h),Ŷ])))) ?_⟩
 rw[Ὥ f,ὗ,Ι,ἶ,hμ,Ϛ (ê (ἒ _ _) _),ŋ]
lemma 𝔖 {p:W} (j:1 ≤ p):Ἳ (λ w:W×W↦(-w.2,-w.1)) (𝒳 p) (𝒳 p):=by
 let ψ:W×W → W×W:=λ w↦(-w.2,-w.1)
 have hψm:ß ψ:=Ü.neg.prodMk â.neg
 have f:ß (λ t:W↦(t,t)):=(𝖕 ķ) ķ
 rcases ἷ j with rfl | hp1
 . refine⟨hψm,?_⟩;rw[𝒳,Ĕ Ĺ,ŧ hψm f,show ψ∘(λ t↦(t,t))=(λ t↦(t,t))∘Neg.neg by rfl,← ŧ f ὄ,(ὧ (Ë:Õ W)).map_eq]
 . have e:Ἳ ψ (Ë.prod Ë) (Ë.prod Ë):=((ὧ (Ë:Õ W)).prod (ὧ (Ë:Õ W))).comp ὲ
   refine⟨hψm,Measure.ext λ s c↦?_⟩
   rw[Ν hψm c,𝒳,Ċ (Ἐ.mpr hp1),ᾱ _ (hψm c),ᾱ _ c,← Ἦ (hψm c),← Ἦ c,
    ← Ἦ 𝓷,← Ἦ 𝓷,← (𝖘 e) (((𝔲 p).indicator (hψm c)).indicator 𝓷)]
   refine Ŧ λ ⟨a,b⟩↦?_
   have i:ψ (a,b)∈𝓢 ↔ (a,b)∈𝓢:=by simp only[ψ,𝓢,ϣ];constructor <;> intro h <;> linarith
   have g:ψ (a,b)∈ψ ⁻¹' s ↔ (a,b)∈s:=by simp[ψ]
   by_cases h:((a,b)∈𝓢) <;> by_cases d:((a,b)∈s) <;>
    simp[ᾀ,h,i.mpr,i.not.mpr,d,g.mpr,g.not.mpr,𝓬,𝒶,ψ,show -a - -b=b-a by ring]
lemma 𝔛 {p:W} (l:1 ≤ p) {f g:W → W} (d:ß f) (j:ß g) (c:∀ x,0 ≤ f x) (b:∀ x,0 ≤ g x):∫⁻ w,Â (Ê (f w.1) (g w.2)) ∂(𝒳 p) ≤ Â (p*(1+(p-1)*2^p))*((∫⁻ u in Ò (0:W),Â (u^(p-1)*f (-u)))+(∫⁻ t in Ò (0:W),Â (t^(p-1)*g t))):=by
 have m:ß (λ t:W↦(t,t)):=(𝖕 ķ) ķ
 have i:ß (λ w:W×W↦Â (Ê (f w.1) (g w.2))):=𝖓 ((d.comp â).min (j.comp Ü))
 rcases ἷ l with rfl | hp1
 . rw[𝒳,Ĕ Ĺ,à i m]
   rw[show (1:W)*(1+(1-1)*2^(1:W))=1 by ring,Ą,İ,← setLIntegral_univ,show (Ð:Į W)=ᾄ (0:W)∪Ò (0:W) from Set.Iic_union_Ioi.symm,lintegral_union ἥ (Set.Iic_disjoint_Ioi Ĺ)]
   refine ŗ ?_ (ὐ ἥ (ἐ λ t _↦by simp only[ł,Real.rpow_zero,İ];exact Ļ (ἠ _ _)))
   refine (ὐ ἱ (ἐ λ t _↦Ļ (ἤ _ _))).trans ?_
   rw[Ὠ Iio_ae_eq_Iic.symm,← Ἦ measurableSet_Iio,← (𝖘 (ὧ (Ë:Õ W))) ((𝖓 d).indicator measurableSet_Iio)]
   rw[show (λ u:W↦ᾀ (Set.Iio (0:W)) (λ w↦Â (f w)) (-u))=ᾀ (Ò (0:W)) (λ u↦Â (u^((1:W)-1)*f (-u))) by
    ext u;simp only[ᾀ,Set.mem_Iio,ἵ,ł,Real.rpow_zero,İ];by_cases h:0 < u <;> simp[h,show -u < 0 ↔ 0 < u by constructor <;> intro <;> linarith],Ἦ ἥ]
 . rw[𝒳,Ċ (Ἐ.mpr hp1),ᾓ _ (𝔲 p) i]
   have a:0 ≤ p*(p-1):=Ô (Ø.trans hp1).le (Ἥ.mpr hp1).le
   have e:∫⁻ w in 𝓢,(𝓬 p*λ w:W×W↦Â (Ê (f w.1) (g w.2))) w ∂(Ë.prod Ë)=Â (p*(p-1))*∫⁻ w in 𝓢,Â ((w.2-w.1)^(p-2)*Ê (f w.1) (g w.2)) ∂(Ë.prod Ë):=by
    rw[← Ὂ _ _ œ];refine Ὡ 𝓷 λ w k↦by change Â (𝒶 p w)*Â _=_;rw[← į (Ô a (ê (ũ.mpr k.le) _)),← į a,Ş]
   rw[e,← Ὅ W W]
   refine (𝖚 (Ñ (XS hp1 d j c b) ἡ)) ?_
   rw[← Ş,← į a];congr 2;field_simp[(Ἥ.mpr hp1).ne']
lemma 𝓾 {p a n:W} (s:1 ≤ p) (u:0 ≤ n) (g:W → W) (v:ß g):∫⁻ f,∫⁻ c,(if a ≤ f.1 ∧ f.2 ≤ c.2 ∧ a ≤ c.1 then Â (n*g c.2) else 0) ∂(𝒳 p) ∂(𝒳 p)=Â (n*p)*∫⁻ b in Ò a,Â ((b-a)^(2*p-1)*g b):=by
 have w:ß (λ t:W↦(t,t)):=(𝖕 ķ) ķ
 let H:(W×W) → (W×W) → Z:=λ f c↦if a ≤ f.1 ∧ f.2 ≤ c.2 ∧ a ≤ c.1 then Â (n*g c.2) else 0
 have y:ß (ἣ H):=ō ((𝖛 (ἓ Ó (â.comp â))) ((𝖛 (ἓ (Ü.comp â) (Ü.comp Ü))) (ἓ Ó (â.comp Ü)))) (𝖓 (Ó.mul (v.comp (Ü.comp Ü)))) Ó
 rw[Ὣ (𝖑 y)]
 have i:∀ c:W×W,∫⁻ f,H f c ∂(𝒳 p)=if a ≤ c.1 then Â ((ᾂ (c.2-a) 0)^p)*Â (n*g c.2) else 0:=λ c↦by
  by_cases d:a ≤ c.1
  . rw[Ĕ d]
    have x:Ũ {f:W×W | a ≤ f.1 ∧ f.2 ≤ c.2}:=(𝖛 (ἓ Ó â)) (ἓ Ü Ó)
    rw[show (λ f:W×W↦H f c)={f:W×W | a ≤ f.1 ∧ f.2 ≤ c.2}.indicator (λ _↦Â (n*g c.2)) by
     ext f;simp only[H,ᾀ,ϣ];by_cases h:a ≤ f.1 ∧ f.2 ≤ c.2 <;> simp[d,h],
     Ῡ x,ŋ,𝓺 s]
  . rw[Ċ d];exact (Ŧ λ _↦Ċ λ h↦d h.2.2).trans ὑ
 simp_rw[i]
 have l:ß (λ c:W×W↦if a ≤ c.1 then Â ((ᾂ (c.2-a) 0)^p)*Â (n*g c.2) else 0):=ō (ἓ Ó â) ((𝖓 ((𝖔 ((Ü.sub Ó).max Ó)) p)).mul (𝖓 (Ó.mul (v.comp Ü)))) Ó
 rcases ἷ s with rfl | hp1
 . rw[𝒳,Ĕ Ĺ,à l w,← Ὂ _ _ œ,← Ἦ ἥ];refine lintegral_congr_ae ?_
   have q:∀ᵐ t:W,t≠a:=ae_iff.mpr (by simp)
   filter_upwards [q] with t ht
   by_cases h:t∈Ò a
   . rw[Ĕ h.le,ϋ h,ἕ (ũ.mpr h.le),ņ,← į (ũ.mpr h.le),← į (Ô u (by norm_num))]
     congr 1;rw[show 2*(1:W)-1=1 by norm_num,ņ];ring
   . rw[Ċ (λ r↦h (lt_of_le_of_ne r ht.symm)),ϊ h]
 . rw[𝒳,Ċ (Ἐ.mpr hp1),ᾓ _ (𝔲 p) l,← Ἦ 𝓷,lintegral_prod_symm]
   . rw[← Ὂ _ _ œ,← Ἦ ἥ];refine Ŧ λ b↦?_
     by_cases h:b∈Ò a
     . rw[ϋ h]
       have o:(λ e:W↦𝓢.indicator (𝓬 p*λ c↦if a ≤ c.1 then Â ((ᾂ (c.2-a) 0)^p)*Â (n*g c.2) else 0) (e,b))=
        (ᾠ a b).indicator (λ e↦Â (p*(p-1))*Â ((b-e)^(p-2))*(Â ((b-a)^p)*Â (n*g b))):=by
        ext e;simp only[ᾀ,Pi.mul_apply]
        by_cases m:a ≤ e ∧ e < b
        . rw[Ĕ (show (e,b)∈𝓢 from m.2),Ĕ m.1,Ĕ (show e∈ᾠ a b from m),ἕ (ũ.mpr (ἵ.mp h).le)]
          congr 1;change Â (p*(p-1)*(b-e)^(p-2))=_;exact į (Ô (Ø.trans hp1).le (Ἥ.mpr hp1).le)
        . by_cases k:e < b
          . rw[Ĕ (show (e,b)∈𝓢 from k),Ċ λ r↦m ⟨r,k⟩,Ŏ,Ċ (show e∉ᾠ a b from m)]
          . rw[Ċ (show (e,b)∉𝓢 from k),Ċ (show e∉ᾠ a b from m)]
       rw[o,Ἦ ὕ,Ὤ _ _ (ϴ œ œ),Ὂ _ _ œ,𝕩 (by linarith) (ἵ.mp h).le,← į (Ô (Ø.trans hp1).le (Ἥ.mpr hp1).le)]
       have j:0 < b-a:=Ἥ.mpr h
       rw[show p*(p-1)*((b-a)^(p-2+1)/(p-2+1))=p*(b-a)^(p-1) by rw[show p-2+1=p-1 by ring];field_simp[(Ἥ.mpr hp1).ne']]
       rw[← Ş,← į (Ô (Ø.trans hp1).le (ê j.le _)),← į (Ô (Ô (Ø.trans hp1).le (ê j.le _)) (ê j.le _)),← į (Ô u (Ø.trans hp1).le)]
       congr 1;have:(b-a)^(p-1)*(b-a)^p=(b-a)^(2*p-1):=by rw[← rpow_add j];congr 1;ring
       linear_combination (n*p*g b)*this
     . rw[ϊ h];exact (Ŧ λ e↦by
        by_cases o:e < b
        . rw[ϋ (show (e,b)∈𝓢 from o)];simp only[Pi.mul_apply,Ċ (λ z:a ≤ e↦h (z.trans_lt o)),Ŏ]
        . exact ϊ (show (e,b)∉𝓢 from o) _).trans ὑ
   . exact ((𝔲 p).mul l).indicator 𝓷 |>.aemeasurable
end
section
lemma 𝒴 {N:ℕ} (h:3 ≤ N):1 < Ì (N:W):=by
 have a:(3:W) ≤ N:=by exact_mod_cast h
 have:=ϵ (ϕ 1) (by linarith[ἀ]:ü 1 < (N:W));rwa[ϡ] at this
lemma 𝓃 {a b:W} (d:0 ≤ a) (c:0 ≤ b):Ã (a+b) ≤ Ã a+Ã b:=
 (𝖚 (ľ (by nlinarith[Ĩ d,Ĩ c,Č a,Č b]:a+b ≤ (Ã a+Ã b)^2))) (Ų (by positivity))
lemma 𝓵 {x y:W} (a:0 ≤ x) (b:0 ≤ y) (k:W):2*k*Ã (x*y) ≤ x+k^2*y:=by
 rw[Ł a];nlinarith[ĵ (Ã x-k*Ã y),Ĩ a,Ĩ b]
def 𝒪 {h:ℕ} (s:W) (x:𝓇 h):𝒢 h:=λ i↦decide (x i ≤ s)
lemma XI (s:W):ß (λ r:W↦decide (r ≤ s)):=Ύ λ b↦by
 cases b
 · exact (show (λ r:W↦decide (r ≤ s)) ⁻¹' {Æ}=Ò s by ext r;simp) ▸ ἥ
 · exact (show (λ r:W↦decide (r ≤ s)) ⁻¹' {Å}=ᾄ s by ext r;simp) ▸ ἱ
lemma 𝓕 {h:ℕ} (s:W):ß (𝒪 (h:=h) s):=Ὁ _ λ i↦(XI s).comp (ἴ i)
lemma 𝓪 {h:ℕ}:ß (λ a:(𝓇 h)×W↦𝒪 a.2 a.1):=Ὁ _ λ i↦Ύ λ b↦by
 have c:Ũ {a:(𝓇 h)×W | a.1 i ≤ a.2}:=ἓ ((ἴ i).comp â) Ü
 cases b
 · exact (show (λ a:(𝓇 h)×W↦𝒪 a.2 a.1 i) ⁻¹' {Æ}={a:(𝓇 h)×W | a.1 i ≤ a.2}ᶜ by ext a;simp[𝒪]) ▸ c.compl
 · exact (show (λ a:(𝓇 h)×W↦𝒪 a.2 a.1 i) ⁻¹' {Å}={a:(𝓇 h)×W | a.1 i ≤ a.2} by ext a;simp[𝒪]) ▸ c
lemma XJ {h:ℕ} (P:Õ W) [é P] (s:W) (a:𝒢 h):(𝖜 ((𝔑 h P) (𝒪 s ⁻¹' {a})))=𝒥 (𝖜 (P (ᾄ s))) a:=by
 rw[show 𝒪 s ⁻¹' {a}=Ð.pi λ i:Ç h↦if a i then ᾄ s else Ò s by ext x;simp only[Ἴ,Ὓ,ϩ,ţ,𝒪];exact forall_congr' λ i↦by cases a i <;> simp,ᾔ,ῤ]
 refine Ż rfl λ i _↦by
  cases a i
  · simp only[ϧ,↓Ù,𝒮,← Set.compl_Iic,ℌ ἱ,Ἡ Ὶ (by simp),ῐ]
  · simp[𝒮]
lemma X6 {h:ℕ} (P:Õ W) [é P] (s:W) (F:(𝒢 h) → W):∫ x:𝓇 h,F (𝒪 s x) ∂(𝔑 h P)=∑ a:𝒢 h,𝒥 (𝖜 (P (ᾄ s))) a*F a:=by
 simp_rw[show ∀ x:𝓇 h,F (𝒪 s x)=∑ a:𝒢 h,(𝒪 s ⁻¹' {a}).indicator (λ _↦F a) x from λ x↦by rw[ē (𝒪 s x)] <;> simp_all[ᾀ,Ě]]
 rw[ὣ _ λ a _↦(Ὄ (F a)).indicator ((𝓕 s) (Ἵ a))]
 exact Û rfl λ a _↦by rw[Ῥ _ ((𝓕 s) (Ἵ a)),Ι,ἶ,XJ P s a]
lemma 𝔏 {h:ℕ} (P Q:Õ W) [é P] [é Q] (s t:W) (F:(𝒢 h) → (𝒢 h) → W):∫ c:𝒿 h,F (𝒪 s c.1) (𝒪 t c.2) ∂(𝓋 h P Q)=∑ a:𝒢 h,∑ b:𝒢 h,𝒥 (𝖜 (P (ᾄ s))) a*𝒥 (𝖜 (Q (ᾄ t))) b*F a b:=by
 have d:ώ (λ c:𝒿 h↦F (𝒪 s c.1) (𝒪 t c.2)) (𝓋 h P Q):=
  ἧ (𝖒 ((Ὦ (λ p:(𝒢 h)×(𝒢 h)↦F p.1 p.2)).comp ((𝖕 ((𝓕 s).comp â)) ((𝓕 t).comp Ü)))) (∑ a:𝒢 h,∑ b:𝒢 h,|F a b|) (ἐ λ c↦by rw[Ζ];exact (Ϝ (f:=λ b↦|F (𝒪 s c.1) b|) (λ _ _↦ë _) (Ĵ _)).trans (Ϝ (f:=λ a↦∑ b:𝒢 h,|F a b|) (λ _ _↦Ķ λ _ _↦ë _) (Ĵ _)))
 rw[ℹ _ d];simp_rw[λ x↦X6 Q t (F (𝒪 s x))];rw[X6 P s λ a↦∑ b,𝒥 (𝖜 (Q (ᾄ t))) b*F a b]
 exact Û rfl λ _ _↦by rw[ø];exact Û rfl λ _ _↦by ring
lemma Wy (P:Õ W) [é P] (c d:W) (j k:È):(𝖜 (P {x:W | decide (x ≤ c)=j ∧ decide (x ≤ d)=k}))=𝓂 (𝖜 (P (ᾄ c))) (𝖜 (P (ᾄ d))) (j,k):=by
 have i:∀ u v:W,u ≤ v → (𝖜 (P (ᾄ u))) ≤ (𝖜 (P (ᾄ v))):=λ _ _ h↦ι (Ἰ P _) (ᾆ (ὅ.mpr h))
 cases j <;> cases k
 · rw[show {x:W | decide (x ≤ c)=Æ ∧ decide (x ≤ d)=Æ}=(ᾄ (ᾂ c d))ᶜ by ext x;simp,ℌ ἱ,Ἡ Ὶ (by simp),ῐ]
   simp only[𝓂];rcases ἔ c d with h | h <;> [rw[Ἑ h,Ἑ (i c d h)];rw[ἕ h,ἕ (i d c h)]]
 · rw[show {x:W | decide (x ≤ c)=Æ ∧ decide (x ≤ d)=Å}=ᾄ d \ ᾄ c by ext x;simp[Ἤ]]
   simp only[𝓂];rcases ἔ c d with h | h
   · rw[ℴ (ὅ.mpr h) ἱ.nullMeasurableSet (Ἰ P _),Ἡ (ᾆ (ὅ.mpr h)) (Ἰ P _),Θ (i c d h)]
   · rw[Ώ.mpr (ὅ.mpr h),ℳ,ῥ,ż (i d c h),ł]
 · rw[show {x:W | decide (x ≤ c)=Å ∧ decide (x ≤ d)=Æ}=ᾄ c \ ᾄ d by ext x;simp[Ἤ]]
   simp only[𝓂];rcases ἔ c d with h | h
   · rw[Ώ.mpr (ὅ.mpr h),ℳ,ῥ,Θ (i c d h),ł]
   · rw[ℴ (ὅ.mpr h) ἱ.nullMeasurableSet (Ἰ P _),Ἡ (ᾆ (ὅ.mpr h)) (Ἰ P _),ż (i d c h)]
 · rw[show {x:W | decide (x ≤ c)=Å ∧ decide (x ≤ d)=Å}=ᾄ (Ê c d) by ext x;simp]
   simp only[𝓂];rcases ἔ c d with h | h <;> [rw[Θ h,Θ (i c d h)];rw[ż h,ż (i d c h)]]
lemma 𝕙 {h:ℕ} (P:Õ W) [é P] (d e:W) (F:(𝒢 h) → (𝒢 h) → W):∫ x:𝓇 h,F (𝒪 d x) (𝒪 e x) ∂(𝔑 h P)=∑ b:𝒢 h,∑ a:𝒢 h,(∏ i:Ç h,𝓂 (𝖜 (P (ᾄ d))) (𝖜 (P (ᾄ e))) (b i,a i))*F b a:=by
 let g:(𝓇 h) → (𝒢 h)×(𝒢 h):=λ x↦(𝒪 d x,𝒪 e x);have j:ß g:=(𝖕 (𝓕 d)) (𝓕 e)
 simp_rw[show ∀ x:𝓇 h,F (𝒪 d x) (𝒪 e x)=∑ p:(𝒢 h)×(𝒢 h),(g ⁻¹' {p}).indicator (λ _↦F p.1 p.2) x from λ x↦by rw[ē (g x)] <;> simp_all[ᾀ,g,Ě]]
 rw[ὣ _ λ p _↦(Ὄ (F p.1 p.2)).indicator (j (Ἵ p)),ś]
 refine Û rfl λ b _↦Û rfl λ a _↦by
  rw[Ῥ _ (j (Ἵ (b,a))),Ι,ἶ,show g ⁻¹' {(b,a)}=Ð.pi λ i:Ç h↦{r:W | decide (r ≤ d)=b i ∧ decide (r ≤ e)=a i} by ext x;simp only[Ἴ,Ὓ,ϩ,ϣ,g,Prod.mk.injEq,ţ,𝒪];exact⟨λ ⟨h1,h2⟩ i↦⟨h1 i,h2 i⟩,λ h↦⟨λ i↦(h i).1,λ i↦(h i).2⟩⟩,ᾔ,ῤ]
  congr 1;exact Ż rfl λ i _↦Wy P d e (b i) (a i)
lemma W3 {h:ℕ} (P Q:Õ W) [é P] [é Q] (o y m p:W) (z l:(𝒢 h) → (𝒢 h) → W):
 let μPQ:=𝓋 h P Q;let J:=𝖜 (P (ᾄ o));let G:=𝖜 (P (ᾄ m));let F:=𝖜 (Q (ᾄ y));let E:=𝖜 (Q (ᾄ p))
 let s:=∫ d,z (𝒪 o d.1) (𝒪 y d.2) ∂μPQ;let t:=∫ d,l (𝒪 m d.1) (𝒪 p d.2) ∂μPQ
 |∫ d,(z (𝒪 o d.1) (𝒪 y d.2)-s)*(l (𝒪 m d.1) (𝒪 p d.2)-t) ∂μPQ| ≤ ᾂ |𝓅 (𝓂 J G)| |𝓅 (𝓂 F E)| *Ã (∫ d,(z (𝒪 o d.1) (𝒪 y d.2)-s)^2 ∂μPQ)*Ã (∫ d,(l (𝒪 m d.1) (𝒪 p d.2)-t)^2 ∂μPQ):=by
 intro μPQ J G F E s t
 have e:∀ (μ:Õ W) [é μ] (r:W),(𝖜 (μ (ᾄ r))) ≤ 1:=λ _ _ _↦ENNReal.toReal_le_of_le_ofReal Ἒ (by simpa using Ὶ)
 let L:=𝓂 J G;let w:=𝓂 F E;let n:Ç (h+h) → È×È → W:=λ k↦if k.1 < h then L else w
 have Y:∀ k x,0 ≤ n k x:=λ k x↦by dsimp[n];split_ifs <;> exact 𝔨 Ἂ (e _ _) Ἂ (e _ _) x
 have 𝖍:∀ k,∑ x,n k x=1:=λ k↦by dsimp[n];split_ifs <;> exact 𝔠 _ _
 let ρ:=ᾂ |𝓅 L| |𝓅 w|
 let c:(𝒢 h)×(𝒢 h) ≃ (Ç (h+h) → È):=⟨λ V k↦if S:k.1 < h then V.1 ⟨k.1,S⟩ else V.2 ⟨k.1-h,by omega⟩,λ u↦(λ i↦u (ᾖ h i),λ j↦u (ᾡ h j)),λ ⟨a,b⟩↦by ext i <;> simp,λ u↦by ext k;by_cases S:k.1 < h <;> simp[S];congr 1;ext;dsimp;omega⟩
 let f:(Ç (h+h) → È) → W:=λ u↦z (c.symm u).1 (c.symm u).2;let g:(Ç (h+h) → È) → W:=λ v↦l (c.symm v).1 (c.symm v).2
 have R:∀ (O N:W) (M:(È×È → W) → È → W) (H:(𝒢 h) → (𝒢 h) → W),(M L Å=𝖜 (P (ᾄ O))) → (M w Å=𝖜 (Q (ᾄ N))) → (∫ d,H (𝒪 O d.1) (𝒪 N d.2) ∂μPQ)=∑ u:Ç (h+h) → È,(∏ k:Ç (h+h),𝒮 (M (n k) Å) (u k))*H (c.symm u).1 (c.symm u).2:=λ O N M H U T↦by
  rw[𝔏 P Q O N H];symm;rw[← Τ c,ś]
  refine Û rfl λ a _↦Û rfl λ b _↦by
   simp only[Equiv.symm_apply_apply];congr 1;rw[Έ];congr 1
   · exact Ż rfl λ i _↦by simp[n,c,i.2,U]
   · exact Ż rfl λ j _↦by simp[n,c,T]
 have 𝖏:s=∑ u:Ç (h+h) → È,(∏ k:Ç (h+h),𝒮 (𝓒 (n k) Å) (u k))*f u:=R o y 𝓒 z (𝔙 J G) (𝔙 F E)
 have 𝖎:t=∑ v:Ç (h+h) → È,(∏ k:Ç (h+h),𝒮 (𝓗 (n k) Å) (v k))*g v:=R m p 𝓗 l (𝓿 J G) (𝓿 F E)
 have ha:(∫ d,(z (𝒪 o d.1) (𝒪 y d.2)-s)^2 ∂μPQ)=∑ u:Ç (h+h) → È,(∏ k:Ç (h+h),𝒮 (𝓒 (n k) Å) (u k))*(f u-s)^2:=R o y 𝓒 (λ a b↦(z a b-s)^2) (𝔙 J G) (𝔙 F E)
 have hb:(∫ d,(l (𝒪 m d.1) (𝒪 p d.2)-t)^2 ∂μPQ)=∑ v:Ç (h+h) → È,(∏ k:Ç (h+h),𝒮 (𝓗 (n k) Å) (v k))*(g v-t)^2:=R m p 𝓗 (λ a b↦(l a b-t)^2) (𝓿 J G) (𝓿 F E)
 have 𝖐:(∫ d,(z (𝒪 o d.1) (𝒪 y d.2)-s)*(l (𝒪 m d.1) (𝒪 p d.2)-t) ∂μPQ)=∑ u:Ç (h+h) → È,∑ v:Ç (h+h) → È,(∏ k:Ç (h+h),n k (u k,v k))*(f u-s)*(g v-t):=by
  let H:((𝒢 h)×(𝒢 h))×((𝒢 h)×(𝒢 h)) → W:=λ q↦(z q.1.1 q.2.1-s)*(l q.1.2 q.2.2-t)
  have 𝖌:ώ (λ d:𝒿 h↦(z (𝒪 o d.1) (𝒪 y d.2)-s)*(l (𝒪 m d.1) (𝒪 p d.2)-t)) μPQ:=
   ἧ (𝖒 ((Ὦ H).comp (((𝖕 ((𝓕 o).comp â)) ((𝓕 m).comp â)).prodMk ((𝖕 ((𝓕 y).comp Ü)) ((𝓕 p).comp Ü))))) (∑ q,|H q|) (ἐ λ d↦by rw[Ζ];exact Ϝ (f:=λ q↦|H q|) (λ _ _↦ë _) (Ĵ ((𝒪 o d.1,𝒪 m d.1),(𝒪 y d.2,𝒪 p d.2))))
  rw[ℹ _ 𝖌];simp_rw[λ x↦𝕙 Q y p λ B A↦(z (𝒪 o x) B-s)*(l (𝒪 m x) A-t)]
  rw[𝕙 P o m λ K D↦∑ B,∑ A,(∏ j,w (B j,A j))*((z K B-s)*(l D A-t))];symm;rw[← Τ c]
  simp_rw[λ u↦show (∑ v,(∏ k,n k (c u k,v k))*(f (c u)-s)*(g v-t))=∑ v:(𝒢 h)×(𝒢 h),(∏ k,n k (c u k,c v k))*(z u.1 u.2-s)*(l v.1 v.2-t) by rw[← Τ c];exact Û rfl λ _ _↦by simp[f,g]]
  rw[ś];refine Û rfl λ K _↦?_
  trans ∑ B:𝒢 h,∑ D:𝒢 h,∑ A:𝒢 h,(∏ i:Ç h,L (K i,D i))*(∏ j:Ç h,w (B j,A j))*((z K B-s)*(l D A-t))
  · exact Û rfl λ B _↦by rw[ś];exact Û rfl λ D _↦Û rfl λ A _↦by rw[Έ,show (∏ i:Ç h,n (ᾖ h i) (c (K,B) (ᾖ h i),c (D,A) (ᾖ h i)))=∏ i:Ç h,L (K i,D i) from Ż rfl λ i _↦by simp[n,c,i.2],show (∏ j:Ç h,n (ᾡ h j) (c (K,B) (ᾡ h j),c (D,A) (ᾡ h j)))=∏ j:Ç h,w (B j,A j) from Ż rfl λ j _↦by simp[n,c]];ring
  · rw[Ű];exact Û rfl λ _ _↦by rw[ø];exact Û rfl λ _ _↦by rw[ø];exact Û rfl λ _ _↦by ring
 rw[𝖐,ha,hb];simpa only[← 𝖏,← 𝖎] using Ww n Y 𝖍 (Ĥ (ë _) (ἲ _ _)) (ἢ (𝔞 (𝔨 Ἂ (e _ _) Ἂ (e _ _)) (𝔠 _ _)) (𝔞 (𝔨 Ἂ (e _ _) Ἂ (e _ _)) (𝔠 _ _))) (λ k↦by dsimp[n];split_ifs <;> [exact ἲ _ _;exact ἒ _ _]) f g
lemma 𝕄 {h:ℕ} (p:W) (b:È):∑ a:𝒢 h,(if ¬∃ i,a i=b then 𝒥 p a else 0)=(𝒮 p (!b))^h:=by
 rw[ē (λ _:Ç h↦!b)]
 · simp[𝒥,𝒮]
 · intro a _ d;have c:∃ i,a i=b:=by by_contra hno;push Not at hno;exact d (funext λ i↦by cases hb:b <;> cases ha:a i <;> simp_all)
   simp[c]
 · intro h;exact Ō (Ĵ _) h
lemma Xp {h:ℕ} (p:W):∑ a:𝒢 h,(if ¬∃ i,a i=Å then 𝒥 p a else 0)=(1-p)^h:=by simpa[𝒮] using 𝕄 p Å
lemma Xf {h:ℕ} (p:W):∑ b:𝒢 h,(if ¬∃ j,b j=Æ then 𝒥 p b else 0)=p^h:=by simpa[𝒮] using 𝕄 p Æ
lemma 𝕾 (h:ℕ) {p:W} (b:0 ≤ p) (a:p ≤ 1):1-(1-p)^h ≤ (h:W)*p:=by
 induction h with | zero => simp | succ n ih => rw[č];push_cast;nlinarith[ξ (by linarith:0 ≤ 1-p) n,Ϭ (by linarith:0 ≤ 1-p) (by linarith:1-p ≤ 1) (n:=n)]
lemma 𝖆 {h:ℕ} {p:W} (e:0 ≤ p) (g:p ≤ 1):∑ a:𝒢 h,(if ∃ i,a i=Å then 𝒥 p a else 0) ≤ Ê 1 ((h:W)*p):=by
 have c:(∑ a:𝒢 h,if ∃ i,a i=Å then 𝒥 p a else 0)+(1-p)^h=1:=by rw[← Xp,← Ů];convert 𝔥 p using 1;exact Û rfl λ _ _↦by split_ifs <;> ring
 rw[show ∑ a:𝒢 h,(if ∃ i,a i=Å then 𝒥 p a else 0)=1-(1-p)^h by linarith];exact Ἅ (by linarith[ξ (by linarith:0 ≤ 1-p) h]) (𝕾 h e g)
lemma YK {h:ℕ} {q:W} (e:0 ≤ q) (a:q ≤ 1):∑ b:𝒢 h,(if ∃ j,b j=Æ then 𝒥 q b else 0) ≤ Ê 1 ((h:W)*(1-q)):=by
 have c:(∑ b:𝒢 h,if ∃ j,b j=Æ then 𝒥 q b else 0)+q^h=1:=by rw[← Xf,← Ů];convert 𝔥 q using 1;exact Û rfl λ _ _↦by split_ifs <;> ring
 rw[show ∑ b:𝒢 h,(if ∃ j,b j=Æ then 𝒥 q b else 0)=1-q^h by linarith];exact Ἅ (by linarith[ξ e h]) (by simpa[Ὰ] using 𝕾 h (show 0 ≤ 1-q by linarith) (by linarith))
def 𝒦 (N:ℕ):ℕ:=N/2
def 𝒯 (N:ℕ):W:=Ì (Ì (N:W))
def 𝓘 (N:ℕ):ℕ:=Ś (𝒯 N/20)
def 𝓀 (c d:W):W:=c*(1-c)+d*(1-d)
def 𝒽 (N:ℕ) (c d:W):W:=160*Ã (𝓀 c d*𝒯 N/(𝒦 N:W))+8000*𝒯 N/(𝒦 N:W)
def 𝕀 (N:ℕ) (c d:W):W:=Ê 1 (Ì (N:W)*𝒽 N c d)
def 𝒷 (N:ℕ) (k l n o:𝒢 (𝒦 N)):W:=
 let h:=𝒦 N;let d:=𝒬 k;let e:=𝒬 l;let q:=d-e;let g:=𝒬 n-𝒬 o
 if (∃ i,k i=Å) ∧ (∃ j,l j=Æ) then
  let M:=𝒽 N d e
  if M/2 < q then g else if q < -(M/2) then 0 else 𝓦 (𝕀 N d e) ((g+𝓥 (2*𝓘 N) h (λ m↦(𝓞 (𝓘 N)).coeff m) M n o)/2)
 else ᾂ g 0
lemma 𝓜 {h:ℕ} (a:𝒢 h):0 ≤ 𝒬 a:=Ô (by positivity) (Ķ λ _ _↦by split_ifs <;> norm_num)
lemma 𝓑 {h:ℕ} (a:𝒢 h):𝒬 a ≤ 1:=by
 rcases ℇ h with rfl | hh
 · simp[𝒬]
 · unfold 𝒬;rw[ŭ (by exact_mod_cast hh),ĸ]
   exact (𝖚 (Ĝ λ _ _↦show (if a _ then (1:W) else 0) ≤ 1 by split_ifs <;> norm_num)) (by simp)
lemma 𝔩 {N:ℕ} (v:3 ≤ N) (g i d e:𝒢 (𝒦 N)):|𝒷 N g i d e| ≤ 1:=by
 have a:0 ≤ 𝒯 N:=ι (𝒴 v).le;have j:0 ≤ 𝒽 N (𝒬 g) (𝒬 i):=by unfold 𝒽;positivity
 have k:0 ≤ 𝕀 N (𝒬 g) (𝒬 i):=Ἅ Ἒ (Ô (by linarith[𝒴 v]) j)
 have:=𝓜 d;have:=𝓑 d;have:=𝓜 e;have:=𝓑 e
 dsimp[𝒷];split_ifs
 · rw[ħ];constructor <;> linarith
 · simp
 · exact (Wr k _).trans (ἤ _ _)
 · rw[ħ];exact⟨by linarith[ἒ (𝒬 d-𝒬 e) 0],ἢ (by linarith) Ἒ⟩
lemma X7 {N:ℕ} (c k d e:𝒢 (𝒦 N)) (l:∀ i,c i=Æ) (n:∀ i,d i=Æ):𝒷 N c k d e=0:=by
 have g:¬∃ i,c i=Å:=λ ⟨i,hi⟩↦by simp[l i] at hi
 unfold 𝒷;rw[Ċ λ h↦g h.1,show 𝒬 d=0 by simp[𝒬,n]];exact Ἑ (by linarith[𝓜 e])
lemma 𝖈 {N:ℕ} (l d e g:𝒢 (𝒦 N)) (n:∀ j,d j=Å) (o:∀ j,g j=Å) (q:0 < 𝒦 N):𝒷 N l d e g=0:=by
 have i:¬∃ j,d j=Æ:=λ ⟨j,hj⟩↦by simp[n j] at hj
 have k:𝒬 g=1:=by
  have c:(0:W) < 𝒦 N:=by exact_mod_cast q
  unfold 𝒬;simp[o,ἂ (Ἓ c)]
 unfold 𝒷;rw[Ċ λ h↦i h.2,k];exact Ἑ (by linarith[𝓑 e])
def 𝓮 {N:ℕ} (x:𝓇 N):𝓇 (𝒦 N):=λ i↦x ⟨i.1,by have:=i.2;unfold 𝒦 at this;omega⟩
def 𝓭 {N:ℕ} (x:𝓇 N):𝓇 (𝒦 N):=λ i↦x ⟨𝒦 N+i.1,by have:=i.2;unfold 𝒦 at this ⊢;omega⟩
def 𝓱 (p:W) (N:ℕ) (x y:𝓇 N):W:=∫ w,𝒷 N (𝒪 w.1 (𝓮 x)) (𝒪 w.2 (𝓮 y)) (𝒪 w.1 (𝓭 x)) (𝒪 w.2 (𝓭 y)) ∂(𝒳 p)
def 𝔸 (p:W) (N:ℕ) (x y:𝓇 N):W:=𝓱 p N x y+𝓱 p N y x
lemma Xq {N:ℕ}:ß (𝓮 (N:=N)):=Ὁ _ λ _↦ἴ _
lemma 𝕺 {N:ℕ}:ß (𝓭 (N:=N)):=Ὁ _ λ _↦ἴ _
lemma 𝔃 (p:W) (N:ℕ):ß (λ a:𝒿 N↦𝓱 p N a.1 a.2):=
 ὂ (ὦ ((Ὦ (λ u:((𝒢 (𝒦 N))×(𝒢 (𝒦 N)))×((𝒢 (𝒦 N))×(𝒢 (𝒦 N)))↦𝒷 N u.1.1 u.1.2 u.2.1 u.2.2)).comp (((𝓪.comp ((𝖕 (Xq.comp (â.comp â))) (â.comp Ü))).prodMk (𝓪.comp ((𝖕 (Xq.comp (Ü.comp â))) (Ü.comp Ü)))).prodMk ((𝓪.comp ((𝖕 (𝕺.comp (â.comp â))) (â.comp Ü))).prodMk (𝓪.comp ((𝖕 (𝕺.comp (Ü.comp â))) (Ü.comp Ü)))))).stronglyMeasurable)
def 𝓍 {N:ℕ} (x y:𝓇 N):W:=(∑ i:Ç N,|x i|)+(∑ j:Ç N,|y j|)+1
lemma 𝔫 {N:ℕ} (x y:𝓇 N):0 < 𝓍 x y:=by unfold 𝓍;linarith[Ķ λ i (_:i∈Þ)↦ë (x i),Ķ λ j (_:j∈Þ)↦ë (y j)]
lemma 𝔵 {N:ℕ} (x y:𝓇 N) (i:Ç N):|x i| < 𝓍 x y:=by unfold 𝓍;linarith[Ϝ (f:=λ k↦|x k|) (λ _ _↦ë _) (Ĵ i),Ķ λ j (_:j∈Þ)↦ë (y j)]
lemma 𝔭 {N:ℕ} (x y:𝓇 N) (j:Ç N):|y j| < 𝓍 x y:=by unfold 𝓍;linarith[Ķ λ i (_:i∈Þ)↦ë (x i),Ϝ (f:=λ k↦|y k|) (λ _ _↦ë _) (Ĵ j)]
lemma 𝕪 {N:ℕ} (a:3 ≤ N) (x y:𝓇 N) (s t:W) (d:s < -𝓍 x y ∨ 𝓍 x y ≤ t):𝒷 N (𝒪 s (𝓮 x)) (𝒪 t (𝓮 y)) (𝒪 s (𝓭 x)) (𝒪 t (𝓭 y))=0:=by
 rcases d with hs | ht
 · exact X7 _ _ _ _ (λ i↦by dsimp[𝒪];rw[ᾅ,Ἐ];dsimp[𝓮];linarith[(ᾳ.mp (𝔵 x y ⟨i.1,by have:=i.2;unfold 𝒦 at this;omega⟩)).1]) (λ i↦by dsimp[𝒪];rw[ᾅ,Ἐ];dsimp[𝓭];linarith[(ᾳ.mp (𝔵 x y ⟨𝒦 N+i.1,by have:=i.2;unfold 𝒦 at this ⊢;omega⟩)).1])
 · exact 𝖈 _ _ _ _ (λ j↦by dsimp[𝒪];rw[ὖ];dsimp[𝓮];linarith[(ᾳ.mp (𝔭 x y ⟨j.1,by have:=j.2;unfold 𝒦 at this;omega⟩)).2]) (λ j↦by dsimp[𝒪];rw[ὖ];dsimp[𝓭];linarith[(ᾳ.mp (𝔭 x y ⟨𝒦 N+j.1,by have:=j.2;unfold 𝒦 at this ⊢;omega⟩)).2]) (by unfold 𝒦;omega)
lemma We {p:W} (e:1 ≤ p) {N:ℕ} (c:3 ≤ N) (x y:𝓇 N):|𝓱 p N x y| ≤ (2*𝓍 x y)^p:=by
 have f:ß (λ w:W×W↦𝒷 N (𝒪 w.1 (𝓮 x)) (𝒪 w.2 (𝓮 y)) (𝒪 w.1 (𝓭 x)) (𝒪 w.2 (𝓭 y))):=(Ὦ (λ u:((𝒢 (𝒦 N))×(𝒢 (𝒦 N)))×((𝒢 (𝒦 N))×(𝒢 (𝒦 N)))↦𝒷 N u.1.1 u.1.2 u.2.1 u.2.2)).comp (((𝓪.comp ((𝖕 (Ó (a:=𝓮 x))) â)).prodMk (𝓪.comp ((𝖕 (Ó (a:=𝓮 y))) Ü))).prodMk ((𝓪.comp ((𝖕 (Ó (a:=𝓭 x))) â)).prodMk (𝓪.comp ((𝖕 (Ó (a:=𝓭 y))) Ü))))
 have h:=(𝓡 e (a:=-𝓍 x y) (b:=𝓍 x y) (C:=1) f (λ _↦𝔩 c _ _ _ _) (λ w d↦𝕪 c x y w.1 w.2 d)).2
 rwa[İ,show 𝓍 x y - -𝓍 x y=2*𝓍 x y by ring,ἕ (by linarith[𝔫 x y])] at h
def 𝔯 (N:ℕ) (u:W):W:=10*Ã (u*(1-u)*𝒯 N/(𝒦 N:W))+48*𝒯 N/(𝒦 N:W)
def 𝓸 (N:ℕ) (p:W) (a:𝒢 (𝒦 N)):Prop:=|𝒬 a-p| < 𝔯 N p
def 𝓌 (N:ℕ) (p q:W) (a b:𝒢 (𝒦 N)):Prop:=𝓸 N p a ∧ 𝓸 N q b
lemma WD {c d p q:W} (e:0 ≤ c) (g:c ≤ 1) (i:0 ≤ d) (j:d ≤ 1) (l:0 ≤ p) (n:p ≤ 1) (o:0 ≤ q) (s:q ≤ 1):|𝓀 c d-𝓀 p q| ≤ |c-p|+|d-q|:=by
 have v:∀ a b:W,0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |a*(1-a)-b*(1-b)| ≤ |a-b|:=λ a b _ _ _ _↦by
  have f:|1-a-b| ≤ 1:=ħ.mpr ⟨by linarith,by linarith⟩
  rw[show a*(1-a)-b*(1-b)=(a-b)*(1-a-b) by ring,Ř];nlinarith[ë (a-b)]
 unfold 𝓀;rw[show c*(1-c)+d*(1-d)-(p*(1-p)+q*(1-q))=(c*(1-c)-p*(1-p))+(d*(1-d)-q*(1-q)) by ring];exact (Ξ _ _).trans (ŗ (v c p e g l n) (v d q i j o s))
lemma V4 {a b:W} (g:0 ≤ a) (i:0 ≤ b):Ã a+Ã b ≤ 2*Ã (a+b):=by
 have:(Ã a+Ã b)^2 ≤ (2*Ã (a+b))^2:=by rw[ĥ,Ĩ (by linarith)];nlinarith[ĵ (Ã a-Ã b),Ĩ g,Ĩ i]
 nlinarith[Č a,Č b,Č (a+b)]
lemma 𝓝 {N:ℕ} (a:3 ≤ N):(0:W) < (𝒦 N:W):=by
 have:0 < 𝒦 N:=by unfold 𝒦;omega
 exact_mod_cast this
lemma 𝕠 {N:ℕ} (t:3 ≤ N) {p q:W} (G:0 ≤ p) (F:p ≤ 1) (E:0 ≤ q) (D:q ≤ 1) {d e:𝒢 (𝒦 N)} (s:𝓌 N p q d e):
 let v:=𝓀 p q;let L:=𝒯 N;let h:W:=(𝒦 N:W);let M:=𝒽 N (𝒬 d) (𝒬 e)
 |(𝒬 d-𝒬 e)-(p-q)| ≤ M/4 ∧ M ≤ 320*Ã (v*L/h)+10400*L/h ∧ 4*((2*𝓘 N:ℕ):W)*v ≤ h*M^2:=by
 intro v L h M;have f:0 ≤ L:=ι (𝒴 t).le;have c:0 < h:=𝓝 t;have x:0 ≤ L/h:=Ŗ f c.le
 have u:0 ≤ v:=by unfold v 𝓀;nlinarith
 have n:0 ≤ 𝓀 (𝒬 d) (𝒬 e):=by unfold 𝓀;nlinarith[𝓜 d,𝓑 d,𝓜 e,𝓑 e]
 have i:|𝒬 d-p|+|𝒬 e-q| ≤ 20*Ã (v*L/h)+96*L/h:=by
  have r:=V4 (Ŗ (Ô (by nlinarith:0 ≤ p*(1-p)) f) c.le) (Ŗ (Ô (by nlinarith:0 ≤ q*(1-q)) f) c.le)
  rw[show p*(1-p)*L/h+q*(1-q)*L/h=v*L/h by simp only[v,𝓀];ring] at r
  have a:=s.1;have A:=s.2;unfold 𝓸 𝔯 at a A;simp only[Ἄ] at a A r ⊢;linarith
 have g:|𝓀 (𝒬 d) (𝒬 e)-v| ≤ 20*Ã (v*L/h)+96*L/h:=(WD (𝓜 d) (𝓑 d) (𝓜 e) (𝓑 e) G F E D).trans i
 have l:|(𝒬 d-𝒬 e)-(p-q)| ≤ 20*Ã (v*L/h)+96*L/h:=by rw[show (𝒬 d-𝒬 e)-(p-q)=(𝒬 d-p)-(𝒬 e-q) by ring];exact (ş _ _).trans i
 have j:M ≤ 320*Ã (v*L/h)+10400*L/h:=by
  have y:𝓀 (𝒬 d) (𝒬 e) ≤ 2*v+200*L/h:=by have m:=𝓵 u x 10;rw[← Ἄ] at m;have a:=(ħ.mp g).2;simp only[Ἄ] at m a ⊢;linarith
  have z:Ã (𝓀 (𝒬 d) (𝒬 e)*L/h) ≤ 2*Ã (v*L/h)+15*L/h:=
   (𝖚 (ľ ((show 𝓀 (𝒬 d) (𝒬 e)*L/h ≤ (2*v+200*L/h)*(L/h) by rw[Ἄ];exact ě y x).trans (show (2*v+200*L/h)*(L/h) ≤ (2*Ã (v*L/h)+15*L/h)^2 by simp only[Ἄ];nlinarith[Ĩ (Ô u x),Č (v*(L/h)),ĵ (L/h)])))) (Ų (by positivity))
  unfold M 𝒽;change 160*Ã (𝓀 (𝒬 d) (𝒬 e)*L/h)+8000*L/h ≤ _;simp only[Ἄ] at z ⊢;linarith
 have b:((2*𝓘 N:ℕ):W) ≤ L/10:=by have:(𝓘 N:W) ≤ L/20:=ň (by positivity);push_cast;linarith
 by_cases J:1600*(L/h) ≤ v
 · have H:v/4 ≤ 𝓀 (𝒬 d) (𝒬 e):=by
    have k:20*Ã (v*L/h) ≤ v/2:=by
     have:(20*Ã (v*L/h))^2 ≤ (v/2)^2:=by rw[ĥ,Ĩ (by positivity)];simp only[Ἄ];nlinarith
     nlinarith[Č (v*L/h)]
    have a:=(ħ.mp g).1;simp only[Ἄ] at k a;linarith
   have B:(1/2:W)*Ã (v*L/h) ≤ Ã (𝓀 (𝒬 d) (𝒬 e)*L/h):=by rw[show (1/2:W)*Ã (v*L/h)=Ã ((1/4:W)*(v*L/h)) by rw[Ł (by norm_num)];norm_num];exact ľ (by rw[Ἄ,Ἄ,show (1/4:W)*(v*(L/h))=(v/4)*(L/h) by ring];exact ě H x)
   have o:80*Ã (v*L/h)+8000*L/h ≤ M:=by unfold M 𝒽;change 80*Ã (v*L/h)+8000*L/h ≤ 160*Ã (𝓀 (𝒬 d) (𝒬 e)*L/h)+8000*L/h;linarith
   refine⟨by simp only[Ἄ] at l o ⊢;linarith,j,?_⟩
   have w:6400*(v*L/h) ≤ M^2:=by have:=Α (by positivity) (by linarith[show 0 ≤ 8000*L/h by positivity]:80*Ã (v*L/h) ≤ M) 2;rw[ĥ,Ĩ (by positivity)] at this;linarith
   have:=Ñ w c.le;rw[show h*(6400*(v*L/h))=6400*v*L by field_simp[c.ne']] at this;nlinarith
 · push Not at J
   have k:Ã (v*L/h) ≤ 40*(L/h):=(𝖚 (ľ (by rw[Ἄ];nlinarith))) (Ų (by positivity))
   have o:8000*(L/h) ≤ M:=by unfold M 𝒽;change 8000*(L/h) ≤ 160*Ã (𝓀 (𝒬 d) (𝒬 e)*L/h)+8000*L/h;linarith[Č (𝓀 (𝒬 d) (𝒬 e)*L/h),Ἄ 8000 L h]
   refine⟨by simp only[Ἄ] at l k;linarith,j,?_⟩
   have:=Ñ (Α (by positivity) o 2) c.le;rw[show h*(8000*(L/h))^2=64000000*L*(L/h) by field_simp[c.ne'];ring] at this;nlinarith
lemma 𝕦 {N:ℕ} (z:3 ≤ N) {c d:W} (v:0 ≤ c) (f:c ≤ 1) (e:0 ≤ d) (b:d ≤ 1) (g:|c-d| ≤ 𝒽 N c d/2):𝒽 N c d ≤ 460*Ã ((1-d)*𝒯 N/(𝒦 N:W))+28800*𝒯 N/(𝒦 N:W) ∧ 𝒽 N c d ≤ 460*Ã (c*𝒯 N/(𝒦 N:W))+28800*𝒯 N/(𝒦 N:W):=by
 let L:=𝒯 N;let h:W:=(𝒦 N:W);let M:=𝒽 N c d
 have w:0 ≤ L:=ι (𝒴 z).le;have j:0 < h:=𝓝 z;have q:0 ≤ L/h:=Ŗ w j.le;have m:0 ≤ M:=by unfold M 𝒽;positivity
 have i:∀ u:W,0 ≤ u → 𝓀 c d ≤ 2*u+M/2 → M ≤ 460*Ã (u*L/h)+28800*L/h:=λ u a y↦by
  have k:Ã (𝓀 c d*L/h) ≤ Ã (2*u*L/h)+Ã ((M/2)*L/h):=(ľ (by simp only[Ἄ];exact (𝖚 (ě y q)) (by ring))).trans (𝓃 (by positivity) (by positivity))
  have l:160*Ã (2*u*L/h) ≤ 230*Ã (u*L/h):=by
   have:(160*Ã (2*u*L/h))^2 ≤ (230*Ã (u*L/h))^2:=by rw[ĥ,ĥ,Ĩ (by positivity),Ĩ (by positivity)];simp only[Ἄ];nlinarith[Ô a q]
   nlinarith[Č (2*u*L/h),Č (u*L/h)]
  have n:=𝓵 (show 0 ≤ M/2 by linarith) q 80;rw[← Ἄ] at n
  have o:M=160*Ã (𝓀 c d*L/h)+8000*L/h:=rfl;simp only[Ἄ] at k l n o ⊢;linarith
 exact⟨i (1-d) (by linarith) (by unfold 𝓀;nlinarith[(ħ.mp g).1]),i c v (by unfold 𝓀;nlinarith[(ħ.mp g).1])⟩
lemma 𝔣 {N:ℕ} (b:3 ≤ N) {p q:W} (t:0 ≤ p) (K:p ≤ 1) (J:0 ≤ q) (H:q ≤ 1) {j i:𝒢 (𝒦 N)} (l:𝓌 N p q j i) (v:|𝒬 j-𝒬 i| ≤ 𝒽 N (𝒬 j) (𝒬 i)/2):
 let L:=𝒯 N;let h:W:=(𝒦 N:W);let M:=𝒽 N (𝒬 j) (𝒬 i)
 |p-q| ≤ M ∧ M ≤ 1000*Ã ((1-q)*L/h)+45000*L/h ∧ M ≤ 1000*Ã (p*L/h)+45000*L/h ∧ 1-p ≤ 2*(1-q)+300000*L/h ∧ q ≤ 2*p+300000*L/h:=by
 intro L h M;have G:0 ≤ L:=ι (𝒴 b).le;have O:0 < h:=𝓝 b;have o:0 ≤ L/h:=Ŗ G O.le
 have k:|p-q| ≤ M:=by have:=ş (𝒬 j-𝒬 i) ((𝒬 j-𝒬 i)-(p-q));rw[Ὰ] at this;linarith[(𝕠 b t K J H l).1,show 0 ≤ M by unfold M 𝒽;positivity]
 have w:=𝕦 b (𝓜 j) (𝓑 j) (𝓜 i) (𝓑 i) v
 have m:∀ (a u r:W) (x:𝒢 (𝒦 N)),0 ≤ r → u*(1-u) ≤ r → |𝒬 x-u| < 𝔯 N u → a ≤ r+|𝒬 x-u| → a ≤ 2*r+100*L/h:=λ a u r x g f c P↦by
  unfold 𝔯 at c;have d:Ã (u*(1-u)*L/h) ≤ Ã (r*L/h):=ľ (by rw[Ἄ,Ἄ];exact ě f o)
  have s:=𝓵 g o 5;rw[← Ἄ] at s;simp only[Ἄ] at s d c ⊢;linarith
 have e:∀ x y:W,0 ≤ x → 0 ≤ y → x ≤ 2*y+100*L/h → 460*Ã (x*L/h)+28800*L/h ≤ 1000*Ã (y*L/h)+45000*L/h:=λ x y c A B↦by
  have F:Ã (x*L/h) ≤ 2*Ã (y*L/h)+10*L/h:=
   (𝖚 (ľ ((show x*L/h ≤ (2*y+100*L/h)*(L/h) by rw[Ἄ];exact ě B o).trans (show (2*y+100*L/h)*(L/h) ≤ (2*Ã (y*L/h)+10*L/h)^2 by simp only[Ἄ];nlinarith[Ĩ (Ô A o),Č (y*(L/h)),ĵ (L/h)])))) (Ų (by positivity))
  simp only[Ἄ] at F ⊢;linarith[Č (y*(L/h))]
 have z:M ≤ 1000*Ã ((1-q)*L/h)+45000*L/h:=w.1.trans (e (1-𝒬 i) (1-q) (by linarith[𝓑 i]) (by linarith) (m (1-𝒬 i) q (1-q) i (by linarith) (by nlinarith) l.2 (by linarith[Ϣ (𝒬 i-q)])))
 have n:M ≤ 1000*Ã (p*L/h)+45000*L/h:=w.2.trans (e (𝒬 j) p (𝓜 j) t (m (𝒬 j) p p j t (by nlinarith) l.1 (by linarith[Η (𝒬 j-p)])))
 have E:1-p ≤ 2*(1-q)+300000*L/h:=by have s:=𝓵 (show 0 ≤ 1-q by linarith) o 500;rw[← Ἄ] at s;simp only[Ἄ] at s z ⊢;linarith[(ħ.mp k).1]
 have D:q ≤ 2*p+300000*L/h:=by have s:=𝓵 t o 500;rw[← Ἄ] at s;simp only[Ἄ] at s n ⊢;linarith[(ħ.mp k).1]
 exact⟨k,z,n,E,D⟩
def 𝔤 (N:ℕ) (p q:W):W:=1000000*(Ã (𝓀 p q*Ì (𝒦 N:W)/(𝒦 N:W))+Ì (𝒦 N:W)/(𝒦 N:W))
lemma Wj {N:ℕ} (n:3 ≤ N) (k:𝒯 N ≤ Ì (𝒦 N:W)) (m:1 ≤ Ì (𝒦 N:W)) {p q:W} (y:0 ≤ p) (z:p ≤ 1) (u:0 ≤ q) (r:q ≤ 1) {d e:𝒢 (𝒦 N)} (b:𝔤 N p q < |p-q|) (a:|𝒬 d-𝒬 e| ≤ 𝒽 N (𝒬 d) (𝒬 e)/2):|p-q|/4 ≤ |𝒬 d-p| ∨ |p-q|/4 ≤ |𝒬 e-q|:=by
 by_contra hno;push Not at hno;rcases hno with ⟨A,x⟩
 let L:=𝒯 N;let v:=Ì (𝒦 N:W);let h:W:=(𝒦 N:W);have c:0 < h:=𝓝 n;have l:0 ≤ L:=ι (𝒴 n).le
 have o:|p-q|/2 < |𝒬 d-𝒬 e|:=by have f:=(Ξ ((𝒬 d-𝒬 e)-(𝒬 d-p)) (𝒬 e-q)).trans (ŗ (ş _ _) Ĺ);rw[show (𝒬 d-𝒬 e)-(𝒬 d-p)+(𝒬 e-q)=p-q by ring] at f;linarith
 have i:𝓀 (𝒬 d) (𝒬 e) ≤ 𝓀 p q+|p-q|/2:=by linarith[(ħ.mp (WD (𝓜 d) (𝓑 d) (𝓜 e) (𝓑 e) y z u r)).2]
 have t:Ã (𝓀 p q*v/h) ≤ |p-q|/1000000:=by unfold 𝔤 at b;linarith[Ŗ (by linarith:0 ≤ v) c.le]
 have s:v/h ≤ |p-q|/1000000:=by unfold 𝔤 at b;linarith[Č (𝓀 p q*v/h)]
 have w:L/h ≤ |p-q|/1000000:=(ς k c.le).trans s
 have j:Ã (𝓀 p q*L/h) ≤ |p-q|/1000000:=(ľ (ς (Ñ k (by unfold 𝓀;nlinarith)) c.le)).trans t
 have hsq_Δ:Ã ((|p-q|/2)*L/h) ≤ |p-q|/1000:=(𝖚 (ľ (by rw[Ἄ];nlinarith[ë (p-q)]))) (Ų (by positivity))
 have g:Ã (𝓀 (𝒬 d) (𝒬 e)*L/h) ≤ Ã (𝓀 p q*L/h)+Ã ((|p-q|/2)*L/h):=
  (ľ (by simp only[Ἄ];exact (𝖚 (ě i (Ŗ l c.le))) (by ring))).trans (𝓃 (Ŗ (Ô (by unfold 𝓀;nlinarith) l) c.le) (by positivity))
 have hΔpos:0 < |p-q|:=Ἣ (by unfold 𝔤;positivity) b
 unfold 𝒽 at a;change |𝒬 d-𝒬 e| ≤ (160*Ã (𝓀 (𝒬 d) (𝒬 e)*L/h)+8000*L/h)/2 at a;linarith[Ἄ 8000 L h]
structure 𝓖 (N:ℕ):Prop where
 a:3 ≤ N
 b:2 ≤ 𝒦 N
 c:100 ≤ 𝒯 N
 d:𝒯 N ≤ Ì (𝒦 N:W)
 e:1 ≤ 𝓘 N
 f:2*(2*𝓘 N) ≤ 𝒦 N
 g:100 ≤ Ì (N:W)
 h:Ì (N:W)*(160*Ã (𝒯 N/(𝒦 N:W))+8000*𝒯 N/(𝒦 N:W)) ≤ 1
 i:(144:W)*(6:W)^(4*𝓘 N)/Ì (N:W) ≤ 1/(2*(𝓘 N:W)+1)
 j:Ã (𝒯 N/(𝒦 N:W))*Ã (Ì (𝒦 N:W))/(2*(𝓘 N:W)+1) ≤ 100*ä N
 k:(6:W)^(2*𝓘 N)*𝒯 N/Ã (𝒦 N:W) ≤ ä N
 l:(Ì (N:W))^(-12:W)*(Ì (𝒦 N:W))^2/Ã (𝒦 N:W) ≤ ä N
 m:(Ì (N:W))^(-5:W)*𝒯 N*Ã (Ì (𝒦 N:W))/Ã (𝒦 N:W) ≤ ä N
 n:1/Ã (𝒦 N:W) ≤ 2*ä N
set_option maxHeartbeats 800000 in
lemma Wz:∃ Q:ℕ,3 ≤ Q ∧ ∀ N:ℕ,Q ≤ N → 𝓖 N:=by
 have i:ì (λ N:ℕ↦(N:W)) ė ė:=tendsto_natCast_atTop_atTop
 have H:ì (λ N:ℕ↦Ì (N:W)) ė ė:=ᾲ.comp i
 have 𝖌:ì (λ N:ℕ↦𝒯 N) ė ė:=ᾲ.comp H
 have b:∀ {f:ℕ → W},ì f ė ė → ∀ᶠ N in ė,(Ì (f N))^2 ≤ (f N)^(1/4:W):=λ {f} tf↦by
  filter_upwards [tf.eventually ((ġ (show (0:W) < 1/8 by norm_num)).bound (show (0:W) < 1 by norm_num)),tf.eventually_ge_atTop 100,(ᾲ.comp tf).eventually_ge_atTop 1] with N E hf hlf
  change 1 ≤ Ì (f N) at hlf;rw[ϲ (by linarith),ϲ (ê (by linarith) _),İ] at E
  exact (𝖚 (Α (by linarith) E 2)) (by rw[← ź ((f N)^(1/8:W)) 2,← Ņ (by linarith)];norm_num)
 have G:∀ᶠ N:ℕ in ė,(144:W)*𝒯 N*(Ì (N:W))^(2/5:W) ≤ Ì (N:W):=by
  filter_upwards [H.eventually ((ġ (show (0:W) < 3/5 by norm_num)).bound (show (0:W) < 1/144 by norm_num)),𝖌.eventually_ge_atTop 100,H.eventually_ge_atTop 100] with N E hL hlog
  change ‖𝒯 N‖ ≤ 1/144*‖(Ì (N:W))^(3/5:W)‖ at E;rw[ϲ (by linarith),ϲ (ê (by linarith) _)] at E
  exact (𝖚 (ě (by linarith:(144:W)*𝒯 N ≤ (Ì (N:W))^(3/5:W)) (ê (by linarith) _))) (by rw[← ἦ (by linarith),show (3/5:W)+2/5=1 by norm_num,ņ])
 have q:∀ᶠ N:ℕ in ė,𝓖 N:=by
  filter_upwards [þ 100,𝖌.eventually_ge_atTop 100,H.eventually_ge_atTop 100,b i,b H,G,((tendsto_rpow_atTop (show (0:W) < 9/80 by norm_num)).comp H).eventually_ge_atTop 4] with N hN100 hf hci h0 h5 h144 h6
  let c:=Ì (N:W);let L:=𝒯 N;let h:W:=(𝒦 N:W);let q:=Ì h;let K:=𝓘 N
  have V:3 ≤ N:=by omega
  have S:2 ≤ 𝒦 N:=by unfold 𝒦;omega
  have d:(0:W) < N:=by positivity
  have e:(0:W) < h:=by positivity
  have n:(N:W) ≤ 3*h:=by dsimp[h];exact_mod_cast (show N ≤ 3*𝒦 N by unfold 𝒦;omega)
  have h8:h ≤ N:=by dsimp[h];exact_mod_cast (show 𝒦 N ≤ N by unfold 𝒦;omega)
  have g:q ≤ c:=Ϙ e h8
  have R:Ì 6 ≤ 2:=by have:=Ϙ (by norm_num) (show (6:W) ≤ ü 2 by rw[show (2:W)=1+1 by norm_num,ϐ];nlinarith[Real.exp_one_gt_d9]);rwa[ϡ] at this
  have J:c ≤ 2*q:=by have z:=Ϙ d n;rw[Real.log_mul (by norm_num) (Ἓ e)] at z;linarith[(Ϙ (by norm_num) (by norm_num:(3:W) ≤ 6)).trans R]
  have r:L ≤ q:=by
   have P:=ἇ (show 0 < c/2 by linarith);rw[Real.log_div (by linarith) (by norm_num)] at P
   have hl2:Ì 2 ≤ 1:=by have:=Ϙ (by norm_num) (show (2:W) ≤ ü 1 by linarith[Ὕ (1:W)]);rwa[ϡ] at this
   dsimp[L,𝒯,c] at P ⊢;linarith
  have F:1 ≤ K:=Nat.le_floor (by linarith);have Y:(K:W) ≤ L/20:=ň (by linarith)
  have O:L/40 ≤ K:=by have:=ῶ (L/20);change L/20 < (K:W)+1 at this;linarith
  have D:2*(2*K) ≤ 𝒦 N:=by exact_mod_cast (show ((2*(2*K):ℕ):W) ≤ 𝒦 N by push_cast;linarith[ἇ e])
  have 𝖏:(6:W)^(4*K) ≤ c^(2/5:W):=by
   rw[show (6:W)^(4*K)=ü (((4*K:ℕ):W)*Ì 6) by rw[← ź,ϻ (by norm_num)];ring_nf,show c^(2/5:W)=ü ((2/5:W)*L) by rw[ϻ (by linarith)];dsimp[L,𝒯,c];ring_nf]
   refine Ϥ.mpr ?_
   have h4K:((4*K:ℕ):W) ≤ L/5:=by push_cast;linarith
   nlinarith[ι (show (1:W) ≤ 6 by norm_num)]
  have hg:(6:W)^(2*K) ≤ c^(1/5:W):=by
   have hb:((6:W)^(2*K))^2 ≤ (c^(1/5:W))^2:=by rw[← Ŭ,show 2*K*2=4*K by ring,← ź (c^(1/5:W)) 2,← Ņ (by linarith:0 ≤ c)];norm_num;exact 𝖏
   nlinarith[ξ (by norm_num:(0:W) ≤ 6) (2*K),ê (by linarith:0 ≤ c) (1/5:W)]
  have j:Ã (c/((N:W)*L))=ä N:=rfl;change L^2 ≤ c^(1/4:W) at h5
  have w:c^(1/4:W)/Ã (N:W) ≤ ä N:=by
   rw[← j];have z:L ≤ c^(1/2:W):=by linarith[show L ≤ L^2 by nlinarith,Ἀ (by linarith:1 ≤ c) (by norm_num:(1/4:W) ≤ 1/2)]
   refine (Ų (by positivity)).symm.trans_le (ľ ?_)
   rw[ϖ,Ĩ d.le,← ź (c^(1/4:W)) 2,← Ņ (by linarith:0 ≤ c),show (1/4:W)*(2:ℕ)=1/2 by norm_num,ϗ d (ο d (by linarith))]
   have hh:c^(1/2:W)*c^(1/2:W)=c:=by rw[← ἦ (by linarith:0 < c)];norm_num
   have:=Ñ z (Ô (ê (by linarith:0 ≤ c) (1/2:W)) d.le);nlinarith
  have l:Ã (N:W) ≤ 2*Ã h:=(𝖚 (ľ (by linarith:(N:W) ≤ 4*h))) (by rw[Ł (by norm_num)];norm_num)
  have U:c^8 ≤ N:=by have:=Α (by positivity) h0 4;rwa[show (c^2)^4=c^8 by ring,← ź ((N:W)^(1/4:W)) 4,← Ņ d.le,show (1/4:W)*(4:ℕ)=1 by norm_num,ņ] at this
  have A:c*(160*Ã (L/h)+8000*L/h) ≤ 1:=by
   have v:L/h ≤ 3/c^7:=by rw[ϗ e (by positivity)];nlinarith[ξ (by linarith:0 ≤ c) 7,show c*c^7=c^8 by ring]
   have o:Ã (L/h) ≤ 2/c^3:=(𝖚 (ľ (v.trans (by rw[ϖ,← Ŭ,show 3*2=6 by norm_num,ϗ (by positivity) (by positivity)];nlinarith[ξ (by linarith:0 ≤ c) 6,show c^7=c*c^6 by ring])))) (Ų (by positivity))
   have hc6:100^6 ≤ c^6:=Α (by norm_num) hci 6
   have ht1:c*(160*Ã (L/h)) ≤ 1/2:=(Ñ (Ñ o (by norm_num:(0:W) ≤ 160)) (by linarith)).trans (by rw[show c*(160*(2/c^3))=320*c/c^3 by ring,ϗ (by positivity) (by norm_num)];nlinarith)
   have 𝖐:c*(8000*L/h) ≤ 1/2:=by rw[Ἄ];exact (Ñ (Ñ v (by norm_num:(0:W) ≤ 8000)) (by linarith)).trans (by rw[show c*(8000*(3/c^7))=24000*c/c^7 by ring,ϗ (by positivity) (by norm_num)];nlinarith[show c^7=c*c^6 by ring])
   linarith
  have B:(144:W)*(6:W)^(4*K)/c ≤ 1/(2*(K:W)+1):=by rw[ϗ (by linarith) (by positivity),İ];linarith[Ū 𝖏 (by linarith:2*(K:W)+1 ≤ L) (by positivity) (ê (by linarith) _)]
  have p:Ã (L/h)*Ã q/(2*(K:W)+1) ≤ 100*ä N:=by
   rw[← j];have hq:Ã (L/h)*Ã q ≤ 2*Ã (L*c/(N:W)):=by
    rw[← Ł (by positivity)];refine (𝖚 (ľ (show L/h*q ≤ 4*(L*c/(N:W)) by
     have h3:(L*c)/h ≤ 4*(L*c/(N:W)):=by rw[ἃ,ϗ e d];nlinarith[Ô (by linarith:0 ≤ L) (by linarith:0 ≤ c)]
     linarith[Ñ g (by positivity:0 ≤ L/h),show L/h*c=(L*c)/h by ring]))) (by rw[Ł (by norm_num)];norm_num)
   have hr:Ã (L*c/(N:W))/(L/20)=20*Ã (c/((N:W)*L)):=by
    have s:0 < L:=by linarith
    have z:Ã (L*c/(N:W))=Ã L*Ã (c/(N:W)):=by rw[Ἄ,Ł s.le]
    have P:Ã (c/((N:W)*L))=Ã (c/(N:W))/Ã L:=by rw[← Ź,υ (by positivity)]
    set 𝖍:=Ã L;have ht:L=𝖍*𝖍:=(ό s.le).symm;rw[z,P,ht];field_simp[Ἓ (ő.mpr s)]
   exact (div_le_div₀ (by positivity) hq (by positivity) (by linarith:L/20 ≤ 2*(K:W)+1)).trans (by rw[mul_div_assoc,hr];nlinarith[Č (c/((N:W)*L))])
  have u:(6:W)^(2*K)*L/Ã h ≤ ä N:=by
   change 4 ≤ c^(9/80:W) at h6;rw[← j]
   have 𝖎:L ≤ c^(1/8:W):=by
    have:L^2 ≤ (c^(1/8:W))^2:=by rw[← ź (c^(1/8:W)) 2,← Ņ (by linarith:0 ≤ c)];norm_num;exact h5
    nlinarith[ê (by linarith:0 ≤ c) (1/8:W)]
   have t:Ã L ≤ c^(1/16:W):=(𝖚 (ľ 𝖎)) (by rw[Ϡ,← Ņ (by linarith:0 ≤ c)];norm_num)
   have x:(6:W)^(2*K)*L*Ã L ≤ (1/2:W)*Ã c:=by
    have z:(6:W)^(2*K)*L*Ã L ≤ c^(31/80:W):=(𝖚 (Ū (Ū hg 𝖎 (by linarith) (ê (by linarith) _)) t (Č _) (by positivity))) (by rw[← ἦ (by linarith:0 < c),← ἦ (by linarith:0 < c)];norm_num)
    have h3:c^(31/80:W)*4 ≤ Ã c:=(𝖚 (Ñ h6 (ê (by linarith:0 ≤ c) (31/80:W)))) (by rw[← ἦ (by linarith:0 < c),show (31/80:W)+9/80=1/2 by norm_num,← Ϡ])
    linarith[ê (by linarith:0 ≤ c) (31/80:W)]
   rw[υ (by linarith),Ł d.le,ϗ (ő.mpr e) (ο (ő.mpr d) (ő.mpr (by linarith)))]
   exact (by ring:(6:W)^(2*K)*L*(Ã (N:W)*Ã L)=((6:W)^(2*K)*L*Ã L)*Ã (N:W)).trans_le ((𝖚 (Ū x l (Č _) (by positivity))) (by ring))
  have k:(1/2:W)/Ã h ≤ ä N:=((show (1/2:W)/Ã h ≤ 1/Ã (N:W) by rw[ϗ (ő.mpr e) (ő.mpr d)];linarith).trans (ς (ℋ (by linarith) (by norm_num)) (Č _))).trans w
  have M:∀ m:ℕ,3 ≤ m → c^(-(m:W))*c^2 ≤ 1/2:=λ m hm↦by
   have h1:c^(-(m:W))*c^2=c^(2-(m:W)):=by rw[← ź c 2,← ἦ (by linarith:0 < c)];congr 1;ring
   rw[h1,show (2:W)-(m:W)=-((m-2:ℕ):W) by rw[Ň (by omega)];push_cast;ring,ὀ (by linarith),inv_le_comm₀ (by positivity) (by norm_num),ź]
   exact (by norm_num:(1/2:W)⁻¹ ≤ 100).trans (hci.trans (le_self_pow₀ (by linarith) (by omega:m-2≠0)))
  have y:c^(-12:W)*q^2/Ã h ≤ ä N:=
   (ς ((Ñ (Α (by linarith) g 2) (ê (by linarith:0 ≤ c) (-12:W))).trans (by simpa using M 12 (by omega))) (Č _)).trans k
  have a:c^(-5:W)*L*Ã q/Ã h ≤ ä N:=
   (ς (by rw[Ş];exact (Ñ (show L*Ã q ≤ c^2 by rw[sq];exact Ū (by linarith) (by nlinarith[Ĩ (show 0 ≤ q by linarith),Č q]:Ã q ≤ c) (Č _) (by linarith)) (ê (by linarith:0 ≤ c) _)).trans (by simpa using M 5 (by omega))) (Č _)).trans k
  exact⟨V,S,hf,r,F,D,hci,A,B,p,u,y,a,by linarith[show 2*((1/2:W)/Ã h)=1/Ã h by ring]⟩
 rcases ă.mp q with ⟨Q,T⟩
 exact⟨ᾂ Q 3,ἒ _ _,λ N E↦T N (Ĥ (ἲ _ _) E)⟩
lemma 𝓖.o {N:ℕ} (g:𝓖 N) {c d:W} (m:0 ≤ c) (k:c ≤ 1) (f:0 ≤ d) (b:d ≤ 1):𝒽 N c d ≤ 1/8 ∧ 𝕀 N c d=Ì (N:W)*𝒽 N c d:=by
 have e:(0:W) < 𝒦 N:=𝓝 g.a;have j:0 ≤ 𝒯 N:=by linarith[g.c]
 have i:𝒽 N c d ≤ 160*Ã (𝒯 N/(𝒦 N:W))+8000*𝒯 N/(𝒦 N:W):=by unfold 𝒽;linarith[ľ (show 𝓀 c d*𝒯 N/(𝒦 N:W) ≤ 𝒯 N/(𝒦 N:W) by rw[Ἄ];exact mul_le_of_le_one_left (Ŗ j e.le) (by unfold 𝓀;nlinarith))]
 have l:Ì (N:W)*𝒽 N c d ≤ 1:=(Ñ i (by linarith[g.g])).trans g.h
 have n:0 ≤ 𝒽 N c d:=by unfold 𝒽;positivity
 exact⟨by nlinarith[g.g],ż l⟩
end
section
open scoped Classical
lemma 𝕁 {l:Type*} [ϔ l] (μ:Õ l) [é μ] {k N:ℕ} (c:Ç k ↪ Ç N):Ἳ (λ (x:Ç N → l) (i:Ç k)↦x (c i)) (ç λ _:Ç N↦μ) (ç λ _:Ç k↦μ):=by
 have y:ß (λ (x:Ç N → l) (i:Ç k)↦x (c i)):=Ὁ _ λ i↦ἴ (c i)
 refine⟨y,(Ė λ s b↦by
  rw[Ν y (ϛ b)]
  let t:Ç N → Į l:=λ j↦if a:∃ i:Ç k,c i=j then s (Classical.choose a) else Ð
  have n:(λ (x:Ç N → l) (i:Ç k)↦x (c i)) ⁻¹' Ð.pi s=Ð.pi t:=by
   ext x;simp only[Ἴ,ϩ,t];refine⟨λ w j↦?_,λ w i↦?_⟩
   · split_ifs with a
     · have:=w (Classical.choose a);rwa[Classical.choose_spec a] at this
     · trivial
   · have a:∃ i',c i'=c i:=⟨i,rfl⟩;have:=w (c i);rwa[dif_pos a,c.injective (Classical.choose_spec a)] at this
  rw[n,ᾔ,← Finset.prod_subset (Ἲ (Finset.image c Þ)),Finset.prod_image λ _ _ _ _ h↦c.injective h]
  · exact Ż rfl λ i _↦by have a:∃ i',c i'=c i:=⟨i,rfl⟩;simp only[t,dif_pos a,c.injective (Classical.choose_spec a)]
  · intro j _ a;have q:¬∃ i:Ç k,c i=j:=λ ⟨i,hi⟩↦a (hi ▸ Finset.mem_image_of_mem c (Ĵ i));simp only[t,dif_neg q,ϝ]).symm⟩
lemma YG {c e:Type*} [ϔ c] [ϔ e] (μ:Õ c) [é μ] {N:ℕ} {f:c → e} (g:ß f):Ἳ (λ (x:Ç N → c) (i:Ç N)↦f (x i)) (ç λ _:Ç N↦μ) (ç λ _:Ç N↦μ.map f):=by
 have j:ß (λ (x:Ç N → c) (i:Ç N)↦f (x i)):=Ὁ _ λ i↦g.comp (ἴ i)
 exact⟨j,(Ė λ s a↦by rw[Ν j (ϛ a),show (λ (x:Ç N → c) (i:Ç N)↦f (x i)) ⁻¹' Ð.pi s=Ð.pi λ i↦f ⁻¹' s i by ext x;simp,ᾔ];exact Ż rfl λ i _↦(Ν g (a i)).symm).symm⟩
lemma Yv {N:ℕ} (P:Õ W) [é P]:Ἳ (λ x:𝓇 N↦(𝓮 x,𝓭 x)) (𝔑 N P) (𝓋 (𝒦 N) P P):=by
 let h:=𝒦 N;let t:=𝔑 h P;let n:Õ (Ç (h+h) → W):=ç λ _:Ç (h+h)↦P
 let ι:Ç (h+h) ↪ Ç N:=⟨λ k↦⟨k.1,by have:=k.2;unfold h 𝒦 at this ⊢;omega⟩,λ _ _ h↦Œ (by simpa using ã ⅆ h)⟩
 let e:(Ç (h+h) → W) → 𝒿 h:=λ z↦(λ i↦z (ᾖ h i),λ j↦z (ᾡ h j))
 let c:𝒿 h → (Ç (h+h) → W):=λ q k↦if f:k.1 < h then q.1 ⟨k.1,f⟩ else q.2 ⟨k.1-h,by omega⟩
 have v:ß e:=(𝖕 (Ὁ _ λ _↦ἴ _)) (Ὁ _ λ _↦ἴ _)
 have d:ß c:=Ὁ _ λ k↦by by_cases f:k.1 < h <;> [exact (show (λ q:𝒿 h↦c q k)=λ q↦q.1 ⟨k.1,f⟩ by ext q;simp[c,f]) ▸ (ἴ _).comp â;exact (show (λ q:𝒿 h↦c q k)=λ q↦q.2 ⟨k.1-h,by omega⟩ by ext q;simp[c,f]) ▸ (ἴ _).comp Ü]
 have l:Ἳ c (t.prod t) n:=⟨d,(Ė λ s m↦by
  rw[Ν d (ϛ m),show c ⁻¹' Ð.pi s=(Ð.pi λ i↦s (ᾖ h i))×ˢ(Ð.pi λ j↦s (ᾡ h j)) by
   ext ⟨a,b⟩;simp only[Ἴ,ϩ,Set.mem_prod,c];refine⟨λ g↦⟨λ i↦by simpa[i.2] using g (ᾖ h i),λ j↦?_⟩,λ ⟨ha,hb⟩ k↦?_⟩
   · have o:¬(h+j.1 < h):=by omega
     simpa[o] using g (ᾡ h j)
   · by_cases f:k.1 < h
     · rw[dif_pos f];exact ha ⟨k.1,f⟩
     · rw[dif_neg f];convert hb ⟨k.1-h,by omega⟩ using 1;exact ã s (Œ (by dsimp;omega)),
   Ϩ,ᾔ,ᾔ,Έ]).symm⟩
 exact (⟨v,by rw[← l.map_eq,ŧ v d,show e∘c=id from funext λ ⟨a,b⟩↦by ext i <;> simp[e,c],Measure.map_id]⟩:Ἳ e n (t.prod t)).comp (𝕁 P ι)
lemma Wk {N:ℕ} (P Q:Õ W) [é P] [é Q] (F:(𝒿 (𝒦 N)) → (𝒿 (𝒦 N)) → Z) (k:ß (ἣ F)):∫⁻ xy:𝒿 N,F (𝓮 xy.1,𝓮 xy.2) (𝓭 xy.1,𝓭 xy.2) ∂(𝓋 N P Q)=∫⁻ j,∫⁻ z2,F j z2 ∂(𝓋 (𝒦 N) P Q) ∂(𝓋 (𝒦 N) P Q):=by
 let d:=𝔑 (𝒦 N) P;let c:=𝔑 (𝒦 N) Q
 let G:(𝒿 (𝒦 N))×(𝒿 (𝒦 N)) → Z:=λ p↦F (p.1.1,p.2.1) (p.1.2,p.2.2)
 have e:ß G:=k.comp (((𝖕 (â.comp â)) (â.comp Ü)).prodMk ((𝖕 (Ü.comp â)) (Ü.comp Ü)))
 rw[show (∫⁻ xy,F (𝓮 xy.1,𝓮 xy.2) (𝓭 xy.1,𝓭 xy.2) ∂(𝓋 N P Q))=∫⁻ b,∫⁻ g,G (b,g) ∂(c.prod c) ∂(d.prod d) by rw[← Ἕ G (𝖑 e),← (𝖘 ((Yv P).prod (Yv Q))) e];rfl]
 simp_rw[λ b↦show (∫⁻ g,G (b,g) ∂(c.prod c))=∫⁻ h,∫⁻ y2,F (b.1,h) (b.2,y2) ∂c ∂c from Ἕ (λ g↦G (b,g)) (𝖑 (e.comp ((𝖕 (Ó (a:=b))) ķ)))]
 rw[Ἕ (λ b:𝒿 (𝒦 N)↦∫⁻ h,∫⁻ y2,F (b.1,h) (b.2,y2) ∂c ∂c) (𝖑 (ὓ (ὓ (k.comp (((𝖕 (â.comp (â.comp â))) (Ü.comp â)).prodMk ((𝖕 (Ü.comp (â.comp â))) Ü))))))]
 rw[Ŧ λ i↦Ὣ (f:=λ l h↦∫⁻ y2,F (i,h) (l,y2) ∂c) (𝖑 (ὓ (k.comp (((𝖕 (Ó (a:=i))) (Ü.comp â)).prodMk ((𝖕 (â.comp â)) Ü)))))]
 rw[Ŧ λ i↦Ŧ λ h↦(Ἕ (F (i,h)) (𝖑 (k.comp ((𝖕 (Ó (a:=(i,h)))) ķ)))).symm]
 exact (Ἕ (λ j↦∫⁻ z2,F j z2 ∂(d.prod c)) (𝖑 (ὓ k))).symm
lemma Xr {p u:W} (y:1 ≤ p) (j:0 < u) (l:u < 1) (P:Õ W) [é P] (z:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤):Ê u (1-u)*|𝒲 P u|^(2*p) ≤ 𝒰 p P^2:=by
 obtain⟨g,w⟩:=𝕓 y P z
 have d:∀ {a b:W},a ≤ b → ᾇ a b ⊆ ᾇ (0:W) 1 → (∀ v∈ᾇ a b,|𝒲 P u| ≤ |𝒲 P v|) → (b-a)*|𝒲 P u|^(2*p) ≤ 𝒰 p P^2:=λ {a b} hab hsub hle↦by
  have e:(b-a)*|𝒲 P u|^(2*p)=∫ _ in ᾇ a b,|𝒲 P u|^(2*p):=by rw[ὗ,Ι,ἶ,ὃ,Ϛ (by linarith)]
  rw[e,← w];exact (Ὢ (Ἆ (hs:=ὔ.ne)) (g.mono_set hsub) Ὗ λ v c↦Ŵ (ë _) (hle v c) (by linarith)).trans (ῄ g (ἐ λ _↦ê (ë _) _) hsub.eventuallyLE)
 rcases ἔ 0 (𝒲 P u) with h0 | h0
 · exact (ě (ἠ _ _) (ê (ë _) _)).trans (d l.le (λ _ c↦⟨j.trans c.1,c.2⟩) λ v c↦by have:=𝔱 P ⟨j,l⟩ ⟨j.trans c.1,c.2⟩ c.1.le;rw[ģ h0,ģ (h0.trans this)];exact this)
 · exact (ě (ἤ _ _) (ê (ë _) _)).trans (by simpa using d j.le (λ _ c↦⟨c.1,c.2.trans l⟩) λ v c↦by have:=𝔱 P ⟨c.1,c.2.trans l⟩ ⟨j,l⟩ c.2.le;rw[Ἧ h0,Ἧ (this.trans h0)];linarith)
lemma 𝕍 {p a M:W} (i:1 ≤ p) (g:W → W) (o:∀ t,0 ≤ g t) (h:∀ t,g t ≤ 1) (f:ὼ (λ t:W↦t^(2*p-1)*g t) (Ò 0) ∧ ∫ t in Ò (0:W),t^(2*p-1)*g t ≤ M^2/(2*p)):∫⁻ t in Ò a,Â ((t-a)^(2*p-1)*g t) ≤ Â (2^(2*p)*(|a|^(2*p)+M^2)/(2*p)):=by
 have l:0 < 2*p:=by linarith
 have c:a ≤ |a|:=Η a
 rw[← Set.Ioc_union_Ioi_eq_Ioi c,lintegral_union ἥ Set.Ioc_disjoint_Ioi_same]
 have j:∫⁻ t in ῧ a |a|,Â ((t-a)^(2*p-1)*g t) ≤ Â (2^(2*p)*|a|^(2*p)/(2*p)):=by
  have n:ὼ (λ t:W↦(t-a)^(2*p-1)) (ῧ a |a|):=(ύ c).mp (by simpa[ł,Ὑ] using (Ἃ (r:=2*p-1) (by linarith:(-1:W) < 2*p-1) (a:=0) (b:=|a|-a)).comp_sub_right a)
  refine (ὐ Ὃ (ἐ λ t e↦Ļ (Ὧ (ê (by linarith[e.1]) _) (h t)))).trans ?_
  rw[← ί n (by filter_upwards [Ὀ Ὃ] with t e;exact ê (by linarith[e.1]) _),← Ἇ c,ή (λ u:W↦u^(2*p-1)) a,ł,integral_rpow (ᾐ (by linarith:(-1:W) < 2*p-1)),show 2*p-1+1=2*p by ring,Ď l.ne',ſ]
  exact Ļ (ς ((𝖚 (Ŵ (by linarith) (by linarith[Ϣ a]:|a|-a ≤ 2*|a|) l.le)) (Υ ĭ (ë a))) l.le)
 have k:∫⁻ t in Ò |a|,Â ((t-a)^(2*p-1)*g t) ≤ Â (2^(2*p)*M^2/(2*p)):=by
  obtain⟨z,d⟩:=f
  refine ((ὐ (g:=λ t↦Â (2^(2*p)*(t^(2*p-1)*g t))) ἥ (ἐ λ t e↦Ļ (by
   have w:0 < t:=Ἣ (ë a) e
   have x:(t-a)^(2*p-1) ≤ 2^(2*p)*t^(2*p-1):=((𝖚 (Ŵ (by linarith[c,e.out]) (by linarith[Ϣ a,e.out]) (by linarith))) (Υ ĭ w.le)).trans (ě (Ἀ ℐ (by linarith)) (ê w.le _))
   linarith[ě x (o t)]))).trans (ℛ (t:=Ò (0:W)) λ _ e↦Ἣ (ë a) e)).trans ?_
  rw[← ί (z.const_mul _) (by filter_upwards [Ὀ ἥ] with t e;exact Ô (ê ĭ _) (Ô (ê e.le _) (o t))),Ἶ]
  exact Ļ ((𝖚 (Ñ d (ê ĭ (2*p)))) (by ring))
 exact (𝖚 (ŗ j k)) (by rw[← ŀ (by positivity) (by positivity)];congr 1;ring)
lemma Ym {p a:W} (c:1 ≤ p) (Q:Õ W) [é Q] (d:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤):∫⁻ t in Ò a,Â ((t-a)^(2*p-1)*𝓔 Q t) ≤ Â (2^(2*p)*(|a|^(2*p)+𝒰 p Q^2)/(2*p)):=𝕍 c (𝓔 Q) (𝔬 Q) (WP Q) (𝔴 c Q d)
def 𝓊 (h:ℕ) (c d e:W) (u:W):W:=c*Ê u (1/(h:W))+d*(if 1/(h:W) ≤ u then Ã u else 0)+e*(Ê 1 ((h:W)*u))^((2:W)/3)
lemma 𝕮 {h:ℕ} {c d e:W} (f:0 ≤ c) (b:0 ≤ d) (a:0 ≤ e) {u:W} (g:0 ≤ u):0 ≤ 𝓊 h c d e u:=by
 unfold 𝓊;have k:0 ≤ Ê u (1/(h:W)):=Ἅ g (by positivity)
 have j:0 ≤ (if 1/(h:W) ≤ u then Ã u else 0):=by split_ifs <;> positivity
 have i:0 ≤ (Ê 1 ((h:W)*u))^((2:W)/3):=ê (Ἅ Ἒ (by positivity)) _;nlinarith
lemma YL (h:ℕ) (g i j:W):ß (𝓊 h g i j):=((Ó.mul (ķ.min Ó)).add (Ó.mul (ō (ἓ Ó ķ) À Ó))).add (Ó.mul ((𝖔 (Ó.min (Ó.mul ķ))) _))
lemma X1 {p M:W} {h:ℕ} {c d e:W} (l:0 ≤ c) (n:0 ≤ d) (o:0 ≤ e) (g:W → W) (w:∀ t,0 ≤ g t) (x:ὼ (λ t:W↦t^(p-1)*Ê (g t) (1/(h:W))) (Ò 0) ∧ ∫ t in Ò (0:W),t^(p-1)*Ê (g t) (1/(h:W)) ≤ 2*M/(p*Ã (h:W))) (y:ὼ (λ t:W↦if 1/(h:W) ≤ g t then t^(p-1)*Ã (g t) else 0) (Ò 0) ∧ ∫ t in Ò (0:W),(if 1/(h:W) ≤ g t then t^(p-1)*Ã (g t) else 0) ≤ 2*M*Ã (Ì (h:W))) (z:ὼ (λ t:W↦t^(p-1)*(Ê 1 ((h:W)*g t))^((2:W)/3)) (Ò 0) ∧ ∫ t in Ò (0:W),t^(p-1)*(Ê 1 ((h:W)*g t))^((2:W)/3) ≤ 4*M*Ã (h:W)/p):∫⁻ t in Ò (0:W),Â (t^(p-1)*𝓊 h c d e (g t)) ≤ Â ((c*(2/(p*Ã (h:W)))+d*(2*Ã (Ì (h:W)))+e*(4*Ã (h:W)/p))*M):=by
 obtain⟨j,f⟩:=x;obtain⟨k,b⟩:=y;obtain⟨v,a⟩:=z
 have i:∀ t:W,t^(p-1)*𝓊 h c d e (g t)=c*(t^(p-1)*Ê (g t) (1/(h:W)))+d*(if 1/(h:W) ≤ g t then t^(p-1)*Ã (g t) else 0)+e*(t^(p-1)*(Ê 1 ((h:W)*g t))^((2:W)/3)):=λ t↦by unfold 𝓊;split_ifs <;> ring
 have s:ὼ (λ t:W↦c*(t^(p-1)*Ê (g t) (1/(h:W)))+d*(if 1/(h:W) ≤ g t then t^(p-1)*Ã (g t) else 0)) (Ò 0):=(j.const_mul c).add (k.const_mul d)
 have q:ὼ (λ t:W↦t^(p-1)*𝓊 h c d e (g t)) (Ò 0):=by simp_rw[i];exact s.add (v.const_mul e)
 rw[← ί q (by filter_upwards [Ὀ ἥ] with t ht;exact Ô (ê ht.le _) (𝕮 l n o (w t)))];refine Ļ ?_
 simp_rw[i];rw[ἰ s (v.const_mul e),ἰ (j.const_mul c) (k.const_mul d),Ἶ,Ἶ,Ἶ]
 linarith[Ñ f l,Ñ b n,Ñ a o,show c*(2*M/(p*Ã (h:W)))+d*(2*M*Ã (Ì (h:W)))+e*(4*M*Ã (h:W)/p)=(c*(2/(p*Ã (h:W)))+d*(2*Ã (Ì (h:W)))+e*(4*Ã (h:W)/p))*M by ring]
lemma YI {p:W} (c:1 ≤ p) (Q:Õ W) [é Q] (d:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤) {h:ℕ} (e:2 ≤ h) {g i j:W} (k:0 ≤ g) (l:0 ≤ i) (n:0 ≤ j):∫⁻ t in Ò (0:W),Â (t^(p-1)*𝓊 h g i j (𝓔 Q t)) ≤ Â ((g*(2/(p*Ã (h:W)))+i*(2*Ã (Ì (h:W)))+j*(4*Ã (h:W)/p))*𝒰 p Q):=X1 k l n (𝓔 Q) (𝔬 Q) (XR c Q d e) (XH c Q d e) (X5 c Q d e)
lemma Yw {p:W} (c:1 ≤ p) (P:Õ W) [é P] (d:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) {h:ℕ} (e:2 ≤ h) {g i j:W} (k:0 ≤ g) (l:0 ≤ i) (n:0 ≤ j):∫⁻ u in Ò (0:W),Â (u^(p-1)*𝓊 h g i j (𝒩 P (-u))) ≤ Â ((g*(2/(p*Ã (h:W)))+i*(2*Ã (Ì (h:W)))+j*(4*Ã (h:W)/p))*𝒰 p P):=X1 k l n (λ u↦𝒩 P (-u)) (λ u↦𝒵 P (-u)) (Xw c P d e) (Xo c P d e) (YV c P d e)
lemma 𝔶 {p:W} (i:1 ≤ p) (P Q:Õ W) [é P] [é Q] (m:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (l:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤) {h:ℕ} (k:2 ≤ h) {c d e:W} (g:0 ≤ c) (f:0 ≤ d) (b:0 ≤ e):∫⁻ w,Â (Ê (𝓊 h c d e (𝒩 P w.1)) (𝓊 h c d e (𝓔 Q w.2))) ∂(𝒳 p) ≤ Â ((p*(1+(p-1)*2^p))*(c*(2/(p*Ã (h:W)))+d*(2*Ã (Ì (h:W)))+e*(4*Ã (h:W)/p))*(𝒰 p P+𝒰 p Q)):=by
 refine (𝔛 i ((YL h c d e).comp (𝓚 P)) ((YL h c d e).comp (𝔾 Q)) (λ s↦𝕮 g f b (𝒵 P s)) (λ t↦𝕮 g f b (𝔬 Q t))).trans ?_
 have j:0 ≤ Ì (h:W):=ι (by exact_mod_cast Ĥ (by norm_num) k)
 have o:=𝓓 p P;have n:=𝓓 p Q
 have a:(∫⁻ u in Ò (0:W),Â (u^(p-1)*𝓊 h c d e (𝒩 P (-u))))+(∫⁻ t in Ò (0:W),Â (t^(p-1)*𝓊 h c d e (𝓔 Q t))) ≤ Â ((c*(2/(p*Ã (h:W)))+d*(2*Ã (Ì (h:W)))+e*(4*Ã (h:W)/p))*(𝒰 p P+𝒰 p Q)):=
  (ŗ (Yw i P m k g f b) (YI i Q l k g f b)).trans (by rw[← ŀ (by positivity) (by positivity)];exact Ļ (by ring_nf;exact Ĺ))
 exact (𝖚 (Ñ a ἡ)) (by rw[← į (Ô (by linarith) (by nlinarith[ê ĭ p]))];congr 1;ring)
def 𝒱 {h:ℕ} (c d:𝒢 h):Prop:=(∃ i,c i=Å) ∧ (∃ j,d j=Æ)
def 𝓼 (N:ℕ) (c d:𝒢 (𝒦 N)):Prop:=𝒽 N (𝒬 c) (𝒬 d)/2 < 𝒬 c-𝒬 d
def 𝔻 (N:ℕ) (c d:𝒢 (𝒦 N)):Prop:=𝒬 c-𝒬 d < -(𝒽 N (𝒬 c) (𝒬 d)/2)
def 𝓎 (N:ℕ) (c d:𝒢 (𝒦 N)):Prop:=|𝒬 c-𝒬 d| ≤ 𝒽 N (𝒬 c) (𝒬 d)/2
lemma 𝓴 {N:ℕ} {b a d c:𝒢 (𝒦 N)} (f:𝒱 b a) (e:𝓼 N b a):𝒷 N b a d c=𝒬 d-𝒬 c:=by unfold 𝒷;exact (Ĕ f).trans (Ĕ e)
lemma 𝓧 {N:ℕ} {b a g f:𝒢 (𝒦 N)} (e:𝒱 b a) (d:¬𝓼 N b a) (c:𝔻 N b a):𝒷 N b a g f=0:=by unfold 𝒷;exact (Ĕ e).trans ((Ċ d).trans (Ĕ c))
lemma 𝔀 {N:ℕ} {b a d c:𝒢 (𝒦 N)} (g:𝒱 b a) (f:¬𝓼 N b a) (e:¬𝔻 N b a):𝒷 N b a d c=𝓦 (𝕀 N (𝒬 b) (𝒬 a)) (((𝒬 d-𝒬 c)+𝓥 (2*𝓘 N) (𝒦 N) (λ m↦(𝓞 (𝓘 N)).coeff m) (𝒽 N (𝒬 b) (𝒬 a)) d c)/2):=by unfold 𝒷;exact (Ĕ g).trans ((Ċ f).trans (Ċ e))
lemma 𝕆 {h:ℕ} (p q:W) (f g:𝒢 h → W):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(f a*g b)=(∑ a:𝒢 h,𝒥 p a*f a)*(∑ b:𝒢 h,𝒥 q b*g b):=by
 rw[ŉ];exact Û rfl λ _ _↦by rw[ø];exact Û rfl λ _ _↦by ring
lemma 𝔈 {h:ℕ} (p q:W) (f:𝒢 h → W):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*f a=∑ a:𝒢 h,𝒥 p a*f a:=by
 simpa[𝔥] using 𝕆 p q f (λ _↦1)
lemma 𝔧 {h:ℕ} (p q:W) (g:𝒢 h → W):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*g b=∑ b:𝒢 h,𝒥 q b*g b:=by
 simpa[𝔥] using 𝕆 p q (λ _↦1) g
lemma 𝔟 {h:ℕ} (p q c:W):∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*c=c:=by
 rw[𝔈,← ŉ,𝔥,İ]
lemma 𝒻 {h:ℕ} (p q c:W) (P:𝒢 h → 𝒢 h → Prop) [DecidableRel P]:(∑ a:𝒢 h,∑ b:𝒢 h,if P a b then 𝒥 p a*𝒥 q b*c else 0)=(∑ a:𝒢 h,∑ b:𝒢 h,if P a b then 𝒥 p a*𝒥 q b else 0)*c:=by
 rw[ŉ];exact Û rfl λ _ _↦by rw[ŉ];exact Û rfl λ _ _↦by split_ifs <;> ring
lemma 𝓐 {h:ℕ} {p q:W} (i:0 ≤ p) (g:p ≤ 1) (e:0 ≤ q) (d:q ≤ 1) {P P1 P2:𝒢 h → 𝒢 h → Prop} [DecidableRel P] [DecidableRel P1] [DecidableRel P2] {f f1 f2:𝒢 h → 𝒢 h → W} (o:∀ a b,P a b → f a b ≤ (if P1 a b then f1 a b else 0)+(if P2 a b then f2 a b else 0)) (n:∀ a b,P1 a b → 0 ≤ f1 a b) (m:∀ a b,P2 a b → 0 ≤ f2 a b):
 (∑ a:𝒢 h,∑ b:𝒢 h,if P a b then 𝒥 p a*𝒥 q b*f a b else 0) ≤ (∑ a:𝒢 h,∑ b:𝒢 h,if P1 a b then 𝒥 p a*𝒥 q b*f1 a b else 0)+(∑ a:𝒢 h,∑ b:𝒢 h,if P2 a b then 𝒥 p a*𝒥 q b*f2 a b else 0):=by
 rw[← Ů];refine Ĝ λ a _↦?_;rw[← Ů];refine Ĝ λ b _↦?_
 have c:=Ô (𝓈 i g a) (𝓈 e d b)
 by_cases j:P a b
 · rw[Ĕ j];have l:=Ñ (o a b j) c;rw[ď] at l;exact l.trans (ŗ (by by_cases k:P1 a b <;> simp[k]) (by by_cases k:P2 a b <;> simp[k]))
 · rw[Ċ j];exact ŵ (by split_ifs with k <;> [exact Ô c (n a b k);exact Ĺ]) (by split_ifs with k <;> [exact Ô c (m a b k);exact Ĺ])
lemma 𝓠 {h:ℕ} {p q:W} (g:0 ≤ p) (f:p ≤ 1) (e:0 ≤ q) (d:q ≤ 1) (P1 P2:𝒢 h → Prop) {R:𝒢 h → 𝒢 h → Prop} [DecidablePred P1] [DecidablePred P2] [DecidableRel R] (j:∀ a b,R a b → P1 a ∨ P2 b):
 (∑ a:𝒢 h,∑ b:𝒢 h,if R a b then 𝒥 p a*𝒥 q b else 0) ≤ (∑ a:𝒢 h,if P1 a then 𝒥 p a else 0)+(∑ b:𝒢 h,if P2 b then 𝒥 q b else 0):=by
 have c:(∑ a:𝒢 h,∑ b:𝒢 h,if R a b then 𝒥 p a*𝒥 q b else 0) ≤ ∑ a:𝒢 h,∑ b:𝒢 h,(𝒥 p a*𝒥 q b*(if P1 a then 1 else 0)+𝒥 p a*𝒥 q b*(if P2 b then 1 else 0)):=
  Ĝ λ a _↦Ĝ λ b _↦by have l:=Ô (𝓈 g f a) (𝓈 e d b);by_cases c:P1 a <;> by_cases k:P2 b <;> by_cases i:R a b <;> simp[c,k,i] <;> first | linarith | exact Ō (j a b i) (by tauto)
 simp_rw[Ů,𝔈,𝔧] at c
 exact (𝖚 c) (congrArg₂ (·+·) (Û rfl λ _ _↦by split_ifs <;> ring) (Û rfl λ _ _↦by split_ifs <;> ring))
lemma 𝓳 {h:ℕ} {p q:W} (f:0 ≤ p) (e:p ≤ 1) (d:0 ≤ q) (c:q ≤ 1) {P:𝒢 h → 𝒢 h → Prop} [DecidableRel P] (k:∀ a b,P a b → 𝒱 a b):
 (∑ a:𝒢 h,∑ b:𝒢 h,if P a b then 𝒥 p a*𝒥 q b else 0) ≤ Ê 1 ((h:W)*p) ∧ (∑ a:𝒢 h,∑ b:𝒢 h,if P a b then 𝒥 p a*𝒥 q b else 0) ≤ Ê 1 ((h:W)*(1-q)):=by
 refine⟨(𝓠 f e d c (λ a↦∃ i,a i=Å) (λ _↦False) λ a b g↦ᾐ (k a b g).1).trans (by simp only[if_false,Ῠ,ť];convert 𝖆 f e using 2),
   (𝓠 f e d c (λ _↦False) (λ b↦∃ j,b j=Æ) λ a b g↦ῃ (k a b g).2).trans (by simp only[if_false,Ῠ,ŷ];convert YK d c using 2)⟩
lemma 𝔔 {h:ℕ} {p q:W} (l:0 ≤ p) (k:p ≤ 1) (j:0 ≤ q) (i:q ≤ 1) (f g:𝒢 h → 𝒢 h → W) (o:∀ a b,0 ≤ f a b) (n:∀ a b,0 ≤ g a b):
 ∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(f a b*g a b) ≤ Ã (∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(f a b)^2)*Ã (∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(g a b)^2):=by
 have e:=ᾶ (Þ:Finset (𝒢 h×𝒢 h)) (λ x↦Ã (𝒥 p x.1*𝒥 q x.2)*f x.1 x.2) (λ x↦Ã (𝒥 p x.1*𝒥 q x.2)*g x.1 x.2)
 have c:∀ a b:𝒢 h,0 ≤ 𝒥 p a*𝒥 q b:=λ a b↦Ô (𝓈 l k a) (𝓈 j i b)
 have m:∀ u:𝒢 h → 𝒢 h → W,∑ x:𝒢 h×𝒢 h,(Ã (𝒥 p x.1*𝒥 q x.2)*u x.1 x.2)^2=∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(u a b)^2:=λ u↦by rw[ś];exact Û rfl λ a _↦Û rfl λ b _↦by rw[ĥ,Ĩ (c a b)]
 rw[show ∑ x:𝒢 h×𝒢 h,(Ã (𝒥 p x.1*𝒥 q x.2)*f x.1 x.2)*(Ã (𝒥 p x.1*𝒥 q x.2)*g x.1 x.2)=∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(f a b*g a b) by rw[ś];exact Û rfl λ a _↦Û rfl λ b _↦by rw[show (Ã (𝒥 p a*𝒥 q b)*f a b)*(Ã (𝒥 p a*𝒥 q b)*g a b)=(Ã (𝒥 p a*𝒥 q b)*Ã (𝒥 p a*𝒥 q b))*(f a b*g a b) by ring,ό (c a b)],m f,m g] at e
 have d:0 ≤ ∑ a:𝒢 h,∑ b:𝒢 h,𝒥 p a*𝒥 q b*(f a b)^2:=Ķ λ a _↦Ķ λ b _↦Ô (c a b) (ĵ _)
 rw[← Ł d];exact (ῂ (Ķ λ a _↦Ķ λ b _↦Ô (c a b) (Ô (o a b) (n a b))) (Ô d (Ķ λ a _↦Ķ λ b _↦Ô (c a b) (ĵ _)))).mpr e
lemma 𝕕 {h:ℕ} (l:0 < h) (p:W):∑ a:𝒢 h,𝒥 p a*𝒬 a=p:=by
 have c:(0:W) < h:=by exact_mod_cast l
 have d:∀ i:Ç h,∑ a:𝒢 h,𝒥 p a*(if a i then (1:W) else 0)=p:=λ i↦by
  simp_rw[show ∀ a:𝒢 h,(if a i then (1:W) else 0)=∏ j:Ç h,if j=i then (if a j then 1 else 0) else 1 from λ a↦by rw[← å Þ _ (Ĵ i),Ĕ rfl,prod_eq_one λ _ k↦Ċ (ϭ k),ĸ]]
  rw[𝓹 p (λ j b↦if j=i then (if b then 1 else 0) else 1),← å Þ _ (Ĵ i),prod_eq_one λ _ k↦by simp[ϭ k,𝒮],ĸ];simp[𝒮]
 rw[show (∑ a:𝒢 h,𝒥 p a*𝒬 a)=(h:W)⁻¹*∑ i:Ç h,∑ a:𝒢 h,𝒥 p a*(if a i then 1 else 0) by rw[Ű,ø];exact Û rfl λ _ _↦by unfold 𝒬;rw[← ø];ring]
 simp_rw[d];simp only[ώ,ζ,η,ϙ];field_simp[c.ne']
lemma X8 (h:ℕ) (i:0 < h) {x:W} (e:0 ≤ x) (g:x ≤ 1):x*(1-x)^h ≤ Ê x (1/(h:W)):=by
 have c:(0:W) < h:=by exact_mod_cast i
 refine Ἅ (Ὧ e (Ϭ (by linarith) (by linarith))) ?_
 have a:(1+(h:W)*x)*(1-x)^h ≤ 1:=((𝖚 (ě (one_add_mul_le_pow (by linarith) h) (ξ (by linarith) h))) (ĥ _ _ h).symm).trans ((𝖚 (Α (by nlinarith) (by nlinarith) h)) (ċ h))
 rw[ą c];nlinarith[ξ (by linarith:0 ≤ 1-x) h]
lemma WA {N:ℕ} (B:𝓖 N) {d c:W} (e:0 ≤ d) (s:d ≤ 1) (k:0 ≤ c) (t:c ≤ 1):
 let h:=𝒦 N
 ∑ n:𝒢 h,∑ m:𝒢 h,(if ¬𝒱 n m then 𝒥 d n*𝒥 c m*(∑ l:𝒢 h,∑ f:𝒢 h,𝒥 d l*𝒥 c f*|𝒷 N n m l f-ᾂ (d-c) 0|) else 0) ≤ 4*Ê (Ê d (1/(h:W))) (Ê (1-c) (1/(h:W))):=by
 intro h;have z:0 < h:=ű (by norm_num) B.b;let w (a b:𝒢 h):=𝒥 d a*𝒥 c b;have p:∀ a b,0 ≤ w a b:=λ a b↦Ô (𝓈 e s a) (𝓈 k t b)
 have A:∑ l,∑ f,w l f*Ê (𝒬 l) (1-𝒬 f) ≤ Ê d (1-c):=
  Ἅ ((𝖚 (Ĝ λ l _↦Ĝ λ f _↦Ñ (ἤ _ _) (p l f))) (by rw[𝔈,𝕕 z d])) ((𝖚 (Ĝ λ l _↦Ĝ λ f _↦Ñ (ἠ _ _) (p l f))) (by rw[𝔧];simp_rw[õ,ĸ,Β,𝔥,𝕕 z c]))
 have v:∀ n m,¬𝒱 n m → ∑ l,∑ f,w l f*|𝒷 N n m l f-ᾂ (d-c) 0| ≤ 2*Ê d (1-c):=λ n m g↦by
  have o:(∑ l,∑ f,w l f*|𝒷 N n m l f-ᾂ (d-c) 0|) ≤ ∑ l,∑ f,w l f*(Ê (𝒬 l) (1-𝒬 f)+Ê d (1-c)):=
   Ĝ λ l _↦Ĝ λ f _↦Ñ (by
    unfold 𝒷;dsimp[𝒱] at g;rw[Ċ g,ħ]
    have E:ᾂ (𝒬 l-𝒬 f) 0 ≤ Ê (𝒬 l) (1-𝒬 f):=ἢ (Ἅ (by linarith[𝓜 f]) (by linarith[𝓑 l])) (Ἅ (𝓜 l) (by linarith[𝓑 f]))
    have D:ᾂ (d-c) 0 ≤ Ê d (1-c):=ἢ (Ἅ (by linarith) (by linarith)) (Ἅ e (by linarith))
    exact⟨by linarith[ἒ (𝒬 l-𝒬 f) 0,ἒ (d-c) 0],by linarith[ἒ (𝒬 l-𝒬 f) 0,ἒ (d-c) 0]⟩) (p l f)
  simp_rw[ď,Ů] at o;rw[𝔟] at o;linarith
 have y:(∑ n,∑ m,if ¬𝒱 n m then w n m else 0) ≤ (1-d)^h+c^h:=by
  have:=𝓠 (h:=h) e s k t (λ a↦¬∃ i,a i=Å) (λ b↦¬∃ j,b j=Æ) (R:=λ a b↦¬𝒱 a b) λ _ _ h↦ı.mp h;rwa[Xp,Xf] at this
 have r:=Ἅ e (by linarith:0 ≤ 1-c)
 have q:(∑ n,∑ m,if ¬𝒱 n m then w n m*(∑ l,∑ f,w l f*|𝒷 N n m l f-ᾂ (d-c) 0|) else 0) ≤ ((1-d)^h+c^h)*(2*Ê d (1-c)):=
  (Ĝ λ n _↦Ĝ λ m _↦show _ ≤ if ¬𝒱 n m then w n m*(2*Ê d (1-c)) else 0 by split_ifs with h <;> [exact Ĺ;exact Ñ (v n m h) (p n m)]).trans (by rw[𝒻 (P:=λ a b↦¬𝒱 a b)];exact ě y (by positivity))
 have o:=(ě (ἤ d (1-c)) (ξ (by linarith) h)).trans (X8 h z e s)
 have x:=X8 h z (by linarith:0 ≤ 1-c) (by linarith);rw[Ὰ] at x
 have u:=(ě (ἠ d (1-c)) (ξ k h)).trans x
 linarith[Ἅ o (Ἅ ((Ὧ r (Ϭ (by linarith) (by linarith))).trans (ἠ _ _)) (o.trans (ἠ _ _))),Ἅ (Ἅ ((Ὧ r (Ϭ k t)).trans (ἤ _ _)) (u.trans (ἠ _ _))) u]
lemma Xz {h:ℕ} (l:0 < h) (d e:W):∑ b:𝒢 h,∑ a:𝒢 h,𝒥 d b*𝒥 e a*((𝒬 b-𝒬 a)-(d-e))^2=𝓀 d e/(h:W):=by
 have g:∀ b a:𝒢 h,𝒬 b-𝒬 a=𝓛 h 1 (𝓤 b a):=λ b a↦by
  unfold 𝓛 𝒬 𝓤;rw[Nat.choose_one_right,show (Þ.powersetCard 1:Finset (Finset (Ç h)))=Þ.image ({·}) by ext S;simp[Finset.card_eq_one,eq_comm],Ό λ _ _ _ _ h↦Finset.singleton_injective h];simp[õ]
 simp_rw[g];simpa[𝓀] using XU (h:=h) (m:=1) (by omega) d e
set_option maxHeartbeats 800000 in
lemma 𝕐 {N:ℕ} (z:𝓖 N) {d e:W} (J:0 ≤ d) (H:d ≤ 1) (G:0 ≤ e) (F:e ≤ 1) {v u:𝒢 (𝒦 N)} (h7:𝒱 v u) (𝖏:𝓌 N d e v u) (s:𝓎 N v u):
 let h:=𝒦 N;let M:=𝒽 N (𝒬 v) (𝒬 u);let K:=𝓘 N;let l:=∑ r:𝒢 h,∑ p:𝒢 h,𝒥 d r*𝒥 e p*𝒷 N v u r p
 |l-ᾂ (d-e) 0| ≤ 3*M/(2*(K:W)+1) ∧ ∑ r:𝒢 h,∑ p:𝒢 h,𝒥 d r*𝒥 e p*(𝒷 N v u r p-l)^2 ≤ (2*(6:W)^(2*K)*M)^2:=by
 intro h M K l;have Q:0 < h:=ű (by norm_num) z.b;have h8:(0:W) < h:=by exact_mod_cast Q
 have hK1:(1:W) ≤ K:=by exact_mod_cast z.e
 have g:0 < M:=by unfold M 𝒽;have:0 < 8000*𝒯 N/(h:W):=Κ (by linarith[z.c]) h8;linarith[Č (𝓀 (𝒬 v) (𝒬 u)*𝒯 N/(h:W))]
 have j:𝕀 N (𝒬 v) (𝒬 u)=Ì (N:W)*M:=(z.o (𝓜 v) (𝓑 v) (𝓜 u) (𝓑 u)).2
 let R:=𝕀 N (𝒬 v) (𝒬 u);have hj:0 < R:=by rw[show R=Ì (N:W)*M from j];nlinarith[z.g]
 have V:=𝕠 z.a J H G F 𝖏;have o:|d-e| ≤ M:=(𝔣 z.a J H G F 𝖏 s).1
 let c:ℕ → W:=λ m↦(𝓞 K).coeff m;let f (r p:𝒢 h):=((𝒬 r-𝒬 p)+𝓥 (2*K) h c M r p)/2
 let w (y:(𝒢 h)×(𝒢 h)):=𝒥 d y.1*𝒥 e y.2;have L:∀ y,0 ≤ w y:=λ y↦Ô (𝓈 J H y.1) (𝓈 G F y.2)
 have t:∀ r p,𝒷 N v u r p=𝓦 R (f r p):=λ r p↦𝔀 h7 (ř.mpr (ħ.mp s).2) (ř.mpr (ħ.mp s).1)
 let i:=∑ r,∑ p,w (r,p)*f r p
 have k:∑ m∈á (2*K+1),c m*((d-e)/M)^m=(𝓞 K).eval ((d-e)/M):=(ℼ (ℎ (XY K)) _).symm
 have q:i=((d-e)+M*(𝓞 K).eval ((d-e)/M))/2:=by
  have ht:∑ r,∑ p,w (r,p)*(𝒬 r-𝒬 p)=d-e:=by simp_rw[w,õ,Β,𝔈,𝔧,𝕕 Q]
  have 𝖎:=Wq (D:=2*K) (h:=h) (by have:=z.f;omega) c M d e;rw[k] at 𝖎
  rw[show i=((∑ r,∑ p,w (r,p)*(𝒬 r-𝒬 p))+(∑ r,∑ p,w (r,p)*𝓥 (2*K) h c M r p))/2 by simp only[i,f];rw[← Ů,ℍ];exact Û rfl λ _ _↦by rw[← Ů,ℍ];exact Û rfl λ _ _↦by ring,ht,𝖎]
 have hμf_bias:|i-ᾂ (d-e) 0| ≤ 3*M/(2*(2*(K:W)+1)):=by
  have hp:i-ᾂ (d-e) 0=(M/2)*((𝓞 K).eval ((d-e)/M)-|(d-e)/M|):=by rw[q,ᾷ,Ž g,show ᾂ (d-e) 0=((d-e)+|d-e|)/2 by rcases ἔ 0 (d-e) with h0 | h0 <;> [rw[ἕ h0,ģ h0];rw[Ἑ h0,Ἧ h0]] <;> ring];field_simp[g.ne'];ring
  rw[hp,Ř,Ž (by positivity:0 < M/2)];exact (𝖚 (Ñ (WF K ((d-e)/M) (ħ.mp (by rw[ᾷ,Ž g,ϫ g];exact o))) (by positivity))) (by rw[div_mul_div_comm,ŋ M 3])
 have h9:∑ r,∑ p,w (r,p)*(f r p-i)^2 ≤ (2*(6:W)^(2*K)*M)^2:=by
  let B (r p:𝒢 h):=(𝒬 r-𝒬 p)-(d-e);let A (r p:𝒢 h):=𝓥 (2*K) h c M r p-M*(𝓞 K).eval ((d-e)/M)
  have 𝖌:=XQ (D:=2*K) (h:=h) z.f c J H G F g o (by simpa[𝓀] using V.2.2);rw[k] at 𝖌
  have O:∑ r,∑ p,w (r,p)*(A r p)^2 ≤ (2*(6:W)^(2*K)*M)^2:=
   𝖌.trans (Α (by positivity) ((𝖚 (Ñ (WK K) (by positivity))) (by rw[show (6:W)^(2*K)=(2:W)^(2*K)*(3:W)^(2*K) by rw[← ĥ];norm_num];ring)) 2)
  have U:∑ r,∑ p,w (r,p)*(B r p)^2 ≤ M^2:=by
   rw[Xz Q d e,ϒ h8];have:=V.2.2;have:0 ≤ 𝓀 d e:=by unfold 𝓀;nlinarith
   have:(1:W) ≤ 4*((2*K:ℕ):W):=by push_cast;linarith
   nlinarith
  have h1:(∑ r,∑ p,w (r,p)*(f r p-i)^2) ≤ (1/2:W)*((∑ r,∑ p,w (r,p)*(B r p)^2)+(∑ r,∑ p,w (r,p)*(A r p)^2)):=by
   rw[← Ů,ø];refine Ĝ λ r _↦?_;rw[← Ů,ø];refine Ĝ λ p _↦?_
   have hd:f r p-i=(B r p+A r p)/2:=by simp only[f,q,B,A];ring
   exact (𝖚 (Ñ (by rw[hd];nlinarith[ĵ (B r p-A r p)]:(f r p-i)^2 ≤ (1/2:W)*((B r p)^2+(A r p)^2)) (L (r,p)))) (by ring)
  have 𝖐:M^2 ≤ (2*(6:W)^(2*K)*M)^2:=Α g.le (by nlinarith[ℿ (show (1:W) ≤ 6 by norm_num) (n:=2*K)]) 2
  linarith
 have j3:∑ y,w y=1:=by rw[ś];simpa[w] using 𝔟 d e 1
 have hμf_le_R2:|i| ≤ R/2:=by
  have 𝖍:|ᾂ (d-e) 0| ≤ M:=by rw[ģ (ἒ _ _)];exact ἢ (Ĥ (Η _) o) g.le
  have h3:3*M/(2*(2*(K:W)+1)) ≤ M:=by rw[ϒ (by linarith)];nlinarith
  have hR2:2*M ≤ R/2:=by rw[show R=Ì (N:W)*M from j];nlinarith[z.g]
  have x:=Ξ (i-ᾂ (d-e) 0) (ᾂ (d-e) 0);rw[Ὑ] at x;linarith
 have S:|l-i| ≤ M/(2*(K:W)+1):=by
  have T:=V5 w L hj (λ y↦f y.1 y.2) (by rwa[ś]);simp only[ś,w] at T
  have P:(2/R)*∑ r,∑ p,w (r,p)*(f r p-i)^2 ≤ (8*(6:W)^(4*K)/Ì (N:W))*M:=
   (𝖚 (Ñ h9 (by positivity))) (by rw[show R=Ì (N:W)*M from j,ĥ,ĥ,show ((6:W)^(2*K))^2=(6:W)^(4*K) by rw[← Ŭ];congr 1;ring];field_simp[g.ne',(by linarith[z.g]:Ì (N:W)≠0)];ring)
  have E:(8*(6:W)^(4*K)/Ì (N:W))*M ≤ M/(2*(K:W)+1):=
   (ě (ς (by nlinarith[ξ (show (0:W) ≤ 6 by norm_num) (4*K)]:8*(6:W)^(4*K) ≤ 144*(6:W)^(4*K)) (by linarith[z.g])) g.le).trans ((𝖚 (ě z.i g.le)) (by ring))
  simpa only[l,t] using (T.trans P).trans E
 refine⟨?_,?_⟩
 · have x:=Ξ (l-i) (i-ᾂ (d-e) 0);rw[ℒ] at x
   rw[ŋ 2 (2*(K:W)+1),div_mul_eq_div_div] at hμf_bias;rw[Ἄ] at hμf_bias ⊢;linarith[Ŗ g.le (by linarith:0 ≤ 2*(K:W)+1)]
 · have Y:=Wv w L j3 R (λ y↦f y.1 y.2);simp only[ś,w] at Y;simpa only[l,t] using Y.trans h9
lemma W5 {N:ℕ} (x:𝓖 N) {c d:W} (k:0 ≤ c) (l:c ≤ 1) (n:0 ≤ d) (o:d ≤ 1):
 let h:=𝒦 N;let L:=𝒯 N;let K:=𝓘 N;let y:=138000*L/(2*(K:W)+1);let z:=3000*Ã (L/(h:W))/(2*(K:W)+1)
 ∑ f:𝒢 h,∑ b:𝒢 h,(if 𝒱 f b ∧ 𝓌 N c d f b ∧ 𝓎 N f b then 𝒥 c f*𝒥 d b*|(∑ a2:𝒢 h,∑ b2:𝒢 h,𝒥 c a2*𝒥 d b2*𝒷 N f b a2 b2)-ᾂ (c-d) 0| else 0) ≤ Ê (𝓊 h y z 0 c) (𝓊 h y z 0 (1-d)):=by
 intro h L K y z;have g:(0:W) < h:=𝓝 x.a;have v:1 ≤ L:=by linarith[x.c]
 have q:0 < 2*(K:W)+1:=by positivity
 let P (f b:𝒢 h):=𝒱 f b ∧ 𝓌 N c d f b ∧ 𝓎 N f b
 let S:=∑ f:𝒢 h,∑ b:𝒢 h,if P f b then 𝒥 c f*𝒥 d b*|(∑ a2:𝒢 h,∑ b2:𝒢 h,𝒥 c a2*𝒥 d b2*𝒷 N f b a2 b2)-ᾂ (c-d) 0| else 0;change S ≤ _
 have r:=𝓳 (h:=h) k l n o (P:=P) λ _ _ hr↦hr.1
 have i:∀ u:W,0 ≤ u → (∑ f,∑ b,if P f b then 𝒥 c f*𝒥 d b else 0) ≤ Ê 1 ((h:W)*u) → (∀ f b,P f b → 𝒽 N (𝒬 f) (𝒬 b) ≤ 1000*Ã (u*L/(h:W))+45000*L/(h:W)) → S ≤ 𝓊 h y z 0 u:=λ u s m p↦by
  let B:=3*(1000*Ã (u*L/(h:W))+45000*L/(h:W))/(2*(K:W)+1)
  have w:S ≤ Ê 1 ((h:W)*u)*B:=(Ĝ λ f _↦Ĝ λ b _↦by split_ifs with j <;> [exact Ñ ((𝕐 x k l n o j.1 j.2.1 j.2.2).1.trans (ς (by linarith[p f b j]) q.le)) (Ô (𝓈 k l f) (𝓈 n o b));exact Ĺ]).trans ((𝒻 c d B P).le.trans (ě m (by positivity)))
  refine w.trans ?_;unfold 𝓊;simp only[ū,ť,y,z]
  by_cases e:1/(h:W) ≤ u
  · rw[Ĕ e,Θ (by rw[ϒ g] at e;linarith),ż e,İ,show B=(135000*L/(2*(K:W)+1))*(1/(h:W))+(3000*Ã (L/(h:W))/(2*(K:W)+1))*Ã u by simp only[B,show Ã (u*L/(h:W))=Ã (L/(h:W))*Ã u by rw[Ἄ,Ł s,ŋ]];ring]
    linarith[ě (ς (by linarith:135000*L ≤ 138000*L) q.le) (by positivity:0 ≤ 1/(h:W))]
  · push Not at e;rw[Ċ (Ἐ.mpr e),Ŏ,ť,Θ e.le,ż (by rw[ℾ g] at e;linarith)]
    have t:Ã (u*L/(h:W)) ≤ L/(h:W):=(𝖚 (ľ (by rw[Ἄ,sq];exact ě (e.le.trans (ς v g.le)) (by positivity)))) (Ų (by positivity))
    exact (𝖚 (Ñ (ς (by linarith[Ἄ 45000 L (h:W)]:3*(1000*Ã (u*L/(h:W))+45000*L/(h:W)) ≤ 138000*(L/(h:W))) q.le) (by positivity))) (by field_simp[g.ne'])
 exact Ἅ (i c k r.1 λ _ _ j↦(𝔣 x.a k l n o j.2.1 j.2.2).2.2.1) (i (1-d) (by linarith) r.2 λ _ _ j↦(𝔣 x.a k l n o j.2.1 j.2.2).2.1)
lemma 𝕎 {N:ℕ} (j:𝓖 N) {p:W} (k:0 ≤ p) (l:p ≤ 1):∑ a:𝒢 (𝒦 N),(if ¬𝓸 N p a then 𝒥 p a else 0) ≤ 2*(Ì (N:W))^(-12:W):=by
 have q:0 < 𝒦 N:=ű (by norm_num) j.b;have c:0 < Ì (N:W):=by linarith[j.g]
 have n:Ã (8*p*(1-p)*(12*𝒯 N)/(𝒦 N:W))+4*(12*𝒯 N)/(𝒦 N:W) ≤ 𝔯 N p:=by
  unfold 𝔯;have:Ã (8*p*(1-p)*(12*𝒯 N)/(𝒦 N:W)) ≤ 10*Ã (p*(1-p)*𝒯 N/(𝒦 N:W)):=by rw[show 8*p*(1-p)*(12*𝒯 N)/(𝒦 N:W)=96*(p*(1-p)*𝒯 N/(𝒦 N:W)) by ring,Ł (by norm_num)];exact ě (by rw[Ὼ (by norm_num)];norm_num) (Č _)
  linarith[show 4*(12*𝒯 N)/(𝒦 N:W)=48*𝒯 N/(𝒦 N:W) by ring]
 rw[show (∑ a:𝒢 (𝒦 N),if ¬𝓸 N p a then 𝒥 p a else 0)=∑ a:𝒢 (𝒦 N),if 𝔯 N p ≤ |𝒬 a-p| then 𝒥 p a else 0 from Û rfl λ _ _↦by simp only[𝓸,ř],← show ü (-(12*𝒯 N))=(Ì (N:W))^(-12:W) by unfold 𝒯;rw[ϻ c];congr 1;ring]
 exact 𝕲 q k l (by linarith[j.c]) n
lemma 𝕥 {A B:W} (d:0 ≤ A) (e:0 ≤ B):Ê A B ≤ A^((2:W)/3)*B^((1:W)/3):=by
 have:=Ū (Ŵ (Ἅ d e) (ἤ A B) (by norm_num:(0:W) ≤ 2/3)) (Ŵ (Ἅ d e) (ἠ A B) (by norm_num:(0:W) ≤ 1/3)) (ê (Ἅ d e) _) (ê d _)
 rwa[← ῗ (Ἅ d e) (by norm_num),show (2:W)/3+1/3=1 by norm_num,ņ] at this
lemma X2 {N:ℕ} (w:𝓖 N) {c d:W} (j:0 ≤ c) (k:c ≤ 1) (n:0 ≤ d) (o:d ≤ 1):
 let h:=𝒦 N;let L:=𝒯 N
 460*Ì (N:W)*Ã (L/(h:W))*(∑ i:𝒢 h,∑ l:𝒢 h,(if 𝒱 i l ∧ ¬𝓌 N c d i l then 𝒥 c i*𝒥 d l*Ã (𝒬 i) else 0)) ≤ 𝓊 h 0 (920*(Ì (N:W))^(-5:W)*Ã (L/(h:W))) (920/(h:W)) c:=by
 intro h L;let g:=Ì (N:W);have E:0 < h:=ű (by norm_num) w.b;have e:(0:W) < h:=by exact_mod_cast E
 have f:0 < g:=(by linarith[w.g]);have z:0 < L:=by linarith[w.c]
 have v:L ≤ g:=Ĥ w.d (Ϙ e (by exact_mod_cast ℑ N 2))
 let m (a b:𝒢 h):=𝒥 c a*𝒥 d b;let R (a b:𝒢 h):=𝒱 a b ∧ ¬𝓌 N c d a b
 have F:(∑ i,∑ l,if R i l then m i l*Ã (𝒬 i) else 0) ≤ ∑ i,∑ l,m i l*((if R i l then (1:W) else 0)*Ã (𝒬 i)):=
  Ĝ λ i _↦Ĝ λ l _↦by split_ifs <;> [rw[İ];rw[zero_mul,Ŏ]]
 have r:=𝔔 j k n o (λ a b↦if R a b then 1 else 0) (λ a _↦Ã (𝒬 a)) (λ _ _↦by split_ifs <;> norm_num) (λ _ _↦Č _)
 rw[show (∑ a,∑ b,m a b*(if R a b then (1:W) else 0)^2)=∑ a,∑ b,if R a b then m a b else 0 from Û rfl λ _ _↦Û rfl λ _ _↦by split_ifs <;> ring,
   show (∑ a,∑ b,m a b*(Ã (𝒬 a))^2)=c by dsimp[m];simp_rw[Ĩ (𝓜 _),𝔈,𝕕 E c]] at r
 have x:(∑ i,∑ l,if R i l then m i l else 0) ≤ 4*g^(-12:W):=by
  have:=𝓠 (h:=h) j k n o (λ a↦¬𝓸 N c a) (λ b↦¬𝓸 N d b) (R:=R) λ _ _ h↦ı.mp h.2;linarith[𝕎 w j k,𝕎 w n o]
 have J:g*g^(-6:W)=g^(-5:W):=by rw[show g*g^(-6:W)=g^(1:W)*g^(-6:W) by rw[ņ],← ἦ f];norm_num
 unfold 𝓊;simp only[zero_mul,ŷ]
 by_cases q:1/(h:W) ≤ c
 · rw[Ĕ q]
   have y:Ã (4*g^(-12:W))=2*g^(-6:W):=by rw[Ł (by norm_num),show Ã 4=2 by rw[ῒ] <;> norm_num,Ϡ,← Ņ f.le];norm_num
   have B:=(F.trans r).trans ((𝖚 (ě (ľ x) (Č c))) (by rw[y]))
   have p:=Ñ B (by positivity:0 ≤ 460*g*Ã (L/(h:W)))
   linarith[show 460*g*Ã (L/(h:W))*(2*g^(-6:W)*Ã c)=920*g^(-5:W)*Ã (L/(h:W))*Ã c by rw[← J];ring,Ô (Ŗ (by norm_num:(0:W) ≤ 920) e.le) (ê (Ἅ Ἒ (Ô e.le j)) ((2:W)/3))]
 · push Not at q;rw[Ċ (Ἐ.mpr q),Ŏ,ŷ]
   have D:(h:W)*c ≤ 1:=by rw[ℾ e] at q;linarith
   have s:=(𝓳 (h:=h) j k n o (P:=R) λ _ _ y↦y.1).1;rw[ż D] at s
   have t:=(Ἅ x s).trans (𝕥 (by positivity) (Ô e.le j))
   have K:(4:W)^((2:W)/3) ≤ 4:=(𝖚 (Ἀ (by norm_num:(1:W) ≤ 4) (by norm_num:(2:W)/3 ≤ 1))) (ņ 4)
   have A:(∑ i,∑ l,if R i l then m i l else 0) ≤ 4*g^(-8:W)*((h:W)*c)^((1:W)/3):=
    t.trans (by rw[Υ (by norm_num) (ê f.le _),← Ņ f.le,show (-12:W)*(2/3)=-8 by norm_num];exact ě (ě K (ê f.le _)) (ê (Ô e.le j) _))
   have u:Ã (4*g^(-8:W)*((h:W)*c)^((1:W)/3))=2*g^(-4:W)*((h:W)*c)^((1:W)/6):=by
    rw[Ł (by positivity),Ł (by norm_num),show Ã 4=2 by rw[ῒ] <;> norm_num,Ϡ,Ϡ,← Ņ f.le,← Ņ (Ô e.le j)];norm_num
   have B:=(F.trans r).trans ((𝖚 (ě (ľ A) (Č c))) (by rw[u]))
   have H:g*g^(-4:W)*Ã L ≤ 1:=((𝖚 (Ñ (by nlinarith[Ĩ z.le,Č L,w.c]:Ã L ≤ g) (Ô f.le (ê f.le _)))) (show g*g^(-4:W)*g=g^(-2:W) by rw[ŋ _ g,← Ş,← sq,← ź g 2,← ἦ f];norm_num)).trans (ό (by linarith[w.g]) (by norm_num))
   have G:((h:W)*c)^((1:W)/6)*Ã c=((h:W)*c)^((2:W)/3)/Ã (h:W):=by
    rw[show Ã c=((h:W)*c)^((1:W)/2)/Ã (h:W) by rw[← Ϡ,Ł e.le,mul_div_cancel_left₀ _ (ő.mpr e).ne'],← mul_div_assoc,← ῗ (Ô e.le j) (by norm_num)];norm_num
   have p:=Ñ B (by positivity:0 ≤ 460*g*Ã (L/(h:W)))
   rw[ż D]
   exact p.trans ((show _=(920/(h:W))*(g*g^(-4:W)*Ã L)*((h:W)*c)^((2:W)/3) by rw[show 460*g*Ã (L/(h:W))*(2*g^(-4:W)*((h:W)*c)^((1:W)/6)*Ã c)=920*g*g^(-4:W)*Ã (L/(h:W))*(((h:W)*c)^((1:W)/6)*Ã c) by ring,G,υ z.le];field_simp[e.ne',(ő.mpr e).ne'];rw[Ĩ e.le]).trans_le (ě ((𝖚 (Ñ H (by positivity))) (ĸ _)) (ê (Ô e.le j) _)))
lemma WJ {N:ℕ} (v:𝓖 N) {c d:W} (w:0 ≤ c) (x:c ≤ 1) (y:0 ≤ d) (z:d ≤ 1):
 let h:=𝒦 N;let L:=𝒯 N
 460*Ì (N:W)*Ã (L/(h:W))*(∑ m:𝒢 h,∑ f:𝒢 h,(if 𝒱 m f ∧ ¬𝓌 N c d m f then 𝒥 c m*𝒥 d f*Ã (𝒬 m) else 0)) ≤ 𝓊 h 0 (920*(Ì (N:W))^(-5:W)*Ã (L/(h:W))) (920/(h:W)) c ∧
 460*Ì (N:W)*Ã (L/(h:W))*(∑ m:𝒢 h,∑ f:𝒢 h,(if 𝒱 m f ∧ ¬𝓌 N c d m f then 𝒥 c m*𝒥 d f*Ã (1-𝒬 f) else 0)) ≤ 𝓊 h 0 (920*(Ì (N:W))^(-5:W)*Ã (L/(h:W))) (920/(h:W)) (1-d):=by
 intro h L;refine⟨X2 v w x y z,?_⟩
 have l:(0:W) < h:=𝓝 v.a
 let e:(𝒢 h) ≃ (𝒢 h):=⟨λ a i↦!a i,λ a i↦!a i,λ a↦by ext i;simp,λ a↦by ext i;simp⟩
 have n:∀ a:𝒢 h,𝒬 (e a)=1-𝒬 a:=λ a↦by
  change 𝒬 (λ i↦!a i)=1-𝒬 a;unfold 𝒬
  rw[show ∑ i:Ç h,(if !a i then (1:W) else 0)=(h:W)-∑ i:Ç h,(if a i then (1:W) else 0) by simp_rw[show ∀ i,(if !a i then (1:W) else 0)=1-(if a i then 1 else 0) from λ i↦by cases a i <;> simp,Β,ώ,ζ,η,ϙ,ĸ],õ,ἂ l.ne']
 have q:∀ u a,𝒥 (1-u) (e a)=𝒥 u a:=λ u a↦Ż rfl λ i _↦by cases hbi:a i <;> simp[e,𝒮,hbi]
 have g:∀ u a,𝓸 N (1-u) (e a) ↔ 𝓸 N u a:=λ u a↦by unfold 𝓸 𝔯;rw[n a,show (1-𝒬 a)-(1-u)=-(𝒬 a-u) by ring,χ,show (1-u)*(1-(1-u))=u*(1-u) by ring]
 have s:∀ a b:𝒢 h,𝒱 (e b) (e a) ↔ 𝒱 a b:=λ a b↦by unfold 𝒱;dsimp[e];simp[Ἤ]
 have j:(∑ m:𝒢 h,∑ f:𝒢 h,if 𝒱 m f ∧ ¬𝓌 N c d m f then 𝒥 c m*𝒥 d f*Ã (1-𝒬 f) else 0)=∑ m:𝒢 h,∑ f:𝒢 h,if 𝒱 m f ∧ ¬𝓌 N (1-d) (1-c) m f then 𝒥 (1-d) m*𝒥 (1-c) f*Ã (𝒬 m) else 0:=by
  symm;rw[Ű,← Τ e];refine Û rfl λ m _↦?_;rw[← Τ e];refine Û rfl λ f _↦?_
  have k:(𝒱 (e f) (e m) ∧ ¬𝓌 N (1-d) (1-c) (e f) (e m)) ↔ (𝒱 m f ∧ ¬𝓌 N c d m f):=by simp only[s,𝓌,g,Ἤ]
  rw[n f,q d f,q c m,ŋ (𝒥 d f) (𝒥 c m)];simp only[k]
 rw[j];exact X2 v (by linarith) (by linarith) (by linarith) (by linarith)
set_option maxHeartbeats 800000 in
lemma WB {N:ℕ} (F:𝓖 N) {d e:W} (G:0 ≤ d) (K:d ≤ 1) (J:0 ≤ e) (H:e ≤ 1):
 let h:=𝒦 N;let L:=𝒯 N;let m:=Ì (h:W);let 𝖍:W:=8010
 let 𝖐:W:=25*(10:W)^6*(Ì (N:W))^(-12:W)*Ã (m/(h:W))+920*(Ì (N:W))^(-5:W)*Ã (L/(h:W));let c3:W:=45*(10:W)^11/(h:W)
 ∑ j:𝒢 h,∑ i:𝒢 h,(if 𝒱 j i ∧ ¬𝓌 N d e j i then 𝒥 d j*𝒥 e i*(∑ D:𝒢 h,∑ B:𝒢 h,𝒥 d D*𝒥 e B*|𝒷 N j i D B-ᾂ (d-e) 0|) else 0) ≤ Ê (𝓊 h 𝖍 𝖐 c3 d) (𝓊 h 𝖍 𝖐 c3 (1-e)):=by
 intro h L m 𝖍 𝖐 c3;let g:=Ì (N:W);have hh:0 < h:=ű (by norm_num) F.b;have c:(0:W) < h:=by exact_mod_cast hh
 have l:0 < g:=by linarith[F.g]
 have hL0:0 < L:=by linarith[F.c]
 have k8:1 ≤ m:=by linarith[F.c,F.d]
 have je:m ≤ g:=Ϙ c (by exact_mod_cast ℑ N 2)
 have kc:L ≤ g:=Ĥ F.d je
 let w (a b:𝒢 h):=𝒥 d a*𝒥 e b;have h4:∀ a b,0 ≤ w a b:=λ a b↦Ô (𝓈 G K a) (𝓈 J H b)
 let z (a b:𝒢 h):=𝒱 a b ∧ ¬𝓌 N d e a b
 let Y (a b:𝒢 h):=|d-e|/4 ≤ |𝒬 a-d| ∨ |d-e|/4 ≤ |𝒬 b-e|
 let k:W:=∑ j,∑ i,if z j i then w j i else 0;let E:W:=𝔤 N d e;let p:W:=𝓀 d e
 let t (j i:𝒢 h):=∑ D,∑ B,w D B*|𝒷 N j i D B-ᾂ (d-e) 0|
 let jo:W:=∑ j,∑ i,if z j i then w j i*t j i else 0;change jo ≤ _
 have jz:∑ D,∑ B,w D B*|(𝒬 D-𝒬 B)-(d-e)| ≤ Ã (p/(h:W)):=by
  have:=𝔔 (h:=h) G K J H (λ _ _↦1) (λ a b↦|(𝒬 a-𝒬 b)-(d-e)|) (λ _ _↦Ἒ) (λ _ _↦ë _)
  simp_rw[İ,ċ,𝔟,ῡ,İ,ų,Xz hh d e] at this;exact this
 have jf:k ≤ 4*g^(-12:W):=by
  have:=𝓠 (h:=h) G K J H (λ a↦¬𝓸 N d a) (λ b↦¬𝓸 N e b) (R:=z) λ _ _ S↦ı.mp S.2;linarith[𝕎 F G K,𝕎 F J H]
 have hz:=𝓳 (h:=h) G K J H (P:=z) λ _ _ S↦S.1
 have jh:(4:W)^((1:W)/3) ≤ 2:=(𝖚 (Ŵ (by norm_num) (by norm_num:(4:W) ≤ 8) (by norm_num))) (by rw[show (8:W)=2^(3:ℕ) by norm_num,← ź,← Ņ ĭ];norm_num)
 have j2:(4*g^(-12:W))^((1:W)/3) ≤ 2*g^(-4:W):=by rw[Υ (by norm_num) (ê l.le _),← Ņ l.le,show (-12:W)*(1/3)=-4 by norm_num];exact ě jh (ê l.le _)
 have hgx:∀ a x:W,a ≤ -1 → x ≤ g → g^a*x ≤ 1:=λ a x ha hx↦((𝖚 (Ñ hx (ê l.le _))) (by rw[show g^a*g=g^a*g^(1:W) by rw[ņ],← ἦ l])).trans (ό (by linarith[F.g]) (by linarith))
 have j0:g^(-4:W)*m ≤ 1:=hgx (-4) m (by norm_num) je
 have 𝖌:0 ≤ m/(h:W):=Ŗ (by linarith) c.le
 by_cases A:E < |d-e|
 · let j1:W:=∑ j,∑ i,if 𝒱 j i ∧ Y j i then w j i else 0
   have j8:j1 ≤ 4*(h:W)^(-6:W):=by
    have ji:∀ v:W,v*(1-v) ≤ p → Ã (8*v*(1-v)*(6*m)/(h:W))+4*(6*m)/(h:W) ≤ |d-e|/4:=λ v hvv↦by
     unfold E 𝔤 at A;have:0 ≤ p:=by unfold p 𝓀;nlinarith
     have hv1:Ã (8*v*(1-v)*(6*m)/(h:W)) ≤ 7*Ã (p*m/(h:W)):=(𝖚 (ľ (show 8*v*(1-v)*(6*m)/(h:W) ≤ 49*(p*m/(h:W)) by simp only[Ἄ];nlinarith))) (by rw[Ł (by norm_num)];norm_num)
     simp only[Ἄ] at hv1 A ⊢;linarith[Č (p*(m/(h:W)))]
    have kv:=𝕲 hh G K (by linarith:0 < 6*m) (ji d (by unfold p 𝓀;nlinarith))
    have kw:=𝕲 hh J H (by linarith:0 < 6*m) (ji e (by unfold p 𝓀;nlinarith))
    rw[show ü (-(6*m))=(h:W)^(-6:W) by unfold m;rw[ϻ c];congr 1;ring] at kv kw
    have:=𝓠 (h:=h) G K J H (λ a↦|d-e|/4 ≤ |𝒬 a-d|) (λ b↦|d-e|/4 ≤ |𝒬 b-e|) (R:=λ a b↦𝒱 a b ∧ Y a b) λ _ _ S↦S.2;linarith
   have hy:2*(4*(h:W)^(-6:W))^((1:W)/3) ≤ 4/(h:W):=by
    rw[Υ (by norm_num) (ê c.le _),← Ņ c.le,show (-6:W)*(1/3)=-2 by norm_num]
    have k0:(h:W)^(-2:W) ≤ 1/(h:W):=by
     rw[ὀ c.le,ļ,inv_le_inv₀ (by positivity) c]
     have:(1:W) ≤ h:=by exact_mod_cast Ĥ (by norm_num) F.b
     simpa[ź] using (show (h:W) ≤ (h:W)^(2:ℕ) by nlinarith)
    have:=Ū jh k0 (ê c.le _) ĭ;simp only[ð] at this ⊢;linarith
   have jq:∀ j i,z j i → t j i ≤ (if 𝓼 N j i ∧ 0 ≤ d-e then Ã (p/(h:W)) else 0)+(if Y j i then 2 else 0):=λ j i ⟨r,_⟩↦by
    have kx:0 ≤ 𝒽 N (𝒬 j) (𝒬 i):=by unfold 𝒽;positivity
    have j9:t j i ≤ 2:=(𝖚 (Ĝ λ D _↦Ĝ λ B _↦Ñ (Ĥ (ş _ _) (by linarith[𝔩 F.a j i D B,show |ᾂ (d-e) 0| ≤ 1 by rw[ģ (ἒ _ _)];exact ἢ (by linarith) Ἒ])) (h4 D B))) (𝔟 d e 2)
    have Q:∀ (hne:d-e≠0),|d-e| ≤ |(𝒬 j-𝒬 i)-(d-e)| → Y j i:=λ hne hle↦by
     have:=hle.trans (by simpa[show (𝒬 j-d)-(𝒬 i-e)=(𝒬 j-𝒬 i)-(d-e) by ring] using ş (𝒬 j-d) (𝒬 i-e))
     have:=abs_pos.mpr hne;dsimp[Y];by_contra hno;push Not at hno;linarith
    by_cases n:𝓼 N j i
    · by_cases q:0 ≤ d-e
      · rw[Ĕ ⟨n,q⟩];dsimp[t];simp_rw[𝓴 r n,ἕ q];linarith[jz,show 0 ≤ (if Y j i then (2:W) else 0) by split_ifs <;> norm_num]
      · push Not at q;rw[Ċ λ h'↦(Ἐ.mpr q) h'.2,Ĕ (Q q.ne (by have:=Ἣ (by linarith:(0:W) ≤ 𝒽 N (𝒬 j) (𝒬 i)/2) n;rw[Ģ q,Ž (by linarith)];linarith)),ŷ];exact j9
    · by_cases s:𝔻 N j i
      · by_cases q:d-e ≤ 0
        · dsimp[t];simp_rw[𝓧 r n s,Ἑ q,ł,Ŷ,Ŏ,Ῠ];exact ŵ (by split_ifs <;> positivity) (by split_ifs <;> norm_num)
        · push Not at q;rw[Ċ λ h'↦n h'.1,Ĕ (Q (Ἓ q) (by have:=ű s (by linarith:-(𝒽 N (𝒬 j) (𝒬 i)/2) ≤ 0);rw[Ž q,Ģ (by linarith)];linarith)),ŷ];exact j9
      · rw[Ċ λ h'↦n h'.1,Ĕ (Wj F.a F.d k8 G K J H A (ħ.mpr ⟨ř.mp s,ř.mp n⟩)),ŷ];exact j9
   have hsum:jo ≤ (if 0 ≤ d-e then k*Ã (p/(h:W)) else 0)+2*j1:=
    (𝖚 (𝓐 G K J H (P:=z) (P1:=λ j i↦z j i ∧ 0 ≤ d-e) (P2:=λ j i↦𝒱 j i ∧ Y j i) (f:=t) (f1:=λ _ _↦Ã (p/(h:W))) (f2:=λ _ _↦2)
     (λ j i V↦(jq j i V).trans (by by_cases q:0 ≤ d-e <;> by_cases hl:𝓼 N j i <;> by_cases hd:Y j i <;> simp[V,V.1,q,hl,hd] <;> positivity))
     (λ _ _ _↦Č _) (λ _ _ _↦ĭ))) (congrArg₂ (·+·) (by by_cases q:0 ≤ d-e <;> [(rw[Ĕ q,← 𝒻];exact Û rfl λ _ _↦Û rfl λ _ _↦by simp[q]); simp[q]]) (by rw[𝒻,ŋ]))
   have hn:∀ u:W,0 ≤ u → (0 ≤ d-e → p ≤ 2*u) → k ≤ Ê (Ê 1 ((h:W)*u)) (4*g^(-12:W)) → j1 ≤ Ê 1 ((h:W)*u) → jo ≤ 𝓊 h 𝖍 𝖐 c3 u:=λ u 𝖎 kn h9 k5↦by
    have ht1:(if 0 ≤ d-e then k*Ã (p/(h:W)) else 0) ≤ 𝖍*Ê u (1/(h:W))+𝖐*(if 1/(h:W) ≤ u then Ã u else 0):=by
     by_cases q:0 ≤ d-e;swap
     · rw[Ċ q];exact ŵ (Ô (by norm_num) (Ἅ 𝖎 (by positivity))) (Ô (by positivity) (by split_ifs <;> positivity))
     rw[Ĕ q]
     have ka:Ã (p/(h:W)) ≤ 2*Ã (u/(h:W)):=(𝖚 (ľ (show p/(h:W) ≤ 4*(u/(h:W)) by rw[← Ἄ];exact ς (by linarith[kn q]) c.le))) (by rw[Ł (by norm_num)];norm_num)
     by_cases o:1/(h:W) ≤ u
     · rw[Ĕ o]
       have h1LH:1 ≤ Ã m:=(ῂ Ἒ (by linarith)).mpr (by linarith)
       have jc:Ã (u/(h:W)) ≤ Ã (m/(h:W))*Ã u:=by rw[υ 𝖎,υ (by linarith),ἁ];exact ς (by nlinarith[Č u]) (Č _)
       have hmul:=Ū (h9.trans (ἠ _ _)) (ka.trans (Ñ jc ĭ)) (Č _) (by positivity)
       have h1:0 ≤ 𝖍*Ê u (1/(h:W)):=Ô (by norm_num) (Ἅ 𝖎 (by positivity))
       have h2:0 ≤ 920*g^(-5:W)*Ã (L/(h:W))*Ã u:=by positivity
       have h3:0 ≤ g^(-12:W)*Ã (m/(h:W))*Ã u:=by positivity
       simp only[𝖐];linarith
     · push Not at o;rw[Ċ (Ἐ.mpr o),Ŏ,ť,Θ o.le]
       have jc:Ã (u/(h:W)) ≤ 1/(h:W):=(𝖚 (ľ (by rw[ϖ,ċ,sq,← Ź,div_le_div_iff_of_pos_right c];exact o.le))) (Ų (by positivity))
       have hmul:k*Ã (p/(h:W)) ≤ 2*u:=(𝖚 (Ū (h9.trans ((ἤ _ _).trans (ἠ _ _))) (ka.trans (Ñ jc ĭ)) (Č _) (by positivity))) (by field_simp[c.ne'])
       simp only[𝖍];linarith
    have ht2:2*j1 ≤ c3*(Ê 1 ((h:W)*u))^((2:W)/3):=
     (Ñ ((Ἅ k5 j8).trans (𝕥 (Ἅ Ἒ (by positivity)) (by positivity))) ĭ).trans ((show _=2*(4*(h:W)^(-6:W))^((1:W)/3)*(Ê 1 ((h:W)*u))^((2:W)/3) by ring).trans_le (ě (hy.trans (ς (by norm_num) c.le)) (ê (Ἅ Ἒ (by positivity)) _)))
    unfold 𝓊;linarith
   have ho:=𝓳 (h:=h) G K J H (P:=λ j i↦𝒱 j i ∧ Y j i) λ _ _ S↦S.1
   exact Ἅ (hn d G (λ _↦by unfold p 𝓀;nlinarith) (Ἅ hz.1 jf) ho.1) (hn (1-e) (by linarith) (λ _↦by unfold p 𝓀;nlinarith) (Ἅ hz.2 jf) ho.2)
 · push Not at A;have 𝖏:0 ≤ E:=by unfold E 𝔤;positivity
   have jd:∀ j i,𝒱 j i → t j i ≤ (if 𝓎 N j i then g*𝒽 N (𝒬 j) (𝒬 i) else 0)+2*E:=λ j i r↦by
    have hv_le_d:Ã (p/(h:W)) ≤ E:=by
     unfold E 𝔤;have:0 ≤ p:=by unfold p 𝓀;nlinarith
     linarith[ľ (ς (by nlinarith:p ≤ p*m) c.le),Č (p*m/(h:W))]
    have hmax:|ᾂ (d-e) 0| ≤ |d-e|:=by rw[ģ (ἒ _ _)];exact ἢ (Η _) (ë _)
    have kx:0 ≤ 𝒽 N (𝒬 j) (𝒬 i):=by unfold 𝒽;positivity
    have js:=(F.o (𝓜 j) (𝓑 j) (𝓜 i) (𝓑 i)).2
    by_cases n:𝓼 N j i
    · have hny:¬𝓎 N j i:=λ hp↦(ř.mpr (ħ.mp hp).2) n;rw[Ċ hny,ŷ]
      have h1:t j i ≤ ∑ D,∑ B,w D B*(|(𝒬 D-𝒬 B)-(d-e)|+|d-e|):=Ĝ λ D _↦Ĝ λ B _↦Ñ (by
       rw[𝓴 r n];have h1:|(d-e)-ᾂ (d-e) 0| ≤ |d-e|:=by rcases ἔ 0 (d-e) with h0 | h0 <;> [rw[ἕ h0,ł,Ŷ];rw[Ἑ h0,ſ]];exact ë _
       have h2:=Ξ ((𝒬 D-𝒬 B)-(d-e)) ((d-e)-ᾂ (d-e) 0);rw[ℒ] at h2;linarith) (h4 D B)
      simp_rw[ď,Ů] at h1;rw[𝔟] at h1;linarith
    · by_cases s:𝔻 N j i
      · have hny:¬𝓎 N j i:=λ hp↦(ř.mpr (ħ.mp hp).1) s;rw[Ċ hny,ŷ];dsimp[t];simp_rw[𝓧 r n s,Ŕ,χ];rw[𝔟];linarith
      · have jb:𝓎 N j i:=ħ.mpr ⟨ř.mp s,ř.mp n⟩;rw[Ĕ jb]
        exact (𝖚 (Ĝ λ D _↦Ĝ λ B _↦Ñ (Ĥ (ş _ _) (by
         have hze:|𝒷 N j i D B| ≤ g*𝒽 N (𝒬 j) (𝒬 i):=by rw[𝔀 r n s,← js];exact Wr (by rw[js];positivity) _
         linarith)) (h4 D B))) (𝔟 d e _)
   have j3:∀ u:W,0 ≤ u → p ≤ 2*u+E → 2*E ≤ 6*(10:W)^6*Ã (u*m/(h:W))+21*(10:W)^11*(m/(h:W)):=λ u 𝖎 kf↦by
    have hsq:Ã (p*m/(h:W)) ≤ Ã (2*u*m/(h:W))+Ã (E*m/(h:W)):=(ľ (by simp only[Ἄ];exact (𝖚 (ě kf 𝖌)) (by ring))).trans (𝓃 (by positivity) (by positivity))
    have h1:Ã (2*u*m/(h:W)) ≤ (3/2:W)*Ã (u*m/(h:W)):=by rw[show 2*u*m/(h:W)=2*(u*m/(h:W)) by ring,Ł ĭ];exact ě (by rw[Ὼ (by norm_num)];norm_num) (Č _)
    have h2:(10:W)^6*Ã (E*m/(h:W)) ≤ E/2+5*(10:W)^11*(m/(h:W)):=by rw[Ἄ,Ł 𝖏];nlinarith[ĵ (Ã E-(10:W)^6*Ã (m/(h:W))),Ĩ 𝖏,Ĩ 𝖌]
    have hdef:E=(10:W)^6*(Ã (p*m/(h:W))+m/(h:W)):=by unfold E 𝔤;dsimp[p,m,h];norm_num
    linarith
   have hg:=WJ F G K J H
   let j4:W:=∑ j,∑ i,if z j i ∧ 𝓎 N j i then w j i*(g*𝒽 N (𝒬 j) (𝒬 i)) else 0
   let k3:W:=920*g^(-5:W)*Ã (L/(h:W))
   have htot:jo ≤ j4+k*(2*E):=
    (𝖚 (𝓐 G K J H (P:=z) (P1:=λ j i↦z j i ∧ 𝓎 N j i) (P2:=z) (f:=t) (f1:=λ j i↦g*𝒽 N (𝒬 j) (𝒬 i)) (f2:=λ _ _↦2*E)
     (λ j i V↦(jd j i V.1).trans (by by_cases hi:𝓎 N j i <;> simp[V,hi])) (λ _ _ _↦Ô l.le (by unfold 𝒽;positivity)) (λ _ _ _↦by linarith))) (by rw[𝒻])
   have hq:∀ (u:W) (f:(𝒢 h) → (𝒢 h) → W),(∀ j i,0 ≤ f j i) → (∀ j i,𝓎 N j i → 𝒽 N (𝒬 j) (𝒬 i) ≤ 460*Ã (f j i*L/(h:W))+28800*L/(h:W)) → 460*g*Ã (L/(h:W))*(∑ j,∑ i,if z j i then w j i*Ã (f j i) else 0) ≤ 𝓊 h 0 k3 (920/(h:W)) u → j4 ≤ 𝓊 h 0 k3 (920/(h:W)) u+k*(28800*g*(L/(h:W))):=λ u f q0 q1 hsqf↦by
    have ju:j4 ≤ 460*g*Ã (L/(h:W))*(∑ j,∑ i,if z j i then w j i*Ã (f j i) else 0)+k*(28800*g*(L/(h:W))):=
     (𝖚 (𝓐 G K J H (P:=λ j i↦z j i ∧ 𝓎 N j i) (P1:=z) (P2:=z) (f:=λ j i↦g*𝒽 N (𝒬 j) (𝒬 i)) (f1:=λ j i↦460*g*Ã (L/(h:W))*Ã (f j i)) (f2:=λ _ _↦28800*g*(L/(h:W)))
      (λ j i V↦by rw[Ĕ V.1,Ĕ V.1];have kl:=q1 j i V.2;rw[Ἄ,Ł (q0 j i),ŋ (Ã (f j i))] at kl;have:=Ñ kl l.le;simp only[Ἄ] at this ⊢;linarith)
      (λ _ _ _↦by positivity) (λ _ _ _↦by positivity))) (congrArg₂ (·+·) (by simp_rw[ø];exact Û rfl λ _ _↦Û rfl λ _ _↦by split_ifs <;> ring) (𝒻 d e _ z))
    linarith
   have h3:∀ u:W,0 ≤ u → p ≤ 2*u+E → k ≤ Ê (Ê 1 ((h:W)*u)) (4*g^(-12:W)) → j4 ≤ 𝓊 h 0 k3 (920/(h:W)) u+k*(28800*g*(L/(h:W))) → jo ≤ 𝓊 h 𝖍 𝖐 c3 u:=λ u 𝖎 kf h9 T↦by
    let y:W:=(Ê 1 ((h:W)*u))^((2:W)/3);have h6:0 ≤ y:=ê (Ἅ Ἒ (by positivity)) _
    have S:k ≤ 2*g^(-4:W)*y:=((𝖚 (h9.trans (𝕥 (Ἅ Ἒ (by positivity)) (by positivity)))) (ŋ _ _)).trans (ě j2 h6)
    have U:k*(28800*g*(L/(h:W))) ≤ (57600/(h:W))*y:=
     (ě S (by positivity)).trans (by rw[show 2*g^(-4:W)*y*(28800*g*(L/(h:W)))=(57600/(h:W))*((g^(-4:W)*g)*L)*y by ring,show g^(-4:W)*g=g^(-3:W) by rw[show g^(-4:W)*g=g^(-4:W)*g^(1:W) by rw[ņ],← ἦ l];norm_num];exact ě ((𝖚 (Ñ (hgx (-3) L (by norm_num) kc) (by positivity))) (ĸ _)) h6)
    have O:k*(21*(10:W)^11*(m/(h:W))) ≤ (42*(10:W)^11/(h:W))*y:=
     (ě S (by positivity)).trans ((show _=(42*(10:W)^11/(h:W))*(g^(-4:W)*m)*y by ring).trans_le (ě ((𝖚 (Ñ j0 (by positivity))) (ĸ _)) h6))
    have M:k*(6*(10:W)^6*Ã (u*m/(h:W))) ≤ 24*(10:W)^6*g^(-12:W)*Ã (m/(h:W))*(if 1/(h:W) ≤ u then Ã u else 0)+((10:W)^11/(h:W))*y:=by
     by_cases o:1/(h:W) ≤ u
     · rw[Ĕ o,Ἄ,Ł 𝖎,ŋ (Ã u)];linarith[ě (h9.trans (ἠ _ _)) (by positivity:0 ≤ 6*(10:W)^6*(Ã (m/(h:W))*Ã u)),Ô (by positivity:0 ≤ (10:W)^11/(h:W)) h6]
     · push Not at o;rw[Ċ (Ἐ.mpr o),Ŏ,ŷ]
       have k4:Ã (u*m/(h:W)) ≤ m/(h:W):=(𝖚 (ľ (by rw[Ἄ,sq];exact ě (o.le.trans (ς k8 c.le)) 𝖌))) (Ų 𝖌)
       exact (Ū S (Ñ k4 (by norm_num)) (by positivity) (by positivity)).trans ((show _=(12*(10:W)^6/(h:W))*(g^(-4:W)*m)*y by ring).trans_le (ě (((𝖚 (Ñ j0 (by positivity))) (ĸ _)).trans (ς (by norm_num) c.le)) h6))
    have jw:0 ≤ k:=Ķ λ j _↦Ķ λ i _↦by split_ifs <;> [exact h4 j i;exact Ĺ]
    have ju:=Ñ (j3 u 𝖎 kf) jw;rw[ď] at ju
    have hfac:0 ≤ g^(-12:W)*Ã (m/(h:W))*(if 1/(h:W) ≤ u then Ã u else 0):=Ô (Ô (ê l.le _) (Č _)) (by split_ifs <;> positivity)
    unfold 𝓊 at T ⊢;simp only[ū,ŷ,İ,𝖍,𝖐,c3,k3,y,g,add_mul,ð] at T U O M ju hfac ⊢
    linarith[Ἅ 𝖎 (inv_nonneg.mpr c.le),Ô (inv_nonneg.mpr c.le) (by simp only[y,ð] at h6;exact h6)]
   exact Ἅ
    (h3 d G (by unfold p 𝓀;nlinarith[(ħ.mp A).1]) (Ἅ hz.1 jf) (hq d (λ j _↦𝒬 j) (λ j _↦𝓜 j) (λ j i hi↦(𝕦 F.a (𝓜 j) (𝓑 j) (𝓜 i) (𝓑 i) hi).2) hg.1))
    (h3 (1-e) (by linarith) (by unfold p 𝓀;nlinarith[(ħ.mp A).1]) (Ἅ hz.2 jf) (hq (1-e) (λ _ i↦1-𝒬 i) (λ _ i↦by linarith[𝓑 i]) (λ j i hi↦(𝕦 F.a (𝓜 j) (𝓑 j) (𝓜 i) (𝓑 i) hi).1) hg.2))
lemma W6 {N:ℕ} (t:3 ≤ N) {p q:W} (k:0 ≤ p) (v:p ≤ 1) (l:0 ≤ q) (w:q ≤ 1) {z a:𝒢 (𝒦 N)} (i:𝓌 N p q z a) (j:𝓎 N z a):
 let L:=𝒯 N;let h:W:=(𝒦 N:W);let M:=𝒽 N (𝒬 z) (𝒬 a)
 M ≤ 11*(10:W)^5*(Ã ((1-p)*L/h)+L/h) ∧ M ≤ 11*(10:W)^5*(Ã (q*L/h)+L/h):=by
 intro L h M;have r:0 ≤ L:=ι (Ŋ (𝒴 t));have g:0 < h:=𝓝 t;have n:0 ≤ L/h:=Ŗ r g.le;have o:0 ≤ M:=by unfold M 𝒽;positivity
 have c:=𝔣 t k v l w i j
 have e:∀ x y:W,0 ≤ x → 0 ≤ y → y ≤ x+M → M ≤ 1000*Ã (y*L/h)+45000*L/h → M ≤ 11*(10:W)^5*(Ã (x*L/h)+L/h):=λ x y u s m f↦by
  have b:Ã (y*L/h) ≤ Ã (x*L/h)+Ã (M*L/h):=(ľ (by simp only[Ἄ];exact (𝖚 (ě m n)) (by ring))).trans (𝓃 (by positivity) (by positivity))
  have d:1000*Ã (M*L/h) ≤ M/2+5*(10:W)^5*(L/h):=by rw[Ἄ,Ł o];nlinarith[ĵ (Ã M-1000*Ã (L/h)),Ĩ o,Ĩ n]
  linarith[Č (x*L/h),Ἄ 45000 L h]
 exact⟨e (1-p) (1-q) (by linarith) (by linarith) (by linarith[(ħ.mp c.1).2]) c.2.1,e q p l k (by linarith[(ħ.mp c.1).2]) c.2.2.1⟩
def 𝔢 (N:ℕ) (p q:W):W:=Ê (45000*(Ã ((1-q)*𝒯 N/(𝒦 N:W))+𝒯 N/(𝒦 N:W))) (11*(10:W)^5*(Ã ((1-p)*𝒯 N/(𝒦 N:W))+𝒯 N/(𝒦 N:W)))
def 𝔡 (N:ℕ) (p q:W):W:=Ê (45000*(Ã (p*𝒯 N/(𝒦 N:W))+𝒯 N/(𝒦 N:W))) (11*(10:W)^5*(Ã (q*𝒯 N/(𝒦 N:W))+𝒯 N/(𝒦 N:W)))
lemma 𝕭 {N:ℕ} (d:3 ≤ N) (p q:W):0 ≤ 𝔢 N p q:=by have:0 ≤ 𝒯 N:=ι (𝒴 d).le;have:0 < (𝒦 N:W):=𝓝 d;unfold 𝔢;exact Ἅ (by positivity) (by positivity)
lemma 𝕶 {N:ℕ} (d:3 ≤ N) (p q:W):0 ≤ 𝔡 N p q:=by have:0 ≤ 𝒯 N:=ι (𝒴 d).le;have:0 < (𝒦 N:W):=𝓝 d;unfold 𝔡;exact Ἅ (by positivity) (by positivity)
lemma XL {N:ℕ} (n:3 ≤ N) {p q:W} (i:0 ≤ p) (j:p ≤ 1) (k:0 ≤ q) (l:q ≤ 1) {o s:𝒢 (𝒦 N)} (c:𝓌 N p q o s) (d:𝓎 N o s):𝒽 N (𝒬 o) (𝒬 s) ≤ 𝔢 N p q ∧ 1-p ≤ 2*(1-q)+3*(10:W)^5*(𝒯 N/(𝒦 N:W)):=by
 have t:0 ≤ 𝒯 N:=ι (𝒴 n).le;have e:0 < (𝒦 N:W):=𝓝 n;have w:=𝔣 n i j k l c d
 exact⟨Ἅ (by have:=w.2.1;simp only[Ἄ] at this ⊢;nlinarith[Č ((1-q)*(𝒯 N/(𝒦 N:W))),Ŗ t e.le]) (W6 n i j k l c d).1,by have:=w.2.2.2.1;simp only[Ἄ] at this ⊢;linarith⟩
lemma XM {N:ℕ} (n:3 ≤ N) {p q:W} (i:0 ≤ p) (j:p ≤ 1) (k:0 ≤ q) (l:q ≤ 1) {o s:𝒢 (𝒦 N)} (c:𝓌 N p q o s) (d:𝓎 N o s):𝒽 N (𝒬 o) (𝒬 s) ≤ 𝔡 N p q ∧ q ≤ 2*p+3*(10:W)^5*(𝒯 N/(𝒦 N:W)):=by
 have t:0 ≤ 𝒯 N:=ι (𝒴 n).le;have e:0 < (𝒦 N:W):=𝓝 n;have w:=𝔣 n i j k l c d
 exact⟨Ἅ (by have:=w.2.2.1;simp only[Ἄ] at this ⊢;nlinarith[Č (p*(𝒯 N/(𝒦 N:W))),Ŗ t e.le]) (W6 n i j k l c d).2,by have:=w.2.2.2.2;simp only[Ἄ] at this ⊢;linarith⟩
lemma 𝕃 {h L C2 K r1 r2 u ρ M1 M2:W} (k:0 < h) (x:1 ≤ L) (l:1 ≤ C2) (b:0 ≤ K) (n:K^2*(3*C2+7) ≤ 2*(10:W)^18) (o:0 ≤ r1) (q:0 ≤ r2) (w:0 ≤ u) (c:0 ≤ ρ) (g:ρ ≤ 1) (d:0 ≤ M2) (e:ρ*Ã r1 ≤ Ã r2) (i:r2 ≤ 2*u+C2*(L/h)) (s:M1 ≤ K*(Ã (r1*L/h)+L/h)) (t:M2 ≤ K*(Ã (r2*L/h)+L/h)):Ê 1 (h*u)*ρ*M1*M2 ≤ 2*(10:W)^18*(L^2/h)*u:=by
 have a:=Ñ (Ū s t d (by positivity)) (Ô (Ἅ Ἒ (Ô k.le w)) c)
 have j:Ê 1 (h*u)*ρ*M1*M2 ≤ K^2*(Ê 1 (h*u)*ρ*(Ã (r1*L/h)+L/h)*(Ã (r2*L/h)+L/h)):=by ring_nf at a ⊢;linarith
 exact (j.trans (Ñ (XE k x l o q w c g e i) (ĵ K))).trans (by have:=ě n (Ô (Ŗ (ĵ L) k.le) w);ring_nf at this ⊢;linarith)
lemma Wl {N:ℕ} (x:𝓖 N) {t v q b:W} (d:0 ≤ t) (e:t ≤ 1) (g:0 ≤ v) (i:v ≤ 1) (j:0 ≤ q) (k:q ≤ 1) (l:0 ≤ b) (n:b ≤ 1) (s:1-q ≤ 2*(1-b)+3*(10:W)^5*(𝒯 N/(𝒦 N:W))):
 let h:W:=(𝒦 N:W);let L:=𝒯 N;let ρ:=ᾂ |𝓅 (𝓂 t q)| |𝓅 (𝓂 v b)|
 Ê 1 (h*(1-b))*ρ*𝔢 N t v*𝔢 N q b ≤ 2*(10:W)^18*(L^2/h)*(1-b):=by
 intro h L ρ;have c:0 < h:=𝓝 x.a;have w:1 ≤ L:=by linarith[x.c]
 rcases ἔ |𝓅 (𝓂 t q)| |𝓅 (𝓂 v b)| with hle | hle
 · simp only[ρ,Ἑ hle];exact 𝕃 c w Ĺ (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (ë _) (𝔞 (𝔨 g i l n) (𝔠 v b)) (𝕭 x.a q b) (Yz g i l n) (by linarith[Ŗ (by linarith:0 ≤ L) c.le]) (ἤ _ _) (ἤ _ _)
 · simp only[ρ,ἕ hle];exact 𝕃 c w (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (ë _) (𝔞 (𝔨 d e j k) (𝔠 t q)) (𝕭 x.a q b) (Yz d e j k) s (ἠ _ _) (ἠ _ _)
lemma Wm {N:ℕ} (x:𝓖 N) {t v j b:W} (e:0 ≤ t) (k:t ≤ 1) (g:0 ≤ v) (l:v ≤ 1) (c:0 ≤ j) (n:j ≤ 1) (i:0 ≤ b) (o:b ≤ 1) (s:b ≤ 2*j+3*(10:W)^5*(𝒯 N/(𝒦 N:W))):
 let h:W:=(𝒦 N:W);let L:=𝒯 N;let ρ:=ᾂ |𝓅 (𝓂 t j)| |𝓅 (𝓂 v b)|
 Ê 1 (h*j)*ρ*𝔡 N t v*𝔡 N j b ≤ 2*(10:W)^18*(L^2/h)*j:=by
 intro h L ρ;have d:0 < h:=𝓝 x.a;have w:1 ≤ L:=by linarith[x.c]
 rcases ἔ |𝓅 (𝓂 t j)| |𝓅 (𝓂 v b)| with hle | hle
 · simp only[ρ,Ἑ hle];exact 𝕃 d w (by norm_num) (by norm_num) (by norm_num) g i c (ë _) (𝔞 (𝔨 g l i o) (𝔠 v b)) (𝕶 x.a j b) (𝕧 g l i o) s (ἠ _ _) (ἠ _ _)
 · simp only[ρ,ἕ hle];exact 𝕃 d w Ĺ (by norm_num) (by norm_num) e c c (ë _) (𝔞 (𝔨 e k c n) (𝔠 t j)) (𝕶 x.a j b) (𝕧 e k c n) (by linarith[Ŗ (by linarith:0 ≤ L) d.le]) (ἤ _ _) (ἤ _ _)
end
section
open scoped Classical
lemma 𝕊 {i:Type*} [ϔ i] (μ:Õ i) [é μ] {f:i → W} (o:ß f) {B:W} (q:0 ≤ B) (k:∫⁻ x,Â ((f x)^2) ∂μ ≤ Â B):∫⁻ x,Â |f x| ∂μ ≤ Â (Ã B):=by
 have c:∀ t:W,0 < t → ∫⁻ x,Â |f x| ∂μ ≤ Â (B/(2*t)+t/2):=λ t j↦by
  have l:∀ x:i,Â |f x| ≤ Â (1/(2*t))*Â ((f x)^2)+Â (t/2):=λ x↦by
   rw[← į (by positivity),← ŀ (by positivity) (by positivity)];refine Ļ ?_
   have:=ĵ (|f x|-t);rw[sub_sq,ų] at this
   have:=(ς (show |f x| *(2*t) ≤ (f x)^2+t^2 by linarith) (by positivity:(0:W) ≤ 2*t))
   rw[show |f x| *(2*t)/(2*t)=|f x| by field_simp[j.ne'],show ((f x)^2+t^2)/(2*t)=1/(2*t)*(f x)^2+t/2 by field_simp[j.ne']] at this;exact this
  refine (ŕ l).trans ?_
  rw[lintegral_add_right _ Ó,ę _ (𝖓 ((𝖔 o) 2)),Ϻ,ϝ,ĸ]
  exact (𝖚 (ŗ (Ñ k ἡ) Ĺ)) (by rw[← į (by positivity),← ŀ (by positivity) (by positivity)];congr 1;ring)
 rcases ἷ q with rfl | hBpos
 . rw[Real.sqrt_zero,Ā];refine ENNReal.le_of_forall_pos_le_add λ ε hε _↦?_
   rw[ŷ];refine (c ε (NNReal.coe_pos.mpr hε)).trans ((𝖚 (Ļ (by rw[zero_div,ŷ];linarith))) ENNReal.ofReal_coe_nnreal)
 . have j:=ő.mpr hBpos
   have n:B/(2*Ã B)+Ã B/2=Ã B:=by have:=ό hBpos.le;field_simp[j.ne'];linarith
   simpa[n] using c (Ã B) j
lemma Xx {l:Type*} [ϔ l] (μ:Õ l) [é μ] {h:ℕ} {i j:Ç h} (m:i≠j):Ἳ (λ x:Ç h → l↦(x i,x j)) (ç λ _:Ç h↦μ) (μ.prod μ):=by
 let v:Ç 2 ↪ Ç h:=⟨λ k↦if k.1=0 then i else j,λ a b o↦by fin_cases a <;> fin_cases b <;> simp_all⟩
 let e:(Ç 2 → l) → l×l:=λ z↦(z 0,z 1);let c:l×l → (Ç 2 → l):=λ y k↦if k.1=0 then y.1 else y.2
 have n:ß e:=(𝖕 (ἴ 0)) (ἴ 1)
 have d:ß c:=Ὁ _ λ k↦by
  fin_cases k
  · simpa[c] using â
  · simpa[c] using Ü
 have g:Ἳ c (μ.prod μ) (ç λ _:Ç 2↦μ):=⟨d,(Ė λ s f↦by
  rw[Ν d (ϛ f),show c ⁻¹' Ð.pi s=s 0×ˢ s 1 by ext ⟨a,b⟩;simp only[Ἴ,ϩ,Set.mem_prod,c];exact⟨λ w↦⟨by simpa using w 0,by simpa using w 1⟩,λ ⟨ha,hb⟩ k↦by fin_cases k <;> simpa⟩,Ϩ,Fin.prod_univ_two]).symm⟩
 exact (⟨n,by rw[← g.map_eq,ŧ n d,show e∘c=id from funext λ ⟨_,_⟩↦rfl,Measure.map_id]⟩:Ἳ e _ _).comp (𝕁 μ v)
lemma YP {h:ℕ} (A:0 < h) (P:Õ W) [é P] {g:W → W} (b:ß g) {C:W} (F:0 ≤ C) (v:∀ r,|g r| ≤ C):∫⁻ x:𝓇 h,Â |((h:W)⁻¹*∑ i:Ç h,(g (x i)-∫ r,g r ∂P))| ∂(𝔑 h P) ≤ Â (Ã ((∫ r,(g r)^2 ∂P)/(h:W))):=by
 let o:Õ (𝓇 h):=𝔑 h P;have d:(0:W) < h:=by exact_mod_cast A
 let c:=∫ r,g r ∂P;let f:W → W:=λ r↦g r-c
 have e:ώ g P:=ἧ (𝖒 b) C (ἐ λ r↦by rw[Ζ];exact v r)
 have l:ß f:=b.sub Ó;have k:∀ r,|f r| ≤ C+|c|:=λ r↦Ĥ (ş _ _) (by linarith[v r])
 have w:∫ r,f r ∂P=0:=by simp only[f,ὁ e (Ὄ c),ῦ,ὒ,ϥ,c,ł]
 have q:ώ (λ r↦(g r)^2) P:=ἧ (𝖒 ((𝖔 b) 2)) (C^2) (ἐ λ r↦by rw[Ζ,ģ (ĵ _),← ų];exact Α (ë _) (v r) 2)
 have y:∫ r,(f r)^2 ∂P ≤ ∫ r,(g r)^2 ∂P:=by
  have D:ώ (λ r↦(g r)^2-(2*c)*g r) P:=q.sub (e.const_mul (2*c));rw[show (λ r↦(f r)^2)=λ r↦((g r)^2-(2*c)*g r)+c^2 by ext r;simp only[f];ring,ἰ D (Ὄ _),ὁ q (e.const_mul (2*c)),Ἶ,ῦ,ὒ,ϥ]
  change (∫ r,(g r)^2 ∂P)-2*c*c+c^2 ≤ _;nlinarith
 let S:(𝓇 h) → W:=λ x↦(h:W)⁻¹*∑ i:Ç h,f (x i)
 have u:ß S:=Ó.mul (ϰ _ λ i _↦l.comp (ἴ i))
 have z:ώ (λ x↦(S x)^2) o:=ἧ (𝖒 ((𝖔 u) 2)) ((C+|c|)^2) (ἐ λ x↦by
  rw[Ζ,ģ (ĵ _),← ų];refine Α (ë _) ?_ 2;simp only[S,Ř,Ž (inv_pos.mpr d)]
  exact (𝖚 (Ñ ((Ϸ _ _).trans (Ĝ λ i _↦k (x i))) (by positivity))) (by simp only[ώ,ζ,η,ϙ];field_simp[d.ne']))
 have n:∀ i j:Ç h,ώ (λ x:𝓇 h↦f (x i)*f (x j)) o:=λ i j↦ἧ (𝖒 ((l.comp (ἴ i)).mul (l.comp (ἴ j)))) ((C+|c|)^2) (ἐ λ x↦by rw[Ζ,Ř,sq];exact Ū (k (x i)) (k (x j)) (ë _) (by positivity))
 have s:∀ i j:Ç h,∫ x:𝓇 h,f (x i)*f (x j) ∂o=if i=j then ∫ r,(f r)^2 ∂P else 0:=λ i j↦by
  by_cases m:i=j
  . subst m;rw[Ĕ rfl];have t:Ἳ (λ x:𝓇 h↦x i) o P:=measurePreserving_eval _ i
    have p:(∫ x:𝓇 h,(f (x i))^2 ∂o)=∫ r,(f r)^2 ∂P:=by rw[← t.map_eq,Ὸ t.measurable.aemeasurable (𝖒 ((𝖔 l) 2))]
    simpa[sq] using p
  . rw[Ċ m];have t:=Xx P m
    have p:(∫ x:𝓇 h,f (x i)*f (x j) ∂o)=∫ a:W×W,f a.1*f a.2 ∂(P.prod P):=by
     have B:AEStronglyMeasurable (λ a:W×W↦f a.1*f a.2) (P.prod P):=𝖒 ((l.comp â).mul (l.comp Ü));symm;rw[← t.map_eq,Ὸ t.measurable.aemeasurable (by simpa[t.map_eq] using B)]
    rw[p,ℨ,w,Ŏ]
 have E:∫ x,(S x)^2 ∂o=(∫ r,(f r)^2 ∂P)/(h:W):=by
  simp_rw[show ∀ x:𝓇 h,(S x)^2=((h:W)⁻¹)^2*∑ i:Ç h,∑ j:Ç h,f (x i)*f (x j) by intro x;simp only[S,sq,ŉ,ø];exact Û rfl λ _ _↦Û rfl λ _ _↦by ring]
  rw[Ἶ,ὣ _ λ i _↦integrable_finsetSum _ λ j _↦n i j]
  simp_rw[λ i↦show ∫ x:𝓇 h,∑ j:Ç h,f (x i)*f (x j) ∂o=∫ r,(f r)^2 ∂P by rw[ὣ _ λ j _↦n i j];simp[s]]
  simp only[ώ,ζ,η,ϙ];field_simp[d.ne']
 refine 𝕊 o u (Ŗ (integral_nonneg λ _↦ĵ _) d.le) ?_
 rw[← ί z (ἐ λ _↦ĵ _),E];exact Ļ (ς y d.le)
def 𝓯 (p:W) (P Q:Õ W):W:=∫ w,ᾂ (𝒩 P w.1-𝒩 Q w.2) 0 ∂(𝒳 p)
def 𝔒 (N:ℕ) (c d:W) (e g:𝒢 (𝒦 N)):W:=∑ a2:𝒢 (𝒦 N),∑ b2:𝒢 (𝒦 N),𝒥 c a2*𝒥 d b2*𝒷 N e g a2 b2
lemma Xa {N:ℕ} (o:3 ≤ N) {c d:W} (i:0 ≤ c) (j:c ≤ 1) (k:0 ≤ d) (l:d ≤ 1) (e g:𝒢 (𝒦 N)):|𝔒 N c d e g| ≤ 1:=
 (Ĥ (Ϸ _ _) (Ĝ λ _ _↦Ϸ _ _)).trans ((𝖚 (Ĝ λ b _↦Ĝ λ a _↦by have n:=Ô (𝓈 i j b) (𝓈 k l a);rw[Ř,ģ n];exact Ñ (𝔩 o e g b a) n)) (𝔟 c d 1))
def 𝔘 (N:ℕ) (e g:W) (c d i j:𝒢 (𝒦 N)):W:=if ¬𝒱 c d then 𝒷 N c d i j-ᾂ (e-g) 0 else 0
def 𝔉 (N:ℕ) (e g:W) (c d i j:𝒢 (𝒦 N)):W:=if 𝒱 c d ∧ ¬𝓌 N e g c d then 𝒷 N c d i j-ᾂ (e-g) 0 else 0
def 𝔚 (N:ℕ) (e g:W) (c d i j:𝒢 (𝒦 N)):W:=if 𝒱 c d ∧ 𝓌 N e g c d ∧ 𝓼 N c d then (𝒬 i-𝒬 j)-(e-g) else 0
def 𝔂 (N:ℕ) (e g:W) (c d:𝒢 (𝒦 N)):W:=if 𝒱 c d ∧ 𝓌 N e g c d ∧ 𝓎 N c d then 𝔒 N e g c d-ᾂ (e-g) 0 else 0
def 𝔮 (N:ℕ) (g e:W) (c d i j:𝒢 (𝒦 N)):W:=if 𝒱 c d ∧ 𝓌 N g e c d ∧ 𝓎 N c d ∧ (3/8:W) ≤ e then 𝒷 N c d i j-𝔒 N g e c d else 0
def 𝔪 (N:ℕ) (g e:W) (c d i j:𝒢 (𝒦 N)):W:=if 𝒱 c d ∧ 𝓌 N g e c d ∧ 𝓎 N c d ∧ e < (3/8:W) then 𝒷 N c d i j-𝔒 N g e c d else 0
lemma Vh {N:ℕ} (x:𝓖 N) {k j:W} (y:0 ≤ k) (z:k ≤ 1) (r:0 ≤ j) (p:j ≤ 1) (g i n o:𝒢 (𝒦 N)):𝒷 N g i n o-ᾂ (k-j) 0=𝔘 N k j g i n o+𝔉 N k j g i n o+𝔚 N k j g i n o+𝔂 N k j g i+𝔮 N k j g i n o+𝔪 N k j g i n o:=by
 unfold 𝔘 𝔉 𝔚 𝔂 𝔮 𝔪
 by_cases c:𝒱 g i;swap;· simp[c]
 by_cases d:𝓌 N k j g i;swap;· simp[c,d]
 have t:=(𝕠 x.a y z r p d).1
 have m:0 ≤ 𝒽 N (𝒬 g) (𝒬 i):=by
  have:0 ≤ 𝒯 N:=by linarith[x.c]
  have:0 < (𝒦 N:W):=𝓝 x.a
  unfold 𝒽;positivity
 by_cases b:𝓼 N g i
 . have e:¬𝓎 N g i:=λ h↦(ř.mpr (ħ.mp h).2) b
   have q:0 ≤ k-j:=by unfold 𝓼 at b;linarith[(ħ.mp t).2]
   simp[c,d,b,e,𝓴 c b,ἕ q]
 . by_cases f:𝔻 N g i
   . have e:¬𝓎 N g i:=λ h↦(ř.mpr (ħ.mp h).1) f
     have s:k-j ≤ 0:=by unfold 𝔻 at f;linarith[(ħ.mp t).1]
     simp[c,d,b,e,𝓧 c b f,Ἑ s]
   . have l:𝓎 N g i:=ħ.mpr ⟨ř.mp f,ř.mp b⟩
     by_cases w:(3/8:W) ≤ j <;> simp[c,d,b,l,w,ř.mpr,Ę]
lemma 𝔦 {h:ℕ} (c d:𝓇 h) (s t:W) (e:𝒱 (𝒪 s c) (𝒪 t d)):-𝓍 c d ≤ s ∧ t < 𝓍 c d:=by
 rcases e with ⟨⟨i,hi⟩,⟨j,hj⟩⟩;dsimp[𝒪] at hi hj;rw[ὖ] at hi;rw[ᾅ,Ἐ] at hj
 exact⟨by linarith[(ᾳ.mp (𝔵 c d i)).1],by linarith[(ᾳ.mp (𝔭 c d j)).2]⟩
lemma 𝔜 {N:ℕ} (E:W → W → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → W) (g:∀ a1 b1 a2 b2,ß (λ a:W×W↦E a.1 a.2 a1 b1 a2 b2)):ß (λ q:(W×W)×(((𝒢 (𝒦 N))×(𝒢 (𝒦 N)))×((𝒢 (𝒦 N))×(𝒢 (𝒦 N))))↦E q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2):=by
 rw[show (λ q:(W×W)×(((𝒢 (𝒦 N))×(𝒢 (𝒦 N)))×((𝒢 (𝒦 N))×(𝒢 (𝒦 N))))↦E q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2)=λ q↦∑ c:((𝒢 (𝒦 N))×(𝒢 (𝒦 N)))×((𝒢 (𝒦 N))×(𝒢 (𝒦 N))),if q.2=c then E q.1.1 q.1.2 c.1.1 c.1.2 c.2.1 c.2.2 else 0 by ext q;rw[ē q.2] <;> simp_all[Ě]]
 exact ϰ _ λ c _↦ō ((έ c).preimage Ü) ((g c.1.1 c.1.2 c.2.1 c.2.2).comp â) Ó
lemma 𝔍 (N:ℕ) (g i:𝒢 (𝒦 N)):Ũ {a:W×W | 𝓌 N a.1 a.2 g i}:=
 (𝖛 (Ἠ (Á.comp (Ó.sub â)) (((Ó.mul (À.comp (((ķ.mul (Ó.sub ķ)).mul Ó).div_const _))).add Ó).comp â)))
 (Ἠ (Á.comp (Ó.sub Ü)) (((Ó.mul (À.comp (((ķ.mul (Ó.sub ķ)).mul Ó).div_const _))).add Ó).comp Ü))
lemma 𝒸 {c:Type*} [ϔ c] {P:Prop} {S:Į c} {R:c → Prop} [Decidable P] [∀ x,Decidable (x∈S)] [∀ x,Decidable (R x)] (d:Ũ S) {f:c → W} (b:ß f) (e:∀ x,R x ↔ P ∧ x∈S):ß (λ x↦if R x then f x else 0):=
 (show (λ x↦if P ∧ x∈S then f x else 0)=_ by ext x;exact if_congr (e x).symm rfl rfl) ▸ by
  by_cases a:P
  · exact ō (by convert d using 1;ext x;simp[a]) b Ó
  · exact (show (λ x↦if P ∧ x∈S then f x else 0)=λ _↦0 by ext x;simp[a]).symm ▸ Ó
lemma YQ {h:ℕ} (s t:W) (F:(𝒢 h) → (𝒢 h) → W):ß (λ z:𝒿 h↦F (𝒪 s z.1) (𝒪 t z.2)):=(Ὦ (λ c:(𝒢 h)×(𝒢 h)↦F c.1 c.2)).comp ((𝖕 ((𝓕 s).comp â)) ((𝓕 t).comp Ü))
lemma 𝔽 (N:ℕ) (k l:𝒢 (𝒦 N)):ß (λ a:W×W↦𝔒 N a.1 a.2 k l):=
 ϰ _ λ e _↦ϰ _ λ g _↦((Finset.measurable_prod _ λ i _↦by cases e i <;> [exact Ó.sub â;exact â]).mul (Finset.measurable_prod _ λ j _↦by cases g j <;> [exact Ó.sub Ü;exact Ü])).mul Ó
lemma XV (N:ℕ) (d e g i:𝒢 (𝒦 N)):ß (λ a:W×W↦𝔘 N a.1 a.2 d e g i):=by unfold 𝔘;by_cases c:𝒱 d e <;> simp[c];exact Ó.sub ((â.sub Ü).max Ó)
lemma 𝕴 (N:ℕ) (d e g i:𝒢 (𝒦 N)):ß (λ a:W×W↦𝔉 N a.1 a.2 d e g i):=𝒸 (P:=𝒱 d e) (𝔍 N d e).compl (Ó.sub ((â.sub Ü).max Ó)) λ _↦by simp
lemma 𝖇 (N:ℕ) (c d g i:𝒢 (𝒦 N)):ß (λ a:W×W↦𝔚 N a.1 a.2 c d g i):=𝒸 (P:=𝒱 c d ∧ 𝓼 N c d) (𝔍 N c d) (Ó.sub (â.sub Ü)) λ _↦by simp;tauto
lemma 𝕳 (N:ℕ) (c d:𝒢 (𝒦 N)):ß (λ a:W×W↦𝔂 N a.1 a.2 c d):=𝒸 (P:=𝒱 c d ∧ 𝓎 N c d) (𝔍 N c d) ((𝔽 N c d).sub ((â.sub Ü).max Ó)) λ _↦by simp;tauto
lemma XN (N:ℕ) (c d g i:𝒢 (𝒦 N)):ß (λ b:W×W↦𝔮 N b.1 b.2 c d g i):=𝒸 (P:=𝒱 c d ∧ 𝓎 N c d) ((𝖛 (𝔍 N c d)) (ἓ (Ó (a:=(3/8:W))) Ü)) (Ó.sub (𝔽 N c d)) λ _↦by simp;tauto
lemma XO (N:ℕ) (c d g i:𝒢 (𝒦 N)):ß (λ b:W×W↦𝔪 N b.1 b.2 c d g i):=𝒸 (P:=𝒱 c d ∧ 𝓎 N c d) ((𝖛 (𝔍 N c d)) (Ἠ Ü (Ó (a:=(3/8:W))))) (Ó.sub (𝔽 N c d)) λ _↦by simp;tauto
def 𝒾 (p:W) {N:ℕ} (P Q:Õ W) (E:W → W → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → W) (c d:𝒿 (𝒦 N)):W:=
 ∫ w,E (𝒩 P w.1) (𝒩 Q w.2) (𝒪 w.1 c.1) (𝒪 w.2 c.2) (𝒪 w.1 d.1) (𝒪 w.2 d.2) ∂(𝒳 p)
lemma 𝒹 {N:ℕ} (P Q:Õ W) [é P] [é Q]:ß (λ q:(((𝒿 (𝒦 N))×(𝒿 (𝒦 N)))×(W×W))↦((𝒩 P q.2.1,𝒩 Q q.2.2),((𝒪 q.2.1 q.1.1.1,𝒪 q.2.2 q.1.1.2),(𝒪 q.2.1 q.1.2.1,𝒪 q.2.2 q.1.2.2)))):=
 ((𝖕 ((𝓚 P).comp (â.comp Ü))) ((𝓚 Q).comp (Ü.comp Ü))).prodMk (((𝓪.comp ((𝖕 (â.comp (â.comp â))) (â.comp Ü))).prodMk (𝓪.comp ((𝖕 (Ü.comp (â.comp â))) (Ü.comp Ü)))).prodMk ((𝓪.comp ((𝖕 (â.comp (Ü.comp â))) (â.comp Ü))).prodMk (𝓪.comp ((𝖕 (Ü.comp (Ü.comp â))) (Ü.comp Ü)))))
lemma 𝓰 (p:W) {N:ℕ} (P Q:Õ W) [é P] [é Q] (E:W → W → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → W) (b:∀ a1 b1 a2 b2,ß (λ a:W×W↦E a.1 a.2 a1 b1 a2 b2)):ß (ἣ (𝒾 p P Q E)):=
 ὂ (ὦ ((𝔜 E b).comp (𝒹 P Q)).stronglyMeasurable)
lemma 𝔅 {p:W} (g:1 ≤ p) {N:ℕ} (P Q:Õ W) [é P] [é Q] (c d:𝒿 (𝒦 N)) (E:W → W → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → W) (l:∀ a1 b1 a2 b2,ß (λ e:W×W↦E e.1 e.2 a1 b1 a2 b2)) (C:W) (j:∀ s t,|E (𝒩 P s) (𝒩 Q t) (𝒪 s c.1) (𝒪 t c.2) (𝒪 s d.1) (𝒪 t d.2)| ≤ C) (hs:∀ s t,¬𝒱 (𝒪 s c.1) (𝒪 t c.2) → E (𝒩 P s) (𝒩 Q t) (𝒪 s c.1) (𝒪 t c.2) (𝒪 s d.1) (𝒪 t d.2)=0):ώ (λ w:W×W↦E (𝒩 P w.1) (𝒩 Q w.2) (𝒪 w.1 c.1) (𝒪 w.2 c.2) (𝒪 w.1 d.1) (𝒪 w.2 d.2)) (𝒳 p):=
 by have k:ß (λ w:W×W↦E (𝒩 P w.1) (𝒩 Q w.2) (𝒪 w.1 c.1) (𝒪 w.2 c.2) (𝒪 w.1 d.1) (𝒪 w.2 d.2)):=(𝔜 E l).comp ((𝒹 P Q).comp ((𝖕 (Ó (a:=(c,d)))) ķ));exact (𝓡 g (a:=-𝓍 c.1 c.2) (b:=𝓍 c.1 c.2) (C:=C) k (λ w↦j w.1 w.2) (λ w f↦hs w.1 w.2 λ i↦by have:=𝔦 c.1 c.2 w.1 w.2 i;rcases f with h | h <;> linarith)).1
lemma 𝔰 {p:W} (D:1 ≤ p) {N:ℕ} (M:𝓖 N) (P Q:Õ W) [é P] [é Q] (R:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (O:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤) (E:W → W → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → W) (H:∀ z u m j,ß (λ B:W×W↦E B.1 B.2 z u m j)) {r q o:W} (L:0 ≤ r) (K:0 ≤ q) (J:0 ≤ o) (G:∀ ps qt:W,0 ≤ ps → ps ≤ 1 → 0 ≤ qt → qt ≤ 1 → ∑ z:𝒢 (𝒦 N),∑ u:𝒢 (𝒦 N),𝒥 ps z*𝒥 qt u*(∑ m:𝒢 (𝒦 N),∑ j:𝒢 (𝒦 N),𝒥 ps m*𝒥 qt j*|E ps qt z u m j|) ≤ Ê (𝓊 (𝒦 N) r q o ps) (𝓊 (𝒦 N) r q o (1-qt))):∫⁻ d,∫⁻ e,Â |𝒾 p P Q E d e| ∂(𝓋 (𝒦 N) P Q) ∂(𝓋 (𝒦 N) P Q) ≤ Â ((p*(1+(p-1)*2^p))*(r*(2/(p*Ã (𝒦 N:W)))+q*(2*Ã (Ì (𝒦 N:W)))+o*(4*Ã (𝒦 N:W)/p))*(𝒰 p P+𝒰 p Q)):=by
 let h:=𝒦 N;let c:=𝓋 h P Q
 have l:∀ s t:W,∫⁻ d,∫⁻ e,Â |E (𝒩 P s) (𝒩 Q t) (𝒪 s d.1) (𝒪 t d.2) (𝒪 s e.1) (𝒪 t e.2)| ∂c ∂c ≤ Â (Ê (𝓊 h r q o (𝒩 P s)) (𝓊 h r q o (𝓔 Q t))):=λ s t↦by
  have n:∀ F:(𝒢 h) → (𝒢 h) → W,(∀ a b,0 ≤ F a b) → ∫⁻ e,Â (F (𝒪 s e.1) (𝒪 t e.2)) ∂c=Â (∑ a,∑ b,𝒥 (𝒩 P s) a*𝒥 (𝒩 Q t) b*F a b):=λ F A↦by
   have v:ώ (λ e:𝒿 h↦F (𝒪 s e.1) (𝒪 t e.2)) c:=ἧ (𝖒 (YQ s t F)) (∑ a,∑ b,F a b) (ἐ λ e↦by rw[Ζ,ģ (A _ _)];exact (Ϝ (f:=F _) (λ _ _↦A _ _) (Ĵ _)).trans (Ϝ (f:=λ a↦∑ b,F a b) (λ _ _↦Ķ λ _ _↦A _ _) (Ĵ _)))
   rw[← ί v (ἐ λ _↦A _ _),𝔏 P Q s t F];rfl
  simp_rw[λ d:𝒿 h↦n (λ m j↦|E (𝒩 P s) (𝒩 Q t) (𝒪 s d.1) (𝒪 t d.2) m j|) λ _ _↦ë _]
  rw[n (λ z u↦∑ m,∑ j,𝒥 (𝒩 P s) m*𝒥 (𝒩 Q t) j*|E (𝒩 P s) (𝒩 Q t) z u m j|) λ _ _↦Ķ λ _ _↦Ķ λ _ _↦Ô (Ô (𝓈 (𝒵 P s) (𝓉 P s) _) (𝓈 (𝒵 Q t) (𝓉 Q t) _)) (ë _)]
  refine Ļ ?_;rw[𝓽 Q t];exact G _ _ (𝒵 P s) (𝓉 P s) (𝒵 Q t) (𝓉 Q t)
 let Φ:((𝒿 h)×(𝒿 h)) → W×W → Z:=λ i w↦Â |E (𝒩 P w.1) (𝒩 Q w.2) (𝒪 w.1 i.1.1) (𝒪 w.2 i.1.2) (𝒪 w.1 i.2.1) (𝒪 w.2 i.2.2)|
 have k:ß (ἣ Φ):=𝖓 (Á.comp ((𝔜 E H).comp (𝒹 P Q)))
 refine (ŕ (g:=λ d↦∫⁻ e,∫⁻ w,Φ (d,e) w ∂(𝒳 p) ∂c) λ d↦ŕ (g:=λ e↦∫⁻ w,Φ (d,e) w ∂(𝒳 p)) λ e↦by dsimp;rw[𝒾,← ὡ];exact (ὺ _).trans (ŕ λ w↦by simp[Φ,ὡ])).trans ?_
 rw[← Ἕ (λ i↦∫⁻ w,Φ i w ∂(𝒳 p)) (𝖑 (ὓ k)),Ὣ (𝖑 k)]
 exact (ŕ λ w↦by rw[Ἕ (λ i↦Φ i w) (𝖑 (k.comp ((𝖕 ķ) Ó)))];exact l w.1 w.2).trans (𝔶 D P Q R O M.b L K J)
set_option maxHeartbeats 1200000 in
lemma VB {p:W} (V:1 ≤ p) {N:ℕ} (hU:𝓖 N) (P Q:Õ W) [é P] [é Q] (hP:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤):∫⁻ T,∫⁻ D,Â |𝒾 p P Q (𝔚 N) T D| ∂(𝓋 (𝒦 N) P Q) ∂(𝓋 (𝒦 N) P Q) ≤ Â (8*2^p*(𝒰 p P+𝒰 p Q)*ä N):=by
 let h:=𝒦 N;let h9:=𝓋 h P Q;have hh:0 < h:=ű (by norm_num) hU.b;have hf:(0:W) < h:=by exact_mod_cast hh
 refine (ŕ (g:=λ _↦Â (4*2^p*(𝒰 p P+𝒰 p Q)/Ã (h:W))) λ T↦?_).trans (by rw[Ϻ,ϝ,ĸ];exact Ļ (by have:=Ñ hU.n (Ô (Ô (by norm_num:(0:W) ≤ 4) (ê ĭ p)) (ŵ (𝓓 p P) (𝓓 p Q)));simp only[ð] at this ⊢;linarith))
 let L:=T.1;let K:=T.2;let A:=𝓍 L K;have hA:0 < A:=𝔫 L K
 let e:W → W → Prop:=λ s t↦𝒱 (𝒪 s L) (𝒪 t K) ∧ 𝓌 N (𝒩 P s) (𝒩 Q t) (𝒪 s L) (𝒪 t K) ∧ 𝓼 N (𝒪 s L) (𝒪 t K)
 have q:∀ s t,e s t → 𝒩 Q t < 𝒩 P s:=λ s t ⟨_,hgood,hlin⟩↦by
  have k7:=(𝕠 hU.a (𝒵 P s) (𝓉 P s) (𝒵 Q t) (𝓉 Q t) hgood).1
  have:0 < 𝒽 N (𝒬 (𝒪 s L)) (𝒬 (𝒪 t K)):=by unfold 𝒽;have:0 < 8000*𝒯 N/(h:W):=Κ (by linarith[hU.c]) hf;linarith[Č (𝓀 (𝒬 (𝒪 s L)) (𝒬 (𝒪 t K))*𝒯 N/(h:W))]
  unfold 𝓼 at hlin;linarith[(ħ.mp k7).2]
 have n:Ũ {w:W×W | e w.1 w.2}:=by
  have k8:=𝔜 (λ ps qt 𝖏 𝖎 _ _↦if 𝒱 𝖏 𝖎 ∧ 𝓌 N ps qt 𝖏 𝖎 ∧ 𝓼 N 𝖏 𝖎 then (1:W) else 0) λ 𝖏 𝖎 _ _↦𝒸 (P:=𝒱 𝖏 𝖎 ∧ 𝓼 N 𝖏 𝖎) (𝔍 N 𝖏 𝖎) Ó λ _↦by simp;tauto
  rw[show {w:W×W | e w.1 w.2}=(λ w:W×W↦if e w.1 w.2 then (1:W) else 0) ⁻¹' {1} by ext w;simp[e]]
  exact (k8.comp ((𝒹 P Q).comp ((𝖕 (Ó (a:=(T,T)))) ķ))) (έ 1)
 let G:=𝒲 P (1/2);let E:=𝒲 Q (1/2);let d:W → W → W:=λ a x↦if a ≤ x then 1 else 0
 let B:(W×W → W) → W → W → W:=λ c m r↦∫ w,(if e w.1 w.2 then d r (c w)-d m (c w) else 0) ∂(𝒳 p)
 let 𝖍:=B ý G;let 𝖌:=B Ă E
 have hI:∀ (f:W×W → W),ß f → (∀ w,e w.1 w.2 → |f w| ≤ 1) → ώ (λ w↦if e w.1 w.2 then f w else 0) (𝒳 p):=λ f hf hb↦
  (𝓡 V (a:=-A) (b:=A) (C:=1) (ō n hf Ó) (λ w↦by split_ifs with h <;> [exact hb w h;simp]) (λ w U↦Ċ λ h↦by have:=𝔦 L K w.1 w.2 h.1;rcases U with h | h <;> linarith)).1
 have h4:∀ (c:W×W → W) (_hc:ß c) (m r a b:W),(∀ s t,e s t → d r (c (s,t))≠d m (c (s,t)) → a ≤ s ∧ t < b) → |B c m r| ≤ (ᾂ (b-a) 0)^p:=λ c k m r a b jm↦
  (𝓡 V (a:=a) (b:=b) (C:=1) (F:=λ w↦if e w.1 w.2 then d r (c w)-d m (c w) else 0) (ō n ((ō (ἓ Ó k) Ó Ó).sub (ō (ἓ Ó k) Ó Ó)) Ó) (λ w↦by dsimp[d];split_ifs <;> norm_num) (λ w U↦by
   by_cases he:e w.1 w.2
   · by_cases ho:d r (c w)=d m (c w)
     · rw[Ĕ he,ho,ł]
     · exfalso;have:=jm w.1 w.2 he ho;rcases U with h | h <;> linarith
   · exact Ċ he)).2.trans_eq (İ _)
 have h5:∀ (c:W×W → W) (k:ß c) m r,|B c m r| ≤ (2*A)^p:=λ c k m r↦by
  have:=h4 c k m r (-A) A (λ s t hA _↦𝔦 L K s t hA.1);rwa[show ᾂ (A - -A) 0=2*A by rw[show A - -A=2*A by ring,ἕ (by linarith)]] at this
 have jn:∀ (c:W×W → W),ß c → ∀ m,ß (B c m):=λ c k m↦ὂ (ὦ (ō (n.preimage Ü) ((ō (ἓ â (k.comp Ü)) Ó Ó).sub (ō (ἓ Ó (k.comp Ü)) Ó Ó)) Ó).stronglyMeasurable)
 have kc:∀ (μ:Õ W) [é μ] (c:W×W → W),ß c → ∀ m,∫ r,B c m r ∂μ=∫ w,(if e w.1 w.2 then 𝒩 μ (c w)-d m (c w) else 0) ∂(𝒳 p):=λ μ _ c k m↦by
  let S:Į (W×W):={w | -A ≤ w.1 ∧ w.2 < A};have hS:Ũ S:=(𝖛 (ἓ Ó â)) (Ἠ Ü Ó)
  have hSμ:𝒳 p S=Â ((2*A)^p):=by rw[𝓟 V,show A - -A=2*A by ring,ἕ (by linarith)]
  have j4:ώ (λ rw:W×(W×W)↦S.indicator (λ _↦(1:W)) rw.2) (μ.prod (𝒳 p)):=by simpa using (Ὄ (1:W):ώ _ μ).mul_prod ((Ἆ (hs:=by rw[hSμ];exact ἑ.ne)).integrable_indicator hS)
  have he:ώ (λ rw:W×(W×W)↦if e rw.2.1 rw.2.2 then d rw.1 (c rw.2)-d m (c rw.2) else 0) (μ.prod (𝒳 p)):=j4.mono' (𝖒 (ō (n.preimage Ü) ((ō (ἓ â (k.comp Ü)) Ó Ó).sub (ō (ἓ Ó (k.comp Ü)) Ó Ó)) Ó)) (ἐ λ rw↦by
   rw[Ζ];by_cases U:rw.2∈S
   · rw[ϋ U];dsimp[d];split_ifs <;> norm_num
   · rw[ϊ U,Ċ (λ h↦U (𝔦 L K rw.2.1 rw.2.2 h.1)),Ŷ])
  rw[ὴ he];refine ὠ (ἐ λ w↦?_);by_cases j8:e w.1 w.2
  · simp only[Ĕ j8];rw[ὁ (ἧ (f:=λ r↦d r (c w)) (𝖒 (ō (ἓ ķ Ó) Ó Ó)) 1 (ἐ λ r↦by rw[Ζ];simp only[d];split_ifs <;> norm_num)) (Ὄ _),show ∫ r,d r (c w) ∂μ=𝒩 μ (c w) by rw[show (λ r:W↦d r (c w))=(ᾄ (c w)).indicator (λ _↦(1:W)) by ext r;simp[d,ᾀ],Ὥ ἱ,ὗ,Ι,ĸ,ἶ,𝒩],ῦ,ὒ,ϥ]
  · simp[j8]
 have j0:∀ (μ:Õ W) [é μ] (c:W×W → W),ß c → ∀ (m:W) (z:𝓇 h),(h:W)⁻¹*∑ i:Ç h,(B c m (z i)-∫ r,B c m r ∂μ)=∫ w,(if e w.1 w.2 then 𝒬 (𝒪 (c w) z)-𝒩 μ (c w) else 0) ∂(𝒳 p):=λ μ _ c k m z↦by
  have h3:∀ r:W,ώ (λ w:W×W↦if e w.1 w.2 then d r (c w)-d m (c w) else 0) (𝒳 p):=λ r↦hI _ ((ō (ἓ Ó k) Ó Ó).sub (ō (ἓ Ó k) Ó Ó)) λ _ _↦by dsimp[d];split_ifs <;> norm_num
  have h6:=hI (λ w↦𝒩 μ (c w)-d m (c w)) (((𝓚 μ).comp k).sub (ō (ἓ Ó k) Ó Ó)) λ w _↦by have:=𝒵 μ (c w);have:=𝓉 μ (c w);dsimp[d];split_ifs <;> rw[ħ] <;> constructor <;> linarith
  rw[kc μ c k m]
  simp_rw[λ i↦show B c m (z i)-(∫ w,if e w.1 w.2 then 𝒩 μ (c w)-d m (c w) else 0 ∂(𝒳 p))=∫ w,if e w.1 w.2 then d (z i) (c w)-𝒩 μ (c w) else 0 ∂(𝒳 p) by rw[← ὁ (h3 (z i)) h6];exact ὠ (ἐ λ w↦by dsimp;split_ifs <;> ring)]
  rw[← ὣ _ λ i _↦((h3 (z i)).sub h6).congr (ἐ λ w↦by simp only[ℯ];split_ifs <;> ring),← Ἶ]
  refine ὠ (ἐ λ w↦?_);by_cases j8:e w.1 w.2
  · simp only[Ĕ j8,d,Β,ώ,ζ,η,ϙ,𝒬,𝒪,ὖ];field_simp[hf.ne']
  · simp[j8]
 have jt:∀ D:𝒿 h,𝒾 p P Q (𝔚 N) T D=((h:W)⁻¹*∑ i:Ç h,(𝖍 (D.1 i)-∫ r,𝖍 r ∂P))-((h:W)⁻¹*∑ j:Ç h,(𝖌 (D.2 j)-∫ r,𝖌 r ∂Q)):=λ D↦by
  have h7:∀ (μ:Õ W) [é μ] (c:W×W → W),ß c → ∀ z:𝓇 h,ώ (λ w↦if e w.1 w.2 then 𝒬 (𝒪 (c w) z)-𝒩 μ (c w) else 0) (𝒳 p):=λ μ _ c k z↦
   hI _ (((Ὦ (λ a:𝒢 h↦𝒬 a)).comp (𝓪.comp ((𝖕 (Ó (a:=z))) k))).sub ((𝓚 μ).comp k)) λ w _↦by have:=𝓜 (𝒪 (c w) z);have:=𝓑 (𝒪 (c w) z);have:=𝒵 μ (c w);have:=𝓉 μ (c w);rw[ħ];constructor <;> linarith
  rw[j0 P ý â G D.1,j0 Q Ă Ü E D.2,← ὁ (h7 P ý â D.1) (h7 Q Ă Ü D.2)]
  refine ὠ (ἐ λ w↦?_);unfold 𝔚;dsimp;by_cases 𝖐:e w.1 w.2 <;> [rw[Ĕ 𝖐,Ĕ 𝖐];rw[Ċ 𝖐,Ċ 𝖐]] <;> [rw[Ĕ (show 𝒱 _ _ ∧ _ from 𝖐)];rw[Ċ (show ¬(𝒱 _ _ ∧ _) from 𝖐)]] <;> ring
 let J:W → W:=λ u↦2^(2*p)*(|𝒲 P u|^(2*p)+|𝒲 Q u|^(2*p)+|G|^(2*p)+|E|^(2*p))
 have hi:∀ {v u:W},|v| ≤ (if u < 1/2 then (|E|+|𝒲 P u|)^p else (|𝒲 Q u|+|G|)^p) → v^2 ≤ J u:=λ {v u} hv↦by
  have hn:∀ (a b:W),0 ≤ a → 0 ≤ b → ((a+b)^p)^2 ≤ 2^(2*p)*(a^(2*p)+b^(2*p)):=λ a b ha hb↦by
   rw[← ź ((a+b)^p) 2,← Ņ (by linarith),show p*(2:ℕ)=2*p by ring]
   refine (Ŵ (by linarith) (by linarith[ἲ a b,ἒ a b]:a+b ≤ 2*ᾂ a b) (by linarith)).trans ?_
   rw[Υ ĭ (ὥ ha)];exact Ñ ((ἔ a b).elim (λ Y↦by rw[Ἑ Y];linarith[ê ha (2*p)]) (λ Y↦by rw[ἕ Y];linarith[ê hb (2*p)])) (ê ĭ _)
  rw[← ų v];split_ifs at hv
  . have:=Ĥ (Α (ë _) hv 2) (hn |E| |𝒲 P u| (ë _) (ë _));dsimp[J];nlinarith[ê ĭ (2*p),ê (ë (𝒲 Q u)) (2*p),ê (ë G) (2*p)]
  . have:=Ĥ (Α (ë _) hv 2) (hn |𝒲 Q u| |G| (ë _) (ë _));dsimp[J];nlinarith[ê ĭ (2*p),ê (ë (𝒲 P u)) (2*p),ê (ë E) (2*p)]
 have h8:∀ {x y z:W},x ≤ y → d x z≠d y z → x ≤ z ∧ ¬(y ≤ z):=λ {x y z} q5 o↦by dsimp[d] at o;by_cases hx:x ≤ z <;> by_cases hy:y ≤ z <;> simp[hx,hy] at o ⊢;exact Ō (q5.trans hy) hx
 have R:∀ a b:W,(ᾂ (b-a) 0)^p ≤ (|b|+|a|)^p:=λ a b↦Ŵ (ἒ _ _) (ἢ (Ĥ (Η _) (ş _ _)) (by positivity)) (by linarith)
 have O:∀ {s t u:W},e s t → u∈ᾇ (0:W) 1 → 𝒲 Q u ≤ t → 𝒲 P u ≤ s:=λ {s t u} l M hge↦(𝔊 P M s).mpr (Ŋ (Ἣ ((𝔊 Q M t).mp hge) (q s t l)))
 have H:(1/2:W)∈ᾇ (0:W) 1:=⟨by norm_num,by norm_num⟩
 have je:∀ u∈ᾇ (0:W) 1,(𝖍 (𝒲 P u))^2 ≤ J u:=λ u M↦hi <| by
  split_ifs with hl
  . exact Ĥ (h4 ý â G (𝒲 P u) (𝒲 P u) E λ s t l o↦let ⟨h1,h2⟩:=h8 (𝔱 P M H hl.le) o;⟨h1,by by_contra hge;exact h2 (O l H (ř.mp hge))⟩) (R _ _)
  . exact Ĥ (h4 ý â G (𝒲 P u) G (𝒲 Q u) λ s t l o↦let ⟨h1,h2⟩:=h8 (𝔱 P H M (ř.mp hl)) (Ě o);⟨h1,by by_contra hge;exact h2 (O l M (ř.mp hge))⟩) (R _ _)
 have jg:∀ u∈ᾇ (0:W) 1,(𝖌 (𝒲 Q u))^2 ≤ J u:=λ u M↦hi <| by
  split_ifs with hl
  . exact Ĥ (h4 Ă Ü E (𝒲 Q u) (𝒲 P u) E λ s t l o↦let ⟨h1,h2⟩:=h8 (𝔱 Q M H hl.le) o;⟨O l M h1,Ę h2⟩) (R _ _)
  . exact Ĥ (h4 Ă Ü E (𝒲 Q u) G (𝒲 Q u) λ s t l o↦let ⟨h1,h2⟩:=h8 (𝔱 Q H M (ř.mp hl)) (Ě o);⟨O l H h1,Ę h2⟩) (R _ _)
 obtain⟨kf,q6⟩:=𝕓 V P hP;obtain⟨kg,q7⟩:=𝕓 V Q hQ
 have ju:ὼ J (ᾇ (0:W) 1):=(((kf.add kg).add (Ἆ (hs:=ὔ.ne))).add (Ἆ (hs:=ὔ.ne))).const_mul _
 have jv:∫ u in ᾇ (0:W) 1,J u ≤ 3*2^(2*p)*(𝒰 p P^2+𝒰 p Q^2):=by
  dsimp[J];rw[Ἶ,show (∫ u in ᾇ (0:W) 1,|𝒲 P u|^(2*p)+|𝒲 Q u|^(2*p)+|G|^(2*p)+|E|^(2*p))=(∫ u in ᾇ (0:W) 1,|𝒲 P u|^(2*p))+(∫ u in ᾇ (0:W) 1,|𝒲 Q u|^(2*p))+(∫ _ in ᾇ (0:W) 1,|G|^(2*p))+(∫ _ in ᾇ (0:W) 1,|E|^(2*p)) from (ἰ ((kf.add kg).add (Ἆ (hs:=ὔ.ne))) (Ἆ (hs:=ὔ.ne))).trans (ã (·+_) ((ἰ (kf.add kg) (Ἆ (hs:=ὔ.ne))).trans (ã (·+_) (ἰ kf kg)))),q6,q7,ὗ,ὗ,Ι,Ι,ἶ,ὃ,ſ,Ϛ Ἒ,İ,İ]
  nlinarith[XG V P hP,XG V Q hQ,ê ĭ (2*p)]
 have jq:∀ (μ:Õ W) [é μ] (g:W → W),ß g → (∀ r,|g r| ≤ (2*A)^p) → (∀ u∈ᾇ (0:W) 1,(g (𝒲 μ u))^2 ≤ J u) → ∫ r,(g r)^2 ∂μ ≤ 3*2^(2*p)*(𝒰 p P^2+𝒰 p Q^2):=λ μ _ g hgm k7 hgq↦by
  rw[show ∫ r,(g r)^2 ∂μ=∫ u in ᾇ (0:W) 1,(g (𝒲 μ u))^2 by symm;rw[← Ὸ (𝖑 (𝓶 μ)) (𝖒 ((𝖔 hgm) 2)),𝕏 μ]]
  exact Ĥ (Ὢ (ἧ (𝖒 ((𝖔 (hgm.comp (𝓶 μ))) 2)) (((2*A)^p)^2) (ἐ λ u↦by rw[Ζ,ģ (ĵ _),← ų];exact Α (ë _) (k7 _) 2)) ju Ὗ hgq) jv
 have jh:=jn ý â G;have ji:=jn Ă Ü E
 have j1:Ã (3*2^(2*p)*(𝒰 p P^2+𝒰 p Q^2)/(h:W)) ≤ 2*2^p*(𝒰 p P+𝒰 p Q)/Ã (h:W):=by
  rw[υ (by positivity)];refine ς (Ĥ (ľ ?_) (ó (Ų (Ô (Ô ĭ (ê ĭ _)) (ŵ (𝓓 p P) (𝓓 p Q)))))) (Č _)
  rw[ĥ,ĥ,← ź ((2:W)^p) 2,← Ņ ĭ,show p*((2:ℕ):W)=2*p by push_cast;ring]
  have:=Ñ (by nlinarith[𝓓 p P,𝓓 p Q]:3*(𝒰 p P^2+𝒰 p Q^2) ≤ 4*(𝒰 p P+𝒰 p Q)^2) (ê ĭ (2*p));linarith
 have hmk:∀ (g:W → W),ß g → ∀ (μ:Õ W) (c:𝒿 h → 𝓇 h),ß c → ß (λ D:𝒿 h↦Â |((h:W)⁻¹*∑ i:Ç h,(g (c D i)-∫ r,g r ∂μ))|):=λ g J μ c k↦𝖓 (Á.comp (Ó.mul (ϰ _ λ i _↦(J.comp ((ἴ i).comp k)).sub Ó)))
 have kq:=hmk 𝖍 jh P ý â;have q4:=hmk 𝖌 ji Q Ă Ü
 have j2:0 ≤ 2*2^p*(𝒰 p P+𝒰 p Q)/Ã (h:W):=by positivity[ê ĭ p,𝓓 p P,𝓓 p Q]
 refine (ŕ (g:=λ D↦Â |((h:W)⁻¹*∑ i:Ç h,(𝖍 (D.1 i)-∫ r,𝖍 r ∂P))|+Â |((h:W)⁻¹*∑ j:Ç h,(𝖌 (D.2 j)-∫ r,𝖌 r ∂Q))|) λ D↦by dsimp;rw[jt D,← ŀ (ë _) (ë _)];exact Ļ (ş _ _)).trans ?_
 rw[ύ kq];dsimp[h9];rw[Ἕ _ (𝖑 kq),Ἕ _ (𝖑 q4)];simp only[Ϻ,ϝ,ĸ]
 exact (𝖚 ((ŗ (YP hh P jh (ê (by linarith) _) (h5 ý â G)) (YP hh Q ji (ê (by linarith) _) (h5 Ă Ü E))).trans (ŗ (Ļ (Ĥ (ľ (ς (jq P 𝖍 jh (h5 ý â G) je) hf.le)) j1)) (Ļ (Ĥ (ľ (ς (jq Q 𝖌 ji (h5 Ă Ü E) jg) hf.le)) j1))))) (by rw[← ŀ j2 j2];congr 1;ring)
lemma VC {p:W} (f:1 ≤ p) {N:ℕ} (o:𝓖 N) (P Q:Õ W) [é P] [é Q] (i:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (h:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤):∫⁻ j,∫⁻ k,Â |𝒾 p P Q (𝔘 N) j k| ∂(𝓋 (𝒦 N) P Q) ∂(𝓋 (𝒦 N) P Q) ≤ Â (16*(1+(p-1)*2^p)*(𝒰 p P+𝒰 p Q)*ä N):=by
 have s:∀ b a:W,0 ≤ b → b ≤ 1 → 0 ≤ a → a ≤ 1 → ∑ d:𝒢 (𝒦 N),∑ c:𝒢 (𝒦 N),𝒥 b d*𝒥 a c*(∑ a2:𝒢 (𝒦 N),∑ b2:𝒢 (𝒦 N),𝒥 b a2*𝒥 a b2*|𝔘 N b a d c a2 b2|) ≤ Ê (𝓊 (𝒦 N) 4 0 0 b) (𝓊 (𝒦 N) 4 0 0 (1-a)):=λ b a g q m l↦by
  have:=WA o g q m l;unfold 𝓊;simp only[ū,ť]
  refine (ó (Û rfl λ d _↦Û rfl λ c _↦by by_cases e:𝒱 d c <;> simp[𝔘,e])).trans (Ĥ this (Ἅ (Ñ (ἤ _ _) (by norm_num)) (Ñ (ἠ _ _) (by norm_num))))
 refine (𝔰 f o P Q i h (𝔘 N) (XV N) (by norm_num) Ĺ Ĺ s).trans (Ļ ?_)
 have g:0 < p:=by linarith
 have z:0 ≤ 1+(p-1)*2^p:=by nlinarith[ê ĭ p]
 have n:p*(1+(p-1)*2^p)*(4*(2/(p*Ã (𝒦 N:W)))+0*(2*Ã (Ì (𝒦 N:W)))+0*(4*Ã (𝒦 N:W)/p)) ≤ 16*(1+(p-1)*2^p)*ä N:=by
  rw[show p*(1+(p-1)*2^p)*(4*(2/(p*Ã (𝒦 N:W)))+0*(2*Ã (Ì (𝒦 N:W)))+0*(4*Ã (𝒦 N:W)/p))=8*(1+(p-1)*2^p)*(1/Ã (𝒦 N:W)) by field_simp[g.ne'];ring]
  linarith[Ñ o.n (Ô (by norm_num:(0:W) ≤ 8) z)]
 have:=ě n (ŵ (𝓓 p P) (𝓓 p Q));linarith
lemma Vq {p:W} (r:1 ≤ p) {N:ℕ} (k:𝓖 N) (P Q:Õ W) [é P] [é Q] (A:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (z:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤):∫⁻ s,∫⁻ z2,Â |𝒾 p P Q (λ f b n m _ _↦𝔂 N f b n m) s z2| ∂(𝓋 (𝒦 N) P Q) ∂(𝓋 (𝒦 N) P Q) ≤ Â (28200000*p*(1+(p-1)*2^p)*(𝒰 p P+𝒰 p Q)*ä N):=by
 let h:=𝒦 N;have i:(0:W) < h:=𝓝 k.a;have v:0 ≤ 𝒯 N:=by linarith[k.c]
 have B:(1:W) ≤ 𝓘 N:=by exact_mod_cast k.e
 let o:W:=138000*𝒯 N/(2*(𝓘 N:W)+1);let q:W:=3000*Ã (𝒯 N/(h:W))/(2*(𝓘 N:W)+1)
 have s:∀ f b:W,0 ≤ f → f ≤ 1 → 0 ≤ b → b ≤ 1 → ∑ n:𝒢 h,∑ m:𝒢 h,𝒥 f n*𝒥 b m*(∑ a2:𝒢 h,∑ b2:𝒢 h,𝒥 f a2*𝒥 b b2*|𝔂 N f b n m|) ≤ Ê (𝓊 h o q 0 f) (𝓊 h o q 0 (1-b)):=λ f b g F E D↦by
  convert W5 k g F E D using 1;refine Û rfl λ n _↦Û rfl λ m _↦by rw[𝔟];by_cases w:𝒱 n m ∧ 𝓌 N f b n m ∧ 𝓎 N n m <;> simp[𝔂,𝔒,w]
 refine (𝔰 r k P Q A z (λ f b n m _ _↦𝔂 N f b n m) (λ n m _ _↦𝕳 N n m) (by positivity) (by positivity) Ĺ s).trans (Ļ ?_)
 have g:0 < p:=by linarith
 have l:(0:W) < 2*(𝓘 N:W)+1:=by linarith
 have G:0 ≤ 1+(p-1)*2^p:=by nlinarith[ê ĭ p]
 have d:𝒯 N/Ã (h:W) ≤ Ã (𝒯 N/(h:W))*Ã (Ì (h:W)):=by
  rw[υ v,← mul_div_right_comm];exact ς ((ό v).symm.trans_le (Ñ (ľ k.d) (Č _))) (Č _)
 have u:o*(2/(p*Ã (h:W))) ≤ 27600000*ä N:=by
  rw[show o*(2/(p*Ã (h:W)))=(276000/p)*((𝒯 N/Ã (h:W))/(2*(𝓘 N:W)+1)) by simp only[o];field_simp[g.ne',l.ne',(ő.mpr i).ne'];ring]
  exact (Ū (Ῑ (by norm_num) r) (ς d l.le) (by positivity) (by norm_num)).trans (by linarith[Ñ k.j (by norm_num:(0:W) ≤ 276000)])
 have t:q*(2*Ã (Ì (h:W))) ≤ 600000*ä N:=by have:=Ñ k.j (by norm_num:(0:W) ≤ 6000);simp only[q];ring_nf at this ⊢;linarith
 have:=ě (Ñ (by linarith:o*(2/(p*Ã (h:W)))+q*(2*Ã (Ì (h:W)))+0*(4*Ã (h:W)/p) ≤ 28200000*ä N) (Ô g.le G)) (ŵ (𝓓 p P) (𝓓 p Q));linarith
lemma VD {p:W} (q:1 ≤ p) {N:ℕ} (k:𝓖 N) (P Q:Õ W) [é P] [é Q] (K:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (J:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤):∫⁻ z1,∫⁻ z2,Â |𝒾 p P Q (𝔉 N) z1 z2| ∂(𝓋 (𝒦 N) P Q) ∂(𝓋 (𝒦 N) P Q) ≤ Â (37000000000000*p*(1+(p-1)*2^p)*(𝒰 p P+𝒰 p Q)*ä N):=by
 let h:=𝒦 N;have c:(0:W) < h:=𝓝 k.a;have e:0 < Ì (N:W):=by linarith[k.g]
 have M:1 ≤ 𝒯 N:=by linarith[k.c]
 have t:1 ≤ Ì (h:W):=Ĥ M k.d
 let s:W:=8010;let v:W:=25*(10:W)^6*(Ì (N:W))^(-12:W)*Ã (Ì (h:W)/(h:W))+920*(Ì (N:W))^(-5:W)*Ã (𝒯 N/(h:W));let z:W:=45*(10:W)^11/(h:W)
 have u:∀ f b:W,0 ≤ f → f ≤ 1 → 0 ≤ b → b ≤ 1 → ∑ o:𝒢 h,∑ j:𝒢 h,𝒥 f o*𝒥 b j*(∑ a2:𝒢 h,∑ b2:𝒢 h,𝒥 f a2*𝒥 b b2*|𝔉 N f b o j a2 b2|) ≤ Ê (𝓊 h s v z f) (𝓊 h s v z (1-b)):=λ f b i F E D↦by
  convert WB k i F E D using 1;refine Û rfl λ o _↦Û rfl λ j _↦by by_cases r:𝒱 o j ∧ ¬𝓌 N f b o j <;> [simp only[𝔉,Ĕ r];simp[𝔉,Ċ r]];rfl
 refine (𝔰 q k P Q K J (𝔉 N) (𝕴 N) (by norm_num) (by positivity) (by positivity) u).trans (Ļ ?_)
 have i:0 < p:=by linarith
 have L:0 ≤ 1+(p-1)*2^p:=by nlinarith[ê ĭ p]
 have B:s*(2/(p*Ã (h:W))) ≤ 32040*ä N:=by
  rw[show s*(2/(p*Ã (h:W)))=(16020/p)*(1/Ã (h:W)) by simp only[s];field_simp[i.ne',(ő.mpr c).ne'];ring]
  exact (𝖚 (Ū (Ῑ (by norm_num) q) k.n (by positivity) (by norm_num))) (by ring)
 have A:v*(2*Ã (Ì (h:W))) ≤ 50002000*ä N:=by
  have H:5*(10:W)^7*(Ì (N:W))^(-12:W)*(Ã (Ì (h:W)/(h:W))*Ã (Ì (h:W))) ≤ 5*(10:W)^7*ä N:=by
   rw[υ (by linarith),ἁ,ό (by linarith)]
   exact ((𝖚 (Ñ (ς (by nlinarith:Ì (h:W) ≤ (Ì (h:W))^2) (Č (h:W))) (Ô (by positivity:(0:W) ≤ 5*(10:W)^7) (ê e.le (-12:W))))) (by dsimp[h];ring)).trans (Ñ k.l (by positivity))
  have G:1840*(Ì (N:W))^(-5:W)*(Ã (𝒯 N/(h:W))*Ã (Ì (h:W))) ≤ 1840*ä N:=by
   have l:Ã (𝒯 N/(h:W))*Ã (Ì (h:W)) ≤ 𝒯 N*Ã (Ì (h:W))/Ã (h:W):=by rw[υ (by linarith),ἁ];exact ς (ě (by nlinarith[Ĩ (show 0 ≤ 𝒯 N by linarith),Č (𝒯 N)]) (Č _)) (Č _)
   exact ((𝖚 (Ñ l (Ô (by norm_num:(0:W) ≤ 1840) (ê e.le (-5:W))))) (by ring)).trans (Ñ k.m (by norm_num))
  have O:0 ≤ ä N:=Č _;simp only[v];ring_nf at H G ⊢;linarith
 have w:z*(4*Ã (h:W)/p) ≤ 36*(10:W)^12*ä N:=by
  rw[show z*(4*Ã (h:W)/p)=(18*(10:W)^12/p)*(1/Ã (h:W)) by simp only[z];have:=ό c.le;field_simp[i.ne',c.ne',(ő.mpr c).ne'];linarith]
  exact (𝖚 (Ū (Ῑ (by norm_num) q) k.n (by positivity) (by norm_num))) (by ring)
 have:=ě (Ñ (by linarith[show (0:W) ≤ ä N from Č _]:s*(2/(p*Ã (h:W)))+v*(2*Ã (Ì (h:W)))+z*(4*Ã (h:W)/p) ≤ 37000000000000*ä N) (Ô i.le L)) (ŵ (𝓓 p P) (𝓓 p Q));linarith
lemma ZB:ß (λ a:W×W↦𝓅 (𝓂 a.1 a.2)):=by
 rw[show (λ a:W×W↦𝓅 (𝓂 a.1 a.2))=λ a↦if 0 < a.1*(1-a.1) ∧ 0 < a.2*(1-a.2) then (Ê a.1 a.2-a.1*a.2)/Ã (a.1*(1-a.1)*(a.2*(1-a.2))) else 0 by ext ⟨p1,p2⟩;unfold 𝓅;rw[𝔙,𝓿];rfl]
 have c:ß (λ a:W×W↦a.1*(1-a.1)):=â.mul (Ó.sub â);have d:ß (λ a:W×W↦a.2*(1-a.2)):=Ü.mul (Ó.sub Ü)
 exact ō ((𝖛 (Ἠ Ó c)) (Ἠ Ó d)) (((â.min Ü).sub (â.mul Ü)).div (À.comp (c.mul d))) Ó
lemma 𝕜 (u v:W):|𝓅 (𝓂 u v)|=|𝓅 (𝓂 v u)|:=by
 unfold 𝓅;rw[𝔙,𝓿,𝔙,𝓿];by_cases c:0 < u*(1-u) ∧ 0 < v*(1-v)
 . rw[Ĕ c,Ĕ ⟨c.2,c.1⟩];congr 1;simp only[𝓂];rw[min_comm,ŋ u v,ŋ (u*(1-u))]
 . rw[Ċ c,Ċ λ d↦c ⟨d.2,d.1⟩]
lemma 𝕔 {d:Type*} [ϔ d] (μ:Õ d) [SFinite μ] {r:d → d → Prop} [∀ x y,Decidable (r x y)] (j:Ũ {p:d×d | r p.1 p.2}) (g:∀ x y,r x y ∨ r y x) {G:d → d → Z} (l:ß (ἣ G)) (e:∀ x y,G x y=G y x):(∫⁻ x,∫⁻ y,G x y ∂μ ∂μ) ≤ (∫⁻ x,∫⁻ y,(if r x y then G x y else 0) ∂μ ∂μ)+(∫⁻ x,∫⁻ y,(if r x y then G x y else 0) ∂μ ∂μ):=by
 have n:ß (λ i:d×d↦if r i.1 i.2 then G i.1 i.2 else 0):=ō j l Ó
 have q:ß (λ i:d×d↦if r i.2 i.1 then G i.1 i.2 else 0):=ō (j.preimage Ρ) l Ó
 have c:(∫⁻ x,∫⁻ y,G x y ∂μ ∂μ) ≤ (∫⁻ x,∫⁻ y,(if r x y then G x y else 0) ∂μ ∂μ)+(∫⁻ x,∫⁻ y,(if r y x then G x y else 0) ∂μ ∂μ):=by
  rw[← ύ (ὓ n)];refine ŕ λ x↦?_;rw[← ύ (show ß (λ y↦if r x y then G x y else 0) from n.comp ((𝖕 (Ó (a:=x))) ķ))];exact ŕ λ y↦(g x y).elim (λ h↦by rw[Ĕ h];exact le_self_add) (λ h↦by rw[Ĕ h];exact le_add_self)
 have b:(∫⁻ x,∫⁻ y,(if r y x then G x y else 0) ∂μ ∂μ)=∫⁻ x,∫⁻ y,(if r x y then G x y else 0) ∂μ ∂μ:=(Ὣ (f:=λ x y↦if r y x then G x y else 0) (𝖑 q)).trans (Ŧ λ x↦Ŧ λ y↦by rw[e y x])
 rwa[b] at c
lemma 𝖀 {N:ℕ} (P Q:Õ W) [é P] [é Q] (R:(𝒿 (𝒦 N)) → W → W → Prop) [∀ c s t,Decidable (R c s t)] (F:(𝒢 (𝒦 N)) → (𝒢 (𝒦 N)) → W) (i:∀ a b,0 ≤ F a b) (k:∀ a b,F a b ≤ 1) (l:∀ c s t,R c s t → F (𝒪 s c.1) (𝒪 t c.2)=1) (n o d e:W):(∫⁻ c,(if R c n o ∧ R c d e then (1:Z) else 0) ∂(𝓋 (𝒦 N) P Q)) ≤ Â (∑ a1:𝒢 (𝒦 N),∑ b1:𝒢 (𝒦 N),𝒥 (𝒩 P d) a1*𝒥 (𝒩 Q e) b1*F a1 b1):=by
 have g:ώ (λ c:𝒿 (𝒦 N)↦F (𝒪 d c.1) (𝒪 e c.2)) (𝓋 (𝒦 N) P Q):=ἧ (𝖒 (YQ d e F)) 1 (ἐ λ _↦by rw[Ζ,ģ (i _ _)];exact k _ _)
 refine (𝖚 (ŕ (g:=λ c↦Â (F (𝒪 d c.1) (𝒪 e c.2))) λ c↦by
  dsimp;by_cases q:R c n o ∧ R c d e
  · rw[Ĕ q,l c d e q.2,Ą]
  · rw[Ċ q];exact ἡ)) ?_
 rw[← ί g (ἐ λ _↦i _ _),𝔏 P Q d e F];rfl
lemma 𝕨 {N:ℕ} (P Q:Õ W) [é P] [é Q] (c:W → Prop) (k:Ũ {q:W | c q}):
 let R:(𝒿 (𝒦 N)) → W → W → Prop:=λ d s t↦𝒱 (𝒪 s d.1) (𝒪 t d.2) ∧ 𝓌 N (𝒩 P s) (𝒩 Q t) (𝒪 s d.1) (𝒪 t d.2) ∧ 𝓎 N (𝒪 s d.1) (𝒪 t d.2) ∧ c (𝒩 Q t)
 ß (λ q:(𝒿 (𝒦 N))×((W×W)×(W×W))↦if R q.1 q.2.1.1 q.2.1.2 ∧ R q.1 q.2.2.1 q.2.2.2 then (1:Z) else 0):=by
 intro R
 have l:=𝔜 (λ f e b a _ _↦if 𝒱 b a ∧ 𝓌 N f e b a ∧ 𝓎 N b a ∧ c e then (1:W) else 0) λ b a _ _↦𝒸 (P:=𝒱 b a ∧ 𝓎 N b a) ((𝖛 (𝔍 N b a)) (k.preimage Ü)) Ó λ _↦by simp;tauto
 have g:ß (λ q:(𝒿 (𝒦 N))×((W×W)×(W×W))↦if R q.1 q.2.1.1 q.2.1.2 then (1:Z) else 0):=by
  rw[show (λ q:(𝒿 (𝒦 N))×((W×W)×(W×W))↦if R q.1 q.2.1.1 q.2.1.2 then (1:Z) else 0)=λ q↦Â (if R q.1 q.2.1.1 q.2.1.2 then (1:W) else 0) by ext q;split_ifs <;> simp]
  exact (𝖓 (l.comp ((𝒹 P Q).comp (((𝖕 â) â).prodMk (â.comp Ü)))))
 rw[show (λ q:(𝒿 (𝒦 N))×((W×W)×(W×W))↦if R q.1 q.2.1.1 q.2.1.2 ∧ R q.1 q.2.2.1 q.2.2.2 then (1:Z) else 0)=λ q↦(if R q.1 q.2.1.1 q.2.1.2 then (1:Z) else 0)*(if R q.1 q.2.2.1 q.2.2.2 then (1:Z) else 0) by ext q;by_cases x:R q.1 q.2.1.1 q.2.1.2 <;> by_cases y:R q.1 q.2.2.1 q.2.2.2 <;> simp[x,y]]
 exact g.mul (g.comp ((𝖕 â) (Ρ.comp Ü)))
set_option maxHeartbeats 1200000 in
lemma X3 {p:W} (hp:1 ≤ p) {N:ℕ} (H:𝓖 N) (P Q:Õ W) [é P] [é Q] (j:W → Prop) (hm:Ũ {q:W | j q}) (d:W → W → W) (hn:ß (ἣ d)) (j1:∀ a b,0 ≤ d a b) (ho:∀ D x r n,0 ≤ D → D ≤ 1 → 0 ≤ x → x ≤ 1 → 𝒱 r n → 𝓌 N D x r n → 𝓎 N r n → j x → 𝒽 N (𝒬 r) (𝒬 n) ≤ d D x):
 let h:=𝒦 N;let K:=𝓘 N;let e:=𝓋 h P Q
 let E:W → W → (𝒢 h) → (𝒢 h) → (𝒢 h) → (𝒢 h) → W:=λ D x r n k l↦if 𝒱 r n ∧ 𝓌 N D x r n ∧ 𝓎 N r n ∧ j x then 𝒷 N r n k l-𝔒 N D x r n else 0
 let R:(𝒿 h) → W → W → Prop:=λ c s t↦𝒱 (𝒪 s c.1) (𝒪 t c.2) ∧ 𝓌 N (𝒩 P s) (𝒩 Q t) (𝒪 s c.1) (𝒪 t c.2) ∧ 𝓎 N (𝒪 s c.1) (𝒪 t c.2) ∧ j (𝒩 Q t)
 let G:(W×W) → (W×W) → Z:=λ f m↦(∫⁻ c,(if R c f.1 f.2 ∧ R c m.1 m.2 then (1:Z) else 0) ∂e)*Â (4*(6:W)^(4*K)*ᾂ |𝓅 (𝓂 (𝒩 P f.1) (𝒩 P m.1))| |𝓅 (𝓂 (𝒩 Q f.2) (𝒩 Q m.2))| *d (𝒩 P f.1) (𝒩 Q f.2)*d (𝒩 P m.1) (𝒩 Q m.2))
 ß (ἣ (𝒾 p P Q E)) ∧ (∀ f m,G f m=G m f) ∧ ß (ἣ G) ∧ (∫⁻ c,∫⁻ i,Â ((𝒾 p P Q E c i)^2) ∂e ∂e ≤ ∫⁻ f,∫⁻ m,G f m ∂(𝒳 p) ∂(𝒳 p)):=by
 intro h K e E R G
 let u:(𝒿 h) → (𝒿 h) → W×W → W:=λ c i w↦E (𝒩 P w.1) (𝒩 Q w.2) (𝒪 w.1 c.1) (𝒪 w.2 c.2) (𝒪 w.1 i.1) (𝒪 w.2 i.2)
 have j2:∀ r n k l,ß (λ y:W×W↦E y.1 y.2 r n k l):=λ r n k l↦𝒸 (P:=𝒱 r n ∧ 𝓎 N r n) ((𝖛 (𝔍 N r n)) (hm.preimage Ü)) (Ó.sub (𝔽 N r n)) λ _↦by simp;tauto
 have z:=𝔜 E j2;have L:=𝓰 p P Q E j2
 let Φ:(W×W)×(W×W) → W:=λ q↦4*(6:W)^(4*K)*ᾂ |𝓅 (𝓂 (𝒩 P q.1.1) (𝒩 P q.2.1))| |𝓅 (𝓂 (𝒩 Q q.1.2) (𝒩 Q q.2.2))| *d (𝒩 P q.1.1) (𝒩 Q q.1.2)*d (𝒩 P q.2.1) (𝒩 Q q.2.2)
 have hoΦ:ß Φ:=by
  have 𝖐:ß (λ q:(W×W)×(W×W)↦𝒩 P q.1.1):=(𝓚 P).comp (â.comp â)
  have 𝖏:ß (λ q:(W×W)×(W×W)↦𝒩 P q.2.1):=(𝓚 P).comp (â.comp Ü)
  have 𝖎:ß (λ q:(W×W)×(W×W)↦𝒩 Q q.1.2):=(𝓚 Q).comp (Ü.comp â)
  have 𝖍:ß (λ q:(W×W)×(W×W)↦𝒩 Q q.2.2):=(𝓚 Q).comp (Ü.comp Ü)
  exact ((Ó.mul ((Á.comp (ZB.comp ((𝖕 𝖐) 𝖏))).max (Á.comp (ZB.comp ((𝖕 𝖎) 𝖍))))).mul (hn.comp ((𝖕 𝖐) 𝖎))).mul (hn.comp ((𝖕 𝖏) 𝖍))
 have J:=𝕨 (N:=N) P Q j hm
 refine⟨L,λ f m↦by dsimp[G];rw[Ŧ λ _↦if_congr Ἤ rfl rfl,𝕜 (𝒩 P f.1),𝕜 (𝒩 Q f.2)];congr 2;ring,(ὰ J).mul (𝖓 hoΦ),?_⟩
 have h3:∀ c i w,|u c i w| ≤ 2:=λ c i w↦by
  dsimp[u,E];split_ifs
  · exact Ĥ (ş _ _) (by linarith[𝔩 H.a (𝒪 w.1 c.1) (𝒪 w.2 c.2) (𝒪 w.1 i.1) (𝒪 w.2 i.2),Xa H.a (𝒵 P w.1) (𝓉 P w.1) (𝒵 Q w.2) (𝓉 Q w.2) (𝒪 w.1 c.1) (𝒪 w.2 c.2)])
  · norm_num
 have o:∀ (c:𝒿 h) (f m:W×W),|∫ i,u c i f*u c i m ∂e| ≤ if R c f.1 f.2 ∧ R c m.1 m.2 then Φ (f,m) else 0:=λ c f m↦by
  by_cases g:R c f.1 f.2 ∧ R c m.1 m.2
  . rw[Ĕ g];let r:=𝒪 f.1 c.1;let n:=𝒪 f.2 c.2;let ha:=𝒪 m.1 c.1;let hb:=𝒪 m.2 c.2
    let V:=𝒷 N r n;let U:=𝒷 N ha hb
    have h4:(∫ i,u c i f*u c i m ∂e)=∫ i,(V (𝒪 f.1 i.1) (𝒪 f.2 i.2)-∫ xy,V (𝒪 f.1 xy.1) (𝒪 f.2 xy.2) ∂e)*(U (𝒪 m.1 i.1) (𝒪 m.2 i.2)-∫ xy,U (𝒪 m.1 xy.1) (𝒪 m.2 xy.2) ∂e) ∂e:=ὠ (ἐ λ i↦by dsimp[u,E];rw[Ĕ g.1,Ĕ g.2,𝔏 P Q f.1 f.2 V,𝔏 P Q m.1 m.2 U];rfl)
    rw[h4]
    have v:∀ (s t:W) (a b:𝒢 h),𝒱 a b → 𝓌 N (𝒩 P s) (𝒩 Q t) a b → 𝓎 N a b → j (𝒩 Q t) → Ã (∫ xy,(𝒷 N a b (𝒪 s xy.1) (𝒪 t xy.2)-∫ xy',𝒷 N a b (𝒪 s xy'.1) (𝒪 t xy'.2) ∂e)^2 ∂e) ≤ 2*(6:W)^(2*K)*d (𝒩 P s) (𝒩 Q t):=λ s t a b hf O h8 je↦by
     have Y:(∫ xy',𝒷 N a b (𝒪 s xy'.1) (𝒪 t xy'.2) ∂e)=𝔒 N (𝒩 P s) (𝒩 Q t) a b:=by rw[𝔏 P Q s t (𝒷 N a b)];rfl
     rw[show (∫ xy,(𝒷 N a b (𝒪 s xy.1) (𝒪 t xy.2)-∫ xy',𝒷 N a b (𝒪 s xy'.1) (𝒪 t xy'.2) ∂e)^2 ∂e)=∑ k,∑ l,𝒥 (𝒩 P s) k*𝒥 (𝒩 Q t) l*(𝒷 N a b k l-𝔒 N (𝒩 P s) (𝒩 Q t) a b)^2 by rw[Y,𝔏 P Q s t (λ k l↦(𝒷 N a b k l-𝔒 N (𝒩 P s) (𝒩 Q t) a b)^2)];rfl]
     have hM0':0 ≤ 𝒽 N (𝒬 a) (𝒬 b):=by
      have:0 ≤ 𝒯 N:=by linarith[H.c]
      have:0 < (h:W):=𝓝 H.a
      unfold 𝒽;positivity
     exact (ľ (𝕐 H (𝒵 P s) (𝓉 P s) (𝒵 Q t) (𝓉 Q t) hf O h8).2).trans ((ó (Ų (by positivity))).trans (Ñ (ho _ _ a b (𝒵 P s) (𝓉 P s) (𝒵 Q t) (𝓉 Q t) hf O h8 je) (by positivity)))
    have h5:=Ū (Ñ (v f.1 f.2 r n g.1.1 g.1.2.1 g.1.2.2.1 g.1.2.2.2) ((ë (𝓅 (𝓂 (𝒩 P f.1) (𝒩 P m.1)))).trans (ἲ _ |𝓅 (𝓂 (𝒩 Q f.2) (𝒩 Q m.2))|))) (v m.1 m.2 ha hb g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2) (Č _) (by positivity[j1 (𝒩 P f.1) (𝒩 Q f.2)])
    exact (W3 P Q f.1 f.2 m.1 m.2 V U).trans ((𝖚 h5) (by dsimp[Φ];rw[← show (6:W)^(2*K)*(6:W)^(2*K)=(6:W)^(4*K) by rw[← Ÿ];congr 1;ring];ring))
  . rw[Ċ g];simp_rw[show ∀ i,u c i f*u c i m=0 from λ i↦by by_cases T:R c f.1 f.2 <;> [rw[show u c i m=0 from Ċ λ h2↦g ⟨T,h2⟩,Ŏ];rw[show u c i f=0 from Ċ T,ū]],Ⅎ,Ŷ,Ĺ]
 have hy:∀ c:𝒿 h,∫⁻ i,Â ((𝒾 p P Q E c i)^2) ∂e ≤ ∫⁻ q:(W×W)×(W×W),(if R c q.1.1 q.1.2 ∧ R c q.2.1 q.2.2 then (1:Z) else 0)*Â (Φ q) ∂((𝒳 p).prod (𝒳 p)):=λ c↦by
  let A:=𝓍 c.1 c.2;let S:Į (W×W):={w | -A ≤ w.1 ∧ w.2 < A};have hS:Ũ S:=(𝖛 (ἓ Ó â)) (Ἠ Ü Ó)
  have hSμ:𝒳 p S=Â ((2*A)^p):=by rw[𝓟 hp,show A - -A=2*A by ring,ἕ (by linarith[𝔫 c.1 c.2])]
  have hv:ώ (S.indicator λ _↦(2:W)) (𝒳 p):=(Ἆ (hs:=by rw[hSμ];exact ἑ.ne)).integrable_indicator hS
  have hx:∀ (i:𝒿 h) (w:W×W),|u c i w| ≤ S.indicator (λ _↦(2:W)) w:=λ i w↦by
   by_cases F:w∈S
   · rw[ϋ F];exact h3 c i w
   · rw[ϊ F];dsimp[u,E];rw[Ċ λ 𝖌↦F (𝔦 c.1 c.2 w.1 w.2 𝖌.1),Ŷ]
  have hh:ώ (λ i↦(𝒾 p P Q E c i)^2) e:=ἧ (𝖒 ((𝖔 (L.comp ((𝖕 (Ó (a:=c))) ķ))) 2)) ((2*(2*A)^p)^2) (ἐ λ i↦by
   rw[Ζ,ģ (ĵ _),← ų];refine Α (ë _) ?_ 2
   have T:=(𝓡 hp (a:=-A) (b:=A) (C:=2) (z.comp ((𝒹 P Q).comp ((𝖕 (Ó (a:=(c,i)))) ķ))) (λ w↦h3 c i w) (λ w F↦by dsimp[E];exact Ċ λ 𝖌↦by have:=𝔦 c.1 c.2 w.1 w.2 𝖌.1;rcases F with h | h <;> linarith)).2
   rwa[show ᾂ (A - -A) 0=2*A by rw[show A - -A=2*A by ring,ἕ (by linarith[𝔫 c.1 c.2])]] at T)
  have O:ώ (λ q:(𝒿 h)×((W×W)×(W×W))↦u c q.1 q.2.1*u c q.1 q.2.2) (e.prod ((𝒳 p).prod (𝒳 p))):=
   (by simpa using (Ὄ (1:W):ώ _ e).mul_prod (hv.mul_prod hv):ώ (λ q:(𝒿 h)×((W×W)×(W×W))↦S.indicator (λ _↦(2:W)) q.2.1*S.indicator (λ _↦(2:W)) q.2.2) _).mono' (𝖒 ((z.comp ((𝒹 P Q).comp (((𝖕 (Ó (a:=c))) â).prodMk (â.comp Ü)))).mul (z.comp ((𝒹 P Q).comp (((𝖕 (Ó (a:=c))) â).prodMk (Ü.comp Ü)))))) (ἐ λ q↦by rw[Ζ,Ř];exact Ū (hx q.1 q.2.1) (hx q.1 q.2.2) (ë _) (Set.indicator_nonneg (λ _ _↦by norm_num) _))
  rw[← ί hh (ἐ λ _↦ĵ _),show (∫ i,(𝒾 p P Q E c i)^2 ∂e)=∫ q:(W×W)×(W×W),∫ i,u c i q.1*u c i q.2 ∂e ∂((𝒳 p).prod (𝒳 p)) by simp_rw[𝒾,sq,← ℨ];exact ὴ O]
  refine (Ļ (Η _)).trans ?_;rw[← ὡ]
  exact (ὺ _).trans (ŕ λ q↦by rw[ὡ];have M:=o c q.1 q.2;by_cases B:R c q.1.1 q.1.2 ∧ R c q.2.1 q.2.2 <;> [rw[Ĕ B,İ];rw[Ċ B,ū]] <;> [rw[Ĕ B] at M;rw[Ċ B] at M] <;> [exact Ļ M;exact (Ļ M).trans (by simp)])
 have hd:ß (λ q:(𝒿 h)×((W×W)×(W×W))↦(if R q.1 q.2.1.1 q.2.1.2 ∧ R q.1 q.2.2.1 q.2.2.2 then (1:Z) else 0)*Â (Φ q.2)):=J.mul (𝖓 (hoΦ.comp Ü))
 refine (ŕ hy).trans ?_;rw[Ὣ (𝖑 hd),Ŧ λ q↦Ὤ _ _ œ]
 exact ó (Ἕ (λ q:(W×W)×(W×W)↦G q.1 q.2) (𝖑 ((show (λ q:(W×W)×(W×W)↦∫⁻ c,(if R c q.1.1 q.1.2 ∧ R c q.2.1 q.2.2 then (1:Z) else 0)*Â (Φ q) ∂e)=λ q:(W×W)×(W×W)↦G q.1 q.2 from funext λ q↦Ὤ _ _ œ) ▸ ὰ hd)))
lemma 𝕻 {p:W} {N:ℕ} (l:𝓖 N) (P Q:Õ W) [é P] [é Q] (c:(𝒿 (𝒦 N)) → (𝒿 (𝒦 N)) → W) (d:ß (ἣ c)) (k:∫⁻ z1,∫⁻ z2,Â ((c z1 z2)^2) ∂(𝓋 (𝒦 N) P Q) ∂(𝓋 (𝒦 N) P Q) ≤ Â (64*(10:W)^18*((6:W)^(2*𝓘 N)*𝒯 N/Ã (𝒦 N:W))^2*(2^p*(𝒰 p P+𝒰 p Q))^2)):∫⁻ z1,∫⁻ z2,Â |c z1 z2| ∂(𝓋 (𝒦 N) P Q) ∂(𝓋 (𝒦 N) P Q) ≤ Â (8*(10:W)^9*2^p*(𝒰 p P+𝒰 p Q)*ä N):=by
 let e:=𝓋 (𝒦 N) P Q;let B:W:=64*(10:W)^18*((6:W)^(2*𝓘 N)*𝒯 N/Ã (𝒦 N:W))^2*(2^p*(𝒰 p P+𝒰 p Q))^2
 have b:0 ≤ 𝒯 N:=by linarith[l.c]
 have g:=𝕊 (e.prod e) d (B:=B) (by positivity) (by change ∫⁻ a,Â ((c a.1 a.2)^2) ∂(e.prod e) ≤ _;rw[Ἕ (f:=λ a↦Â ((c a.1 a.2)^2)) (𝖑 (𝖓 ((𝖔 d) 2)))];exact k)
 change ∫⁻ a,Â |c a.1 a.2| ∂(e.prod e) ≤ _ at g;rw[Ἕ (f:=λ a↦Â |c a.1 a.2|) (𝖓 (Á.comp d)).aemeasurable] at g
 refine g.trans (Ļ ?_)
 rw[show B=(8*(10:W)^9*((6:W)^(2*𝓘 N)*𝒯 N/Ã (𝒦 N:W))*(2^p*(𝒰 p P+𝒰 p Q)))^2 by simp only[B];ring,Ų (Ô (Ô (by positivity) (by positivity)) (Ô (ê ĭ p) (ŵ (𝓓 p P) (𝓓 p Q))))]
 have:=ě (Ñ l.k (by positivity:(0:W) ≤ 8*(10:W)^9)) (Ô (ê ĭ p) (ŵ (𝓓 p P) (𝓓 p Q)));linarith
lemma Xj {p c M1 M2:W} {N:ℕ} (o:𝓖 N) (f:0 ≤ M1) (b:0 ≤ M2) (j:|c|^(2*p) ≤ 4*M1^2):
 let i:W:=8*(10:W)^18*(6:W)^(4*𝓘 N)*((𝒯 N)^2/(𝒦 N:W))
 Â (i*(2^(2*p)*(|c|^(2*p)+M2^2)/2))+Â (i*(2^(2*p)*(|c|^(2*p)+M2^2)/2)) ≤ Â (64*(10:W)^18*((6:W)^(2*𝓘 N)*𝒯 N/Ã (𝒦 N:W))^2*(2^p*(M1+M2))^2):=by
 intro i;have e:(0:W) < 𝒦 N:=𝓝 o.a;have h:0 ≤ 𝒯 N:=by linarith[o.c]
 rw[← ŀ (by positivity) (by positivity)];refine Ļ ?_
 have l:(2^p)^2=(2:W)^(2*p):=by rw[← ź (2^p) 2,← Ņ ĭ];congr 1;ring
 have d:2^(2*p)*(|c|^(2*p)+M2^2) ≤ 4*(2^p*(M1+M2))^2:=(𝖚 (Ñ (by nlinarith:|c|^(2*p)+M2^2 ≤ 4*(M1+M2)^2) (ê ĭ (2*p)))) (by rw[ĥ,l];ring)
 have g:2*i*(4*(2^p*(M1+M2))^2)=64*(10:W)^18*((6:W)^(2*𝓘 N)*𝒯 N/Ã (𝒦 N:W))^2*(2^p*(M1+M2))^2:=by
  simp only[i,ϖ,ĥ,Ĩ e.le,show ((6:W)^(2*𝓘 N))^2=(6:W)^(4*𝓘 N) by rw[← Ŭ];congr 1;ring];ring
 nlinarith[Ñ d (by positivity:0 ≤ i)]
lemma Vr {p:W} (F:1 ≤ p) {N:ℕ} (w:𝓖 N) (P Q:Õ W) [é P] [é Q] (hP:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤):∫⁻ c,∫⁻ z2,Â |𝒾 p P Q (𝔮 N) c z2| ∂(𝓋 (𝒦 N) P Q) ∂(𝓋 (𝒦 N) P Q) ≤ Â (8*(10:W)^9*2^p*(𝒰 p P+𝒰 p Q)*ä N):=by
 let h:=𝒦 N;let K:=𝓘 N;let L:=𝒯 N;let i:=𝓋 h P Q
 have h7:(0:W) < h:=𝓝 w.a;have hL0:0 ≤ L:=by linarith[w.c]
 have 𝖏:ß (ἣ (𝔢 N)):=(Ó.mul ((À.comp (((Ó.sub Ü).mul Ó).div_const _)).add Ó)).min (Ó.mul ((À.comp (((Ó.sub â).mul Ó).div_const _)).add Ó))
 obtain⟨h5,E,S,hb⟩:=X3 F w P Q (λ q↦(3/8:W) ≤ q) (ἓ Ó ķ) (𝔢 N) 𝖏 (𝕭 w.a) (λ ps qt a1 𝖍 O M J H _ m l _↦(XL w.a O M J H m l).1)
 refine 𝕻 w P Q _ h5 (hb.trans ((𝕔 (𝒳 p) (r:=λ e b↦e.2 ≤ b.2) (ἓ (Ü.comp â) (Ü.comp Ü)) (λ _ _↦ἔ _ _) S E).trans ?_))
 let R:(𝒿 h) → W → W → Prop:=λ c s t↦𝒱 (𝒪 s c.1) (𝒪 t c.2) ∧ 𝓌 N (𝒩 P s) (𝒩 Q t) (𝒪 s c.1) (𝒪 t c.2) ∧ 𝓎 N (𝒪 s c.1) (𝒪 t c.2) ∧ (3/8:W) ≤ 𝒩 Q t
 let v:W:=𝒲 P (1/4);let G:W:=8*(10:W)^18*(6:W)^(4*K)*(L^2/(h:W))
 let D:(W×W) → (W×W) → Z:=λ e b↦(∫⁻ c,(if R c e.1 e.2 ∧ R c b.1 b.2 then (1:Z) else 0) ∂i)*Â (4*(6:W)^(4*K)*ᾂ |𝓅 (𝓂 (𝒩 P e.1) (𝒩 P b.1))| |𝓅 (𝓂 (𝒩 Q e.2) (𝒩 Q b.2))| *𝔢 N (𝒩 P e.1) (𝒩 Q e.2)*𝔢 N (𝒩 P b.1) (𝒩 Q b.2))
 have n:∀ c s t,R c s t → v ≤ s:=λ c s t ⟨_,m,l,hq38⟩↦
  (𝔊 P ⟨by norm_num,by norm_num⟩ s).mpr (by linarith[(ħ.mp (𝔣 w.a (𝒵 P s) (𝓉 P s) (𝒵 Q t) (𝓉 Q t) m l).1).1,(w.o (𝓜 (𝒪 s c.1)) (𝓑 (𝒪 s c.1)) (𝓜 (𝒪 t c.2)) (𝓑 (𝒪 t c.2))).1])
 have h3:∀ A z u f,(∫⁻ c,(if R c A z ∧ R c u f then (1:Z) else 0) ∂i) ≤ Â (Ê 1 ((h:W)*𝓔 Q f)):=λ A z u f↦
  (𝖀 P Q R (λ _ 𝖍↦if ∃ j,𝖍 j=Æ then 1 else 0) (λ _ _↦by split_ifs <;> norm_num) (λ _ _↦by split_ifs <;> norm_num) (λ _ _ _ hR↦Ĕ hR.1.2) A z u f).trans (Ļ <| by rw[𝔧,𝓽];exact (Û rfl λ _ _↦by split_ifs <;> ring).le.trans (YK (𝒵 Q f) (𝓉 Q f)))
 have k:∀ e b,D e b ≤ if v ≤ e.1 ∧ v ≤ b.1 then Â (G*𝓔 Q b.2) else 0:=λ ⟨A,z⟩ ⟨u,f⟩↦by
  dsimp[D];by_cases Y:∃ c,R c A z ∧ R c u f
  . rcases Y with ⟨c,U,B⟩;rw[Ĕ ⟨n c A z U,n c u f B⟩]
    have 𝖎:=Wl w (𝒵 P A) (𝓉 P A) (𝒵 Q z) (𝓉 Q z) (𝒵 P u) (𝓉 P u) (𝒵 Q f) (𝓉 Q f) (XL w.a (𝒵 P u) (𝓉 P u) (𝒵 Q f) (𝓉 Q f) B.2.1 B.2.2.1).2
    refine (ě (h3 A z u f) ἡ).trans ?_;rw[← į (Ἅ Ἒ (Ô h7.le (𝔬 Q f))),𝓽]
    exact Ļ (by have:=Ñ 𝖎 (by positivity:(0:W) ≤ 4*(6:W)^(4*K));dsimp[G];linarith)
  . simp_rw[show ∀ c,(if R c A z ∧ R c u f then (1:Z) else 0)=0 from λ c↦Ċ λ 𝖐↦Y ⟨c,𝖐⟩,ὑ,ū];exact ἡ
 have d:∫⁻ e,∫⁻ b,(if e.2 ≤ b.2 then D e b else 0) ∂(𝒳 p) ∂(𝒳 p) ≤ Â (G*(2^(2*p)*(|v|^(2*p)+𝒰 p Q^2)/2)):=by
  refine (ŕ (g:=λ e↦∫⁻ b,(if v ≤ e.1 ∧ e.2 ≤ b.2 ∧ v ≤ b.1 then Â (G*𝓔 Q b.2) else 0) ∂(𝒳 p)) λ e↦ŕ λ b↦by
   split_ifs with V T <;> [(have:=k e b;rwa[Ĕ ⟨T.1,T.2.2⟩] at this); (have:=k e b;rwa[Ċ λ 𝖌↦T ⟨𝖌.1,V,𝖌.2⟩] at this); exact ἡ; exact Ĺ]).trans ?_
  rw[𝓾 F (by positivity) (𝓔 Q) (𝔾 Q)]
  exact (𝖚 (Ñ (Ym F Q hQ) ἡ)) (by rw[← į (by positivity)];congr 1;field_simp[show p≠0 by linarith])
 exact (ŗ d d).trans (Xj w Ἂ Ἂ (by have:=Xr F (by norm_num:(0:W) < 1/4) (by norm_num:(1/4:W) < 1) P hP;rw[show Ê (1/4:W) (1-1/4)=1/4 by norm_num] at this;linarith))
lemma Vs {p:W} (F:1 ≤ p) {N:ℕ} (w:𝓖 N) (P Q:Õ W) [é P] [é Q] (hP:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤):∫⁻ c,∫⁻ z2,Â |𝒾 p P Q (𝔪 N) c z2| ∂(𝓋 (𝒦 N) P Q) ∂(𝓋 (𝒦 N) P Q) ≤ Â (8*(10:W)^9*2^p*(𝒰 p P+𝒰 p Q)*ä N):=by
 let h:=𝒦 N;let K:=𝓘 N;let L:=𝒯 N;let i:=𝓋 h P Q
 have h7:(0:W) < h:=𝓝 w.a;have hL0:0 ≤ L:=by linarith[w.c]
 have ht:ß (ἣ (𝔡 N)):=(Ó.mul ((À.comp ((â.mul Ó).div_const _)).add Ó)).min (Ó.mul ((À.comp ((Ü.mul Ó).div_const _)).add Ó))
 obtain⟨h5,G,V,hb⟩:=X3 F w P Q (λ q↦q < (3/8:W)) (Ἠ ķ Ó) (𝔡 N) ht (𝕶 w.a) (λ ps qt a1 b1 U T S O _ B A _↦(XM w.a U T S O B A).1)
 refine 𝕻 w P Q _ h5 (hb.trans ((𝕔 (𝒳 p) (r:=λ e b↦b.1 ≤ e.1) (ἓ (â.comp Ü) (â.comp â)) (λ _ _↦ἔ _ _) V G).trans ?_))
 let R:(𝒿 h) → W → W → Prop:=λ c s t↦𝒱 (𝒪 s c.1) (𝒪 t c.2) ∧ 𝓌 N (𝒩 P s) (𝒩 Q t) (𝒪 s c.1) (𝒪 t c.2) ∧ 𝓎 N (𝒪 s c.1) (𝒪 t c.2) ∧ 𝒩 Q t < (3/8:W)
 let n:W:=𝒲 Q (3/4);let M:W:=8*(10:W)^18*(6:W)^(4*K)*(L^2/(h:W))
 let E:(W×W) → (W×W) → Z:=λ e b↦(∫⁻ c,(if R c e.1 e.2 ∧ R c b.1 b.2 then (1:Z) else 0) ∂i)*Â (4*(6:W)^(4*K)*ᾂ |𝓅 (𝓂 (𝒩 P e.1) (𝒩 P b.1))| |𝓅 (𝓂 (𝒩 Q e.2) (𝒩 Q b.2))| *𝔡 N (𝒩 P e.1) (𝒩 Q e.2)*𝔡 N (𝒩 P b.1) (𝒩 Q b.2))
 have v:∀ c s t,R c s t → t < n:=λ c s t ⟨_,_,_,hq38⟩↦by by_contra hnot;push Not at hnot;linarith[(𝔊 Q ⟨by norm_num,by norm_num⟩ t).mp hnot]
 have h3:∀ o m f l,(∫⁻ c,(if R c o m ∧ R c f l then (1:Z) else 0) ∂i) ≤ Â (Ê 1 ((h:W)*𝒩 P f)):=λ o m f l↦
  (𝖀 P Q R (λ a1 _↦if ∃ i,a1 i=Å then 1 else 0) (λ _ _↦by split_ifs <;> norm_num) (λ _ _↦by split_ifs <;> norm_num) (λ _ _ _ hR↦Ĕ hR.1.1) o m f l).trans (Ļ <| by rw[𝔈];exact (Û rfl λ _ _↦by split_ifs <;> ring).le.trans (𝖆 (𝒵 P f) (𝓉 P f)))
 have k:∀ e b,E e b ≤ if e.2 < n ∧ b.2 < n then Â (M*𝒩 P b.1) else 0:=λ ⟨o,m⟩ ⟨f,l⟩↦by
  dsimp[E];by_cases 𝖐:∃ c,R c o m ∧ R c f l
  . rcases 𝖐 with ⟨c,Y,D⟩;rw[Ĕ ⟨v c o m Y,v c f l D⟩]
    have hh:=Wm w (𝒵 P o) (𝓉 P o) (𝒵 Q m) (𝓉 Q m) (𝒵 P f) (𝓉 P f) (𝒵 Q l) (𝓉 Q l) (XM w.a (𝒵 P f) (𝓉 P f) (𝒵 Q l) (𝓉 Q l) D.2.1 D.2.2.1).2
    refine (ě (h3 o m f l) ἡ).trans ?_;rw[← į (Ἅ Ἒ (Ô h7.le (𝒵 P f)))]
    exact Ļ (by have:=Ñ hh (by positivity:(0:W) ≤ 4*(6:W)^(4*K));dsimp[M];linarith)
  . simp_rw[show ∀ c,(if R c o m ∧ R c f l then (1:Z) else 0)=0 from λ c↦Ċ λ hc↦𝖐 ⟨c,hc⟩,ὑ,ū];exact ἡ
 let H:(W×W) → (W×W) → Z:=λ e b↦if b.1 ≤ e.1 ∧ e.2 < n ∧ b.2 < n then Â (M*𝒩 P b.1) else 0
 have hH:ß (ἣ H):=ō ((𝖛 (ἓ (â.comp Ü) (â.comp â))) ((𝖛 (Ἠ (Ü.comp â) Ó)) (Ἠ (Ü.comp Ü) Ó))) (𝖓 (Ó.mul ((𝓚 P).comp (â.comp Ü)))) Ó
 have d:∫⁻ e,∫⁻ b,(if b.1 ≤ e.1 then E e b else 0) ∂(𝒳 p) ∂(𝒳 p) ≤ Â (M*(2^(2*p)*(|n|^(2*p)+𝒰 p P^2)/2)):=by
  refine (ŕ (g:=λ e↦∫⁻ b,H e b ∂(𝒳 p)) λ e↦ŕ λ b↦by
   dsimp[H];split_ifs with 𝖍 J <;> [(have:=k e b;rwa[Ĕ J.2] at this); (have:=k e b;rwa[Ċ λ h'↦J ⟨𝖍,h'⟩] at this); exact ἡ; exact Ĺ]).trans ?_
  have 𝖏:=𝔖 F;have 𝖌:ß (λ e↦∫⁻ b,H e b ∂(𝒳 p)):=ὓ hH
  rw[← (𝖘 𝖏) 𝖌,show (∫⁻ j,∫⁻ b,H (-j.2,-j.1) b ∂(𝒳 p) ∂(𝒳 p))=∫⁻ j,∫⁻ z,H (-j.2,-j.1) (-z.2,-z.1) ∂(𝒳 p) ∂(𝒳 p) from Ŧ λ j↦((𝖘 𝖏) (hH.comp ((𝖕 (Ó (a:=(-j.2,-j.1)))) ķ))).symm]
  refine (ŕ (g:=λ j↦∫⁻ z,(if -n ≤ j.1 ∧ j.2 ≤ z.2 ∧ -n ≤ z.1 then Â (M*𝒩 P (-z.2)) else 0) ∂(𝒳 p)) λ j↦ŕ λ z↦by
   dsimp[H];split_ifs with 𝖎 h2 <;> [exact Ĺ; exact Ō ⟨by linarith[𝖎.2.1],by linarith[𝖎.1],by linarith[𝖎.2.2]⟩ h2; exact ἡ; exact Ĺ]).trans ?_
  rw[𝓾 F (by positivity) (λ u↦𝒩 P (-u)) ((𝓚 P).comp ὄ)]
  have g:=𝕍 (a:=-n) F (λ u↦𝒩 P (-u)) (λ u↦𝒵 P (-u)) (λ u↦𝓉 P (-u)) (𝔷 F P hP);rw[χ n] at g
  exact (𝖚 (Ñ g ἡ)) (by rw[← į (by positivity)];congr 1;field_simp[show p≠0 by linarith])
 exact (ŗ d d).trans (by have:=Xj (M1:=𝒰 p Q) (M2:=𝒰 p P) w Ἂ Ἂ (by have:=Xr F (by norm_num:(0:W) < 3/4) (by norm_num:(3/4:W) < 1) Q hQ;rw[show Ê (3/4:W) (1-3/4)=1/4 by norm_num] at this;linarith);rwa[Ϟ (𝒰 p Q) (𝒰 p P)] at this)
def 𝔗 (p:W):W:=38*(10:W)^12*p*(1+(p-1)*2^p)+17*(10:W)^9*2^p
lemma 𝕘 {p:W} (a:1 ≤ p):0 < 𝔗 p:=by unfold 𝔗;have c:=Ŝ ℽ p;have:0 ≤ (p-1)*2^p:=Ô (by linarith) c.le;nlinarith
lemma W8 {p:W} (B:1 ≤ p) {N:ℕ} (r:𝓖 N) (P Q:Õ W) [é P] [é Q] (K:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (J:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤):∫⁻ u:𝒿 N,Â |𝓱 p N u.1 u.2-𝓯 p P Q| ∂(𝓋 N P Q) ≤ Â (𝔗 p*(𝒰 p P+𝒰 p Q)*ä N):=by
 let h:=𝒦 N;let g:=𝓋 h P Q;let e:=𝒾 p (N:=N) P Q
 let o:=e (𝔘 N);let v:=e (𝔉 N);let F:=e (𝔚 N);let l:=e (λ T S n m _ _↦𝔂 N T S n m);let z:=e (𝔮 N);let 𝖎:=e (𝔪 N)
 let L:=e (λ _ _ n m a2 b2↦𝒷 N n m a2 b2)
 have hg:ß (ἣ L):=𝓰 p P Q _ λ _ _ _ _↦Ó
 have hx:∀ c d,L c d-𝓯 p P Q=o c d+v c d+F c d+l c d+z c d+𝖎 c d:=λ c d↦by
  have h7:ώ (λ w:W×W↦𝒷 N (𝒪 w.1 c.1) (𝒪 w.2 c.2) (𝒪 w.1 d.1) (𝒪 w.2 d.2)) (𝒳 p):=by
   let A:=ᾂ (𝓍 c.1 c.2) (𝓍 d.1 d.2)
   refine (𝓡 B (a:=-A) (b:=A) (C:=1) ((𝔜 (λ _ _ n m a2 b2↦𝒷 N n m a2 b2) λ _ _ _ _↦Ó).comp ((𝒹 P Q).comp ((𝖕 (Ó (a:=(c,d)))) ķ))) (λ _↦𝔩 r.a _ _ _ _) λ w hw↦?_).1
   rcases hw with hs | ht
   · refine X7 _ _ _ _ (λ i↦by dsimp[𝒪];rw[ᾅ,Ἐ];linarith[(ᾳ.mp (𝔵 c.1 c.2 i)).1,ἲ (𝓍 c.1 c.2) (𝓍 d.1 d.2)]) (λ i↦by dsimp[𝒪];rw[ᾅ,Ἐ];linarith[(ᾳ.mp (𝔵 d.1 d.2 i)).1,ἒ (𝓍 c.1 c.2) (𝓍 d.1 d.2)])
   · refine 𝖈 _ _ _ _ (λ j↦by dsimp[𝒪];rw[ὖ];linarith[(ᾳ.mp (𝔭 c.1 c.2 j)).2,ἲ (𝓍 c.1 c.2) (𝓍 d.1 d.2)]) (λ j↦by dsimp[𝒪];rw[ὖ];linarith[(ᾳ.mp (𝔭 d.1 d.2 j)).2,ἒ (𝓍 c.1 c.2) (𝓍 d.1 d.2)]) (ű (by norm_num) r.b)
  have Y:∀ s t,|ᾂ (𝒩 P s-𝒩 Q t) 0| ≤ 1:=λ s t↦by rw[ģ (ἒ _ _)];exact ἢ (by linarith[𝓉 P s,𝒵 Q t]) Ἒ
  have G:∀ s t,|𝒷 N (𝒪 s c.1) (𝒪 t c.2) (𝒪 s d.1) (𝒪 t d.2)| ≤ 1:=λ _ _↦𝔩 r.a _ _ _ _
  have H:∀ s t,|𝔒 N (𝒩 P s) (𝒩 Q t) (𝒪 s c.1) (𝒪 t c.2)| ≤ 1:=λ s t↦Xa r.a (𝒵 P s) (𝓉 P s) (𝒵 Q t) (𝓉 Q t) _ _
  have q:∀ (E:W → W → (𝒢 h) → (𝒢 h) → (𝒢 h) → (𝒢 h) → W),(∀ n m a2 b2,ß (λ U:W×W↦E U.1 U.2 n m a2 b2)) → (∀ s t,|E (𝒩 P s) (𝒩 Q t) (𝒪 s c.1) (𝒪 t c.2) (𝒪 s d.1) (𝒪 t d.2)| ≤ 2) → (∀ s t,¬𝒱 (𝒪 s c.1) (𝒪 t c.2) → E (𝒩 P s) (𝒩 Q t) (𝒪 s c.1) (𝒪 t c.2) (𝒪 s d.1) (𝒪 t d.2)=0) → ώ (λ w:W×W↦E (𝒩 P w.1) (𝒩 Q w.2) (𝒪 w.1 c.1) (𝒪 w.2 c.2) (𝒪 w.1 d.1) (𝒪 w.2 d.2)) (𝒳 p):=λ E hE↦𝔅 B P Q c d E hE 2
  have R:=q (𝔉 N) (𝕴 N) (λ s t↦by unfold 𝔉;split_ifs <;> [exact Ĥ (ş _ _) (by linarith[G s t,Y s t]);norm_num]) λ _ _ hn↦Ċ λ D↦hn D.1
  have 𝖍:=q (𝔚 N) (𝖇 N) (λ s t↦by unfold 𝔚;split_ifs <;> [exact Ĥ (ş _ _) (by linarith[(ħ.mpr ⟨by linarith[𝓜 (𝒪 s d.1),𝓑 (𝒪 t d.2)],by linarith[𝓑 (𝒪 s d.1),𝓜 (𝒪 t d.2)]⟩:|𝒬 (𝒪 s d.1)-𝒬 (𝒪 t d.2)| ≤ 1),(ħ.mpr ⟨by linarith[𝒵 P s,𝓉 Q t],by linarith[𝓉 P s,𝒵 Q t]⟩:|𝒩 P s-𝒩 Q t| ≤ 1)]);norm_num]) λ _ _ hn↦Ċ λ D↦hn D.1
  have 𝖐:=q (λ T S n m _ _↦𝔂 N T S n m) (λ n m _ _↦𝕳 N n m) (λ s t↦by dsimp[𝔂];split_ifs <;> [exact Ĥ (ş _ _) (by linarith[H s t,Y s t]);norm_num]) λ _ _ hn↦Ċ λ D↦hn D.1
  have hc:=q (𝔮 N) (XN N) (λ s t↦by unfold 𝔮;split_ifs <;> [exact Ĥ (ş _ _) (by linarith[G s t,H s t]);norm_num]) λ _ _ hn↦Ċ λ D↦hn D.1
  have hd:=q (𝔪 N) (XO N) (λ s t↦by unfold 𝔪;split_ifs <;> [exact Ĥ (ş _ _) (by linarith[G s t,H s t]);norm_num]) λ _ _ hn↦Ċ λ D↦hn D.1
  have hh:=(𝔁 B P Q K J).1
  have j4:=λ w:W×W↦Vh r (𝒵 P w.1) (𝓉 P w.1) (𝒵 Q w.2) (𝓉 Q w.2) (𝒪 w.1 c.1) (𝒪 w.2 c.2) (𝒪 w.1 d.1) (𝒪 w.2 d.2)
  have 𝖌:ώ (λ w:W×W↦𝔘 N (𝒩 P w.1) (𝒩 Q w.2) (𝒪 w.1 c.1) (𝒪 w.2 c.2) (𝒪 w.1 d.1) (𝒪 w.2 d.2)) (𝒳 p):=((h7.sub hh).sub ((((R.add 𝖍).add 𝖐).add hc).add hd)).congr (ἐ λ w↦by simp only[ℯ,Pi.add_apply];linarith[j4 w])
  dsimp[L,𝓯,o,v,F,l,z,𝖎,e,𝒾];rw[← ὁ h7 hh,show (λ w:W×W↦𝒷 N (𝒪 w.1 c.1) (𝒪 w.2 c.2) (𝒪 w.1 d.1) (𝒪 w.2 d.2)-ᾂ (𝒩 P w.1-𝒩 Q w.2) 0)=_ from funext j4]
  exact (ἰ ((((𝖌.add R).add 𝖍).add 𝖐).add hc) hd).trans (ã (·+_) ((ἰ (((𝖌.add R).add 𝖍).add 𝖐) hc).trans (ã (·+_) ((ἰ ((𝖌.add R).add 𝖍) 𝖐).trans (ã (·+_) ((ἰ (𝖌.add R) 𝖍).trans (ã (·+_) (ἰ 𝖌 R))))))))
 rw[show (λ u:𝒿 N↦Â |𝓱 p N u.1 u.2-𝓯 p P Q|)=λ u↦Â |L (𝓮 u.1,𝓮 u.2) (𝓭 u.1,𝓭 u.2)-𝓯 p P Q| from rfl,Wk P Q (λ c d↦Â |L c d-𝓯 p P Q|) (𝖓 (Á.comp (hg.sub Ó)))]
 have O:∀ E,(∀ n m a2 b2,ß (λ U:W×W↦E U.1 U.2 n m a2 b2)) → ß (λ k:(𝒿 h)×(𝒿 h)↦Â |e E k.1 k.2|):=λ E hE↦𝖓 (Á.comp (𝓰 p P Q E hE))
 have M:=O (𝔘 N) (XV N);have V:=O (𝔉 N) (𝕴 N);have 𝖏:=O (𝔚 N) (𝖇 N);have hr:=O (λ T S n m _ _↦𝔂 N T S n m) (λ n m _ _↦𝕳 N n m);have j8:=O (𝔮 N) (XN N);have jr:=O (𝔪 N) (XO N)
 have ho:(∫⁻ c,∫⁻ d,Â |L c d-𝓯 p P Q| ∂g ∂g) ≤ (∫⁻ c,∫⁻ d,Â |o c d| ∂g ∂g)+(∫⁻ c,∫⁻ d,Â |v c d| ∂g ∂g)+(∫⁻ c,∫⁻ d,Â |F c d| ∂g ∂g)+(∫⁻ c,∫⁻ d,Â |l c d| ∂g ∂g)+(∫⁻ c,∫⁻ d,Â |z c d| ∂g ∂g)+(∫⁻ c,∫⁻ d,Â |𝖎 c d| ∂g ∂g):=by
  rw[← Ἕ (f:=λ k↦Â |L k.1 k.2-𝓯 p P Q|) (𝖓 (Á.comp (hg.sub Ó))).aemeasurable,← Ἕ _ (𝖑 M),← Ἕ _ (𝖑 V),← Ἕ _ (𝖑 𝖏),← Ἕ _ (𝖑 hr),← Ἕ _ (𝖑 j8),← Ἕ _ (𝖑 jr)]
  refine (𝖚 (ŕ (g:=λ k↦Â |o k.1 k.2|+Â |v k.1 k.2|+Â |F k.1 k.2|+Â |l k.1 k.2|+Â |z k.1 k.2|+Â |𝖎 k.1 k.2|) λ k↦by
   dsimp;rw[hx k.1 k.2,← ŀ (ë _) (ë _),← ŀ (by positivity) (ë _),← ŀ (by positivity) (ë _),← ŀ (by positivity) (ë _),← ŀ (by positivity) (ë _)]
   exact Ļ (by linarith[Ξ (o k.1 k.2+v k.1 k.2+F k.1 k.2+l k.1 k.2+z k.1 k.2) (𝖎 k.1 k.2),Ξ (o k.1 k.2+v k.1 k.2+F k.1 k.2+l k.1 k.2) (z k.1 k.2),Ξ (o k.1 k.2+v k.1 k.2+F k.1 k.2) (l k.1 k.2),Ξ (o k.1 k.2+v k.1 k.2) (F k.1 k.2),Ξ (o k.1 k.2) (v k.1 k.2)]))) ?_
  exact (ύ ((((M.add V).add 𝖏).add hr).add j8) _).trans (ã (·+_) ((ύ (((M.add V).add 𝖏).add hr) _).trans (ã (·+_) ((ύ ((M.add V).add 𝖏) _).trans (ã (·+_) ((ύ (M.add V) _).trans (ã (·+_) (ύ M _))))))))
 refine ho.trans ((ŗ (ŗ (ŗ (ŗ (ŗ (VC B r P Q K J) (VD B r P Q K J)) (VB B r P Q K J)) (Vq B r P Q K J)) (Vr B r P Q K J)) (Vs B r P Q K J)).trans ?_)
 have h1p:0 ≤ 1+(p-1)*2^p:=by nlinarith[ê ĭ p]
 have hZ:0 ≤ 𝒰 p P+𝒰 p Q:=ŵ (𝓓 p P) (𝓓 p Q);have hR:0 ≤ ä N:=Č _;have h2p:0 ≤ (2:W)^p:=ê ĭ p
 rw[← ŀ (by positivity) (by positivity),← ŀ (by positivity) (by positivity),← ŀ (by positivity) (by positivity),← ŀ (by positivity) (by positivity),← ŀ (by positivity) (by positivity)]
 exact Ļ (by have:=ě (ě (show 16*(1+(p-1)*2^p)+37000000000000*p*(1+(p-1)*2^p)+8*2^p+28200000*p*(1+(p-1)*2^p)+8*(10:W)^9*2^p+8*(10:W)^9*2^p ≤ 𝔗 p by unfold 𝔗;nlinarith) hZ) hR;linarith)
lemma Vi {p:W} (j:1 ≤ p) {N:ℕ} (v:𝓖 N) (P Q:Õ W) [é P] [é Q] (k:∫⁻ x,(Â |x|)^(2*p) ∂P<⊤) (l:∫⁻ y,(Â |y|)^(2*p) ∂Q<⊤):∫⁻ a:𝒿 N,Â |𝔸 p N a.1 a.2-(𝖜 (É p P Q))| ∂(𝓋 N P Q) ≤ Â (2*𝔗 p*(𝒰 p P+𝒰 p Q)*ä N):=by
 have e:=(𝔁 j P Q k l).2
 have g:∫⁻ a:𝒿 N,Â |𝓱 p N a.2 a.1-𝓯 p Q P| ∂(𝓋 N P Q)=∫⁻ yx:𝒿 N,Â |𝓱 p N yx.1 yx.2-𝓯 p Q P| ∂(𝓋 N Q P):=(𝖘 ὲ) (𝖓 (Á.comp ((𝔃 p N).sub Ó)))
 refine (ŕ (g:=λ a↦Â |𝓱 p N a.1 a.2-𝓯 p P Q|+Â |𝓱 p N a.2 a.1-𝓯 p Q P|) λ a↦by dsimp;rw[e,𝔸,← ŀ (ë _) (ë _)];exact Ļ (by change |𝓱 p N a.1 a.2+𝓱 p N a.2 a.1-(𝓯 p P Q+𝓯 p Q P)| ≤ _;rw[show 𝓱 p N a.1 a.2+𝓱 p N a.2 a.1-(𝓯 p P Q+𝓯 p Q P)=(𝓱 p N a.1 a.2-𝓯 p P Q)+(𝓱 p N a.2 a.1-𝓯 p Q P) by ring];exact Ξ _ _)).trans ?_
 rw[ύ (f:=λ a:𝒿 N↦Â |𝓱 p N a.1 a.2-𝓯 p P Q|) (𝖓 (Á.comp ((𝔃 p N).sub Ó))),g]
 refine (𝖚 (ŗ (W8 j v P Q k l) (W8 j v Q P l k))) ?_
 have b:0 ≤ 𝔗 p:=(𝕘 j).le;have d:0 ≤ 𝒰 p P+𝒰 p Q:=ŵ Ἂ Ἂ;have c:0 ≤ ä N:=Č _
 rw[← ŀ (Ô (Ô b d) c) (Ô (Ô b (by linarith)) c)];congr 1;ring
lemma 𝔎 {d:ℕ}:Continuous (λ θx:ž d×Í d↦Î θx.1 θx.2):=Continuous.inner (û.comp ī) Ĭ
lemma YJ {d:ℕ} (μ:ϟ (Í d)):ß (λ θt:ž d×W↦𝒩 ((μ:Õ (Í d)).map (Î θt.1)) θt.2):=by
 rw[show (λ θt:ž d×W↦𝒩 ((μ:Õ (Í d)).map (Î θt.1)) θt.2)=λ θt↦(𝖜 (∫⁻ x,(if Î θt.1 x ≤ θt.2 then (1:Z) else 0) ∂(μ:Õ (Í d)))) by
  ext ⟨θ,t⟩;unfold 𝒩;have c:ß (Î θ):=(𝔎.comp (Ö.prodMk đ)).measurable
  rw[Ν c ἱ,show (λ x↦if Î θ x ≤ t then (1:Z) else 0)=(Î θ ⁻¹' ᾄ t).indicator (λ _↦(1:Z)) by ext x;simp[ᾀ],Ἦ (c ἱ),ἅ,İ]]
 exact ὤ.comp (ὓ (ō (ἓ (𝔎.measurable.comp ((𝖕 (â.comp â)) Ü)) (Ü.comp â)) Ó Ó))
lemma Xl {d:ℕ} {p:W} (j:1 ≤ p) (μ ν:ϟ (Í d)):ß (λ θ:ž d↦É p ((μ:Õ (Í d)).map (Î θ)) ((ν:Õ (Í d)).map (Î θ))):=by
 have e:=YJ μ;have g:=YJ ν
 rw[show (λ θ:ž d↦É p ((μ:Õ (Í d)).map (Î θ)) ((ν:Õ (Í d)).map (Î θ)))=λ θ↦∫⁻ w,Â (ᾂ (𝒩 ((μ:Õ (Í d)).map (Î θ)) w.1-𝒩 ((ν:Õ (Í d)).map (Î θ)) w.2) 0+ᾂ (𝒩 ((ν:Õ (Í d)).map (Î θ)) w.1-𝒩 ((μ:Õ (Í d)).map (Î θ)) w.2) 0) ∂(𝒳 p) by
  ext θ;have:é ((μ:Õ (Í d)).map (Î θ)):=ἆ (𝔎.comp (Ö.prodMk đ)).measurable.aemeasurable;have:é ((ν:Õ (Í d)).map (Î θ)):=ἆ (𝔎.comp (Ö.prodMk đ)).measurable.aemeasurable;exact 𝓻 j _ _]
 exact ὓ (𝖓 ((((e.comp ((𝖕 â) (â.comp Ü))).sub (g.comp ((𝖕 â) (Ü.comp Ü)))).max Ó).add (((g.comp ((𝖕 â) (â.comp Ü))).sub (e.comp ((𝖕 â) (Ü.comp Ü)))).max Ó)))
lemma XT {p:W} (e:1 ≤ p) (P Q:Õ W) [é P] [é Q]:É p P Q ≤ Â (2^p)*((∫⁻ x,(Â |x|)^(2*p) ∂P)^(1/2:W)+(∫⁻ y,(Â |y|)^(2*p) ∂Q)^(1/2:W)):=by
 have c:∀ (μ:Õ W) [é μ],∫⁻ x,(Â |x|)^p ∂μ ≤ (∫⁻ x,(Â |x|)^(2*p) ∂μ)^(1/2:W):=λ μ _↦by
  set M:=∫⁻ x,(Â |x|)^(2*p) ∂μ;by_cases i:M=⊤
  · rw[i,Ῐ (by norm_num:(0:W) < 1/2)];exact le_top
  have j:∫⁻ x,Â ((|x|^p)^2) ∂μ ≤ Â (𝖜 M):=by rw[Ϧ i];exact (Ŧ λ x↦by rw[← ź (|x|^p) 2,← Ņ (ë x),show p*(2:ℕ)=2*p by push_cast;ring,ϓ (ë x) (by linarith)]).le
  rw[show ∫⁻ x,(Â |x|)^p ∂μ=∫⁻ x,Â |(|x|^p)| ∂μ from Ŧ λ x↦by rw[ģ (ê (ë x) p),ϓ (ë x) (by linarith)],← show Â (Ã (𝖜 M))=M^(1/2:W) by rw[Ϡ,← ϓ Ἂ (by norm_num),Ϧ i]]
  exact 𝕊 μ ((𝖔 Á) p) Ἂ j
 refine (î ⟨P.prod Q,ῲ,ῳ⟩ Ĺ).trans ((ŕ (g:=λ z↦Â (2^p)*((Â |z.1|)^p+(Â |z.2|)^p)) λ ⟨x,y⟩↦by
  dsimp;rw[ϓ (ë _) (by linarith),ϓ (ë _) (by linarith),ϓ (ë _) (by linarith),← ŀ (ê (ë _) p) (ê (ë _) p),← į (ê ĭ p)]
  refine Ļ ((Ŵ (ë _) (by linarith[ş x y,ἲ |x| |y|,ἒ |x| |y|]:|x-y| ≤ 2*ᾂ |x| |y|) (by linarith)).trans ?_)
  rw[Υ ĭ (ὥ (ë x))];exact Ñ ((ἔ |x| |y|).elim (λ h↦by rw[Ἑ h];linarith[ê (ë x) p]) (λ h↦by rw[ἕ h];linarith[ê (ë y) p])) (ê ĭ p)).trans ?_)
 have b:ß (λ a:W×W↦(Â |a.1|)^p):=(𝖔 (𝖓 (Á.comp â))) p
 have d:ß (λ a:W×W↦(Â |a.2|)^p):=(𝖔 (𝖓 (Á.comp Ü))) p
 rw[Ὂ _ _ œ,ύ b,Ἕ _ (𝖑 b),Ἕ _ (𝖑 d)]
 simp only[Ϻ,ϝ,ĸ];exact Ñ (ŗ (c P) (c Q)) ἡ
def 𝕵 {d n m:ℕ} (x:Ç n → Í d):Ç (Ê n m) → Í d:=λ i↦x ⟨i.1,ű i.2 (ῖ n m)⟩
def 𝕷 {d n m:ℕ} (y:Ç m → Í d):Ç (Ê n m) → Í d:=λ j↦y ⟨j.1,ű j.2 (ῑ n m)⟩
def 𝓆 (d n m:ℕ) (z:Ľ d n m) (θ:ž d):𝒿 (Ê n m):=(λ i↦Î θ (𝕵 z.1 i),λ j↦Î θ (𝕷 z.2 j))
lemma 𝓩 (d n m:ℕ):ß (ἣ (𝓆 d n m)):=(Ὁ _ λ i↦𝔎.measurable.comp ((𝖕 Ü) ((ἴ (⟨i.1,ű i.2 (ῖ n m)⟩:Ç n)).comp (â.comp â)))).prodMk (Ὁ _ λ j↦𝔎.measurable.comp ((𝖕 Ü) ((ἴ (⟨j.1,ű j.2 (ῑ n m)⟩:Ç m)).comp (Ü.comp â))))
def 𝕒 (d n m:ℕ) (p:W) (z:Ľ d n m):W:=∫ θ:ž d,𝔸 p (Ê n m) (𝓆 d n m z θ).1 (𝓆 d n m z θ).2 ∂Ú d
lemma V7 (d n m:ℕ) (p:W) (k:0 < d):ß (𝕒 d n m p):=by have:é (Ú d):=𝕣 k;exact ὂ (ὦ (((𝔃 p (Ê n m)).add ((𝔃 p (Ê n m)).comp Ρ)).comp (𝓩 d n m)).stronglyMeasurable)
set_option maxHeartbeats 1200000 in
lemma 𝓲:∀ p:W,1 ≤ p → ∃ C:W,0 < C ∧ ∃ E:ℕ,∀ d n m:ℕ,0 < d → 3 ≤ Ê n m → E ≤ Ê n m → ∀ b:W,0 < b → ć d n m p b ≤ Â (C*b*ä (Ê n m)):=by
 intro p y;obtain⟨E,_,K⟩:=Wz;refine⟨4*𝔗 p,by linarith[𝕘 y],E,λ d n m F J R b G↦?_⟩
 set N:=Ê n m;have Q:𝓖 N:=K N R;have:é (Ú d):=𝕣 F
 refine î ⟨𝕒 d n m p,V7 d n m p F⟩ (Ţ λ ⟨μ,hμ⟩↦Ţ λ ⟨ν,hν⟩↦?_)
 let c:ž d → Õ W:=λ θ↦(μ:Õ (Í d)).map (Î θ);let e:ž d → Õ W:=λ θ↦(ν:Õ (Í d)).map (Î θ)
 have k:∀ θ:ž d,ß (Î θ):=λ θ↦(𝔎.comp (Ö.prodMk đ)).measurable
 have t:∀ θ,é (c θ):=λ θ↦ἆ (𝖑 (k θ));have w:∀ θ,é (e θ):=λ θ↦ἆ (𝖑 (k θ))
 have D:=Xl y μ ν
 have s:∀ ρ:ϟ (Í d),ß (λ θ:ž d↦(∫⁻ x,(Â |Î θ x|)^(2*p) ∂(ρ:Õ (Í d)))^(1/2:W)):=λ ρ↦(ὓ ((𝖔 (𝖓 (Á.comp 𝔎.measurable))) (2*p))).pow_const _
 have g:∀ (ρ:ϟ (Í d)) (θ:ž d),∫⁻ r,(Â |r|)^(2*p) ∂((ρ:Õ (Í d)).map (Î θ))=∫⁻ x,(Â |Î θ x|)^(2*p) ∂(ρ:Õ (Í d)):=λ ρ θ↦à ((𝖔 (𝖓 Á)) (2*p)) (k θ)
 have o:æ p μ ν < ⊤:=Ἣ ((𝖚 (ŕ λ θ↦by have:=t θ;have:=w θ;simpa only[c,e,g] using XT y (c θ) (e θ))) (by rw[Ὂ _ _ œ,ύ (s μ)];rfl)) (Ἣ (Ñ (ŗ hμ hν) ἡ) (ΰ ἑ (Ὴ.mpr ⟨ἑ,ἑ⟩)))
 have P:ώ (λ θ↦𝖜 (É p (c θ) (e θ))) (Ú d):=⟨𝖒 (ὤ.comp D),by rw[ὸ];exact Ἣ (ŕ λ θ↦by rw[ů Ἂ];exact ⅉ) o⟩
 have U:(𝖜 (æ p μ ν))=∫ θ,(𝖜 (É p (c θ) (e θ))) ∂Ú d:=by rw[integral_toReal (𝖑 D) (K D o.ne)];rfl
 have S:∀ z:Ľ d n m,ώ (λ θ:ž d↦𝔸 p N (𝓆 d n m z θ).1 (𝓆 d n m z θ).2) (Ú d):=λ z↦by
  let B:W:=(∑ i:Ç N,‖𝕵 z.1 i‖)+(∑ j:Ç N,‖𝕷 z.2 j‖)+1
  refine ἧ (𝖒 (((𝔃 p N).add ((𝔃 p N).comp Ρ)).comp ((𝓩 d n m).comp ((𝖕 (Ó (a:=z))) ķ)))) (2*(2*B)^p) (ἐ λ θ↦?_)
  rw[Ζ,𝔸];have l:∀ v:Í d,|Î θ v| ≤ ‖v‖:=λ v↦(𝖚 (abs_real_inner_le_norm _ _)) (by rw[Ἁ.mp θ.2,İ])
  let u:=(𝓆 d n m z θ).1;let f:=(𝓆 d n m z θ).2
  have O:𝓍 u f ≤ B ∧ 𝓍 f u ≤ B:=by unfold 𝓍 B u f 𝓆;have Y:=Ĝ λ i (_:i∈(Þ:Finset (Ç N)))↦l (𝕵 z.1 i);have V:=Ĝ λ j (_:j∈(Þ:Finset (Ç N)))↦l (𝕷 z.2 j);exact⟨by linarith,by linarith⟩
  exact Ĥ (Ξ _ _) (by linarith[Ĥ (We y J u f) (Ŵ (by linarith[𝔫 u f]) (by linarith:2*𝓍 u f ≤ 2*B) (by linarith)),Ĥ (We y J f u) (Ŵ (by linarith[𝔫 f u]) (by linarith:2*𝓍 f u ≤ 2*B) (by linarith))])
 have T:∀ θ:ž d,Ἳ (λ z:Ľ d n m↦𝓆 d n m z θ) (Ğ n m μ ν) (𝓋 N (c θ) (e θ)):=λ θ↦
  let emb {q:ℕ} (L:N ≤ q):Ç N ↪ Ç q:=⟨λ i↦⟨i.1,ű i.2 L⟩,λ _ _ h↦Œ (by simpa using ã ⅆ h)⟩
  ((YG (μ:Õ (Í d)) (N:=N) (k θ)).comp (𝕁 (μ:Õ (Í d)) (emb (ῖ n m)))).prod ((YG (ν:Õ (Í d)) (N:=N) (k θ)).comp (𝕁 (ν:Õ (Í d)) (emb (ῑ n m))))
 let Ψ:Ľ d n m → ž d → Z:=λ z θ↦Â |𝔸 p N (𝓆 d n m z θ).1 (𝓆 d n m z θ).2-(𝖜 (É p (c θ) (e θ)))|
 have M:ß (ἣ Ψ):=𝖓 (Á.comp ((((𝔃 p N).add ((𝔃 p N).comp Ρ)).comp (𝓩 d n m)).sub ((ὤ.comp D).comp Ü)))
 have:é (Ğ n m μ ν):=by unfold Ğ;infer_instance
 refine (ŕ (g:=λ z↦∫⁻ θ,Ψ z θ ∂Ú d) λ z↦by change Â |𝕒 d n m p z-(𝖜 (æ p μ ν))| ≤ _;rw[𝕒,U,← ὁ (S z) P,← ὡ];exact (ὺ _).trans (ŕ λ θ↦by simp[Ψ,ὡ])).trans ?_
 rw[Ὣ (𝖑 M)];have H:0 ≤ ä N:=Č _
 refine (Ť (g:=λ θ↦Â (2*𝔗 p*ä N)*((∫⁻ x,(Â |Î θ x|)^(2*p) ∂(μ:Õ (Í d)))^(1/2:W)+(∫⁻ x,(Â |Î θ x|)^(2*p) ∂(ν:Õ (Í d)))^(1/2:W))) ?_).trans (by rw[Ὂ _ _ œ,ύ (s μ)];exact (𝖚 (Ñ (ŗ hμ hν) ἡ)) (by rw[← ŀ G.le G.le,← į (Ô (Ô ĭ (𝕘 y).le) H)];congr 1;ring))
 filter_upwards [K (s μ) (Ἣ hμ ἑ).ne,K (s ν) (Ἣ hν ἑ).ne] with θ hμθ hνθ
 have:=t θ;have:=w θ
 have A:∀ (ρ:ϟ (Í d)),(∫⁻ x,(Â |Î θ x|)^(2*p) ∂(ρ:Õ (Í d)))^(1/2:W) < ⊤ → ∫⁻ r,(Â |r|)^(2*p) ∂((ρ:Õ (Í d)).map (Î θ)) < ⊤:=λ ρ hρ↦by
  rw[g];by_contra htop;rw[ř,top_le_iff] at htop;rw[htop,Ῐ (by norm_num:(0:W) < 1/2)] at hρ;exact lt_irrefl ⊤ hρ
 rw[show ∫⁻ x,Ψ x θ ∂Ğ n m μ ν=∫⁻ xy:𝒿 N,Â |𝔸 p N xy.1 xy.2-(𝖜 (É p (c θ) (e θ)))| ∂(𝓋 N (c θ) (e θ)) from (𝖘 (T θ)) (𝖓 (Á.comp (((𝔃 p N).add ((𝔃 p N).comp Ρ)).sub Ó)))]
 refine (𝖚 (Vi y Q (c θ) (e θ) (A μ hμθ) (A ν hνθ))) ?_
 rw[show 2*𝔗 p*(𝒰 p (c θ)+𝒰 p (e θ))*ä N=(2*𝔗 p*ä N)*(𝒰 p (c θ)+𝒰 p (e θ)) by ring,į (Ô (Ô ĭ (𝕘 y).le) H)]
 unfold 𝒰;rw[ŀ Ἂ Ἂ,g μ θ,g ν θ,Ϧ hμθ.ne,Ϧ hνθ.ne]
end
end
end 𝖋
end
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12740.main := by
 intro p hp
 obtain ⟨c,hc,N1,h1⟩:=𝖊.έ p hp
 obtain ⟨C,hC,N2,h2⟩:=𝖋.𝓲 p hp
 exact ⟨c,C,hc,hC,max N1 N2,λ d n m hd h3 hN b hb↦⟨h1 d n m hd h3 (le_trans (le_max_left _ _) hN) b hb,h2 d n m hd h3 (le_trans (le_max_right _ _) hN) b hb⟩⟩
