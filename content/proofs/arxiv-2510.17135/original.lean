import OMAStatements.S_arxiv_2510_17135
open scoped BigOperators
namespace P2510
universe u
section
open Finset
section CoreDefsBody
open Finset
def zA:ℕ→ℕ
 | 0=>1
 | n+1=>(2*n+1)*zA n
@[simp] lemma oddDF_zero:zA 0=1:=rfl
@[simp] lemma oddDF_succ (n:ℕ):zA (n+1)=(2*n+1)*zA n:=rfl
lemma vb (n:ℕ):0 < zA n:=by induction n with | zero=>simp | succ k ih=>exact Nat.mul_pos (by omega) ih
lemma xn (n:ℕ):(0:ℝ) < (zA n:ℝ):=Nat.cast_pos.mpr (vb n)
abbrev PM (V:Type*):={p:Equiv.Perm V // p*p=1∧∀ u:V,p u≠u}
noncomputable instance instFintypePM (V:Type*) [Finite V]:Fintype (PM V):=Fintype.ofFinite _
abbrev xx (V:Type*):={e:Finset V // e.card=2}
section cd_V
variable {V:Type*}
lemma kd (p:PM V):p.val*p.val=1:=p.2.1
lemma zf (p:PM V) (u:V):p.val (p.val u)=u:=by simpa [Equiv.Perm.mul_apply] using congr_arg (fun f:Equiv.Perm V=>f u) p.2.1
lemma wU (p:PM V):p.val⁻¹=p.val:=inv_eq_iff_mul_eq_one.mpr p.2.1
lemma qC (p:PM V) (u:V):p.val u≠u:=p.2.2 u
lemma zX (p:PM V) {u v:V} (h:p.val u=v):p.val v=u:=by rw[← h,zf]
lemma kv {p q:PM V} (h:∀ u,p.val u=q.val u):p=q:=Subtype.ext (Equiv.Perm.ext h)
lemma z8 [DecidableEq V] (p q:PM V) (u:V):(p.val*q.val) u=u↔q.val u=p.val u:=by rw[Equiv.Perm.mul_apply];exact ⟨fun h=>by have:=congr_arg p.val h;rwa [zf] at this,fun h=>by rw[h,zf]⟩
end cd_V
section cd_VW
variable {V W:Type*}
lemma wV (e:V≃ W) (σ τ:Equiv.Perm V):e.permCongr (σ*τ)=e.permCongr σ*e.permCongr τ:=by ext w;simp
lemma cL (e:V≃ W):e.permCongr (1:Equiv.Perm V)=1:=by ext w;simp
lemma we (e:V≃ W) (p:PM V):e.permCongr p.val*e.permCongr p.val=1∧∀ w,e.permCongr p.val w≠w:=
 ⟨by rw[← wV,p.2.1,cL],fun w hw=>p.2.2 (e.symm w) (e.injective (by simpa using hw))⟩
def zq (e:V≃ W):PM V≃ PM W:=
 ⟨fun p=>⟨e.permCongr p.val,we e p⟩,fun q=>⟨e.symm.permCongr q.val,we e.symm q⟩,
  fun _=>kv fun _=>by simp,fun _=>kv fun _=>by simp⟩
@[simp] lemma pmCongr_apply_val (e:V≃ W) (p:PM V) (w:W):(zq e p).val w=e (p.val (e.symm w)):=rfl
lemma wI (e:V≃ W) (p:PM V):(zq e p).val=e.permCongr p.val:=rfl
lemma c6 (e:V≃ W):(zq e).symm=zq e.symm:=by ext q v;rfl
end cd_VW
section cd_Vdec
variable {V:Type*} [DecidableEq V]
def qx {u v:V} (huv:u≠v) (p':PM {w:V // w≠u∧w≠v}):PM V:=
 ⟨Equiv.swap u v*Equiv.Perm.ofSubtype p'.val,by
   have hd:(Equiv.swap u v).Disjoint (Equiv.Perm.ofSubtype p'.val):=fun w =>
     if hw:w=u∨w=v then Or.inr (Equiv.Perm.ofSubtype_apply_of_not_mem p'.val (by rcases hw with rfl | rfl<;>simp))
     else Or.inl (Equiv.swap_apply_of_ne_of_ne (not_or.mp hw).1 (not_or.mp hw).2)
   refine ⟨by rw[mul_assoc,← mul_assoc (Equiv.Perm.ofSubtype p'.val),hd.commute.symm.eq,mul_assoc,← map_mul,p'.2.1,map_one,mul_one,Equiv.swap_mul_self],fun w => ?_⟩
   by_cases hwu:w=u
   · subst hwu;rw[Equiv.Perm.mul_apply,Equiv.Perm.ofSubtype_apply_of_not_mem p'.val (by simp),Equiv.swap_apply_left];exact huv.symm
   · by_cases hwv:w=v
     · subst hwv;rw[Equiv.Perm.mul_apply,Equiv.Perm.ofSubtype_apply_of_not_mem p'.val (by simp),Equiv.swap_apply_right];exact huv
     · have hm:w≠u∧w≠v:=⟨hwu,hwv⟩
       rw[Equiv.Perm.mul_apply,Equiv.Perm.ofSubtype_apply_of_mem p'.val hm,Equiv.swap_apply_of_ne_of_ne (p'.val ⟨w,hm⟩).2.1 (p'.val ⟨w,hm⟩).2.2]
       exact fun h=>p'.2.2 ⟨w,hm⟩ (Subtype.ext h)⟩
lemma zR {u v:V} (huv:u≠v) (p':PM {w:V // w≠u∧w≠v}):(qx huv p').val u=v:=by simp[qx,Equiv.Perm.ofSubtype_apply_of_not_mem p'.val (by simp:¬(u≠u∧u≠v))]
lemma yA {u v:V} (huv:u≠v) (p':PM {w:V // w≠u∧w≠v}):(qx huv p').val v=u:=by simp[qx,Equiv.Perm.ofSubtype_apply_of_not_mem p'.val (by simp:¬(v≠u∧v≠v))]
lemma kn {u v:V} (huv:u≠v) (p':PM {w:V // w≠u∧w≠v}) (w:{w:V // w≠u∧w≠v}):(qx huv p').val w.val=(p'.val w).val:=by
 simp only[qx,Equiv.Perm.mul_apply,Equiv.Perm.ofSubtype_apply_coe];exact Equiv.swap_apply_of_ne_of_ne (p'.val w).2.1 (p'.val w).2.2
def zS {u v:V} (huv:u≠v):{p:PM V // p.val u=v}≃ PM {w:V // w≠u∧w≠v} where
 toFun p:=⟨Equiv.Perm.subtypePerm p.1.val fun w =>
   ⟨fun hw => ⟨fun h => hw.2 (by rw [h, p.2]), fun h => hw.1 (by rw [h, zX p.1 p.2])⟩,
    fun hw=>⟨fun h=>hw.2 (by rw[← zf p.1 w,h,p.2]),fun h=>hw.1 (by rw[← zf p.1 w,h,zX p.1 p.2])⟩⟩,
   ⟨by ext w;exact zf p.1 w.1,fun w hw=>qC p.1 w.1 (congr_arg Subtype.val hw)⟩⟩
 invFun p':=⟨qx huv p',zR huv p'⟩
 left_inv p:=Subtype.ext<|kv fun w=>by
   by_cases hwu:w=u;· subst hwu;rw[zR,p.2]
   · by_cases hwv:w=v;· subst hwv;rw[yA,zX p.1 p.2]
     · exact kn huv _ ⟨w,hwu,hwv⟩
 right_inv p':=kv fun w=>Subtype.ext (kn huv p' w)
def z5 {V:Type*} [DecidableEq V] (e:Finset V) (p:PM V):Prop:=∀ u∈ e,p.val u∈ e
lemma jg {u v:V} (huv:u≠v) (p:PM V):z5 ({u,v}:Finset V) p↔p.val u=v:=by
 have _:=huv
 exact ⟨fun h => (mem_insert.mp (h u (by simp))).elim (fun h1 => (qC p u h1).elim) mem_singleton.mp,
   fun h w hw=>by rcases mem_insert.mp hw with rfl | h2;exact mem_insert_of_mem (mem_singleton.mpr h);exact mem_insert.mpr (Or.inl (mem_singleton.mp h2 ▸ zX p h))⟩
lemma kj {e:Finset V} (he:e.card=2) (p:PM V) (h:z5 e p) {u:V} (hu:u∈ e):e={u,p.val u}:=
 (eq_of_subset_of_card_le (fun _ hx => by rcases mem_insert.mp hx with rfl | hx; exact hu; exact mem_singleton.mp hx ▸ h u hu)
   (by rw[he,card_pair (qC p u).symm])).symm
abbrev zB (V:Type*) [DecidableEq V] (r:ℕ):=
 {M:Finset (Finset V) // M.card=r∧(∀ e∈ M,e.card=2)∧(M:Set (Finset V)).PairwiseDisjoint id}
def zP {r:ℕ} (M:zB V r) (p:PM V):Prop:=∀ e∈ M.val,z5 e p
noncomputable def kU {r:ℕ} (M:zB V r):PM V→ℝ:=by classical exact fun p=>if zP M p then 1 else 0
def qw (r:ℕ):Submodule ℝ (PM V→ℝ):=Submodule.span ℝ (Set.range (kU (V:=V) (r:=r)))
def zh {V:Type*} [DecidableEq V] (S:Finset V) (p:PM V):Prop:=∀ u∈ S,p.val u∈ S
lemma cM (r:PM V) (x w:V):w∈({x,r.val x}:Finset V)↔r.val w∈({x,r.val x}:Finset V):=by
 simp only[mem_insert,mem_singleton]
 exact ⟨by rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (zf r x),
        by rintro (h | h);exact Or.inr (zX r h).symm;exact Or.inl (r.val.injective h)⟩
lemma d5 (r:PM V) (x y w:V):w∈({x,r.val x,y,r.val y}:Finset V)↔r.val w∈({x,r.val x,y,r.val y}:Finset V):=by
 have:({x,r.val x,y,r.val y}:Finset V)={x,r.val x} ∪ {y,r.val y}:=by ext z;simp only[mem_insert,mem_singleton,mem_union];tauto
 rw[this,mem_union,mem_union];exact or_congr (cM r x w) (cM r y w)
def wW (p:PM V) {S:Finset V} (hS:∀ w,w∈ S↔p.val w∈ S):PM {w // w∉ S}:=
 ⟨Equiv.Perm.subtypePerm p.val fun w=>not_congr (hS w).symm,
  ⟨by ext w;exact zf p w.1,fun w h=>qC p w.1 (congr_arg Subtype.val h)⟩⟩
def d6 (r:PM V) (x y:V) (hxy:x≠y) (hrxy:r.val x≠y):Fin 4≃{w:V // w∈({x,r.val x,y,r.val y}:Finset V)}:=
 have h1:=qC r x;have h2:=qC r y;have h3:r.val y≠x:=fun h=>hrxy (zX r h);have h4:r.val y≠r.val x:=fun h=>hxy (r.val.injective h).symm
 ⟨fun i => match i with | ⟨0, _⟩ => ⟨x, by simp⟩ | ⟨1, _⟩ => ⟨r.val x, by simp⟩ | ⟨2, _⟩ => ⟨y, by simp⟩ | ⟨3, _⟩ => ⟨r.val y, by simp⟩,
  fun ⟨w,_⟩=>if w=x then 0 else if w=r.val x then 1 else if w=y then 2 else 3,
  fun i=>by fin_cases i<;>simp[h1,hxy.symm,hrxy.symm,h3,h4,h2],
  fun ⟨w,hw⟩=>by simp only[mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl | rfl<;>simp[h1,hxy.symm,hrxy.symm,h3,h4,h2]⟩
end cd_Vdec
noncomputable instance instFintypePMatch (V:Type*) [Fintype V] [DecidableEq V] (r:ℕ):Fintype (zB V r):=Fintype.ofFinite _
section cd_a
variable {α:Type*} [Fintype α]
def zg (A:Matrix α α ℝ) (x:α→ℝ):ℝ:=dotProduct x (A.mulVec x)
def zc (x:α→ℝ):ℝ:=∑ a:α,x a^2
lemma zu (x:α→ℝ):0≤ zc x:=sum_nonneg fun _ _=>sq_nonneg _
lemma zv (x:α→ℝ):zc x=dotProduct x x:=by simp[zc,dotProduct,sq]
lemma qV (x:α→ℝ):zc x=0↔x=0:=
 ⟨fun h=>funext fun a=>sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _=>sq_nonneg _).mp h a (mem_univ a)),by rintro rfl;simp[zc]⟩
lemma zC {A:Matrix α α ℝ} (hA:A.transpose=A) (x y:α→ℝ):dotProduct x (A.mulVec y)=dotProduct y (A.mulVec x):=by
 simp only[dotProduct,Matrix.mulVec,mul_sum];rw[sum_comm]
 exact sum_congr rfl fun j _=>sum_congr rfl fun i _=>by rw[show A i j=A j i by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA j) i];ring
lemma kH {A:Matrix α α ℝ} (hA:A.transpose=A) (x y:α→ℝ):zg A (x+y)=zg A x+2*dotProduct x (A.mulVec y)+zg A y:=by simp only[zg,Matrix.mulVec_add,add_dotProduct,dotProduct_add];rw[zC hA y x];ring
lemma kE {A:Matrix α α ℝ} (hA:A.transpose=A) (S:Submodule ℝ (α→ℝ)) (hinv:∀ u∈ S,A.mulVec u∈ S) {u v:α→ℝ} (hu:u∈ S) (hv:∀ w∈ S,dotProduct v w=0):zg A (u+v)=zg A u+zg A v:=by rw[kH hA u v,zC hA u v,hv (A.mulVec u) (hinv u hu)];ring
lemma zZ {u v:α→ℝ} (h:dotProduct u v=0):zc (u+v)=zc u+zc v:=by rw[zv,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u,h,zv,zv];ring
lemma kf (S:Submodule ℝ (α→ℝ)) (x:α→ℝ):∃ u∈ S,∃ v:α→ℝ,(∀ w∈ S,dotProduct v w=0)∧x=u+v:=by
 let e:(α→ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ α:=(WithLp.linearEquiv 2 ℝ (α→ℝ)).symm
 obtain ⟨_,⟨u,hu,rfl⟩,z,hz,hsum⟩:=Submodule.exists_add_mem_mem_orthogonal (K:=S.map e.toLinearMap) (e x)
 refine ⟨u,hu,e.symm z,fun w hw => ?_,by simpa [map_add] using congr_arg e.symm hsum⟩
 have h1 : @inner ℝ _ _ z (e w)=0:=by rw[real_inner_comm];exact hz (e w) ⟨w,hw,rfl⟩
 rw[EuclideanSpace.inner_eq_star_dotProduct] at h1;simpa [star_trivial,dotProduct_comm,e] using h1
lemma v3 {A:Matrix α α ℝ} (hA:A.transpose=A) (W:Submodule ℝ (α→ℝ)) (hW:∀ x∈ W,A.mulVec x∈ W) (c_lo c_hi:ℝ) (heig:∀ v∈ W,v≠0→∀ lam:ℝ,A.mulVec v=lam•v→ c_lo≤ lam∧lam≤ c_hi):∀ x∈ W,c_lo*zc x≤ zg A x∧zg A x≤ c_hi*zc x:=by
 let e:(α→ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ α:=(WithLp.linearEquiv 2 ℝ (α→ℝ)).symm;let K:Submodule ℝ (EuclideanSpace ℝ α):=W.map e.toLinearMap
 let T:K →ₗ[ℝ] K:=
   { toFun := fun v => ⟨e (A.mulVec (e.symm v.1)), by obtain ⟨w, hw, h7⟩ := v.2; exact ⟨A.mulVec w, hW w hw, by rw [show e.symm v.1 = w by rw [← h7]; simp]; rfl⟩⟩
     map_add':=fun _ _=>Subtype.ext (by simp[Matrix.mulVec_add])
     map_smul':=fun _ _=>Subtype.ext (by simp[Matrix.mulVec_smul]) }
 have h4:T.IsSymmetric:=fun u v=>by
   simp only[Submodule.coe_inner,T,LinearMap.coe_mk,AddHom.coe_mk,EuclideanSpace.inner_eq_star_dotProduct,star_trivial];change dotProduct v.1.ofLp (A.mulVec u.1.ofLp)=dotProduct (A.mulVec v.1.ofLp) u.1.ofLp;rw[dotProduct_comm (A.mulVec v.1.ofLp)];exact zC hA v.1.ofLp u.1.ofLp
 let d:=Module.finrank ℝ K;let b:=h4.eigenvectorBasis (n:=d) rfl;let lam:=h4.eigenvalues (n:=d) rfl
 have h3:∀ i,c_lo≤ lam i∧lam i≤ c_hi:=fun i=>by
   obtain ⟨w,hw,h8⟩:=(b i).2
   have h1:e.symm (b i).1=w:=by rw[← h8];simp
   have h5:e.symm (b i).1≠0:=fun h0=>by have h2:b i=0:=Subtype.ext (by simpa using congr_arg e h0);have:=b.orthonormal.1 i;simp[h2] at this
   have h6:T (b i)=(lam i)•b i:=h4.apply_eigenvectorBasis rfl i
   exact heig _ (h1 ▸ hw) h5 (lam i) (by simpa [T] using congr_arg (fun z:K=>e.symm z.1) h6)
 intro x hx;let kx:K:=⟨e x,⟨x,hx,rfl⟩⟩
 have hq:zg A x=∑ i,lam i*(@inner ℝ K _ (b i) kx)^2:=by
   rw[← show @inner ℝ K _ kx (T (∑ i,@inner ℝ K _ (b i) kx•b i))=zg A x by
     rw[b.sum_repr' kx];simp only[Submodule.coe_inner,T,LinearMap.coe_mk,AddHom.coe_mk,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,kx];exact dotProduct_comm _ _,
     map_sum,inner_sum]
   refine sum_congr rfl fun i _ => ?_
   rw[map_smul,show T (b i)=(lam i)•b i from h4.apply_eigenvectorBasis rfl i];simp only[Submodule.coe_inner,Submodule.coe_smul];rw[real_inner_smul_right,real_inner_smul_right,real_inner_comm];simp only[← Submodule.coe_inner];ring
 have hn:zc x=∑ i,(@inner ℝ K _ (b i) kx)^2:=by
   rw[← show @inner ℝ K _ (∑ i,@inner ℝ K _ (b i) kx•b i) kx=zc x by
     rw[b.sum_repr' kx];simp only[Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,kx];exact (zv x).symm,
     sum_inner]
   exact sum_congr rfl fun i _=>by simp only[Submodule.coe_inner,Submodule.coe_smul];rw[real_inner_smul_left];simp only[← Submodule.coe_inner,sq]
 rw[hq,hn,mul_sum,mul_sum]
 exact ⟨sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (h3 i).1 (sq_nonneg _),sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (h3 i).2 (sq_nonneg _)⟩
lemma yL [DecidableEq α] {K:Matrix α α ℝ} (hK:K.transpose=K) (lo hi:ℝ) (hlo:∀ i:α,lo≤ K i i-∑ j∈ univ.erase i,|K i j|) (hhi:∀ i:α,K i i+∑ j∈ univ.erase i,|K i j|≤ hi) (y:α→ℝ):lo*zc y≤ zg K y∧zg K y≤ hi*zc y:=by
 have h3:∀ i j,K i j=K j i:=fun i j=>by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hK j) i
 have h0:zg K y=(∑ i,K i i*y i^2)+∑ i,∑ j,if j≠i then K i j*(y i*y j) else 0:=by
   simp only[zg,dotProduct,Matrix.mulVec,mul_sum,← sum_add_distrib]
   refine sum_congr rfl fun i _ => ?_;rw[← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_univ i)]
   simp only[ne_eq,not_true_eq_false,ite_false,zero_add];congr 1;· ring
   · exact sum_congr rfl fun j hj=>by rw[if_pos (mem_erase.mp hj).1];ring
 have hR:(∑ i,(∑ j∈ univ.erase i,|K i j|)*y i^2)=∑ i,∑ j,if j≠i then |K i j| * y i^2 else 0:=
   sum_congr rfl fun i _=>by rw[sum_ite,sum_const_zero,add_zero,sum_mul];exact sum_congr (by ext j;simp) fun _ _=>rfl
 have h4:∀ s:ℝ,s^2=1→0≤∑ i,∑ j,if j≠i then |K i j| * y i^2+s*(K i j*(y i*y j)) else 0:=fun s hs=>by
   have h5:(∑ i,∑ j,if j≠i then |K i j| * y i^2+s*(K i j*(y i*y j)) else 0) =
       ∑ i,∑ j,if j≠i then |K i j| * y j^2+s*(K i j*(y i*y j)) else 0:=by
     rw[sum_comm];exact sum_congr rfl fun j _=>sum_congr rfl fun i _ =>
       if h:j=i then by simp[h] else by simp only[ne_eq,h,Ne.symm h,not_false_eq_true,if_true,h3];ring
   have h2:0≤(∑ i,∑ j,if j≠i then |K i j| * y i^2+s*(K i j*(y i*y j)) else 0) +
       ∑ i,∑ j,if j≠i then |K i j| * y j^2+s*(K i j*(y i*y j)) else 0:=by
     rw[← sum_add_distrib];refine sum_nonneg fun i _ => ?_;rw[← sum_add_distrib];refine sum_nonneg fun j _ => ?_
     split_ifs
     · rcases sq_eq_one_iff.mp hs with rfl | rfl<;>rcases le_or_gt 0 (K i j) with h | h
       · rw[abs_of_nonneg h];nlinarith [mul_nonneg h (sq_nonneg (y i+y j))]
       · rw[abs_of_neg h];nlinarith [mul_nonneg (neg_nonneg.mpr h.le) (sq_nonneg (y i-y j))]
       · rw[abs_of_nonneg h];nlinarith [mul_nonneg h (sq_nonneg (y i-y j))]
       · rw[abs_of_neg h];nlinarith [mul_nonneg (neg_nonneg.mpr h.le) (sq_nonneg (y i+y j))]
     · norm_num
   linarith
 have h1:∀ s:ℝ,(∑ i,∑ j,if j≠i then |K i j| * y i^2+s*(K i j*(y i*y j)) else 0) =
     (∑ i,(∑ j∈ univ.erase i,|K i j|)*y i^2)+s*∑ i,∑ j,if j≠i then K i j*(y i*y j) else 0:=fun s=>by
   rw[hR,mul_sum,← sum_add_distrib];exact sum_congr rfl fun _ _=>by rw[mul_sum,← sum_add_distrib];exact sum_congr rfl fun _ _=>by split_ifs<;>ring
 have hp:=h4 1 (by norm_num);have hm:=h4 (-1) (by norm_num);rw[h1 1] at hp;rw[h1 (-1)] at hm;rw[h0]
 refine ⟨?_,?_⟩
 · have:=sum_le_sum fun i (_:i∈ univ)=>mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg (y i))
   simp only[sub_mul,sum_sub_distrib,← mul_sum] at this;rw[zc];linarith
 · have:=sum_le_sum fun i (_:i∈ univ)=>mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg (y i))
   simp only[add_mul,sum_add_distrib,← mul_sum] at this;rw[zc];linarith
end cd_a
section cd_ab
variable {α β:Type*}
def wX (A:Matrix α α ℝ) (B:Matrix β β ℝ):Matrix (α×β) (α×β) ℝ:=fun p q=>A p.1 q.1*B p.2 q.2
lemma co {A:Matrix α α ℝ} {B:Matrix β β ℝ} (hA:A.transpose=A) (hB:B.transpose=B):(wX A B).transpose=wX A B:=by
 ext ⟨a1,b1⟩ ⟨a2,b2⟩;simp only[Matrix.transpose_apply,wX]
 rw [show A a2 a1 = A a1 a2 by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA a1) a2,
     show B b2 b1=B b1 b2 by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hB b1) b2]
variable [Fintype α] [Fintype β]
noncomputable def p11 (x:α×β→ℝ):α×β→ℝ:=
 let avg:=(∑ p:α×β,x p)/((Fintype.card α:ℝ)*(Fintype.card β:ℝ));fun _=>avg
noncomputable def p10 {α β:Type*} [Fintype α] [Fintype β] (x:α×β→ℝ):α×β→ℝ:=fun p=>(∑ a:α,x (a,p.2))/(Fintype.card α:ℝ)
noncomputable def p01 {α β:Type*} [Fintype α] [Fintype β] (x:α×β→ℝ):α×β→ℝ:=fun p=>(∑ b:β,x (p.1,b))/(Fintype.card β:ℝ)
lemma xJ [Nonempty α] [Nonempty β] {A:Matrix α α ℝ} {B:Matrix β β ℝ} (hA:A.transpose=A) (hB:B.transpose=B) {a0 b0:ℝ} (hA1:∀ a:α,∑ a':α,A a a'=a0) (hB1:∀ b:β,∑ b':β,B b b'=b0) (x:α×β→ℝ):let x11:=p11 x
   let x1p:=fun p=>p10 x p-p11 x p
   let xp1:=fun p=>p01 x p-p11 x p
   let xpp:=fun p=>x p-p10 x p-p01 x p+p11 x p
   zg (wX A B) x =
     a0*b0*zc x11
     + a0*(∑ a:α,zg B (fun b=>x1p (a,b)))
     + b0*(∑ b:β,zg A (fun a=>xp1 (a,b)))
     + zg (wX A B) xpp
   ∧ zc x=zc x11+zc x1p+zc xp1+zc xpp
   ∧ zc (p10 x)=zc x11+zc x1p
   ∧ zc (p01 x)=zc x11+zc xp1
   ∧ (∀ a:α,∑ b:β,x1p (a,b)=0)
   ∧ (∀ b:β,∑ a:α,xp1 (a,b)=0)
   ∧ (∀ b:β,∑ a:α,xpp (a,b)=0)
   ∧ (∀ a:α,∑ b:β,xpp (a,b)=0):=by
 have hm:(Fintype.card α:ℝ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero;have hn:(Fintype.card β:ℝ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero;intro x11 x1p xp1 xpp;let a_:=Classical.arbitrary α;let b_:=Classical.arbitrary β
 have ha:∀ b,∑ a,p10 x (a,b)=∑ a,x (a,b):=fun b=>by simp[p10,mul_div_cancel₀ _ hm]
 have hb:∀ a,∑ b,p01 x (a,b)=∑ b,x (a,b):=fun a=>by simp[p01,mul_div_cancel₀ _ hn]
 have h3:∀ a,∑ b,p11 x (a,b)=∑ b,p10 x (a,b):=fun a=>by simp only[p10,p11,sum_const,card_univ,nsmul_eq_mul,← sum_div,Fintype.sum_prod_type_right];field_simp
 have h4:∀ b,∑ a,p11 x (a,b)=∑ a,p01 x (a,b):=fun b=>by simp only[p01,p11,sum_const,card_univ,nsmul_eq_mul,← sum_div,Fintype.sum_prod_type];field_simp
 have h9:∀ a,∑ b,x1p (a,b)=0:=fun a=>by simp[x1p,sum_sub_distrib,h3]
 have h1:∀ b,∑ a,xp1 (a,b)=0:=fun b=>by simp[xp1,sum_sub_distrib,h4]
 have h2:∀ b,∑ a,xpp (a,b)=0:=fun b=>by simp[xpp,sum_add_distrib,sum_sub_distrib,ha,h4]
 have h7:∀ a,∑ b,xpp (a,b)=0:=fun a=>by simp[xpp,sum_add_distrib,sum_sub_distrib,hb,h3]
 let g1p (b:β):=a0*∑ b',B b b'*x1p (a_,b');let gp1 (a:α):=b0*∑ a',A a a'*xp1 (a',b_)
 have h5:(wX A B).mulVec x11=(a0*b0)•x11:=by
   ext ⟨a,b⟩;simp only[Matrix.mulVec,dotProduct,wX,x11,p11,Fintype.sum_prod_type,Pi.smul_apply,smul_eq_mul]
   simp_rw[← sum_mul,← mul_sum,hB1,← sum_mul,hA1]
 have h0:(wX A B).mulVec x1p=fun p=>g1p p.2:=by
   ext ⟨a,b⟩;simp only[Matrix.mulVec,dotProduct,wX,Fintype.sum_prod_type,g1p]
   have hc:∀ a' b',A a a'*B b b'*x1p (a',b')=A a a'*(B b b'*x1p (a_,b')):=fun _ _=>mul_assoc _ _ _
   simp_rw[hc,← mul_sum,← sum_mul,hA1]
 have h6:(wX A B).mulVec xp1=fun p=>gp1 p.1:=by
   ext ⟨a,b⟩;simp only[Matrix.mulVec,dotProduct,wX,Fintype.sum_prod_type,gp1];rw[sum_comm]
   have hc:∀ a' b',A a a'*B b b'*xp1 (a',b')=B b b'*(A a a'*xp1 (a',b_)):=fun a' b'=>by change A a a'*B b b'*xp1 (a',b_)=_;ring
   simp_rw[hc,← mul_sum,← sum_mul,hB1]
 have hd:∀ (f:α×β→ℝ) (c:α→ℝ),(∀ a,∑ b,f (a,b)=0)→ dotProduct f (fun p=>c p.1)=0:=
   fun _ _ hf=>by simp[dotProduct,Fintype.sum_prod_type,← sum_mul,hf]
 have h8:∀ (f:α×β→ℝ) (c:β→ℝ),(∀ b,∑ a,f (a,b)=0)→ dotProduct f (fun p=>c p.2)=0:=
   fun _ _ hf=>by simp[dotProduct,Fintype.sum_prod_type_right,← sum_mul,hf]
 have he:dotProduct x1p x11=0:=hd x1p (fun _=>_) h9
 have hg:dotProduct xp1 x11=0:=h8 xp1 (fun _=>_) h1
 have hl:dotProduct xpp x11=0:=h8 xpp (fun _=>_) h2
 have ho:dotProduct xp1 x1p=0:=h8 xp1 (fun b=>x1p (a_,b)) h1
 have hp:dotProduct xpp x1p=0:=h8 xpp (fun b=>x1p (a_,b)) h2
 have hq:dotProduct xpp xp1=0:=hd xpp (fun a=>xp1 (a,b_)) h7
 have hh:∀ f,dotProduct f x11=0→ dotProduct f ((wX A B).mulVec x11)=0:=fun f h=>by rw[h5,dotProduct_smul,h,smul_zero]
 have hK:=co hA hB
 have hi:zg (wX A B) x11=a0*b0*zc x11:=by rw[zg,h5,dotProduct_smul,smul_eq_mul,zv]
 have hj:zg (wX A B) x1p=a0*∑ a,zg B (fun b=>x1p (a,b)):=by
   rw[zg,h0,dotProduct,Fintype.sum_prod_type,mul_sum];refine sum_congr rfl fun a _ => ?_
   simp only[g1p,zg,dotProduct,Matrix.mulVec,mul_sum];exact sum_congr rfl fun _ _=>sum_congr rfl fun b' _=>by rw[show x1p (a_,b')=x1p (a,b') from rfl];ring
 have hk:zg (wX A B) xp1=b0*∑ b,zg A (fun a=>xp1 (a,b)):=by
   rw[zg,h6,dotProduct,Fintype.sum_prod_type_right,mul_sum];refine sum_congr rfl fun b _ => ?_
   simp only[gp1,zg,dotProduct,Matrix.mulVec,mul_sum];exact sum_congr rfl fun _ _=>sum_congr rfl fun a' _=>by rw[show xp1 (a',b_)=xp1 (a',b) from rfl];ring
 have hx:x=(x11+x1p)+(xp1+xpp):=by ext p;simp only[Pi.add_apply,x11,x1p,xp1,xpp];ring
 refine ⟨?_,?_,?_,?_,h9,h1,h2,h7⟩
 · rw[hx,kH hK,kH hK,kH hK,Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
     zC hK x11 x1p,hh _ he,zC hK x11 xp1,hh _ hg,zC hK x11 xpp,hh _ hl,
     zC hK x1p xp1,h0,h8 xp1 g1p h1,zC hK x1p xpp,h0,h8 xpp g1p h2,
     zC hK xp1 xpp,h6,hd xpp gp1 h7,hi,hj,hk];ring
 · rw [hx, zZ (by rw [dotProduct_comm, add_dotProduct, dotProduct_add, dotProduct_add, hg, hl, ho, hp]; ring),
     zZ (dotProduct_comm x1p x11 ▸ he),zZ (dotProduct_comm xpp xp1 ▸ hq)];ring
 · rw[show p10 x=x11+x1p by ext p;simp[x11,x1p],zZ (dotProduct_comm x1p x11 ▸ he)]
 · rw[show p01 x=x11+xp1 by ext p;simp[x11,xp1],zZ (dotProduct_comm xp1 x11 ▸ hg)]
end cd_ab
section cd_Vfd
variable {V:Type*} [Fintype V] [DecidableEq V]
def zj (μ:Multiset ℕ) (p q:PM V):Prop:=
 let σ:=p.val*q.val
 σ.cycleType+Multiset.replicate (Fintype.card V-σ.support.card) 1=μ+μ
lemma yM (μ:Multiset ℕ) (p q:PM V):zj μ p q↔zj μ q p:=by
 have h0:(p.val*q.val)⁻¹=q.val*p.val:=by rw[mul_inv_rev,wU,wU]
 simp only[zj];rw[← h0,Equiv.Perm.cycleType_inv,Equiv.Perm.support_inv]
noncomputable def zO (μ:Multiset ℕ):Matrix (PM V) (PM V) ℝ:=by classical exact fun p q=>if zj μ p q then 1 else 0
lemma qg (μ:Multiset ℕ):(zO (V:=V) μ).transpose=zO μ:=by ext p q;classical simp[zO,Matrix.transpose_apply,yM]
lemma wG (p q:PM V):∃ π:Equiv.Perm V,zq π p=q:=by
 have h0:∀ (r:PM V) k,k∈ r.val.cycleType→ k=2:=fun r k hk=>by
   have:=Equiv.Perm.two_le_of_mem_cycleType hk
   have:=Nat.le_of_dvd (by norm_num:0 < 2) (dvd_trans (Equiv.Perm.dvd_of_mem_cycleType hk) (orderOf_dvd_of_pow_eq_one (by rw[sq];exact r.2.1)))
   omega
 have h2:∀ r:PM V,2*r.val.cycleType.card=Fintype.card V:=fun r=>by
   have h1:=Equiv.Perm.sum_cycleType r.val
   rw[Multiset.eq_replicate.mpr ⟨rfl,h0 r⟩,Multiset.sum_replicate,smul_eq_mul,
     show r.val.support=univ by ext u;simp[Equiv.Perm.mem_support,qC],card_univ] at h1;omega
 have h3:p.val.cycleType=q.val.cycleType:=by rw[Multiset.eq_replicate.mpr ⟨rfl,h0 p⟩,Multiset.eq_replicate.mpr ⟨rfl,h0 q⟩];congr 1;linarith [h2 p,h2 q]
 obtain ⟨π,hπ⟩:=isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr h3)
 exact ⟨π,kv fun w=>by simp[← hπ,Equiv.Perm.mul_apply]⟩
lemma kO (p q:PM V) (S1 S2:Finset V) (hpS1:∀ w,w∈ S1↔p.val w∈ S1) (hqS2:∀ w,w∈ S2↔q.val w∈ S2) (f:{w:V // w∈ S1}≃{w:V // w∈ S2}) (hf:∀ w:{w:V // w∈ S1},q.val (f w).val=(f ⟨p.val w.val,(hpS1 w.val).mp w.property⟩).val):∃ π:Equiv.Perm V,zq π p=q∧∀ (w:V) (hw:w∈ S1),π w=(f ⟨w,hw⟩).val:=by
 let eC:{w // w∉ S1}≃{w // w∉ S2}:=Fintype.equivOfCardEq (by rw[Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_congr f])
 obtain ⟨πC,hπC⟩:=wG (zq eC (wW p hpS1)) (wW q hqS2)
 let g:=eC.trans πC
 have hg:zq g (wW p hpS1)=wW q hqS2:=by rw[← hπC];exact kv fun _=>rfl
 let π:Equiv.Perm V:=(Equiv.sumCompl (·∈ S1)).symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl (·∈ S2)))
 have h0:∀ (w:V) (hw:w∈ S1),π w=(f ⟨w,hw⟩).1:=fun w hw=>by simp[π,Equiv.sumCompl_symm_apply_of_pos hw]
 refine ⟨π,kv fun w => ?_,h0⟩;rw[pmCongr_apply_val]
 by_cases hw:w∈ S2
 · rw [show π.symm w = (f.symm ⟨w, hw⟩).1 by simp [π, Equiv.sumCompl_symm_apply_of_pos hw],
     h0 _ ((hpS1 _).mp (f.symm ⟨w,hw⟩).2),← hf (f.symm ⟨w,hw⟩)];simp
 · have h1 : ∀ (u : V) (hu : u ∉ S1), π u = (g ⟨u, hu⟩).1 := fun u hu => by simp [π, Equiv.sumCompl_symm_apply_of_neg hu]
   rw[show π.symm w=(g.symm ⟨w,hw⟩).1 by simp[π,Equiv.sumCompl_symm_apply_of_neg hw],h1 _ ((not_congr (hpS1 _)).mp (g.symm ⟨w,hw⟩).2)]
   simpa [pmCongr_apply_val,wW] using congr_arg (fun m:PM _=>(m.val ⟨w,hw⟩).1) hg
lemma kI:∀ (n:ℕ),Fintype.card V=2*n→ Fintype.card (PM V)=zA n:=by
 intro n;induction n generalizing V with
 | zero =>
   intro h0;have:IsEmpty V:=Fintype.card_eq_zero_iff.mp h0
   let _:Unique (PM V):=⟨⟨⟨1,rfl,fun u=>(IsEmpty.false u).elim⟩⟩,fun _=>kv fun u=>(IsEmpty.false u).elim⟩;simp[zA]
 | succ k ih =>
   intro h0;have:Nonempty V:=Fintype.card_pos_iff.mp (by omega);let u0:=Classical.arbitrary V
   let eP:PM V≃ Σ v:{v:V // v≠u0},{p:PM V // p.val u0=v.1}:=
     ⟨fun p=>⟨⟨p.val u0,qC p u0⟩,⟨p,rfl⟩⟩,fun s=>s.2.1,fun _=>rfl,fun ⟨⟨_,_⟩,⟨_,hp⟩⟩=>by cases hp;rfl⟩
   rw[Fintype.card_congr eP,Fintype.card_sigma]
   have h1:∀ v:{v:V // v≠u0},Fintype.card {p:PM V // p.val u0=v.1}=zA k:=fun v=>by
     rw[Fintype.card_congr (zS v.2.symm)];apply ih
     have hc:Fintype.card {w:V // w≠u0∧w≠v.1}=Fintype.card V-2:=by
       rw[show Fintype.card {w:V // w≠u0∧w≠v.1}=({u0,v.1}:Finset V)ᶜ.card by
         rw[← Fintype.card_coe];exact Fintype.card_congr (Equiv.subtypeEquivRight fun _=>by simp),card_compl,card_pair v.2.symm]
     omega
   simp_rw[h1,sum_const,card_univ,smul_eq_mul,oddDF_succ];congr 1
   have:Fintype.card {v:V // v≠u0}=Fintype.card V-1:=by rw[Fintype.card_subtype_compl,Fintype.card_subtype_eq]
   omega
lemma xQ {n:ℕ} (hcard:Fintype.card V=2*n):Nonempty (PM V):=
 Fintype.card_pos_iff.mp (by rw[kI n hcard];exact vb n)
noncomputable def xc (r:ℕ) (x:PM V→ℝ):zB V r→ℝ:=fun M=>∑ p:PM V,kU M p*x p
noncomputable def gc (r:ℕ) (x:PM V→ℝ):PM V→ℝ:=fun p=>∑ M:zB V r,kU M p*xc r x M
noncomputable def xS (r:ℕ):Matrix (PM V) (PM V) ℝ:=fun p q=>∑ M:zB V r,kU M p*kU M q
lemma yo (r:ℕ) (x:PM V→ℝ):(xS r).mulVec x=gc r x:=by ext p;simp only[Matrix.mulVec,dotProduct,xS,gc,xc,sum_mul,mul_sum];rw[sum_comm];exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
lemma vt (r:ℕ):(xS (V:=V) r).transpose=xS r:=by ext p q;simp only[Matrix.transpose_apply,xS];exact sum_congr rfl fun _ _=>by ring
def zm (r:ℕ):Submodule ℝ (PM V→ℝ) where
 carrier:={x | ∀ M:zB V r,xc r x M=0}
 add_mem' {x y} hx hy M:=by rw[show xc r (x+y) M=xc r x M+xc r y M by simp[xc,mul_add,sum_add_distrib],hx M,hy M,add_zero]
 zero_mem' M:=by simp[xc]
 smul_mem' c {x} hx M:=by rw[show xc r (c•x) M=c*xc r x M by simp only[xc,Pi.smul_apply,smul_eq_mul,mul_sum];exact sum_congr rfl fun _ _=>by ring,hx M,mul_zero]
lemma qD (r:ℕ) (x:PM V→ℝ):x∈ zm r↔∀ v∈ qw r,dotProduct x v=0:=
 ⟨fun hx _ hv => Submodule.span_induction (by rintro _ ⟨M, rfl⟩; simpa [xc, dotProduct, mul_comm] using hx M)
   (by simp[dotProduct]) (fun _ _ _ _ ha hb=>by simp[dotProduct_add,ha,hb]) (fun _ _ _ ha=>by simp[dotProduct_smul,ha]) hv,
  fun hx M=>by simpa [xc,dotProduct,mul_comm] using hx (kU M) (Submodule.subset_span ⟨M,rfl⟩)⟩
lemma qL (x:PM V→ℝ):x∈ zm 0↔(∑ p:PM V,x p)=0:=
 ⟨fun hx=>by simpa [xc,kU,zP] using hx ⟨∅,by simp⟩,fun hx M=>by simpa [xc,kU,zP,card_eq_zero.mp M.2.1] using hx⟩
lemma kX (r:ℕ) (x:PM V→ℝ):zg (xS r) x=zc (xc r x):=by
 simp only[zg,yo,dotProduct,gc,xc,zc,sq,mul_sum];rw[sum_comm]
 refine sum_congr rfl fun _ _ => ?_;simp only[sum_mul];rw[sum_comm];exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
lemma x9 (r:ℕ) {A:Matrix (PM V) (PM V) ℝ} (hA:A.transpose=A) (hW:∀ x∈ qw r ⊓ zm (r-1),A.mulVec x∈ qw r ⊓ zm (r-1)) (L:Matrix (zB V r) (zB V r) ℝ) (c_lo c_hi:ℝ) (hL:∀ y:zB V r→ℝ,c_lo*zc y≤ zg L y∧zg L y≤ c_hi*zc y) (hB:∀ x∈ zm (r-1),xc r (A.mulVec x)=L.mulVec (xc r x)):∀ x∈ qw r ⊓ zm (r-1),c_lo*zc x≤ zg A x∧zg A x≤ c_hi*zc x:=by
 refine v3 hA (qw r ⊓ zm (r-1)) hW c_lo c_hi fun v hv hv0 lam hAv => ?_
 have h2:xc r v≠0:=fun h0=>hv0 ((qV v).mp (by rw[zv];exact (qD r v).mp (fun M=>congr_fun h0 M) v hv.1))
 have h1:0 < zc (xc r v):=lt_of_le_of_ne (zu _) fun h=>h2 ((qV _).mp h.symm)
 have h3:L.mulVec (xc r v)=lam•xc r v:=by rw[← hB v hv.2,hAv];ext M;simp only[xc,Pi.smul_apply,smul_eq_mul,mul_sum];exact sum_congr rfl fun _ _=>by ring
 have h4:zg L (xc r v)=lam*zc (xc r v):=by simp only[zg,h3,dotProduct,Pi.smul_apply,smul_eq_mul,zc,sq,mul_sum];exact sum_congr rfl fun _ _=>by ring
 have ⟨hlo,hhi⟩:=hL (xc r v);rw[h4] at hlo hhi;exact ⟨le_of_mul_le_mul_right hlo h1,le_of_mul_le_mul_right hhi h1⟩
lemma x0 {n:ℕ} (hcard:Fintype.card V=2*n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) {p q:PM V} (hrel:zj μ p q):Fintype.card V-(p.val*q.val).support.card=2*μ.count 1:=by
 have _:=hcard;have _:=hsum;have _:=hpos;have h1:=congr_arg (Multiset.count 1) hrel
 rw[Multiset.count_add,Multiset.count_replicate_self,Multiset.count_add,
   Multiset.count_eq_zero.mpr fun h=>by have:=Equiv.Perm.two_le_of_mem_cycleType h;omega] at h1;omega
lemma kC {n:ℕ} (hcard:Fintype.card V=2*n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) {p q:PM V} (hrel:zj μ p q):(univ.filter fun u:V=>q.val u=p.val u).card=2*μ.count 1:=by
 rw[show (univ.filter fun u:V=>q.val u=p.val u)=(p.val*q.val).supportᶜ by
   ext u;simp only[mem_filter,mem_univ,true_and,mem_compl,Equiv.Perm.mem_support,not_not];exact (z8 p q u).symm,
   card_compl,x0 hcard hsum hpos hrel]
lemma wJ (r p:PM V) (x u v:V) (hp:p.val u=v):∃ π:Equiv.Perm V,zq π r=p∧π x=u∧π (r.val x)=v:=by
 subst hp;have h0:=qC r x;have h1:=qC p u;let S1:Finset V:={x,r.val x};let S2:Finset V:={u,p.val u}
 let f:{w // w∈ S1}≃{w // w∈ S2}:=
   ⟨fun w => if w.1 = x then ⟨u, by simp [S2]⟩ else ⟨p.val u, by simp [S2]⟩, fun w => if w.1 = u then ⟨x, by simp [S1]⟩ else ⟨r.val x, by simp [S1]⟩,
    fun ⟨w,hw⟩=>by simp only[S1,mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl<;>simp[h0,h1],
    fun ⟨w,hw⟩=>by simp only[S2,mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl<;>simp[h0,h1]⟩
 obtain ⟨π,hπp,hπS⟩:=kO r p S1 S2 (cM r x) (cM p u) f fun ⟨w,hw⟩=>by
   simp only[S1,mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl<;>simp[f,h0,zf]
 exact ⟨π,hπp,by simpa [f] using hπS x (by simp[S1]),by simpa [f,h0] using hπS (r.val x) (by simp[S1])⟩
lemma y5 (r q:PM V) (x y u v:V) (hxy:x≠y) (hrxy:r.val x≠y) (huv:u≠v) (hquv:q.val u≠v):∃ π:Equiv.Perm V,zq π r=q∧π x=u∧π y=v:=by
 let S1:Finset V:={x,r.val x,y,r.val y};let S2:Finset V:={u,q.val u,v,q.val v};let e1:=d6 r x y hxy hrxy;let e2:=d6 q u v huv hquv;let f:=e1.symm.trans e2
 have hi:∀ i,f (e1 i)=e2 i:=fun i=>congr_arg e2 (e1.symm_apply_apply i)
 obtain ⟨π,hπq,hπS⟩:=kO r q S1 S2 (d5 r x y) (d5 q u v) f fun w=>by
   obtain ⟨i,rfl⟩:=e1.surjective w;rw[hi i];fin_cases i<;>dsimp only
   · rw[show (⟨r.val (e1 ⟨0,by omega⟩).1,_⟩:{w // w∈ S1})=e1 1 from rfl,hi 1];rfl
   · rw[show (⟨r.val (e1 ⟨1,by omega⟩).1,_⟩:{w // w∈ S1})=e1 0 from Subtype.ext (zf r x),hi 0];exact zf q u
   · rw[show (⟨r.val (e1 ⟨2,by omega⟩).1,_⟩:{w // w∈ S1})=e1 3 from rfl,hi 3];rfl
   · rw[show (⟨r.val (e1 ⟨3,by omega⟩).1,_⟩:{w // w∈ S1})=e1 2 from Subtype.ext (zf r y),hi 2];exact zf q v
 exact ⟨π,hπq,(hπS x (e1 0).2).trans (congr_arg Subtype.val (hi 0)),(hπS y (e1 2).2).trans (congr_arg Subtype.val (hi 2))⟩
noncomputable def xy (m k:ℕ):Matrix (PM V) (PM V) ℝ:=by
 classical exact fun p q=>(1/((m.choose k:ℝ)*(zA k:ℝ))) *
   ∑ S∈(univ:Finset V).powersetCard (2*k),if zh S p∧zh S q∧(∀ u∉ S,q.val u=p.val u) then (1:ℝ) else 0
noncomputable def xd {V:Type*} [Fintype V] [DecidableEq V] (m k:ℕ):Matrix (PM V) (PM V) ℝ:=by
 classical exact fun p q=>(1/((m.choose k:ℝ)*(zA k:ℝ)*(zA (m-k):ℝ))) *
   ∑ S∈(univ:Finset V).powersetCard (2*k),if zh S p∧zh S q then (1:ℝ) else 0
lemma bS (m k:ℕ):(xy (V:=V) m k).transpose=xy m k:=by
 ext p q;classical
 simp only[Matrix.transpose_apply,xy];congr 1
 exact sum_congr rfl fun S _=>if_congr ⟨fun ⟨h1,h2,h3⟩=>⟨h2,h1,fun u hu=>(h3 u hu).symm⟩,fun ⟨h1,h2,h3⟩=>⟨h2,h1,fun u hu=>(h3 u hu).symm⟩⟩ rfl rfl
end cd_Vfd
section cd_VWfd
variable {V W:Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
lemma ya (e:V≃ W) (σ:Equiv.Perm V):(e.permCongr σ).cycleType=σ.cycleType:=by
 let f:V≃{w:W // True}:=e.trans (Equiv.subtypeUnivEquiv fun _:W=>trivial).symm
 rw[show e.permCongr σ=σ.extendDomain f by ext w;simpa [f] using (Equiv.Perm.extendDomain_apply_image σ f (e.symm w)).symm,Equiv.Perm.cycleType_extendDomain]
lemma y6 (e:V≃ W) (σ:Equiv.Perm V):(e.permCongr σ).support.card=σ.support.card:=by rw[← Equiv.Perm.sum_cycleType,← Equiv.Perm.sum_cycleType,ya]
lemma ki (e:V≃ W) (μ:Multiset ℕ) (p q:PM V):zj μ (zq e p) (zq e q)↔zj μ p q:=by simp only[zj,wI,← wV,ya,y6,Fintype.card_congr e]
lemma wr (e:V≃ W) (μ:Multiset ℕ) (p q:PM V):zO μ (zq e p) (zq e q)=zO μ p q:=by classical simp[zO,ki]
lemma yB (e:V≃ W) (μ:Multiset ℕ) (p:PM V) [DecidablePred (zj μ p)] [DecidablePred (zj μ (zq e p))]:(univ.filter fun q:PM V=>zj μ p q).card=(univ.filter fun q:PM W=>zj μ (zq e p) q).card:=
 card_bij (fun q _ => zq e q) (fun q hq => by simp only [mem_filter, mem_univ, true_and] at hq ⊢; rwa [ki])
   (fun _ _ _ _ h=>(zq e).injective h)
   (fun q hq=>⟨(zq e).symm q,by simp only[mem_filter,mem_univ,true_and] at hq ⊢;rw[← ki e,(zq e).apply_symm_apply];exact hq,(zq e).apply_symm_apply q⟩)
end cd_VWfd
noncomputable def zW (n:ℕ) (μ:Multiset ℕ):ℕ:=by classical exact if h:Nonempty (PM (Fin (2*n))) then (univ.filter fun q:PM (Fin (2*n))=>zj μ (Classical.choice h) q).card else 0
section cd_val
variable {V:Type*} [Fintype V] [DecidableEq V]
open Classical in
lemma wx (μ:Multiset ℕ) (p1 p2:PM V) :
   (univ.filter fun q:PM V=>zj μ p1 q).card=(univ.filter fun q:PM V=>zj μ p2 q).card:=by obtain ⟨π,rfl⟩:=wG p1 p2;exact yB π μ p1
open Classical in
lemma zJ {n:ℕ} (hcard:Fintype.card V=2*n) (μ:Multiset ℕ) (p:PM V) :
   (univ.filter fun q:PM V=>zj μ p q).card=zW n μ:=by
 have h0:Nonempty (PM (Fin (2*n))):=xQ (Fintype.card_fin (2*n));simp only[zW,dif_pos h0];rw[yB (Fintype.equivFinOfCardEq hcard) μ p];exact wx μ _ (Classical.choice h0)
lemma xh {n:ℕ} (hcard:Fintype.card V=2*n) (μ:Multiset ℕ) (p:PM V):(∑ q:PM V,zO μ p q)=(zW n μ:ℝ):=by classical simp only[zO,sum_boole];exact_mod_cast zJ hcard μ p
lemma x3 {n:ℕ} (hcard:Fintype.card V=2*n) (μ:Multiset ℕ) (c:ℝ):(zO (V:=V) μ).mulVec (fun _=>c)=fun _=>(zW n μ:ℝ)*c:=by ext p;simp only[Matrix.mulVec,dotProduct,← sum_mul,xh hcard]
end cd_val
lemma vX {n:ℕ} (μ:Multiset ℕ) (p q:OMA.S_arxiv_2510_17135.Matching n):zj μ p q↔OMA.S_arxiv_2510_17135.Related μ p q:=by simp[zj,OMA.S_arxiv_2510_17135.Related]
lemma bi {n:ℕ} (μ:Multiset ℕ):zO (V:=Fin (2*n)) μ=OMA.S_arxiv_2510_17135.adjacency μ:=by ext p q;classical simp[zO,OMA.S_arxiv_2510_17135.adjacency,vX]
lemma gE {n:ℕ} (hn:2≤ n) (μ:Multiset ℕ) (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (u v:Fin (2*n)) (huv:u≠v) (p q:OMA.S_arxiv_2510_17135.Matching n) (hp:p.val u=v) (hq:q.val u≠v):(OMA.S_arxiv_2510_17135.neighborsWithEdge μ p u v:ℝ)-(OMA.S_arxiv_2510_17135.neighborsWithEdge μ q u v:ℝ)=(zW n μ:ℝ)*(((2*(n:ℝ)-1)*(μ.count 1:ℝ)-(n:ℝ))/(2*(n:ℝ)*((n:ℝ)-1))):=by
 classical
 have hc:=Fintype.card_fin (2*n)
 let N (r:PM (Fin (2*n))) x y:=(univ.filter fun s:PM (Fin (2*n))=>zj μ r s∧s.val x=y).card
 have h8:∀ r:PM (Fin (2*n)),OMA.S_arxiv_2510_17135.neighborsWithEdge μ r u v=N r u v:=fun r=>by
   simp only[OMA.S_arxiv_2510_17135.neighborsWithEdge,N];rw[← Set.ncard_coe_finset];congr 1;ext s;simp[vX]
 rw[h8 p,h8 q];let a:=N p u v;let b:=N q u v
 have h0:∀ {r1 r2:PM _} {x1 y1 x2 y2} (π:Equiv.Perm _),zq π r1=r2→ π x1=x2→ π y1=y2→ N r1 x1 y1=N r2 x2 y2:=
   fun π hr hx hy=>card_bij (fun s _=>zq π s)
     (fun s hs=>by rcases mem_filter.mp hs with ⟨_,h1,h2⟩;exact mem_filter.mpr ⟨mem_univ _,hr ▸ (ki π μ _ s).2 h1,by rw[pmCongr_apply_val,π.symm_apply_eq.2 hx.symm,h2,hy]⟩)
     (fun _ _ _ _ h=>(zq π).injective h)
     (fun s hs=>by rcases mem_filter.mp hs with ⟨_,h1,h2⟩;exact ⟨(zq π).symm s,mem_filter.mpr ⟨mem_univ _,by rw[← ki π,hr,(zq π).apply_symm_apply];exact h1,by change π.symm (s.val (π _))=_;rw[hx,h2,π.symm_apply_eq.2 hy.symm]⟩,(zq π).apply_symm_apply s⟩)
 have ha:∀ r x,N r x (r.val x)=a:=fun r x=>let ⟨π,h1,h2,h3⟩:=wJ r p x u v hp;h0 π h1 h2 h3
 have hb:∀ r x y,x≠y→ r.val x≠y→ N r x y=b:=fun r x y h1 h2=>let ⟨π,h3,h4,h5⟩:=y5 r q x y u v h1 h2 huv hq;h0 π h3 h4 h5
 have h9:(2*n)*a=(2*μ.count 1)*zW n μ:=by
   rw[← show ∑ x:Fin (2*n),N p x (p.val x)=(2*n)*a by simp[ha]]
   simp_rw[N,card_filter];rw[sum_comm]
   rw[sum_congr rfl fun s _=>show (∑ x,if zj μ p s∧s.val x=p.val x then 1 else 0)=if zj μ p s then 2*μ.count 1 else 0 by
     by_cases hrel:zj μ p s;· simp only[hrel,true_and,ite_true,← card_filter];exact kC hc hsum hpos hrel
     · simp[hrel],sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul,zJ hc μ p,mul_comm]
 have h6:a+(2*n-2)*b=zW n μ:=by
   rw[← show ∑ y∈ univ.erase u,N q u y=zW n μ by
     rw[← zJ hc μ q];simp_rw[N,card_filter];rw[sum_comm]
     exact sum_congr rfl fun s _ => by by_cases hrel : zj μ q s; · simp only [hrel, true_and, ite_true, sum_ite_eq]; simp [qC s u]
                                       · simp[hrel],
     ← add_sum_erase _ _ (mem_erase.mpr ⟨qC q u,mem_univ _⟩)]
   congr 1;· exact (ha q u).symm
   · rw [sum_congr rfl fun y hy => by simp only [mem_erase, mem_univ, and_true] at hy; exact hb q u y hy.2.symm hy.1.symm,
       sum_const,smul_eq_mul,card_erase_of_mem (mem_erase.mpr ⟨qC q u,mem_univ _⟩),card_erase_of_mem (mem_univ _),card_univ,hc];congr 1
 have hd:(n:ℝ)*a=μ.count 1*zW n μ:=by exact_mod_cast Nat.eq_of_mul_eq_mul_left (by norm_num:0 < 2) (by linarith:2*(n*a)=2*(μ.count 1*zW n μ))
 have he:(a:ℝ)+(2*(n:ℝ)-2)*b=zW n μ:=by
   have:=congr_arg (Nat.cast (R:=ℝ)) h6;rw[Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega:2≤2*n)] at this;push_cast at this;linarith
 have h7:2*(n:ℝ)*((n:ℝ)-1)≠0:=by
   have:(2:ℝ)≤ n:=by exact_mod_cast hn
   have:(0:ℝ) < (n:ℝ)-1:=by linarith
   positivity
 rw[← mul_div_assoc,eq_div_iff h7];nlinarith
end CoreDefsBody
end
section
open Finset
section CoreMobiusBody
open Finset
def xi {V:Type*} (A:Matrix (PM V) (PM V) ℝ):Prop:=
 ∀ (π:Equiv.Perm V) (p q:PM V),A (zq π p) (zq π q)=A p q
lemma xq {α:Type*} [DecidableEq α] (s:Finset α):(∑ t∈ s.powerset,(-1:ℝ)^t.card)=if s = ∅ then 1 else 0:=by
 have h:=prod_add (fun _:α=>(-1:ℝ)) (fun _:α=>(1:ℝ)) s
 simp only[prod_const,one_pow,mul_one,neg_add_cancel] at h
 rw[← h];by_cases hs:s = ∅<;>simp[hs]
noncomputable def zz {V:Type*} [DecidableEq V] (W:Finset V):Finset (Finset (Finset V)):=by classical exact (W.powersetCard 2).powerset.filter fun N=>(N:Set (Finset V)).PairwiseDisjoint id
lemma zr {V:Type*} [DecidableEq V] (W:Finset V) (N:Finset (Finset V)):N∈ zz W↔(∀ e∈ N,e.card=2∧e⊆ W)∧(N:Set (Finset V)).PairwiseDisjoint id:=by classical simp only[zz,mem_filter,mem_powerset,subset_iff,mem_powersetCard,and_comm]
section cm_Vdec
variable {V:Type*} [DecidableEq V]
lemma qG {W:Finset V} {N:Finset (Finset V)} (hN:N∈ zz W):2*N.card≤ W.card:=by
 rw[zr] at hN
 have h1:(N.biUnion id).card=∑ e∈ N,e.card:=card_biUnion fun _ h1 _ h2 hne=>hN.2 h1 h2 hne
 rw[sum_congr rfl fun e he=>(hN.1 e he).1,sum_const,smul_eq_mul] at h1
 have:=card_le_card (fun _ hu=>by rcases mem_biUnion.mp hu with ⟨e,he,h0⟩;exact (hN.1 e he).2 h0:N.biUnion id⊆ W);omega
lemma xj (π:Equiv.Perm V) (e:Finset V) (p:PM V):z5 (e.image π) (zq π p)↔z5 e p:=
 ⟨fun h u hu => by have h1 := h (π u) (mem_image.mpr ⟨u, hu, rfl⟩); rw [pmCongr_apply_val, π.symm_apply_apply] at h1; rcases mem_image.mp h1 with ⟨v, hv, eq⟩; rwa [← π.injective eq],
  fun h _ hw=>by rcases mem_image.mp hw with ⟨u,hu,rfl⟩;rw[pmCongr_apply_val,π.symm_apply_apply];exact mem_image.mpr ⟨p.val u,h u hu,rfl⟩⟩
lemma y7 (π:Equiv.Perm V) (S:Finset V) (p:PM V):zh (S.image π) (zq π p)↔zh S p:=
 xj π S p
def ws {r:ℕ} (π:Equiv.Perm V) (M:zB V r):zB V r:=
 ⟨M.1.image (image π), by rw [card_image_of_injective _ (image_injective π.injective), M.2.1],
  fun _ h=>by rcases mem_image.mp h with ⟨e,he,rfl⟩;rw[card_image_of_injective _ π.injective];exact M.2.2.1 e he,
  fun _ h1 _ h2 hne=>by
    rcases mem_image.mp (mem_coe.mp h1) with ⟨e1,he1,rfl⟩;rcases mem_image.mp (mem_coe.mp h2) with ⟨e2,he2,rfl⟩
    exact disjoint_left.mpr fun _ u1 u2=>by
      rcases mem_image.mp u1 with ⟨_,hx1,rfl⟩;rcases mem_image.mp u2 with ⟨_,hx2,eq⟩
      exact disjoint_left.mp (M.2.2.2 he1 he2 fun h=>hne (h ▸ rfl)) hx1 (π.injective eq.symm ▸ hx2)⟩
lemma bv {r:ℕ} (π:Equiv.Perm V) (M:zB V r):ws π.symm (ws π M)=M:=
 Subtype.ext (by simp[ws,image_image,Function.comp_def])
def kl {r:ℕ} (π:Equiv.Perm V):zB V r≃ zB V r:=⟨ws π,ws π.symm,bv π,bv π.symm⟩
lemma kL {r:ℕ} (π:Equiv.Perm V) (M:zB V r) (p:PM V):zP (kl π M) (zq π p)↔zP M p:=
 ⟨fun h e he=>(xj π e p).1 (h (e.image π) (mem_image.mpr ⟨e,he,rfl⟩)),
  fun h _ he'=>by rcases mem_image.mp he' with ⟨e,he,rfl⟩;exact (xj π e p).2 (h e he)⟩
lemma zM {r:ℕ} (M:zB V r):(M.val.biUnion id).card=2*r:=by
 rw[card_biUnion fun _ h1 _ h2 hne=>M.2.2.2 h1 h2 hne];simp only[id_eq]
 rw[sum_congr rfl fun e he=>M.2.2.1 e he,sum_const,smul_eq_mul,M.2.1];ring
end cm_Vdec
section cm_Vfd
variable {V:Type*} [Fintype V] [DecidableEq V]
def z9 (p:PM V):Finset (Finset V):=univ.image fun u:V=>({u,p.val u}:Finset V)
lemma zl (p:PM V) (e:Finset V):e∈ z9 p↔e.card=2∧z5 e p:=
 ⟨fun he => by rcases mem_image.mp he with ⟨u, _, rfl⟩; exact ⟨card_pair (qC p u).symm, (jg (qC p u).symm p).2 rfl⟩,
  fun ⟨hc,he⟩=>by rcases card_pos.mp (by omega:0 < e.card) with ⟨u,hu⟩;rw[kj hc p he hu];exact mem_image.mpr ⟨u,mem_univ u,rfl⟩⟩
lemma zI (p:PM V):(z9 p:Set (Finset V)).PairwiseDisjoint id:=fun _ h1 _ h2 hne=>by
 rw[mem_coe,zl] at h1 h2
 exact disjoint_left.mpr fun _ u1 u2=>hne ((kj h1.1 p h1.2 u1).trans (kj h2.1 p h2.2 u2).symm)
lemma wf (p:PM V):(z9 p).biUnion id=univ:=by ext u;simp only[mem_biUnion,id_eq,mem_univ,iff_true];exact ⟨{u,p.val u},mem_image.mpr ⟨u,mem_univ u,rfl⟩,by simp⟩
lemma xz {n:ℕ} (hcard:Fintype.card V=2*n) (p:PM V):(z9 p).card=n:=by
 have h1:((z9 p).biUnion id).card=∑ e∈ z9 p,e.card:=card_biUnion fun _ h1 _ h2 hne=>zI p h1 h2 hne
 rw[wf,card_univ,hcard,sum_congr rfl fun e he=>((zl p e).1 he).1,sum_const,smul_eq_mul] at h1;omega
lemma zw {r:ℕ} (M:zB V r) (p:PM V):zP M p↔M.val⊆ z9 p:=
 ⟨fun h e he=>(zl p e).2 ⟨M.2.2.1 e he,h e he⟩,fun h e he=>((zl p e).1 (h he)).2⟩
lemma bD {n r:ℕ} (hcard:Fintype.card V=2*n) (hr:r+1≤ n) (M:zB V r):kU M=((n-r:ℝ)⁻¹)•∑ M'∈ univ.filter (fun M':zB V (r+1)=>M.val⊆ M'.val),kU M':=by
 classical
 have h6:(0:ℝ) < n-r:=sub_pos.mpr (by exact_mod_cast (by omega:r < n))
 ext p;simp only[Pi.smul_apply,smul_eq_mul,Finset.sum_apply,kU]
 by_cases hMp:zP M p
 · rw[if_pos hMp,← sum_filter,sum_const,nsmul_eq_mul,mul_one];have h0:=(zw M p).1 hMp
   have h4:(z9 p \ M.val).card=((univ.filter fun M':zB V (r+1)=>M.val⊆ M'.val).filter fun M'=>zP M' p).card:=
     card_bij (fun e he => ⟨insert e M.val, by rw [card_insert_of_notMem (mem_sdiff.mp he).2, M.2.1],
       fun f hf=>(mem_insert.mp hf).elim (fun h=>h ▸ ((zl p e).1 (mem_sdiff.mp he).1).1) (M.2.2.1 f),
       (zI p).subset (coe_subset.mpr (insert_subset (mem_sdiff.mp he).1 h0))⟩)
       (fun e he=>mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,subset_insert e M.val⟩,(zw _ p).2 (insert_subset (mem_sdiff.mp he).1 h0)⟩)
       (fun e1 h1 e2 _ h=>by have h7:insert e1 M.val=insert e2 M.val:=congr_arg Subtype.val h;exact (mem_insert.mp (h7 ▸ mem_insert_self e1 M.val)).resolve_right (mem_sdiff.mp h1).2)
       (fun M' hM'=>by
         rcases mem_filter.mp hM' with ⟨h1,h2⟩;have h3:=(mem_filter.mp h1).2
         rcases card_eq_one.mp (by rw[card_sdiff_of_subset h3,M'.2.1,M.2.1];omega:(M'.val \ M.val).card=1) with ⟨e,he⟩
         have h5:=mem_sdiff.mp (he ▸ mem_singleton_self e)
         exact ⟨e,mem_sdiff.mpr ⟨(zw M' p).1 h2 h5.1,h5.2⟩,
           Subtype.ext (show insert e M.val=M'.val by rw[← union_singleton,← he,union_comm,sdiff_union_of_subset h3])⟩)
   rw[← h4,card_sdiff_of_subset h0,xz hcard p,M.2.1,Nat.cast_sub (by omega:r≤ n),inv_mul_cancel₀ h6.ne']
 · rw[if_neg hMp,sum_eq_zero fun M' hM'=>if_neg fun hM'p=>hMp fun e he=>hM'p e ((mem_filter.mp hM').2 he),mul_zero]
lemma wt {n r:ℕ} (hcard:Fintype.card V=2*n) (hr:r+1≤ n):qw (V:=V) r≤ qw (r+1):=by
 rw[qw,Submodule.span_le];rintro _ ⟨M,rfl⟩;rw[bD hcard hr M]
 exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun M' _=>Submodule.subset_span ⟨M',rfl⟩)
lemma vH {n r1 r2:ℕ} (hcard:Fintype.card V=2*n) (h12:r1≤ r2) (h2n:r2≤ n):qw (V:=V) r1≤ qw r2:=by induction h12 with | refl=>exact le_refl _ | @step _ _ ih=>exact le_trans (ih (by omega)) (wt hcard h2n)
lemma qM {n r1 r2:ℕ} (hcard:Fintype.card V=2*n) (h12:r1≤ r2) (h2n:r2≤ n):zm (V:=V) r2≤ zm r1:=
 fun _ hx=>(qD _ _).2 fun v hv=>(qD _ _).1 hx v (vH hcard h12 h2n hv)
def zi (W:Finset V) (p:PM V):Finset (Finset V):=(z9 p).filter (·⊆ W)
lemma z6 (W:Finset V) (p:PM V):zi W p∈ zz W:=
 (zr W _).2 ⟨fun e he=>⟨((zl p e).1 (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩,
   (zI p).subset (coe_subset.mpr (filter_subset _ _))⟩
lemma zT {W:Finset V} {N:Finset (Finset V)} (hN:N∈ zz W) (p:PM V):N⊆ z9 p↔N⊆ zi W p:=
 ⟨fun h e he=>mem_filter.mpr ⟨h he,((zr W N).1 hN).1 e he |>.2⟩,fun h _ he=>(mem_filter.mp (h he)).1⟩
noncomputable def xT (W:Finset V) (N:Finset (Finset V)):PM V→ℝ:=by classical exact fun p=>if zi W p=N then 1 else 0
lemma vj (W:Finset V) {N:Finset (Finset V)} (hN:N∈ zz W) (p:PM V):xT W N p=∑ N'∈(zz W).filter (fun N'=>N⊆ N'),(-1:ℝ)^(N'.card-N.card)*(if N'⊆ z9 p then 1 else 0):=by
 classical
 have _:=hN;simp only[xT];let R:=zi W p
 by_cases hsub:N⊆ R
 · have h3:((zz W).filter (N⊆ ·)).filter (·⊆ z9 p)=(R \ N).powerset.image (N ∪ ·):=by
     ext N';simp only[mem_filter,mem_image,mem_powerset]
     refine ⟨fun ⟨⟨hW,h1⟩,h2⟩=>⟨N' \ N,sdiff_subset_sdiff ((zT hW p).1 h2) Subset.rfl,union_sdiff_of_subset h1⟩,
       fun ⟨T,hT,hEq⟩ => ?_⟩
     subst hEq;have h0:N ∪ T⊆ R:=union_subset hsub (hT.trans sdiff_subset)
     have h4:N ∪ T∈ zz W:=by have hR:=(zr W _).1 (z6 W p);exact (zr W _).2 ⟨fun e he=>hR.1 e (h0 he),hR.2.subset (coe_subset.mpr h0)⟩
     exact ⟨⟨h4,subset_union_left⟩,(zT h4 p).2 h0⟩
   have hd:∀ T∈(R \ N).powerset,Disjoint N T:=fun _ h=>disjoint_sdiff.mono_right (mem_powerset.mp h)
   simp_rw[mul_ite,mul_one,mul_zero];rw[← sum_filter,h3,
     sum_image fun T1 h1 T2 h2 h=>by simpa [union_sdiff_cancel_left (hd T1 h1),union_sdiff_cancel_left (hd T2 h2)] using congr_arg (· \ N) h,
     sum_congr rfl fun T hT=>by rw[card_union_of_disjoint (hd T hT),Nat.add_sub_cancel_left],xq]
   by_cases heq:R=N
   · simp[R,heq]
   · simp[R,heq,sdiff_eq_empty_iff_subset];exact fun h=>heq (Subset.antisymm h hsub)
 · rw[if_neg fun h:R=N=>hsub (h ▸ Subset.rfl)]
   exact (sum_eq_zero fun N' hN'=>by rw[if_neg fun h=>hsub ((mem_filter.mp hN').2.trans ((zT (mem_filter.mp hN').1 p).1 h)),mul_zero]).symm
noncomputable def zn (W:Finset V) (r:ℕ):Finset (zB V r):=by classical exact univ.filter fun F:zB V r=>∀ e∈ F.val,e⊆ W
lemma z7 {W:Finset V} {r:ℕ} (hW:W.card=2*r) {F:zB V r} (hF:F∈ zn W r):F.val.biUnion id=W:=by classical exact eq_of_subset_of_card_le (fun _ hu=>by rcases mem_biUnion.mp hu with ⟨e,he,h0⟩;exact (mem_filter.mp hF).2 e he h0) (by rw[zM F,hW])
lemma xr {W:Finset V} {N':Finset (Finset V)} (hN':N'∈ zz W):∃ M':zB V N'.card,M'.val=N'∧∀ p:PM V,(if N'⊆ z9 p then (1:ℝ) else 0)=kU M' p:=by classical have h:=(zr W N').1 hN';exact ⟨⟨N',rfl,fun e he=>(h.1 e he).1,h.2⟩,rfl,fun p=>by simp only[kU,zw]⟩
lemma wK {n r:ℕ} (hcard:Fintype.card V=2*n) (hrn:r≤ n) {W:Finset V} (hW:W.card=2*r) {N:Finset (Finset V)} (hN:N∈ zz W):xT W N∈ qw r:=by
 classical
 rw[show xT W N=∑ N'∈(zz W).filter (N⊆ ·),((-1:ℝ)^(N'.card-N.card))•fun p:PM V=>if N'⊆ z9 p then (1:ℝ) else 0 from
   funext fun p=>by simpa [Finset.sum_apply] using vj W hN p]
 refine Submodule.sum_mem _ fun N' hN'=>Submodule.smul_mem _ _ ?_
 have h0:=(mem_filter.mp hN').1;have:=qG h0
 obtain ⟨M',_,hM'⟩:=xr h0
 rw[funext hM'];exact vH hcard (by omega:N'.card≤ r) hrn (Submodule.subset_span ⟨M',rfl⟩)
lemma yN {n r:ℕ} (hcard:Fintype.card V=2*n) (hr1:1≤ r) (hrn:r≤ n) {W:Finset V} (hW:W.card=2*r) {N:Finset (Finset V)} (hN:N∈ zz W) {x:PM V→ℝ} (hx:x∈ zm (r-1)):dotProduct (xT W N) x=(-1:ℝ)^(r-N.card)*∑ F∈ zn W r,if N⊆ F.val then xc r x F else 0:=by
 classical
 simp only[dotProduct];simp_rw[vj W hN,sum_mul];rw[sum_comm];simp_rw[mul_assoc,← mul_sum]
 rw[← sum_filter_of_ne (p:=fun N'=>N'.card=r) fun N' hN' h=>by
   by_contra hne;apply h;have h0:=(mem_filter.mp hN').1;have:=qG h0
   obtain ⟨M',_,hM'⟩:=xr h0
   simp_rw[hM'];rw[show (∑ p,kU M' p*x p)=0 from qM hcard (by omega:N'.card≤ r-1) (by omega) hx M',mul_zero],
   ← sum_filter,mul_sum]
 have h1:∀ N',N'∈(zz W).filter (N⊆ ·)→(∀ e∈ N',e.card=2∧e⊆ W)∧(N':Set (Finset V)).PairwiseDisjoint id:=fun N' h=>(zr W N').1 (mem_filter.mp h).1
 refine sum_bij (fun N' hN'=>⟨N',(mem_filter.mp hN').2,fun e he=>((h1 N' (mem_filter.mp hN').1).1 e he).1,(h1 N' (mem_filter.mp hN').1).2⟩)
   (fun N' hN'=>mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e he=>((h1 N' (mem_filter.mp hN').1).1 e he).2⟩,(mem_filter.mp (mem_filter.mp hN').1).2⟩)
   (fun _ _ _ _ h=>congr_arg Subtype.val h)
   (fun F hF=>by rcases mem_filter.mp hF with ⟨h2,h3⟩;exact ⟨F.1,mem_filter.mpr ⟨mem_filter.mpr ⟨(zr W F.1).2 ⟨fun e he=>⟨F.2.2.1 e he,(mem_filter.mp h2).2 e he⟩,F.2.2.2⟩,h3⟩,F.2.1⟩,Subtype.ext rfl⟩)
   (fun N' hN'=>congr_arg₂ (· * ·) (by rw[(mem_filter.mp hN').2]) (by simp only[xc,kU,zw]))
lemma xB (W:Finset V) (p1 p2:PM V) (h:zi W p1=zi W p2):∃ π:Equiv.Perm V,zq π p1=p2∧∀ w∈ W,π w=w:=by
 classical
 have h0:∀ p q:PM V,zi W p=zi W q→∀ w∈ W,p.val w∈ W→ q.val w=p.val w:=fun p q hpq w hw hp=>by
   have he:({w,p.val w}:Finset V)∈ zi W p:=mem_filter.mpr ⟨mem_image.mpr ⟨w,mem_univ w,rfl⟩,fun z hz=>by rcases mem_insert.mp hz with rfl | hz;exact hw;exact mem_singleton.mp hz ▸ hp⟩
   rw[hpq] at he;exact (jg (qC p w).symm q).1 ((zl q _).1 (mem_filter.mp he).1).2
 have h5:=h0 p1 p2 h;have h3:∀ w∈ W,p1.val w∈ W↔p2.val w∈ W:=fun w hw=>⟨fun h1=>h5 w hw h1 ▸ h1,fun h2=>h0 p2 p1 h.symm w hw h2 ▸ h2⟩
 let Wout:=W.filter fun w=>p1.val w∉ W;let S (p:PM V):=W ∪ Wout.image p.val
 have h4:∀ p:PM V,(∀ w∈ W,w∈ Wout↔p.val w∉ W)→(∀ w,w∈ S p↔p.val w∈ S p)∧∀ w∈ S p,w∉ W→ p.val w∈ Wout:=fun p hW=>by
   have hf:∀ w∈ S p,p.val w∈ S p:=fun w hw=>(mem_union.mp hw).elim
     (fun hwW=>if hp:p.val w∈ W then mem_union_left _ hp else mem_union_right _ (mem_image.mpr ⟨w,(hW w hwW).2 hp,rfl⟩))
     (fun hu=>by rcases mem_image.mp hu with ⟨u,hu',rfl⟩;rw[zf];exact mem_union_left _ (mem_filter.mp hu').1)
   exact ⟨fun w=>⟨hf w,fun h1=>zf p w ▸ hf _ h1⟩,
     fun w hw hwW=>(mem_union.mp hw).elim (fun h1=>(hwW h1).elim) fun hu=>by rcases mem_image.mp hu with ⟨u,hu',rfl⟩;rwa [zf]⟩
 have ⟨hS1,ho1⟩:=h4 p1 fun w hw=>by simp[Wout,hw]
 have ⟨hS2,ho2⟩:=h4 p2 fun w hw=>by simp[Wout,hw,h3 w hw]
 let g (p q:PM V) (ho:∀ w∈ S p,w∉ W→ p.val w∈ Wout):{w // w∈ S p}→{w // w∈ S q}:=
   fun ⟨w,hw⟩=>if hW:w∈ W then ⟨w,mem_union_left _ hW⟩ else ⟨q.val (p.val w),mem_union_right _ (mem_image.mpr ⟨_,ho w hw hW,rfl⟩)⟩
 let f:{w // w∈ S p1}≃{w // w∈ S p2}:=⟨g p1 p2 ho1,g p2 p1 ho2,
   fun ⟨w,hw⟩=>if hW:w∈ W then by simp[g,hW] else by have hu:=mem_filter.mp (ho1 w hw hW);simp[g,hW,mt (h3 _ hu.1).2 hu.2,zf],
   fun ⟨w,hw⟩=>if hW:w∈ W then by simp[g,hW] else by have hu:=mem_filter.mp (ho2 w hw hW);simp[g,hW,hu.2,zf]⟩
 obtain ⟨π,hπp,hπS⟩:=kO p1 p2 (S p1) (S p2) hS1 hS2 f fun ⟨w,hw⟩=>by
   dsimp only[f,g];by_cases hW:w∈ W
   · by_cases hp1:p1.val w∈ W<;>simp[hW,hp1,zf,h5]
   · simp[hW,(mem_filter.mp (ho1 w hw hW)).1,zf]
 exact ⟨π,hπp,fun w hw=>by simpa [f,g,hw] using hπS w (mem_union_left _ hw)⟩
lemma kg (μ:Multiset ℕ):xi (zO (V:=V) μ):=fun π p q=>wr π μ p q
lemma xC (r:ℕ):xi (xS (V:=V) r):=fun π p q=>by
 classical simp only[xS];rw[← (kl π).sum_comp];exact sum_congr rfl fun _ _=>by simp only[kU,kL]
lemma cN (π:Equiv.Perm V) (k:ℕ) (f:Finset V→ℝ):(∑ S∈(univ:Finset V).powersetCard k,f S)=∑ S∈(univ:Finset V).powersetCard k,f (S.image π):=
 sum_bij (fun S _=>S.image π.symm)
   (fun _ hS=>mem_powersetCard.mpr ⟨subset_univ _,by rw[card_image_of_injective _ π.symm.injective,(mem_powersetCard.mp hS).2]⟩)
   (fun _ _ _ _ h=>image_injective π.symm.injective h)
   (fun S hS=>⟨S.image π,mem_powersetCard.mpr ⟨subset_univ _,by rw[card_image_of_injective _ π.injective,(mem_powersetCard.mp hS).2]⟩,by ext;simp⟩)
   (fun S _=>by rw[show (S.image π.symm).image π=S by ext;simp])
lemma wL (m k:ℕ):xi (xy (V:=V) m k):=fun π p q=>by
 classical
 simp only[xy];rw[cN π];congr 1;refine sum_congr rfl fun S _ => ?_
 have h3:(∀ u∉ S.image π,(zq π q).val u=(zq π p).val u)↔∀ u∉ S,q.val u=p.val u:=
   ⟨fun h u hu => π.injective (by simpa using h (π u) fun h1 => hu (by simpa using h1)),
    fun h u hu=>congr_arg π (h (π.symm u) fun h1=>hu (mem_image.mpr ⟨_,h1,π.apply_symm_apply u⟩))⟩
 simp only[y7,h3]
lemma kF {r:ℕ} {A:Matrix (PM V) (PM V) ℝ} (hA:xi A) (M:zB V r) {p1 p2:PM V} (hres:zi (M.val.biUnion id) p1=zi (M.val.biUnion id) p2):(A.mulVec (kU M)) p1=(A.mulVec (kU M)) p2:=by
 classical
 obtain ⟨π,hπp,hπW⟩:=xB (M.val.biUnion id) p1 p2 hres
 have h1:∀ e∈ M.val,e.image π=e:=fun e he=>by
   ext u;simp only[mem_image];exact ⟨by rintro ⟨v,hv,rfl⟩;rwa [hπW v (mem_biUnion.mpr ⟨e,he,hv⟩)],fun hu=>⟨u,hu,hπW u (mem_biUnion.mpr ⟨e,he,hu⟩)⟩⟩
 have h2:kl π M=M:=Subtype.ext (by ext e;simp only[kl,ws,Equiv.coe_fn_mk,mem_image];exact ⟨by rintro ⟨e0,h0,rfl⟩;rwa [h1 e0 h0],fun h=>⟨e,h,h1 e h⟩⟩)
 simp only[Matrix.mulVec,dotProduct];conv_rhs=>rw[← hπp,← (zq π).sum_comp]
 refine sum_congr rfl fun q _ => ?_;rw[hA π p1 q];congr 1;simp only[kU]
 exact if_congr (by (conv_rhs=>rw[← h2]);exact (kL π M q).symm) rfl rfl
noncomputable def vf {r:ℕ} (A:Matrix (PM V) (PM V) ℝ) (M:zB V r) (N:Finset (Finset V)):ℝ:=by classical exact if h:∃ p:PM V,zi (M.val.biUnion id) p=N then (A.mulVec (kU M)) (Classical.choose h) else 0
lemma kK {r:ℕ} {A:Matrix (PM V) (PM V) ℝ} (hA:xi A) (M:zB V r):A.mulVec (kU M)=∑ N∈ zz (M.val.biUnion id),vf A M N•xT (M.val.biUnion id) N:=by
 classical
 ext p;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,xT]
 rw[sum_eq_single (zi (M.val.biUnion id) p) (fun _ _ hne=>by rw[if_neg hne.symm,mul_zero]) (fun h=>(h (z6 _ p)).elim),if_pos rfl,mul_one]
 have h0:∃ q:PM V,zi (M.val.biUnion id) q=zi (M.val.biUnion id) p:=⟨p,rfl⟩;simp only[vf,dif_pos h0];exact kF hA M (Classical.choose_spec h0).symm
lemma zF {n r:ℕ} (hcard:Fintype.card V=2*n) (hrn:r≤ n) {A:Matrix (PM V) (PM V) ℝ} (hA:xi A):∀ x∈ qw r,A.mulVec x∈ qw r:=fun x hx =>
 Submodule.span_induction
   (by rintro _ ⟨M,rfl⟩;rw[kK hA M];exact Submodule.sum_mem _ fun N hN=>Submodule.smul_mem _ _ (wK hcard hrn (zM M) hN))
   (by rw[Matrix.mulVec_zero];exact Submodule.zero_mem _)
   (fun _ _ _ _ ha hb=>by rw[Matrix.mulVec_add];exact Submodule.add_mem _ ha hb)
   (fun _ _ _ ha=>by rw[Matrix.mulVec_smul];exact Submodule.smul_mem _ _ ha) hx
lemma ka {n r:ℕ} (hcard:Fintype.card V=2*n) (hrn:r≤ n) {A:Matrix (PM V) (PM V) ℝ} (hAsymm:A.transpose=A) (hA:xi A):∀ x∈ zm r,A.mulVec x∈ zm r:=fun x hx =>
 (qD r _).2 fun v hv=>by rw[dotProduct_comm,zC hAsymm v x];exact (qD r x).1 hx _ (zF hcard hrn hA v hv)
lemma kW {n r:ℕ} (hcard:Fintype.card V=2*n) (hr1:1≤ r) (hrn:r≤ n) {A:Matrix (PM V) (PM V) ℝ} (hAsymm:A.transpose=A) (hA:xi A) {x:PM V→ℝ} (hx:x∈ zm (r-1)) (M:zB V r):let W:=M.val.biUnion id
   xc r (A.mulVec x) M =
     ∑ F∈ zn W r,(∑ N∈(zz W).filter (fun N=>N⊆ F.val),(-1:ℝ)^(r-N.card)*vf A M N)*xc r x F:=by
 classical
 intro W
 rw [show xc r (A.mulVec x) M = dotProduct (A.mulVec (kU M)) x by rw [dotProduct_comm, ← zC hAsymm]; rfl,
   kK hA M]
 simp only[dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul];rw[sum_comm];simp_rw[mul_assoc,← mul_sum]
 trans ∑ N∈ zz W,∑ F∈ zn W r,if N⊆ F.val then ((-1:ℝ)^(r-N.card)*vf A M N)*xc r x F else 0
 · exact sum_congr rfl fun N hN=>by rw[show (∑ p,xT W N p*x p)=dotProduct (xT W N) x from rfl,yN hcard hr1 hrn (zM M) hN hx,← mul_assoc,mul_sum];exact sum_congr rfl fun _ _=>by split_ifs<;>ring
 · rw[sum_comm];exact sum_congr rfl fun F _=>by rw[sum_filter];exact sum_congr rfl fun _ _=>by split_ifs<;>ring
end cm_Vfd
end CoreMobiusBody
end
section
open Finset
section CP
open Finset Equiv
lemma bT {V:Type*} [DecidableEq V] (S:Finset V) (σ1:Perm {w:V // w∈ S}) (σ2:Perm {w:V // w∉ S}):(Perm.ofSubtype σ1).Disjoint (Perm.ofSubtype σ2):=fun w =>
 if hw:w∈ S then Or.inr (Perm.ofSubtype_apply_of_not_mem σ2 (not_not.mpr hw))
 else Or.inl (Perm.ofSubtype_apply_of_not_mem σ1 hw)
lemma vF {V:Type*} [DecidableEq V] (S:Finset V) (σ1:Perm {w:V // w∈ S}) (σ2:Perm {w:V // w∉ S}) {w:V} (hw:w∈ S):(Perm.ofSubtype σ1*Perm.ofSubtype σ2) w=(σ1 ⟨w,hw⟩).val:=by rw[Perm.mul_apply,Perm.ofSubtype_apply_of_not_mem σ2 (not_not.mpr hw),Perm.ofSubtype_apply_of_mem σ1 hw]
lemma vL {V:Type*} [DecidableEq V] (S:Finset V) (σ1:Perm {w:V // w∈ S}) (σ2:Perm {w:V // w∉ S}) {w:V} (hw:w∉ S):(Perm.ofSubtype σ1*Perm.ofSubtype σ2) w=(σ2 ⟨w,hw⟩).val:=by rw[Perm.mul_apply,Perm.ofSubtype_apply_of_mem σ2 hw,Perm.ofSubtype_apply_of_not_mem σ1 (σ2 ⟨w,hw⟩).property]
lemma y8 {V:Type*} [DecidableEq V] (S:Finset V) (p:PM V):zh S p↔∀ u:V,u∈ S↔p.val u∈ S:=
 ⟨fun h u => ⟨h u, fun hp => by rw [← zf p u]; exact h (p.val u) hp⟩,
  fun h u hu=>(h u).mp hu⟩
def zd {V:Type*} [DecidableEq V] (S:Finset V):{p:PM V // zh S p}≃ PM {w:V // w∈ S}×PM {w:V // w∉ S} where
 toFun p:=
   let h:=(y8 S p.val).mp p.property
   (⟨Perm.subtypePerm p.val.val (fun w=>(h w).symm),
     ⟨by ext w;exact zf p.val w.val,fun w hw=>qC p.val w.val (congr_arg Subtype.val hw)⟩⟩,
    ⟨Perm.subtypePerm p.val.val (fun w=>not_congr (h w).symm),
     ⟨by ext w;exact zf p.val w.val,fun w hw=>qC p.val w.val (congr_arg Subtype.val hw)⟩⟩)
 invFun pq:=
   ⟨⟨Perm.ofSubtype pq.1.val*Perm.ofSubtype pq.2.val,
     by rw [mul_assoc, ← mul_assoc (Perm.ofSubtype pq.2.val), (bT S pq.1.val pq.2.val).commute.symm.eq,
            mul_assoc,← map_mul,pq.2.property.1,map_one,mul_one,← map_mul,pq.1.property.1,map_one],
     fun w=>by
       by_cases hw:w∈ S
       · rw[vF S _ _ hw];exact fun h=>pq.1.property.2 ⟨w,hw⟩ (Subtype.ext h)
       · rw[vL S _ _ hw];exact fun h=>pq.2.property.2 ⟨w,hw⟩ (Subtype.ext h)⟩,
    fun u hu=>by show (Perm.ofSubtype pq.1.val*Perm.ofSubtype pq.2.val) u∈ S;rw[vF S _ _ hu];exact (pq.1.val ⟨u,hu⟩).property⟩
 left_inv p:=Subtype.ext (kv fun w=>by
   by_cases hw:w∈ S
   · exact vF S _ _ hw
   · exact vL S _ _ hw)
 right_inv pq:=Prod.ext
   (kv fun w=>Subtype.ext (vF S pq.1.val pq.2.val w.property))
   (kv fun w=>Subtype.ext (vL S pq.1.val pq.2.val w.property))
@[simp] lemma pmSplitEquiv_fst_apply {V:Type*} [DecidableEq V] (S:Finset V)
(p:{r:PM V // zh S r}) (w:{w:V // w∈ S}):((zd S p).1.val w).val=p.val.val w.val:=rfl
@[simp] lemma pmSplitEquiv_snd_apply {V:Type*} [DecidableEq V] (S:Finset V)
(p:{r:PM V // zh S r}) (w:{w:V // w∉ S}):((zd S p).2.val w).val=p.val.val w.val:=rfl
lemma z0 {V:Type*} [DecidableEq V] (S:Finset V) (p1:PM {w:V // w∈ S}) (p2:PM {w:V // w∉ S}) {w:V} (hw:w∈ S):((zd S).symm (p1,p2)).val.val w=(p1.val ⟨w,hw⟩).val:=
 vF S p1.val p2.val hw
lemma zK {V:Type*} [DecidableEq V] (S:Finset V) (p1:PM {w:V // w∈ S}) (p2:PM {w:V // w∉ S}) {w:V} (hw:w∉ S):((zd S).symm (p1,p2)).val.val w=(p2.val ⟨w,hw⟩).val:=
 vL S p1.val p2.val hw
def zL {V:Type*} [Fintype V] [DecidableEq V] (p q:PM V):Multiset ℕ:=
 let σ:=p.val*q.val
 σ.cycleType+Multiset.replicate (Fintype.card V-σ.support.card) 1
lemma zy {V:Type*} [Fintype V] [DecidableEq V] (μ:Multiset ℕ) (p q:PM V):zj μ p q↔zL p q=μ+μ:=Iff.rfl
lemma yC {V:Type*} [Fintype V] [DecidableEq V] (p q:PM V):(zL p q).count 0=0:=by
 simp only[zL,Multiset.count_add,Multiset.count_replicate,show ¬((1:ℕ)=0) by omega,ite_false,add_zero]
 exact Multiset.count_eq_zero.mpr fun h=>by have:=Perm.two_le_of_mem_cycleType h;omega
lemma bj {V:Type*} [Fintype V] [DecidableEq V] (p q:PM V):(zL p q).sum=Fintype.card V:=by
 simp only[zL,Multiset.sum_add,Perm.sum_cycleType,Multiset.sum_replicate,smul_eq_mul,mul_one];have:=card_le_univ (p.val*q.val).support;omega
lemma km {V:Type*} [Fintype V] [DecidableEq V] (S:Finset V) (p q:{r:PM V // zh S r}):zL p.val q.val=zL (zd S p).1 (zd S q).1+zL (zd S p).2 (zd S q).2:=by
 let p1:=(zd S p).1;let p2:=(zd S p).2;let q1:=(zd S q).1;let q2:=(zd S q).2
 have h0:p.val.val*q.val.val=Perm.ofSubtype (p1.val*q1.val)*Perm.ofSubtype (p2.val*q2.val):=by
   ext w
   by_cases hw:w∈ S
   · exact (vF S (p1.val*q1.val) (p2.val*q2.val) hw).symm
   · exact (vL S (p1.val*q1.val) (p2.val*q2.val) hw).symm
 have h3:(p.val.val*q.val.val).cycleType=(p1.val*q1.val).cycleType+(p2.val*q2.val).cycleType:=by
   rw[h0,(bT S _ _).cycleType_mul,Perm.cycleType_ofSubtype,Perm.cycleType_ofSubtype]
 have h4:(p.val.val*q.val.val).support.card=(p1.val*q1.val).support.card+(p2.val*q2.val).support.card:=by
   rw[← Perm.sum_cycleType,← Perm.sum_cycleType,← Perm.sum_cycleType,h3,Multiset.sum_add]
 have h1:=Fintype.card_subtype_compl (fun w:V=>w∈ S)
 have:=Fintype.card_subtype_le (fun w:V=>w∈ S)
 have:=card_le_univ (p1.val*q1.val).support;have:=card_le_univ (p2.val*q2.val).support
 have h2:Fintype.card V-(p.val.val*q.val.val).support.card =
     (Fintype.card {w:V // w∈ S}-(p1.val*q1.val).support.card) +
     (Fintype.card {w:V // w∉ S}-(p2.val*q2.val).support.card):=by omega
 simp only[zL,h3,h2,Multiset.replicate_add];abel
noncomputable def zs {V:Type*} [Fintype V] [DecidableEq V] (σ:Equiv.Perm V) (u:V):Finset V:=by
 classical
 exact univ.filter (fun v=>σ.SameCycle u v)
lemma zx {V:Type*} [Fintype V] [DecidableEq V] (σ:Equiv.Perm V) (u v:V):v∈ zs σ u↔σ.SameCycle u v:=by
 classical
 simp[zs]
lemma qp {V:Type*} [Fintype V] [DecidableEq V] (σ:Equiv.Perm V) (u:V):u∈ zs σ u:=
 (zx σ u u).mpr (Perm.SameCycle.refl σ u)
lemma kw {V:Type*} [Fintype V] [DecidableEq V] {σ:Equiv.Perm V} {u v:V} (hv:v∈ zs σ u):zs σ v=zs σ u:=by
 rw[zx] at hv;ext w;rw[zx,zx]
 exact ⟨fun h=>hv.trans h,fun h=>hv.symm.trans h⟩
lemma qW {V:Type*} [Fintype V] [DecidableEq V] {σ:Equiv.Perm V} {u:V} (hu:σ u=u):zs σ u={u}:=by ext v;rw[zx,mem_singleton];exact ⟨fun h=>(h.eq_of_left hu).symm,fun h=>by rw[h]⟩
lemma qB {V:Type*} [Fintype V] [DecidableEq V] {σ:Equiv.Perm V} {u:V} (hu:σ u≠u):zs σ u=(σ.cycleOf u).support:=by
 classical
 ext v;rw[zx,Perm.mem_support_cycleOf_iff' hu]
lemma bw {V:Type*} {a b:Perm V} (ha:a⁻¹=a) (h:a*b*a=b⁻¹) (i:ℤ) (u:V):a ((b^i) u)=(b^(-i)) (a u):=by
 have h1:a*b^i*a=b^(-i):=by
   have hc:=(conj_zpow (a:=a) (b:=b) (i:=i)).symm;rwa [ha,h,inv_zpow,← zpow_neg] at hc
 have:=congr_arg (fun f:Perm V=>f (a u)) h1
 have h0:a (a u)=u:=by rw[show a (a u)=(a⁻¹*a) u by rw[ha];rfl,inv_mul_cancel];rfl
 simpa [Perm.mul_apply,h0] using this
lemma vS {V:Type*} (p q:PM V) (i:ℤ) (u:V):p.val (((p.val*q.val)^i) u)=((p.val*q.val)^(-i)) (p.val u):=
 bw (wU p) (by simp only[mul_inv_rev,wU];rw[← mul_assoc,kd,one_mul]) i u
lemma bE {V:Type*} (p q:PM V) (i:ℤ) (u:V):q.val (((p.val*q.val)^i) u)=((p.val*q.val)^(-i)) (q.val u):=
 bw (wU q) (by simp only[mul_inv_rev,wU];rw[mul_assoc,mul_assoc,kd,mul_one]) i u
lemma kS {V:Type*} [Fintype V] [DecidableEq V] (p q:PM V) (u:V):(zs (p.val*q.val) u).image p.val=zs (p.val*q.val) (p.val u):=by
 ext v;simp only[mem_image,zx,Perm.SameCycle]
 exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨-i, (vS p q i u).symm⟩,
        by rintro ⟨i,hi⟩;exact ⟨((p.val*q.val)^(-i)) u,⟨-i,rfl⟩,by rw[vS,neg_neg,hi]⟩⟩
lemma zY {V:Type*} [Fintype V] [DecidableEq V] (p q:PM V) (u:V):Disjoint (zs (p.val*q.val) u) ((zs (p.val*q.val) u).image p.val):=by
 rw[disjoint_left];intro v h1 h2;rw[kS,zx] at h2;rw[zx] at h1
 rcases h1.trans h2.symm with ⟨j,hj⟩
 rcases Int.even_or_odd j with ⟨t,rfl⟩ | ⟨t,rfl⟩
 · refine qC p (((p.val*q.val)^t) u) ?_
   rw[vS,← hj,← Perm.mul_apply,← zpow_add];congr 2;omega
 · have h0:((p.val*q.val)^(2*t)) u=q.val u:=by
     have h1:((p.val*q.val)⁻¹) (p.val u)=q.val u:=by rw[mul_inv_rev,wU,wU,Perm.mul_apply,zf]
     rw[← h1,← hj,← Perm.mul_apply,← zpow_neg_one,← zpow_add];congr 2;omega
   refine qC q (((p.val*q.val)^t) u) ?_
   rw[bE,← h0,← Perm.mul_apply,← zpow_add];congr 2;omega
noncomputable def zV {V:Type*} [Fintype V] [DecidableEq V] (σ:Equiv.Perm V) (k:ℕ):Finset (Finset V):=by
 classical
 exact (univ.image (zs σ)).filter (fun C=>C.card=k)
lemma kc {V:Type*} [Fintype V] [DecidableEq V] (p q:PM V) {k:ℕ} (hk:1≤ k):(zV (p.val*q.val) k).card=(zL p q).count k:=by
 classical
 let σ:=p.val*q.val
 by_cases hk1:k=1
 · subst hk1
   have h4:σ.cycleType.count 1=0:=Multiset.count_eq_zero.mpr fun h=>by have:=Perm.two_le_of_mem_cycleType h;omega
   rw [show (zL p q).count 1 = (σ.supportᶜ : Finset V).card by rw [card_compl]; simp [zL, σ, h4],
       ← card_image_of_injective (σ.supportᶜ) singleton_injective]
   refine card_bij (fun C _=>C) (fun C hC => ?_) (fun _ _ _ _ h=>h) (fun s hs => ?_)
   · simp only[zV,mem_filter,mem_image,mem_univ,true_and] at hC
     rcases hC with ⟨⟨u,rfl⟩,hc⟩
     have hf:σ u=u:=by by_contra hne;have h2:2≤(zs σ u).card:=(by rw[qB hne];exact Perm.two_le_card_support_cycleOf_iff.mpr hne);change (zs σ u).card=1 at hc;omega
     rw[qW hf];exact mem_image.mpr ⟨u,mem_compl.mpr (by simp[Perm.mem_support,hf]),rfl⟩
   · rcases mem_image.mp hs with ⟨u,hu,rfl⟩
     simp only[mem_compl,Perm.mem_support,not_not] at hu
     exact ⟨{u},by simp only[zV,mem_filter,mem_image,mem_univ,true_and];exact ⟨⟨u,qW hu⟩,card_singleton u⟩,rfl⟩
 · have h0:(zL p q).count k=(σ.cycleFactorsFinset.filter (fun c=>c.support.card=k)).card:=by
     simp only[zL,Multiset.count_add,Multiset.count_replicate,show ¬((1:ℕ)=k) by omega,ite_false,add_zero,σ]
     rw[Perm.cycleType_def,Multiset.count_map,card_def];congr 1;rw[filter_val];exact Multiset.filter_congr fun _ _=>eq_comm
   rw[h0];symm
   refine card_bij (fun c _=>c.support) (fun c hc => ?_) (fun c1 h3 c2 h6 h5 => ?_) (fun C hC => ?_)
   · rcases mem_filter.mp hc with ⟨h3,h6⟩
     obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < c.support.card)
     have hσu:σ u≠u:=by rw[← (Perm.mem_cycleFactorsFinset_iff.mp h3).2 u hu];exact Perm.mem_support.mp hu
     have h7:=Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hσu)
     have h5:c=σ.cycleOf u:=by
       by_contra hne
       exact disjoint_left.mp (Perm.cycleFactorsFinset_pairwise_disjoint σ h3 h7 hne).disjoint_support hu (qB hσu ▸ qp σ u)
     simp only[zV,mem_filter,mem_image,mem_univ,true_and]
     exact ⟨⟨u,by rw[qB hσu,← h5]⟩,h6⟩
   · rcases mem_filter.mp h3 with ⟨h1,h8⟩;rcases mem_filter.mp h6 with ⟨h2,_⟩
     obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < c1.support.card)
     by_contra hne;exact disjoint_left.mp (Perm.cycleFactorsFinset_pairwise_disjoint σ h1 h2 hne).disjoint_support hu (h5 ▸ hu)
   · simp only[zV,mem_filter,mem_image,mem_univ,true_and] at hC
     rcases hC with ⟨⟨u,rfl⟩,hc⟩
     have hσu:σ u≠u:=fun h=>by rw[qW h,card_singleton] at hc;omega
     exact ⟨σ.cycleOf u,mem_filter.mpr ⟨Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hσu),by rw[← qB hσu,hc]⟩,(qB hσu).symm⟩
lemma bO {V:Type*} [Fintype V] [DecidableEq V] {m:ℕ} {a b:PM V} (hr:zj {m} a b) (u:V):(zs (a.val*b.val) u).card=m:=by
 classical
 have h0:=kc a b (card_pos.mpr ⟨u,qp (a.val*b.val) u⟩);rw[(zy {m} a b).mp hr] at h0
 have h1:1≤(zV (a.val*b.val) (zs (a.val*b.val) u).card).card:=
   card_pos.mpr ⟨zs (a.val*b.val) u,by simp only[zV,mem_filter,mem_image,mem_univ,true_and];exact ⟨⟨u,rfl⟩,trivial⟩⟩
 rw[h0] at h1;by_contra hne
 have:(({m}:Multiset ℕ)+{m}).count (zs (a.val*b.val) u).card=0:=by rw[Multiset.count_add,Multiset.count_singleton,if_neg hne]
 omega
lemma cy {α:Type*} [Fintype α] [DecidableEq α] {τ:Perm α} {S:Finset α} (hS:∀ x∈ S,τ x∈ S) {a:α} (ha:a∈ S):zs τ a⊆ S:=by
 have h0:=eq_of_subset_of_card_le (image_subset_iff.mpr hS) (by rw[card_image_of_injective _ τ.injective])
 intro x hx;rcases (zx τ a x).mp hx with ⟨i,rfl⟩
 refine Int.induction_on i (by simpa using ha)
   (fun m ih=>by rw[add_comm (m:ℤ) 1,zpow_add,zpow_one,Perm.mul_apply];exact hS _ ih)
   (fun m ih=>by rw[show -(m:ℤ)-1=(-1) + -(m:ℤ) by omega,zpow_add,zpow_neg_one,Perm.mul_apply];rw[← h0] at ih;rcases mem_image.mp ih with ⟨y,hy,h1⟩;rw[← h1];simpa using hy)
lemma qs {V:Type*} [Fintype V] [DecidableEq V] {k:ℕ} (hcard:Fintype.card V=2*k) (hk:1≤ k) (p q:PM V) (u:V) (horb:(zs (p.val*q.val) u).card=k):zj {k} p q:=by
 classical
 let σ:=p.val*q.val
 have h0:zs σ u ∪ (zs σ u).image p.val=univ:=
   eq_of_subset_of_card_le (subset_univ _) (by rw[card_union_of_disjoint (zY p q u),card_image_of_injective _ p.val.injective,horb,card_univ,hcard];omega)
 have h3:univ.image (zs σ)={zs σ u,(zs σ u).image p.val}:=by
   ext D;simp only[mem_image,mem_univ,true_and,mem_insert,mem_singleton]
   refine ⟨by rintro ⟨x, rfl⟩; rcases mem_union.mp (h0 ▸ mem_univ x) with h1 | h2; exact Or.inl (kw h1); rw [kS] at h2 ⊢; exact Or.inr (kw h2),
           by rintro (rfl | rfl);exact ⟨u,rfl⟩;exact ⟨p.val u,(kS p q u).symm⟩⟩
 have h4:zs σ u≠(zs σ u).image p.val:=fun h=>disjoint_left.mp (zY p q u) (qp σ u) (h ▸ qp σ u)
 have h5:((zs σ u).image p.val).card=k:=by rw[card_image_of_injective _ p.val.injective,horb]
 rw[zy];ext d
 by_cases hd0:d=0
 · subst hd0;rw[yC,Multiset.count_add,Multiset.count_singleton,if_neg (by omega)]
 · rw [← kc p q (by omega)]; change (zV σ d).card = _; simp only [zV, h3]
   by_cases hdk:d=k
   · subst hdk
     rw[filter_eq_self.mpr (by intro D hD;simp at hD;rcases hD with rfl | rfl<;>assumption),card_pair h4];simp
   · rw[filter_eq_empty_iff.mpr (by intro D hD;simp at hD;rcases hD with rfl | rfl;rw[horb];exact Ne.symm hdk;rw[h5];exact Ne.symm hdk),card_empty,Multiset.count_add,Multiset.count_singleton,if_neg hdk]
lemma vu {V:Type*} [DecidableEq V] (S:Finset V) (p q:{r:PM V // zh S r}) (i:ℤ) (w:{w:V // w∈ S}):((((zd S p).1.val*(zd S q).1.val)^i) w).val=((p.val.val*q.val.val)^i) w.val:=by
 let σ:=p.val.val*q.val.val;let σ1:=(zd S p).1.val*(zd S q).1.val;have hstep (z:{w:V // w∈ S}):(σ1 z).val=σ z.val:=rfl
 have hinv (z:{w:V // w∈ S}):(σ1⁻¹ z).val=σ⁻¹ z.val:=σ.injective (by
   have h1:σ (σ⁻¹ z.val)=z.val:=by rw[← Perm.mul_apply,mul_inv_cancel];rfl
   have h2:σ1 (σ1⁻¹ z)=z:=by rw[← Perm.mul_apply,mul_inv_cancel];rfl
   rw[h1,← hstep,h2])
 refine Int.induction_on i (by simp)
   (fun n ih=>by rw[show (n:ℤ)+1=1+(n:ℤ) by omega,zpow_add,zpow_one,Perm.mul_apply,hstep,ih,zpow_add,zpow_one,Perm.mul_apply];rfl)
   (fun n ih=>by rw[show -(n:ℤ)-1=(-1) + -(n:ℤ) by omega,zpow_add,zpow_neg_one,Perm.mul_apply,hinv,ih,zpow_add,zpow_neg_one,Perm.mul_apply])
lemma wg {V:Type*} [Fintype V] [DecidableEq V] (S:Finset V) (p q:{r:PM V // zh S r}) {u:V} (hu:u∈ S):zs (p.val.val*q.val.val) u⊆ S∧(zs ((zd S p).1.val*(zd S q).1.val) ⟨u,hu⟩).card=(zs (p.val.val*q.val.val) u).card:=by
 have h0:zs (p.val.val*q.val.val) u⊆ S:=fun v hv=>by
   rcases (zx _ _ _).mp hv with ⟨i,rfl⟩
   rw[← vu S p q i ⟨u,hu⟩];exact ((((zd S p).1.val*(zd S q).1.val)^i) ⟨u,hu⟩).property
 refine ⟨h0,card_bij (fun w _=>w.val) (fun w hw => ?_) (fun _ _ _ _ h=>Subtype.ext h) (fun v hv => ?_)⟩
 · rcases (zx _ _ _).mp hw with ⟨i,hi⟩
   exact (zx _ _ _).mpr ⟨i,by rw[← vu S p q i ⟨u,hu⟩,hi]⟩
 · rcases (zx _ _ _).mp hv with ⟨i,hi⟩
   exact ⟨⟨v,h0 hv⟩,(zx _ _ _).mpr ⟨i,Subtype.ext (by rw[vu S p q i ⟨u,hu⟩,hi])⟩,rfl⟩
noncomputable def kJ {V:Type*} [Fintype V] [DecidableEq V] (p q:PM V) (k:ℕ):Finset (Finset V):=by
 classical
 exact (univ:Finset V).powersetCard (2*k) |>.filter (fun S =>
   ∃ hp:zh S p,∃ hq:zh S q,
     zj {k} (zd S ⟨p,hp⟩).1 (zd S ⟨q,hq⟩).1)
lemma yl {V:Type*} [Fintype V] [DecidableEq V] (p q:PM V) {k:ℕ} (hk:1≤ k):kJ p q k=(zV (p.val*q.val) k).image (fun C=>C ∪ C.image p.val):=by
 classical
 let σ:=p.val*q.val;ext S;simp only[kJ,mem_filter,mem_powersetCard,subset_univ,true_and,mem_image];constructor
 · rintro ⟨h5,hp,hq,h6⟩
   obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < S.card)
   obtain ⟨h0,h4⟩:=wg S ⟨p,hp⟩ ⟨q,hq⟩ hu
   have h7:(zs σ u).card=k:=h4.symm.trans (bO h6 ⟨u,hu⟩)
   have h3:zs σ u ∪ (zs σ u).image p.val⊆ S:=
     union_subset h0 fun _ hv=>by rcases mem_image.mp hv with ⟨w,hw,rfl⟩;exact hp w (h0 hw)
   have h9:(zs σ u ∪ (zs σ u).image p.val).card=2*k:=by
     rw[card_union_of_disjoint (zY p q u),card_image_of_injective _ p.val.injective,h7];ring
   exact ⟨zs σ u,by simp only[zV,mem_filter,mem_image,mem_univ,true_and];exact ⟨⟨u,rfl⟩,h7⟩,eq_of_subset_of_card_le h3 (by omega)⟩
 · rintro ⟨C,hC,rfl⟩
   simp only[zV,mem_filter,mem_image,mem_univ,true_and] at hC
   rcases hC with ⟨⟨u,rfl⟩,h4⟩
   have h5:(zs σ u ∪ (zs σ u).image p.val).card=2*k:=by
     rw[card_union_of_disjoint (zY p q u),card_image_of_injective _ p.val.injective,h4];ring
   have hp:zh (zs σ u ∪ (zs σ u).image p.val) p:=fun w hw=>by
     rcases mem_union.mp hw with h1 | h2
     · exact mem_union_right _ (mem_image.mpr ⟨w,h1,rfl⟩)
     · rcases mem_image.mp h2 with ⟨v,hv,rfl⟩;rw[zf];exact mem_union_left _ hv
   have hq:zh (zs σ u ∪ (zs σ u).image p.val) q:=fun w hw=>by
     rcases mem_union.mp hw with h1 | h2
     · rw[← zf p (q.val w)]
       exact mem_union_right _ (mem_image.mpr ⟨p.val (q.val w),(zx _ _ _).mpr (((zx _ _ _).mp h1).trans (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl σ w))),rfl⟩)
     · rcases mem_image.mp h2 with ⟨v,hv,rfl⟩
       rw[show q.val (p.val v)=σ⁻¹ v by simp[σ,mul_inv_rev,wU,Perm.mul_apply]]
       exact mem_union_left _ ((zx _ _ _).mpr (((zx _ _ _).mp hv).trans (Perm.sameCycle_symm_apply_right.mpr (Perm.SameCycle.refl σ v))))
   refine ⟨h5,hp,hq,?_⟩
   have h8:u∈ zs σ u ∪ (zs σ u).image p.val:=mem_union_left _ (qp σ u)
   exact qs (by rw [Fintype.card_coe, h5]) hk _ _ ⟨u, h8⟩
     ((wg _ ⟨p,hp⟩ ⟨q,hq⟩ h8).2.trans h4)
lemma kP {V:Type*} [Fintype V] [DecidableEq V] {μ:Multiset ℕ} {p q:PM V} (hrel:zj μ p q) {k:ℕ} (hk:1≤ k):(kJ p q k).card=μ.count k:=by
 classical
 let σ:=p.val*q.val
 have h4:(zV σ k).card=2*μ.count k:=by
   rw[kc p q hk,(zy μ p q).mp hrel,Multiset.count_add];ring
 have h2:(zV σ k).card=2*(kJ p q k).card:=by
   rw[yl p q hk,card_eq_sum_card_fiberwise (f:=fun C=>C ∪ C.image p.val) (fun C hC=>mem_image.mpr ⟨C,hC,rfl⟩)]
   have h3:∀ S∈(zV σ k).image (fun C=>C ∪ C.image p.val),((zV σ k).filter (fun C=>C ∪ C.image p.val=S)).card=2:=by
     intro S hS;rcases mem_image.mp hS with ⟨C0,h0,rfl⟩
     have h0':=h0;simp only[zV,mem_filter,mem_image,mem_univ,true_and] at h0'
     rcases h0' with ⟨⟨u,rfl⟩,hCc⟩
     have h5:zs σ u≠(zs σ u).image p.val:=fun h=>disjoint_left.mp (zY p q u) (qp σ u) (h ▸ qp σ u)
     rw[show (zV σ k).filter (fun C=>C ∪ C.image p.val=zs σ u ∪ (zs σ u).image p.val)={zs σ u,(zs σ u).image p.val} by
       ext C;simp only[mem_filter,mem_insert,mem_singleton]
       refine ⟨by rintro ⟨hC, hU⟩; simp only [zV, mem_filter, mem_image, mem_univ, true_and] at hC; rcases hC with ⟨⟨v, rfl⟩, _⟩
                  rcases mem_union.mp (hU ▸ mem_union_left _ (qp σ v)) with h1 | h2
                  exact Or.inl (kw h1);rw[kS] at h2 ⊢;exact Or.inr (kw h2),
               by rintro (rfl | rfl)
                  · exact ⟨h0,rfl⟩
                  · refine ⟨by simp only [zV, mem_filter, mem_image, mem_univ, true_and]; exact ⟨⟨p.val u, (kS p q u).symm⟩, by rw [card_image_of_injective _ p.val.injective, hCc]⟩, ?_⟩
                    rw[show ((zs σ u).image p.val).image p.val=zs σ u by ext z;simp only[mem_image];exact ⟨by rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩;rwa [zf],fun hz=>⟨p.val z,⟨z,hz,rfl⟩,zf p z⟩⟩,union_comm]⟩,
       card_pair h5]
   rw[sum_congr rfl h3,sum_const,smul_eq_mul,mul_comm]
 omega
def zo {V:Type*} [DecidableEq V] (S:Finset V) (x:PM V→ℝ):PM {w:V // w∈ S}×PM {w:V // w∉ S}→ℝ:=
 fun pq=>x ((zd S).symm pq).val
open Classical in
lemma wh {V:Type*} [Fintype V] [DecidableEq V] (S:Finset V) (g:PM V→ℝ) :
   ∑ pq:PM {w:V // w∈ S}×PM {w:V // w∉ S},g ((zd S).symm pq).val =
     ∑ p:PM V,if zh S p then g p else 0:=by
 rw[Equiv.sum_comp (zd S).symm (fun r:{p:PM V // zh S p}=>g r.val),
     ← sum_subtype (univ.filter (fun p:PM V=>zh S p)) (fun _=>by simp) g,sum_filter]
lemma q5 {V:Type*} [Fintype V] [DecidableEq V] {m k:ℕ} (hcard:Fintype.card V=2*m) (hkm:k≤ m) (x:PM V→ℝ):∑ S∈(univ:Finset V).powersetCard (2*k),zc (zo S x)=(m.choose k:ℝ)*zc x:=by
 classical
 have _:=hkm
 simp_rw[show ∀ S,zc (zo S x)=∑ p,if zh S p then x p^2 else 0 from fun S=>wh S (fun p=>x p^2)]
 rw[sum_comm,zc,mul_sum]
 refine sum_congr rfl fun p _ => ?_
 rw[← sum_filter,sum_const,nsmul_eq_mul];congr 1;norm_cast
 have hbi {A:Finset (Finset V)} (hA:A⊆ z9 p):(A.biUnion id).card=2*A.card:=by
   have hd:=(zI p).subset (coe_subset.mpr hA)
   rw[card_biUnion fun _ h1 _ h2 hne=>hd h1 h2 hne,show ∑ e∈ A,(id e).card=∑ _∈ A,2 from sum_congr rfl fun e he=>((zl p e).mp (hA he)).1,sum_const,smul_eq_mul,mul_comm]
 have hsub {A1 A2:Finset (Finset V)} (h1:A1⊆ z9 p) (h2:A2⊆ z9 p) (heq:A1.biUnion id=A2.biUnion id):A1⊆ A2:=fun e h3=>by
   have h3':=(zl p e).mp (h1 h3)
   obtain ⟨u,hu⟩:=card_pos.mp (by rw[h3'.1];omega:0 < e.card)
   rcases mem_biUnion.mp (heq ▸ mem_biUnion.mpr ⟨e,h3,hu⟩) with ⟨e2,he2,hue2⟩
   have he2':=(zl p e2).mp (h2 he2);rwa [kj h3'.1 p h3'.2 hu,← kj he2'.1 p he2'.2 hue2]
 rw[← xz hcard p,← card_powersetCard];symm
 refine card_bij (fun A _=>A.biUnion id) (fun A hA => ?_) (fun _ h1 _ h2 heq=>Subset.antisymm (hsub (mem_powersetCard.mp h1).1 (mem_powersetCard.mp h2).1 heq) (hsub (mem_powersetCard.mp h2).1 (mem_powersetCard.mp h1).1 heq.symm)) (fun S hS => ?_)
 · rcases mem_powersetCard.mp hA with ⟨h4,h6⟩
   simp only[mem_filter,mem_powersetCard,subset_univ,true_and]
   exact ⟨by rw[hbi h4,h6],fun u hu=>by rcases mem_biUnion.mp hu with ⟨e,h5,h7⟩;exact mem_biUnion.mpr ⟨e,h5,((zl p e).mp (h4 h5)).2 u h7⟩⟩
 · simp only[mem_filter,mem_powersetCard,subset_univ,true_and] at hS
   have hU:(zi S p).biUnion id=S:=by
     ext u;simp only[mem_biUnion,id_eq,zi,mem_filter]
     exact ⟨by rintro ⟨_,⟨_,h⟩,hu⟩;exact h hu,fun hu=>⟨{u,p.val u},⟨mem_image.mpr ⟨u,mem_univ u,rfl⟩,fun z hz=>by simp at hz;rcases hz with rfl | rfl;exact hu;exact hS.2 u hu⟩,by simp⟩⟩
   have h0:zi S p⊆ z9 p:=filter_subset _ _
   exact ⟨zi S p,mem_powersetCard.mpr ⟨h0,by have:=hbi h0;rw[hU,hS.1] at this;omega⟩,hU⟩
lemma kt {V:Type*} [Fintype V] [DecidableEq V] {m k:ℕ} (hcard:Fintype.card V=2*m) {μ:Multiset ℕ} (hsum:μ.sum=m) (hpos:∀ t∈ μ,0 < t) (hk:1≤ k) (x:PM V→ℝ):∑ S∈(univ:Finset V).powersetCard (2*k),zg (wX (zO ({k}:Multiset ℕ)) (zO (μ.erase k))) (zo S x)=(μ.count k:ℝ)*zg (zO μ) x:=by
 classical
 have _:=hpos
 let R (S:Finset V) (p q:PM V):Prop:=
   ∃ hp:zh S p,∃ hq:zh S q,
     zj {k} (zd S ⟨p,hp⟩).1 (zd S ⟨q,hq⟩).1 ∧
     zj (μ.erase k) (zd S ⟨p,hp⟩).2 (zd S ⟨q,hq⟩).2
 have h1 (S:Finset V):zg (wX (zO ({k}:Multiset ℕ)) (zO (μ.erase k))) (zo S x) =
     ∑ p:PM V,∑ q:PM V,if R S p q then x p*x q else 0:=by
   simp only[zg,dotProduct,Matrix.mulVec,mul_sum,wX,zO,zo]
   rw[show (∑ pq:PM {w:V // w∈ S}×PM {w:V // w∉ S},∑ pq':PM {w:V // w∈ S}×PM {w:V // w∉ S},
         x ((zd S).symm pq).val*((if zj {k} pq.1 pq'.1 then (1:ℝ) else 0)*(if zj (μ.erase k) pq.2 pq'.2 then (1:ℝ) else 0)*x ((zd S).symm pq').val)) =
       ∑ pq:PM {w:V // w∈ S}×PM {w:V // w∉ S},∑ q:PM V,if R S ((zd S).symm pq).val q then x ((zd S).symm pq).val*x q else 0 from
     sum_congr rfl fun pq _=>by
       rw[show (∑ pq':PM {w:V // w∈ S}×PM {w:V // w∉ S},
             x ((zd S).symm pq).val*((if zj {k} pq.1 pq'.1 then (1:ℝ) else 0)*(if zj (μ.erase k) pq.2 pq'.2 then (1:ℝ) else 0)*x ((zd S).symm pq').val)) =
           ∑ pq':PM {w:V // w∈ S}×PM {w:V // w∉ S},
             if R S ((zd S).symm pq).val ((zd S).symm pq').val then x ((zd S).symm pq).val*x ((zd S).symm pq').val else 0 from
         sum_congr rfl fun pq' _=>by
           have hR:R S ((zd S).symm pq).val ((zd S).symm pq').val↔zj {k} pq.1 pq'.1∧zj (μ.erase k) pq.2 pq'.2:=
             ⟨by rintro ⟨_, _, h1, h2⟩; simpa [Subtype.eta] using And.intro h1 h2,
              by rintro ⟨h1,h2⟩;exact ⟨((zd S).symm pq).2,((zd S).symm pq').2,by simpa [Subtype.eta] using h1,by simpa [Subtype.eta] using h2⟩⟩
           by_cases h1:zj {k} pq.1 pq'.1<;>by_cases h2:zj (μ.erase k) pq.2 pq'.2<;>simp[hR,h1,h2],
         wh S (fun q=>if R S ((zd S).symm pq).val q then x ((zd S).symm pq).val*x q else 0)]
       exact sum_congr rfl fun q _=>by
         by_cases hq:zh S q
         · simp[hq]
         · rw[if_neg hq,if_neg fun ⟨_,h,_⟩=>hq h],
     wh S (fun p=>∑ q,if R S p q then x p*x q else 0)]
   exact sum_congr rfl fun p _=>by
     by_cases hp:zh S p
     · simp[hp]
     · rw[if_neg hp];exact (sum_eq_zero fun q _=>if_neg fun ⟨h,_⟩=>hp h).symm
 simp_rw[h1];rw[sum_comm];simp_rw[sum_comm (s:=(univ:Finset V).powersetCard (2*k))]
 simp only[zg,dotProduct,Matrix.mulVec,mul_sum,zO]
 refine sum_congr rfl fun p _=>sum_congr rfl fun q _ => ?_
 by_cases hrel:zj μ p q
 · rw[if_pos hrel]
   have hiff (S) (hS:S∈(univ:Finset V).powersetCard (2*k)):R S p q↔S∈ kJ p q k:=by
     simp only[kJ,mem_filter,hS,true_and,R]
     refine ⟨by rintro ⟨hp,hq,h1,_⟩;exact ⟨hp,hq,h1⟩,by rintro ⟨hp,hq,h1⟩;refine ⟨hp,hq,h1,?_⟩;rw[zy] at hrel h1 ⊢;have h3:=km S ⟨p,hp⟩ ⟨q,hq⟩;rw[hrel,h1] at h3;have h0:k∈ μ:=Multiset.count_pos.mp (by have:=congr_arg (fun s=>s.count k) h3;simp only[Multiset.count_add,Multiset.count_singleton_self] at this;omega);exact add_left_cancel (show (({k}:Multiset ℕ)+{k})+zL (zd S ⟨p,hp⟩).2 (zd S ⟨q,hq⟩).2=(({k}:Multiset ℕ)+{k})+(μ.erase k+μ.erase k) by rw[← h3];(conv_lhs=>rw[← Multiset.cons_erase h0]);simp[Multiset.singleton_add])⟩
   rw[show (∑ S∈(univ:Finset V).powersetCard (2*k),if R S p q then x p*x q else 0) =
         ∑ S∈(univ:Finset V).powersetCard (2*k),if S∈ kJ p q k then x p*x q else 0 from sum_congr rfl fun S hS=>by simp only[hiff S hS],
       ← sum_filter,show ((univ:Finset V).powersetCard (2*k)).filter (·∈ kJ p q k)=kJ p q k by ext;simp[kJ],
       sum_const,nsmul_eq_mul,kP hrel hk];ring
 · rw[if_neg hrel,sum_eq_zero fun S _=>if_neg fun ⟨hp,hq,h1,h2⟩=>hrel (by
     rw[zy] at h1 h2 ⊢;have h3:=km S ⟨p,hp⟩ ⟨q,hq⟩;rw[h1,h2] at h3;have h4:=congr_arg Multiset.sum h3;rw[bj,hcard] at h4;simp only[Multiset.sum_add,Multiset.sum_singleton] at h4
     have h0:k∈ μ:=by by_contra hn;rw[Multiset.erase_of_notMem hn,hsum] at h4;omega
     rw[h3];(conv_rhs=>rw[← Multiset.cons_erase h0]);simp[Multiset.singleton_add])];ring
lemma yq {m k:ℕ} {μ:Multiset ℕ} (hsum:μ.sum=m) (hpos:∀ t∈ μ,0 < t) (hk:1≤ k) (hkm:k≤ m):μ.count k*zW m μ=m.choose k*zW k {k}*zW (m-k) (μ.erase k):=by
 classical
 have h0:Fintype.card (Fin (2*m))=2*m:=Fintype.card_fin (2*m)
 let x:PM (Fin (2*m))→ℝ:=fun _=>1
 have h3:=kt h0 hsum hpos hk x
 have hterm (S) (hS:S∈(univ:Finset (Fin (2*m))).powersetCard (2*k)) :
     zg (wX (zO ({k}:Multiset ℕ)) (zO (μ.erase k))) (zo S x) =
       (zW k {k}:ℝ)*(zW (m-k) (μ.erase k):ℝ)*zc (zo S x):=by
   have h5:=(mem_powersetCard.mp hS).2
   have h1:Fintype.card {w:Fin (2*m) // w∈ S}=2*k:=by rw[Fintype.card_coe,h5]
   have h2:Fintype.card {w:Fin (2*m) // w∉ S}=2*(m-k):=by rw[Fintype.card_subtype_compl,Fintype.card_coe,h5,Fintype.card_fin];omega
   simp only[zg,dotProduct,Matrix.mulVec,wX,zo,x,zc,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul]
   simp_rw[Fintype.sum_prod_type,← mul_sum,xh h2,← sum_mul,xh h1,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul];ring
 rw[sum_congr rfl hterm,← mul_sum,q5 h0 hkm x,
     show zc x=(zA m:ℝ) by simp[zc,x,kI m h0],
     show zg (zO μ) x=(zW m μ:ℝ)*(zA m:ℝ) by simp[zg,dotProduct,x,x3 h0 μ 1];rw[kI m h0];ring] at h3
 have h4:(μ.count k:ℝ)*(zW m μ:ℝ)=(m.choose k:ℝ)*(zW k {k}:ℝ)*(zW (m-k) (μ.erase k):ℝ):=
   mul_right_cancel₀ (ne_of_gt (xn m)) (by linarith)
 exact_mod_cast h4
lemma fD:zW 1 {1}=1:=by
 classical
 have h0:Fintype.card (Fin (2*1))=2*1:=Fintype.card_fin 2;have h1:Nonempty (PM (Fin (2*1))):=xQ h0;have h2:Fintype.card (PM (Fin (2*1)))=1:=kI 1 h0
 have:Subsingleton (PM (Fin (2*1))):=Fintype.card_le_one_iff_subsingleton.mp (by omega)
 simp only[zW,dif_pos h1]
 rw[show (univ.filter fun q:PM (Fin (2*1))=>zj {1} (Classical.choice h1) q)=univ by ext q;simp only[mem_filter,mem_univ,true_and,iff_true];rw[Subsingleton.elim q (Classical.choice h1),zj,kd];simp[Multiset.replicate_succ],card_univ,h2]
lemma kM:zW 2 {2}=2:=by
 classical
 have h0:Fintype.card (Fin (2*2))=2*2:=Fintype.card_fin 4;have h1:Nonempty (PM (Fin (2*2))):=xQ h0
 let p0:=Classical.choice h1;let u0:Fin (2*2):=⟨0,by norm_num⟩
 have hrel (q:PM (Fin (2*2))):zj {2} p0 q↔q≠p0:=by
   refine ⟨fun hr h=>by subst h;rw[zj,kd] at hr;have:=congr_arg (fun s:Multiset ℕ=>s.count 2) hr;simp at this,fun hnq => ?_⟩
   have h2:(p0.val*q.val) u0≠u0:=fun hf=>hnq (by
     let S:Finset (Fin (2*2)):={u0,p0.val u0};have h4:q.val u0=p0.val u0:=(z8 p0 q u0).mp hf;have h5:zh S p0:=(jg (qC p0 u0).symm p0).mpr rfl;have h6:zh S q:=(jg (qC p0 u0).symm q).mpr h4
     have h3:Fintype.card {w:Fin (2*2) // w∈ S}=2*1:=by rw[Fintype.card_coe,card_pair (qC p0 u0).symm]
     have h7:Fintype.card {w:Fin (2*2) // w∉ S}=2*1:=by rw[Fintype.card_subtype_compl,h3,Fintype.card_fin]
     have:Subsingleton (PM {w:Fin (2*2) // w∈ S}):=Fintype.card_le_one_iff_subsingleton.mp (by rw[kI 1 h3];rfl)
     have:Subsingleton (PM {w:Fin (2*2) // w∉ S}):=Fintype.card_le_one_iff_subsingleton.mp (by rw[kI 1 h7];rfl)
     exact congr_arg Subtype.val ((zd S).injective (Subsingleton.elim (zd S ⟨q,h6⟩) (zd S ⟨p0,h5⟩))))
   have h8:2≤(zs (p0.val*q.val) u0).card:=by rw[qB h2];exact Perm.two_le_card_support_cycleOf_iff.mpr h2
   have h9:(zs (p0.val*q.val) u0).card≤2:=by
     have hu:=card_le_univ (zs (p0.val*q.val) u0 ∪ (zs (p0.val*q.val) u0).image p0.val);rw[card_union_of_disjoint (zY p0 q u0),card_image_of_injective _ p0.val.injective,Fintype.card_fin] at hu;omega
   exact qs h0 (by norm_num) p0 q u0 (by omega)
 simp only[zW,dif_pos h1]
 rw[show (univ.filter fun q:PM (Fin (2*2))=>zj {2} p0 q)=univ.erase p0 by ext;simp[hrel],card_erase_of_mem (mem_univ _),card_univ,kI 2 h0];rfl
lemma bF {k:ℕ} (hk:1≤ k):zW (k+1) {k+1}=2*k*zW k {k}:=by
 classical
 have h4:Fintype.card (Fin (2*(k+1)))=2*(k+1):=Fintype.card_fin _;let p0:PM (Fin (2*(k+1))):=Classical.choice (xQ h4)
 let u0:Fin (2*(k+1)):=⟨0,by omega⟩;let v0:=p0.val u0;have h0:u0≠v0:=(qC p0 u0).symm
 let W:={w:Fin (2*(k+1)) // w≠u0∧w≠v0}
 have h3:Fintype.card W=2*k:=by
   have:Fintype.card W=(({u0,v0}:Finset (Fin (2*(k+1))))ᶜ:Finset _).card:=by rw[← Fintype.card_coe];exact Fintype.card_congr (subtypeEquivRight fun w=>by simp)
   rw[this,card_compl,card_pair h0,Fintype.card_fin];omega
 let p0':PM W:=zS h0 ⟨p0,rfl⟩;rw[← zJ h4 {k+1} p0,← zJ h3 {k} p0',← h3];let liftPM (w:W) (q':PM W):PM (Fin (2*(k+1))):=zq (swap v0 w.val) (qx h0 q')
 have hlu (w q'):(liftPM w q').val u0=w.val:=by simp only[liftPM,pmCongr_apply_val,symm_swap];rw[swap_apply_of_ne_of_ne h0 w.2.1.symm,zR,swap_apply_left]
 have hlv (w q'):(liftPM w q').val v0=(q'.val w).val:=by simp only[liftPM,pmCongr_apply_val,symm_swap,swap_apply_left,kn];exact swap_apply_of_ne_of_ne (q'.val w).2.2 (fun h=>q'.2.2 w (Subtype.ext h))
 have hlo (w q') (z:W) (hzw:z≠w) (hzqw:z≠q'.val w):(liftPM w q').val z.val=(q'.val z).val:=by
   simp only[liftPM,pmCongr_apply_val,symm_swap];rw[swap_apply_of_ne_of_ne z.2.2 (fun h=>hzw (Subtype.ext h)),kn]
   exact swap_apply_of_ne_of_ne (q'.val z).2.2 (fun h=>hzqw (by have:=congr_arg q'.val (Subtype.ext h:q'.val z=w);rwa [zf] at this))
 have hrel (w:W) (q':PM W):zj {k+1} p0 (liftPM w q')↔zj {k} p0' q':=by
   let σ':=p0'.val*q'.val;let σ:=p0.val*(liftPM w q').val;let O:=zs σ' w;let I:=insert v0 (O.image Subtype.val)
   have hσv0:σ v0=(σ' w).val:=by change p0.val ((liftPM w q').val v0)=(p0'.val (q'.val w)).val;rw[hlv];rfl
   have hσw:σ w.val=v0:=by change p0.val ((liftPM w q').val w.val)=v0;rw[zX (liftPM w q') (hlu w q')]
   have hd:Disjoint O (zs σ' (q'.val w)):=by
     rw[show zs σ' (q'.val w)=O.image p0'.val by rw[kS p0' q' w];exact kw ((zx _ _ _).mpr (by rw[show p0'.val w=σ' (q'.val w) by simp[σ',Perm.mul_apply,zf]];exact Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl σ' _)))]
     exact zY p0' q' w
   have hsm (z) (hz:z∈ O) (hzw:z≠w):σ z.val=(σ' z).val:=by
     change p0.val ((liftPM w q').val z.val)=(p0'.val (q'.val z)).val
     rw[hlo w q' z hzw (fun h=>disjoint_left.mp hd (h ▸ hz) (qp σ' _))];rfl
   have hO (z) (hz:z∈ O):σ' z∈ O:=(zx σ' w _).mpr (((zx σ' w _).mp hz).trans (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl σ' z)));have h7:=hO w (qp σ' w)
   have h9:(σ' w).val∈ zs σ v0:=by rw[← hσv0,zx];exact ⟨1,by simp⟩
   have h8:zs σ v0=I:=Subset.antisymm
     (cy (fun x hx=>by
       rcases mem_insert.mp hx with rfl | hx2
       · rw[hσv0];exact mem_insert_of_mem (mem_image.mpr ⟨σ' w,h7,rfl⟩)
       · rcases mem_image.mp hx2 with ⟨z,hz,rfl⟩;rcases eq_or_ne z w with rfl | hzw
         · rw[hσw];exact mem_insert_self _ _
         · rw[hsm z hz hzw];exact mem_insert_of_mem (mem_image.mpr ⟨σ' z,hO z hz,rfl⟩)) (mem_insert_self _ _))
     (fun x hx=>by
       rcases mem_insert.mp hx with rfl | hx2;· exact qp σ v0
       rcases mem_image.mp hx2 with ⟨z,hz,rfl⟩
       have h5:=cy (τ:=σ') (S:=O.filter (fun t=>t.val∈ zs σ v0)) (fun t ht=>by
         rcases mem_filter.mp ht with ⟨hb,hc⟩;refine mem_filter.mpr ⟨hO t hb,?_⟩
         rcases eq_or_ne t w with rfl | htw;· exact h9
         rw[zx] at hc;rw[← hsm t hb htw,zx];exact hc.trans (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl σ t.val))) (mem_filter.mpr ⟨h7,h9⟩)
       rw[kw h7] at h5;exact (mem_filter.mp (h5 hz)).2)
   have hh:(zs σ v0).card=O.card+1:=by rw[h8,card_insert_of_notMem (fun h=>by rcases mem_image.mp h with ⟨z,_,hz⟩;exact z.2.2 hz),card_image_of_injective _ Subtype.val_injective]
   exact ⟨fun hr => qs h3 hk p0' q' w (by have := bO hr v0; change (zs σ v0).card = k + 1 at this; change O.card = k; omega),
          fun hr=>qs h4 (by omega) p0 (liftPM w q') v0 (by have:=bO hr w;change O.card=k at this;change (zs σ v0).card=k+1;omega)⟩
 rw[← card_univ (α:=W),← card_product];symm
 refine card_bij (fun (p : W × PM W) _ => liftPM p.1 p.2) (fun ⟨w, q'⟩ hp => by simp only [mem_product, mem_univ, true_and, mem_filter] at hp ⊢; exact (hrel w q').mpr hp)
   (fun ⟨w1,q1⟩ _ ⟨w2,q2⟩ _ h6=>by
     have hw:w1=w2:=Subtype.ext (by rw[← hlu w1 q1,← hlu w2 q2,h6]);subst hw
     have h1:qx h0 q1=qx h0 q2:=(zq (swap v0 w1.val)).injective h6;have h2:=congr_arg (zS h0) (Subtype.ext h1:(⟨qx h0 q1,zR h0 q1⟩:{r:PM _ // r.val u0=v0})=⟨qx h0 q2,zR h0 q2⟩);have he:zS h0 ⟨qx h0 q1,zR h0 q1⟩=q1:=(zS h0).right_inv q1;have hf:zS h0 ⟨qx h0 q2,zR h0 q2⟩=q2:=(zS h0).right_inv q2
     rw[he,hf] at h2;exact Prod.ext rfl h2)
   (fun q hq=>by
     simp only[mem_filter,mem_univ,true_and] at hq
     have hg:q.val u0≠v0:=fun h=>by have:=bO hq u0;rw[qW ((z8 p0 q u0).mpr h),card_singleton] at this;omega
     let w:W:=⟨q.val u0,qC q u0,hg⟩;let q0:=zq (swap v0 w.val) q
     have ha:q0.val u0=v0:=by simp only[q0,pmCongr_apply_val,symm_swap];rw[swap_apply_of_ne_of_ne h0 w.2.1.symm,swap_apply_right]
     let q':PM W:=zS h0 ⟨q0,ha⟩
     have h6:liftPM w q'=q:=by
       dsimp only[liftPM];rw[show qx h0 q'=q0 from congr_arg Subtype.val ((zS h0).symm_apply_apply ⟨q0,ha⟩)]
       exact kv fun x=>by simp[q0,pmCongr_apply_val]
     exact ⟨(w,q'),by simp only[mem_product,mem_univ,true_and,mem_filter];exact (hrel w q').mp (h6.symm ▸ hq),h6⟩)
noncomputable def vI {V:Type*} [DecidableEq V] (e:xx V):PM {w:V // w∈ e.val}:=by
 classical
 let u:=Classical.choose (card_eq_two.mp e.property);let hv:=Classical.choose_spec (card_eq_two.mp e.property);let v:=Classical.choose hv;have h0:u≠v∧e.val={u,v}:=Classical.choose_spec hv
 let u':{w:V // w∈ e.val}:=⟨u,by rw[h0.2];simp⟩;let v':{w:V // w∈ e.val}:=⟨v,by rw[h0.2];simp⟩
 exact ⟨swap u' v',⟨swap_mul_self u' v',fun w=>by
   have hw:w.val∈({u,v}:Finset V):=h0.2 ▸ w.property;simp only[mem_insert,mem_singleton] at hw
   rcases hw with h | h
   · rw[(Subtype.ext h:w=u'),swap_apply_left];exact fun h'=>h0.1 (congr_arg Subtype.val h').symm
   · rw[(Subtype.ext h:w=v'),swap_apply_right];exact fun h'=>h0.1 (congr_arg Subtype.val h')⟩⟩
lemma xU {V:Type*} [DecidableEq V] (e:xx V) (p:PM {w:V // w∈ e.val}):p=vI e:=by
 have h0:Fintype.card {w:V // w∈ e.val}=2*1:=by rw[Fintype.card_coe,e.property]
 have:Subsingleton (PM {w:V // w∈ e.val}):=Fintype.card_le_one_iff_subsingleton.mp (by rw[kI 1 h0];rfl)
 exact Subsingleton.elim p (vI e)
noncomputable def zk {V:Type*} [DecidableEq V] (e:xx V):{p:PM V // z5 e.val p}≃ PM {w:V // w∉ e.val} where
 toFun p:=(zd e.val p).2
 invFun p':=(zd e.val).symm (vI e,p')
 left_inv p:=Subtype.ext (kv fun w=>by
   by_cases hw:w∈ e.val
   · rw[z0 e.val (vI e) _ hw,← xU e (zd e.val p).1];rfl
   · exact zK e.val (vI e) _ hw)
 right_inv p':=by simp
noncomputable def ze {V:Type*} [DecidableEq V] (e:xx V) (x:PM V→ℝ):PM {w:V // w∉ e.val}→ℝ:=
 fun p'=>x ((zk e).symm p').val
lemma kb {V:Type*} [Fintype V] [DecidableEq V] {r:ℕ} (e:xx V) {x:PM V→ℝ} (hx:x∈ zm (r+1)):ze e x∈ zm r:=by
 classical
 intro M'
 have h0:e.val∉ M'.val.image (fun f=>f.image Subtype.val):=fun h=>by
   rcases mem_image.mp h with ⟨f,_,h4⟩;obtain ⟨u,hu⟩:=card_pos.mp (by rw[e.2];omega:0 < e.1.card)
   rcases mem_image.mp (h4.symm ▸ hu) with ⟨w,_,rfl⟩;exact w.2 hu
 let M:zB V (r+1):=⟨insert e.val (M'.val.image (fun f=>f.image Subtype.val)),
   by rw[card_insert_of_notMem h0,card_image_of_injective _ (image_injective Subtype.val_injective),M'.2.1],
   fun f hf=>by rcases mem_insert.mp hf with rfl | hf2;exact e.2;rcases mem_image.mp hf2 with ⟨g,hg,rfl⟩;rw[card_image_of_injective _ Subtype.val_injective];exact M'.2.2.1 g hg,
   fun f1 hf1 f2 hf2 hne=>disjoint_left.mpr fun u hu1 hu2=>by
     rcases mem_insert.mp (mem_coe.mp hf1) with rfl | h1<;>rcases mem_insert.mp (mem_coe.mp hf2) with rfl | h2
     · exact hne rfl
     · rcases mem_image.mp h2 with ⟨_,_,rfl⟩;rcases mem_image.mp hu2 with ⟨w,_,rfl⟩;exact w.2 hu1
     · rcases mem_image.mp h1 with ⟨_,_,rfl⟩;rcases mem_image.mp hu1 with ⟨w,_,rfl⟩;exact w.2 hu2
     · rcases mem_image.mp h1 with ⟨g1,h5,rfl⟩;rcases mem_image.mp h2 with ⟨g2,h6,rfl⟩
       rcases mem_image.mp hu1 with ⟨w1,h7,rfl⟩;rcases mem_image.mp hu2 with ⟨w2,h8,h9⟩
       exact disjoint_left.mp (M'.2.2.2 h5 h6 fun h=>hne (by rw[h])) h7 ((Subtype.ext h9.symm:w1=w2) ▸ h8)⟩
 have hB:xc r (ze e x) M'=xc (r+1) x M:=by
   simp only[xc,kU,ze];rw[← (zk e).sum_comp];simp only[symm_apply_apply];symm
   rw[show (∑ p:PM V,(if zP M p then (1:ℝ) else 0)*x p)=∑ p∈ univ.filter (fun p:PM V=>z5 e.1 p),(if zP M p then (1:ℝ) else 0)*x p from
         (sum_subset (filter_subset _ _) fun p _ hp=>by simp only[mem_filter,mem_univ,true_and] at hp;rw[if_neg fun h=>hp (h e.1 (mem_insert_self _ _)),zero_mul]).symm,
       sum_subtype (univ.filter (fun p:PM V=>z5 e.1 p)) (p:=fun p:PM V=>z5 e.1 p) (fun _=>by simp)]
   refine sum_congr rfl fun p _=>by
     have h3:zP M p.val↔zP M' (zk e p):=
       ⟨fun h g hg w hw => by rcases mem_image.mp (h (g.image Subtype.val) (mem_insert_of_mem (mem_image.mpr ⟨g, hg, rfl⟩)) w.1 (mem_image.mpr ⟨w, hw, rfl⟩)) with ⟨z, hz, hze⟩; rwa [show (zk e p).val w = z from Subtype.ext hze.symm],
        fun h f hf=>by rcases mem_insert.mp hf with rfl | hf2;exact p.2;rcases mem_image.mp hf2 with ⟨g,hg,rfl⟩;intro u hu;rcases mem_image.mp hu with ⟨w,hw,rfl⟩;exact mem_image.mpr ⟨(zk e p).val w,h g hg w hw,rfl⟩⟩
     simp only[h3]
 rw[hB];exact hx M
lemma ky {V:Type*} [Fintype V] [DecidableEq V] {n:ℕ} (hcard:Fintype.card V=2*n) (x:PM V→ℝ):∑ e:xx V,zc (ze e x)=(n:ℝ)*zc x:=by
 classical
 have h1:∑ e:xx V,zc (ze e x)=∑ S∈(univ:Finset V).powersetCard (2*1),zc (zo S x):=by
   rw[show (2*1:ℕ)=2 by rfl,sum_subtype ((univ:Finset V).powersetCard 2) (p:=fun S:Finset V=>S.card=2) (fun _=>by simp) (fun S=>zc (zo S x))]
   refine sum_congr rfl fun e _ => ?_
   have h0:(univ:Finset (PM {w:V // w∈ e.val}))={vI e}:=by ext p;simp[xU e p]
   simp only[zc,ze,zo,Fintype.sum_prod_type,h0,sum_singleton];rfl
 rw[h1]
 by_cases hn:n=0
 · subst hn;have:IsEmpty V:=Fintype.card_eq_zero_iff.mp hcard
   rw[show ((univ:Finset V).powersetCard (2*1)) = ∅ by ext S;simp;intro hS;have:=card_eq_zero.mpr (eq_empty_of_isEmpty S);omega,sum_empty];simp
 · rw[q5 hcard (by omega:1≤ n) x,Nat.choose_one_right]
lemma kh {V:Type*} [Fintype V] [DecidableEq V] {n:ℕ} (hcard:Fintype.card V=2*n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (x:PM V→ℝ):∑ e:xx V,zg (zO (μ.erase 1)) (ze e x)=(μ.count 1:ℝ)*zg (zO μ) x:=by
 classical
 have h1:∑ e:xx V,zg (zO (μ.erase 1)) (ze e x) =
     ∑ S∈(univ:Finset V).powersetCard (2*1),zg (wX (zO ({1}:Multiset ℕ)) (zO (μ.erase 1))) (zo S x):=by
   rw[show (2*1:ℕ)=2 by rfl,sum_subtype ((univ:Finset V).powersetCard 2) (p:=fun S:Finset V=>S.card=2) (fun _=>by simp) (fun S=>zg (wX (zO ({1}:Multiset ℕ)) (zO (μ.erase 1))) (zo S x))]
   refine sum_congr rfl fun e _ => ?_
   have h2:Fintype.card {w:V // w∈ e.val}=2*1:=by rw[Fintype.card_coe,e.2]
   have h0:(univ:Finset (PM {w:V // w∈ e.val}))={vI e}:=by ext p;simp[xU e p]
   have h3:zO ({1}:Multiset ℕ) (vI e) (vI e)=1:=by simp only[zO];rw[if_pos];rw[zj,kd];simp[h2,Multiset.replicate_succ]
   simp only[zg,dotProduct,Matrix.mulVec,wX,ze,zo,Fintype.sum_prod_type,h0,sum_singleton,h3,one_mul];rfl
 rw[h1,kt hcard hsum hpos (by norm_num:1≤1) x]
lemma xH {n:ℕ} {μ:Multiset ℕ} (hn:1≤ n) (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t):μ.count 1*zW n μ=n*zW (n-1) (μ.erase 1):=by simpa [Nat.choose_one_right,fD] using yq hsum hpos (by norm_num:1≤1) hn
end CP
lemma vT {V:Type u} [Fintype V] [DecidableEq V] {m:ℕ} (hcard:Fintype.card V=2*(m+2)) {ν:Multiset ℕ} (hsum:ν.sum=m) (hpos:∀ t∈ ν,0 < t) (hder:ν.count 1=0) (lo hi:ℝ) (hν:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*m→∀ y:PM W→ℝ,y∈ zm 0→ lo*(zW m ν:ℝ)*zc y≤ zg (zO ν) y∧zg (zO ν) y≤ hi*(zW m ν:ℝ)*zc y) {x:PM V→ℝ} (hx:x∈ zm 2):let μ:=1 ::ₘ 1 ::ₘ ν
   lo*(zW (m+2) μ:ℝ)*zc x≤ zg (zO μ) x ∧
   zg (zO μ) x≤ hi*(zW (m+2) μ:ℝ)*zc x:=by
 intro μ
 have hμs:μ.sum=m+2:=by simp[μ,hsum];omega
 have hμp:∀ t∈ μ,0 < t:=fun t ht=>by simp only[μ,Multiset.mem_cons] at ht;rcases ht with rfl | rfl | h;exact Nat.one_pos;exact Nat.one_pos;exact hpos t h
 have hμ's:(1 ::ₘ ν).sum=m+1:=by simp[hsum];omega
 have hμ'p:∀ t∈(1 ::ₘ ν),0 < t:=fun t ht=>by simp only[Multiset.mem_cons] at ht;rcases ht with rfl | h;exact Nat.one_pos;exact hpos t h
 have h6:2*zW (m+2) μ=(m+2)*zW (m+1) (1 ::ₘ ν):=by simpa [μ,hder] using xH (by omega:1≤ m+2) hμs hμp
 have h7:1*zW (m+1) (1 ::ₘ ν)=(m+1)*zW m ν:=by simpa [hder] using xH (by omega:1≤ m+1) hμ's hμ'p
 have h2:(2:ℝ)*(zW (m+2) μ:ℝ)=((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*(zW m ν:ℝ):=by exact_mod_cast (show 2*zW (m+2) μ=(m+2)*(m+1)*zW m ν by rw[h6,mul_assoc,← h7,one_mul])
 have h0:=kh hcard hμs hμp x;simp[μ,hder] at h0;have h3:=ky hcard x
 have hstep (e:xx V) :
     lo*((m+1:ℕ):ℝ)*(zW m ν:ℝ)*zc (ze e x)≤ zg (zO (1 ::ₘ ν)) (ze e x) ∧
     zg (zO (1 ::ₘ ν)) (ze e x)≤ hi*((m+1:ℕ):ℝ)*(zW m ν:ℝ)*zc (ze e x):=by
   have h1:Fintype.card {w:V // w∉ e.val}=2*(m+1):=by rw[Fintype.card_subtype_compl,Fintype.card_coe,e.2,hcard];omega
   have h4:=kh h1 hμ's hμ'p (ze e x);simp[hder] at h4;have h5:=ky h1 (ze e x)
   have hin (e':xx {w:V // w∉ e.val}):=hν (by rw[Fintype.card_subtype_compl,Fintype.card_coe,e'.2,h1];omega) (ze e' (ze e x)) (kb e' (kb e hx))
   rw[← h4];constructor
   · rw[show lo*((m+1:ℕ):ℝ)*(zW m ν:ℝ)*zc (ze e x)=lo*(zW m ν:ℝ)*(((m+1:ℕ):ℝ)*zc (ze e x)) by ring,← h5,mul_sum];exact sum_le_sum fun e' _=>(hin e').1
   · rw[show hi*((m+1:ℕ):ℝ)*(zW m ν:ℝ)*zc (ze e x)=hi*(zW m ν:ℝ)*(((m+1:ℕ):ℝ)*zc (ze e x)) by ring,← h5,mul_sum];exact sum_le_sum fun e' _=>(hin e').2
 have h8:lo*((m+1:ℕ):ℝ)*(zW m ν:ℝ)*(((m+2:ℕ):ℝ)*zc x)≤(2:ℝ)*zg (zO μ) x:=by
   rw[← h0,← h3,mul_sum];exact sum_le_sum fun e _=>(hstep e).1
 have h9:(2:ℝ)*zg (zO μ) x≤ hi*((m+1:ℕ):ℝ)*(zW m ν:ℝ)*(((m+2:ℕ):ℝ)*zc x):=by
   rw[← h0,← h3,mul_sum];exact sum_le_sum fun e _=>(hstep e).2
 exact ⟨by linarith [show (2 : ℝ) * (lo * (zW (m + 2) μ : ℝ) * zc x) = lo * ((m + 1 : ℕ) : ℝ) * (zW m ν : ℝ) * (((m + 2 : ℕ) : ℝ) * zc x) by linear_combination lo * zc x * h2],
        by linarith [show (2:ℝ)*(hi*(zW (m+2) μ:ℝ)*zc x)=hi*((m+1:ℕ):ℝ)*(zW m ν:ℝ)*(((m+2:ℕ):ℝ)*zc x) by linear_combination hi*zc x*h2]⟩
end
section
open Finset
section CoreQMat
variable {V:Type*} [DecidableEq V]
def cqP (S:Finset V) (p q:PM V):Prop:=zh S p∧zh S q∧∀ u∉ S,q.val u=p.val u
noncomputable def c7 (A B:Finset V):Finset {w:V // w∉ B}:=A.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
lemma d7 {B:Finset V} (A:Finset {w // w∉ B}):(A.image Subtype.val).card=A.card:=card_image_of_injective _ Subtype.val_injective
lemma fE {A B:Finset V} (hd:Disjoint A B):(c7 A B).image Subtype.val=A:=by ext u;simp only[c7,mem_image,mem_preimage];exact ⟨fun ⟨_,h,e⟩=>e ▸ h,fun h=>⟨⟨u,disjoint_left.mp hd h⟩,h,rfl⟩⟩
lemma gd {B:Finset V} (A:Finset {w // w∉ B}):Disjoint B (A.image Subtype.val):=
 disjoint_right.mpr fun _ h=>by rcases mem_image.mp h with ⟨w,_,rfl⟩;exact w.2
lemma lg (e:xx V) (p:{r:PM V // z5 e.1 r}) (S':Finset {w // w∉ e.1}):zh S' (zk e p)↔zh (S'.image Subtype.val) p.1:=
 ⟨fun h _ hu => by rcases mem_image.mp hu with ⟨w, hw, rfl⟩; exact mem_image.mpr ⟨_, h w hw, rfl⟩,
  fun h w hw=>by rcases mem_image.mp (h w.1 (mem_image.mpr ⟨w,hw,rfl⟩)) with ⟨z,hz,eq⟩;rwa [show (zk e p).val w=z from Subtype.ext eq.symm]⟩
end CoreQMat
section CoreQMatMain
variable {V:Type*} [Fintype V] [DecidableEq V]
def fZ (k:ℕ):Finset (Finset V):=(univ:Finset V).powersetCard (2*k)
lemma fF {m k:ℕ} (hc:Fintype.card V=2*m) {S:Finset V} (hS:S.card=2*k):Fintype.card {w // w∉ S}=2*(m-k):=by rw[Fintype.card_subtype_compl,Fintype.card_coe,hS,hc];omega
lemma fG {α:Type*} [Fintype α] [DecidableEq α] {P:α→ Prop} [DecidablePred P] (f:{a:α // P a}→ℝ):(∑ x:{a:α // P a},f x)=∑ a:α,if h:P a then f ⟨a,h⟩ else 0:=by
 rw [show (∑ x : {a : α // P a}, f x) = ∑ x : {a : α // P a}, if h : P x.1 then f ⟨x.1, h⟩ else 0 from sum_congr rfl fun x _ => by rw [dif_pos x.2],
   ← sum_subtype (univ.filter P) (fun _=>by simp) (fun a=>if h:P a then f ⟨a,h⟩ else 0),sum_filter]
 exact sum_congr rfl fun _ _=>by split_ifs<;>rfl
open Classical in
lemma gF (m k:ℕ) (p q:PM V) :
   xy m k p q=(1/((m.choose k:ℝ)*zA k))*∑ S∈ fZ k,if cqP S p q then 1 else 0:=by simp only[xy,fZ];congr 1;exact sum_congr rfl fun S _=>by by_cases h:zh S p∧zh S q∧∀ u∉ S,q.val u=p.val u<;>simp[cqP,h]
open Classical in
lemma lh (m k:ℕ) (x:PM V→ℝ) :
   zg (xy m k) x=(1/((m.choose k:ℝ)*zA k))*∑ p:PM V,∑ q:PM V,∑ S∈ fZ k,if cqP S p q then x p*x q else 0:=by
 simp only[zg,dotProduct,Matrix.mulVec,gF,mul_sum,sum_mul]
 exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by split_ifs<;>ring
lemma qv {m k:ℕ} (hcard:Fintype.card V=2*m) (hkm:k≤ m) (x:PM V→ℝ):∑ S∈(univ:Finset V).powersetCard (2*k),zc (p10 (zo S x))=(m.choose k:ℝ)*zg (xy m k) x:=by
 classical
 have _:=hcard;have ho:(zA k:ℝ)≠0:=(xn k).ne';have h0:(m.choose k:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
 rw[lh,← mul_assoc,show (m.choose k:ℝ)*(1/((m.choose k:ℝ)*zA k))=1/zA k by field_simp]
 conv_rhs=>arg 2;arg 2;ext p;rw[sum_comm]
 conv_rhs=>arg 2;rw[sum_comm]
 rw[mul_sum];refine sum_congr rfl fun S hS => ?_
 have hm:=kI (V:={w // w∈ S}) k (by rw[Fintype.card_coe,(mem_powersetCard.mp hS).2])
 simp only[zc,p10,Fintype.sum_prod_type];rw[sum_comm];simp only[sum_const,card_univ,nsmul_eq_mul,hm,div_pow,← mul_sum,← sum_div];rw[← mul_div_assoc,sq (zA k:ℝ),mul_div_mul_left _ _ ho,← one_div_mul_eq_div];congr 1
 trans ∑ u,∑ v,if v.2=u.2 then zo S x u*zo S x v else 0
 · symm;simp_rw[Fintype.sum_prod_type];rw[sum_comm]
   exact sum_congr rfl fun b _=>by simp_rw[sq,sum_mul,mul_sum,sum_ite_eq' univ b,mem_univ,if_true]
 · simp only[zo];rw[← (zd S).sum_comp]
   simp_rw[Equiv.symm_apply_apply,← (zd S).sum_comp,Equiv.symm_apply_apply]
   have hi:∀ p q:{r:PM V // zh S r},(zd S q).2=(zd S p).2↔∀ u∉ S,q.1.val u=p.1.val u:=
     fun p q=>⟨fun h u hu=>congr_arg (fun r:PM _=>(r.val ⟨u,hu⟩).1) h,fun h=>kv fun w=>Subtype.ext (h w.1 w.2)⟩
   simp_rw[hi,fG];refine sum_congr rfl fun p _ => ?_
   by_cases hp:zh S p
   · simp only[cqP,hp,true_and,dif_pos];exact sum_congr rfl fun q _=>by by_cases hq:zh S q<;>simp[hq]
   · simp[cqP,hp]
lemma xs {m k:ℕ} (hcard:Fintype.card V=2*m) (hkm:k≤ m) (x:PM V→ℝ):∑ S∈(univ:Finset V).powersetCard (2*k),zc (p11 (zo S x))=(m.choose k:ℝ)*zg (xd m k) x:=by
 classical
 have h1:(zA k:ℝ)≠0:=(xn k).ne';have h2:(zA (m-k):ℝ)≠0:=(xn (m-k)).ne';have h3:(m.choose k:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne';simp only[zg,dotProduct,Matrix.mulVec,xd,mul_sum,sum_mul]
 conv_rhs=>arg 2;ext p;rw[sum_comm]
 rw[sum_comm (s:=univ)];refine sum_congr rfl fun S hS => ?_;have h0:=(mem_powersetCard.mp hS).2
 have hA:=kI (V:={w // w∈ S}) k (by rw[Fintype.card_coe,h0])
 have hB:=kI (V:={w // w∉ S}) (m-k) (fF hcard h0);simp only[zc,p11,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,hA,hB,zo]
 rw[Equiv.sum_comp (zd S).symm (fun r:{p:PM V // zh S p}=>x r.1),fG,div_pow,sq,sum_mul]
 simp_rw[div_eq_mul_inv,mul_sum,sum_mul,mul_sum]
 exact sum_congr rfl fun p _=>sum_congr rfl fun q _=>by by_cases hp:zh S p<;>by_cases hq:zh S q<;>simp[hp,hq];field_simp
lemma kT {m k:ℕ} (hcard:Fintype.card V=2*m) (hkm:k≤ m) (x:PM V→ℝ):∑ S∈(univ:Finset V).powersetCard (2*k),zc (p01 (zo S x))=(m.choose k:ℝ)*zg (xy m (m-k)) x:=by
 classical
 rw[← Nat.choose_symm hkm,← qv hcard (Nat.sub_le m k) x]
 have hm:∀ S:Finset V,S.card=2*k↔Sᶜ.card=2*(m-k):=fun S=>by have:=hcard ▸ card_le_univ S;rw[card_compl,hcard];omega
 refine sum_bij (fun S _=>Sᶜ)
   (fun S hS=>mem_powersetCard.mpr ⟨subset_univ _,(hm S).1 (mem_powersetCard.mp hS).2⟩)
   (fun _ _ _ _ h=>compl_injective h)
   (fun T hT=>⟨Tᶜ,mem_powersetCard.mpr ⟨subset_univ _,(hm Tᶜ).2 (by rw[compl_compl];exact (mem_powersetCard.mp hT).2)⟩,compl_compl T⟩)
   (fun S _=>by
     let e1:{w // w∈ S}≃{w // w∉ Sᶜ}:=Equiv.subtypeEquivRight fun _=>by simp
     let e2:{w // w∉ S}≃{w // w∈ Sᶜ}:=Equiv.subtypeEquivRight fun _=>by simp
     let eP:=(Equiv.prodComm _ _).trans (Equiv.prodCongr (zq e2) (zq e1))
     simp only[zc];rw[← eP.sum_comp];refine sum_congr rfl fun ⟨a,b⟩ _=>congr_arg (·^2)<|by
       simp only[p01,p10,eP,Equiv.trans_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,Equiv.prodCongr_apply,Prod.map_apply,Fintype.card_congr (zq e2)]
       congr 1;rw[← (zq e2).sum_comp];refine sum_congr rfl fun b' _=>congr_arg x<|kv fun w=>by
         let c:=zq e2 b';let d:=zq e1 a
         by_cases hw:w∈ S
         · rw[z0 S a b' hw,zK Sᶜ c d (by simp[hw])];rfl
         · rw[zK S a b' hw,z0 Sᶜ c d (by simp[hw])];rfl)
lemma c8 {m k:ℕ} (hcard:Fintype.card V=2*m) (hk1:1≤ k) (hkm:k < m) (x:PM V→ℝ):(m:ℝ)*zg (xy m k) x=∑ e:xx V,zg (xy (m-1) k) (ze e x):=by
 classical
 have _:=hk1
 let g (e:xx V) (p q:PM V) (S:Finset V):ℝ:=if z5 e.1 p∧z5 e.1 q∧Disjoint e.1 S∧cqP S p q then x p*x q else 0
 have h1 (e:xx V):zg (xy (m-1) k) (ze e x)=(1/(((m-1).choose k:ℝ)*zA k))*∑ p,∑ q,∑ S∈ fZ k,g e p q S:=by
   rw[lh];congr 1;simp only[ze];rw[← (zk e).sum_comp]
   simp_rw[Equiv.symm_apply_apply,← (zk e).sum_comp,Equiv.symm_apply_apply,fG]
   refine sum_congr rfl fun p _ => ?_;split_ifs with hp
   · refine sum_congr rfl fun q _ => ?_;split_ifs with hq
     · conv_rhs=>rw[← sum_subset (filter_subset (Disjoint e.1) (fZ k)) fun S hS hn=>if_neg fun h=>hn (mem_filter.mpr ⟨hS,h.2.2.1⟩)]
       refine sum_bij (fun S' _=>S'.image Subtype.val)
         (fun S' hS'=>mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw[d7,(mem_powersetCard.mp hS').2]⟩,gd S'⟩)
         (fun _ _ _ _ h=>image_injective Subtype.val_injective h)
         (fun S hS=>by rcases mem_filter.mp hS with ⟨h1,h2⟩;have hi:=fE h2.symm;exact ⟨c7 S e.1,mem_powersetCard.mpr ⟨subset_univ _,by rw[← d7,hi,(mem_powersetCard.mp h1).2]⟩,hi⟩)
         (fun S' _=>by
           have ho:(∀ u∉ S',(zk e ⟨q,hq⟩).val u=(zk e ⟨p,hp⟩).val u)↔∀ u∉ S'.image Subtype.val,q.val u=p.val u:=
             ⟨fun h u hu=>if hue:u∈ e.1 then mem_singleton.mp ((mem_insert.mp (kj e.2 p hp hue ▸ hq u hue)).resolve_left (qC q u))
               else congr_arg Subtype.val (h ⟨u,hue⟩ fun h1=>hu (mem_image.mpr ⟨_,h1,rfl⟩)),
              fun h w hw=>Subtype.ext (h w.1 (by simpa [w.2]))⟩
           simp only[cqP,hp,hq,gd S',true_and,lg,ho])
     · exact (sum_eq_zero fun _ _=>if_neg fun h=>hq h.2.1).symm
   · exact (sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hp h.1).symm
 rw[sum_congr rfl fun e _=>h1 e,← mul_sum,lh,← mul_assoc]
 conv_rhs=>arg 2;rw[sum_comm];arg 2;ext p;rw[sum_comm];arg 2;ext q;rw[sum_comm]
 have h4:∀ p q,∀ S∈ fZ k,(∑ e:xx V,g e p q S)=((m-k:ℕ):ℝ)*if cqP S p q then x p*x q else 0:=fun p q S hS=>by
   by_cases hc:cqP S p q
   · rw[if_pos hc];let F:=univ.filter fun e:xx V=>z5 e.1 p∧z5 e.1 q∧Disjoint e.1 S
     rw[show (∑ e,g e p q S)=∑ _∈ F,x p*x q by rw[sum_filter];exact sum_congr rfl fun e _=>by simp only[g,hc,and_true],sum_const,nsmul_eq_mul]
     congr 1;norm_cast;rw[← xz (fF hcard (mem_powersetCard.mp hS).2) (zd S ⟨p,hc.1⟩).2]
     exact card_bij (fun e _=>c7 e.1 S)
       (fun e he=>by rcases mem_filter.mp he with ⟨_,h1,_,h3⟩;exact (zl _ _).mpr ⟨by rw[← d7,fE h3,e.2],fun w hw=>mem_preimage.mpr (h1 w.1 (mem_preimage.mp hw))⟩)
       (fun e1 h1 e2 h2 h=>Subtype.ext (by rw[← fE (mem_filter.mp h1).2.2.2,← fE (mem_filter.mp h2).2.2.2,h]))
       (fun f hf=>by
         have ⟨h1,h2⟩:=(zl _ f).mp hf;have hd:=(gd f).symm
         have h0:z5 (f.image Subtype.val) p:=fun u hu=>by rcases mem_image.mp hu with ⟨w,hw,rfl⟩;exact mem_image.mpr ⟨_,h2 w hw,rfl⟩
         exact ⟨⟨f.image Subtype.val,by rw[d7,h1]⟩,mem_filter.mpr ⟨mem_univ _,h0,fun u hu=>hc.2.2 u (disjoint_left.mp hd hu) ▸ h0 u hu,hd⟩,by ext z;simp[c7,z.2]⟩)
   · rw[if_neg hc,mul_zero];exact sum_eq_zero fun e _=>if_neg fun h=>hc h.2.2.2
 conv_rhs=>arg 2;arg 2;ext p;arg 2;ext q;rw[sum_congr rfl (h4 p q),← mul_sum]
 simp_rw[← mul_sum,← mul_assoc];congr 1
 have h2:m.choose (m-k)*(m-k).choose 1=m.choose 1*(m-1).choose (m-k-1):=Nat.choose_mul (by omega)
 rw[Nat.choose_one_right,Nat.choose_one_right,Nat.choose_symm (by omega:k≤ m),show m-k-1=m-1-k by omega,Nat.choose_symm (by omega:k≤ m-1)] at h2
 have:((m-1).choose k:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
 have:(m.choose k:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
 have:(zA k:ℝ)≠0:=(xn k).ne'
 field_simp;exact_mod_cast (by linarith:m*(m-1).choose k=m.choose k*(m-k))
lemma kz {m k r:ℕ} (hcard:Fintype.card V=2*m) (hkm:k≤ m) (hr:1≤ r) (hr1_le:r-1≤ m) (hmk:m≤ k+r-1) {x:PM V→ℝ} (hx:x∈ zm (r-1)):zg (xy m k) x=0:=by
 classical
 have h0:=qv hcard hkm x
 rw[sum_eq_zero fun S hS => ?_] at h0
 · exact (mul_eq_zero.mp h0.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne')
 · rw[qV];ext ⟨a,b⟩;simp only[p10,Pi.zero_apply,div_eq_zero_iff];left;let φ:=zd S
   let Mb:zB V (m-k):=⟨(z9 b).image (image Subtype.val),
     by rw[card_image_of_injective _ (image_injective Subtype.val_injective),xz (fF hcard (mem_powersetCard.mp hS).2) b],
     fun _ hf=>by rcases mem_image.mp hf with ⟨g,hg,rfl⟩;rw[d7];exact ((zl b g).mp hg).1,
     fun _ h1 _ h2 hne=>by
       rcases mem_image.mp (mem_coe.mp h1) with ⟨g1,h4,rfl⟩;rcases mem_image.mp (mem_coe.mp h2) with ⟨g2,h5,rfl⟩
       exact disjoint_left.mpr fun _ u1 u2=>by rcases mem_image.mp u1 with ⟨w1,h6,rfl⟩;rcases mem_image.mp u2 with ⟨w2,h7,e⟩;exact disjoint_left.mp (zI b h4 h5 fun h=>hne (h ▸ rfl)) h6 (Subtype.ext e.symm ▸ h7)⟩
   rw[← qM hcard (by omega:m-k≤ r-1) hr1_le hx Mb]
   simp only[xc,kU,zo,ite_mul,one_mul,zero_mul,← sum_filter]
   refine sum_bij (fun a' _=>(φ.symm (a',b)).1)
     (fun a' _=>mem_filter.mpr ⟨mem_univ _,fun f hf=>by
       rcases mem_image.mp hf with ⟨g,hg,rfl⟩;intro u hu;rcases mem_image.mp hu with ⟨w,hw,rfl⟩
       rw[zK S a' b w.2];exact mem_image.mpr ⟨b.val w,((zl b g).mp hg).2 w hw,rfl⟩⟩)
     (fun _ _ _ _ e=>by simpa using congr_arg φ (Subtype.ext e:φ.symm _=φ.symm _))
     (fun p hp=>by
       have ho:∀ w:{w // w∉ S},p.val w.1=(b.val w).1:=fun w=>by
         rcases mem_image.mp ((mem_filter.mp hp).2 _ (mem_image.mpr ⟨_,mem_image.mpr ⟨w,mem_univ _,rfl⟩,rfl⟩) w.1 (by simp)) with ⟨z,hz,e⟩
         rcases mem_insert.mp hz with h | h;· exact (qC p w.1 (e.symm.trans (congr_arg Subtype.val h))).elim
         · exact e.symm.trans (congr_arg Subtype.val (mem_singleton.mp h))
       have h3:zh S p:=fun u hu=>by by_contra hn;have h1:=ho ⟨p.val u,hn⟩;rw[zf] at h1;exact (b.val _).2 (h1 ▸ hu)
       exact ⟨(φ ⟨p,h3⟩).1,mem_univ _,(kv fun w=>Subtype.ext (ho w):(φ ⟨p,h3⟩).2=b) ▸ congr_arg Subtype.val (φ.symm_apply_apply ⟨p,h3⟩)⟩)
     (fun _ _=>rfl)
lemma bx {m:ℕ} (hcard:Fintype.card V=2*m) (hm:2≤ m):xy (V:=V) m 2=(1/3:ℝ)•(1:Matrix (PM V) (PM V) ℝ) +
     (2/(3*(m:ℝ)*((m:ℝ)-1)))•zO (2 ::ₘ Multiset.replicate (m-2) 1):=by
 classical
 let μ2:Multiset ℕ:=2 ::ₘ Multiset.replicate (m-2) 1;have ho:zA 2=3:=by decide
 have h3:(m.choose 2:ℝ)=m*(m-1)/2:=by
   rw[Nat.choose_two_right,Nat.cast_div (Nat.even_mul_pred_self m).two_dvd (by norm_num),Nat.cast_mul,Nat.cast_sub (by omega:1≤ m)];norm_num
 have h9:(0:ℝ) < m:=by positivity
 have h4:(0:ℝ) < (m:ℝ)-1:=sub_pos.mpr (by exact_mod_cast (by omega:1 < m))
 have hμ:μ2+μ2=({2}:Multiset ℕ)+{2}+Multiset.replicate (2*(m-2)) 1:=by
   simp only[μ2,Multiset.cons_add,Multiset.add_cons,← Multiset.replicate_add];rw[show m-2+(m-2)=2*(m-2) by omega];simp[Multiset.singleton_add]
 have h5:∀ {S:Finset V} {p q:PM V} (hS:S.card=2*2) (hp:zh S p) (hq:zh S q),(∀ u∉ S,q.val u=p.val u) →
     zL (zd S ⟨p,hp⟩).2 (zd S ⟨q,hq⟩).2=Multiset.replicate (2*(m-2)) 1:=fun {S p q} hS hp hq ho'=>by
   rw[(kv fun w=>Subtype.ext (ho' w.1 w.2).symm:(zd S ⟨p,hp⟩).2=(zd S ⟨q,hq⟩).2),zL,kd,fF hcard hS];simp
 ext p q;simp only[gF,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,zO,smul_eq_mul,ho,h3]
 by_cases hpq:p=q
 · subst hpq
   have hn:¬ zj μ2 p p:=fun h=>by rw[zj,kd] at h;simpa [μ2,Multiset.count_replicate] using congr_arg (Multiset.count 2) h
   rw[if_pos rfl,if_neg hn,mul_one,mul_zero,add_zero]
   let d:PM V→ℝ:=fun r=>if r=p then 1 else 0;have h2:=q5 hcard hm d
   rw[show zc d=1 by simp[zc,d],mul_one] at h2
   rw[show (∑ S∈ fZ 2,if cqP S p p then (1:ℝ) else 0)=m.choose 2 from h2 ▸ sum_congr rfl fun S _=>by
     simp only[zc,zo];rw[← (zd S).sum_comp];simp only[Equiv.symm_apply_apply]
     rw[fG,sum_eq_single p (fun _ _ h=>by split_ifs<;>simp[d,h]) (by simp)];by_cases hp:zh S p<;>simp[cqP,d,hp],h3];push_cast;field_simp
 · rw[if_neg hpq,mul_zero,zero_add]
   by_cases hrel:zj μ2 p q
   · rw[if_pos hrel,mul_one]
     have hc:=kP hrel (by omega:1≤2);simp[μ2,Multiset.count_replicate] at hc
     rw[show (∑ S∈ fZ 2,if cqP S p q then (1:ℝ) else 0)=1 by
       conv_rhs=>rw[show (1:ℝ)=∑ _∈ kJ p q 2,(1:ℝ) by rw[sum_const,nsmul_eq_mul,mul_one,hc,Nat.cast_one],kJ,sum_filter]
       refine sum_congr rfl fun S hS=>if_congr ⟨fun ⟨hp,hq,ho'⟩=>⟨hp,hq,?_⟩,fun ⟨hp,hq,h1⟩=>⟨hp,hq,?_⟩⟩ rfl rfl
       · have h0:=km S ⟨p,hp⟩ ⟨q,hq⟩;rw[zy] at hrel ⊢
         rw[hrel,h5 (mem_powersetCard.mp hS).2 hp hq ho',hμ] at h0;exact add_right_cancel h0.symm
       · let φ:=zd S;have h0:=km S ⟨p,hp⟩ ⟨q,hq⟩;rw[zy] at hrel h1;rw[hrel,h1,hμ] at h0
         have h2:=add_left_cancel h0.symm
         have h4':(φ ⟨p,hp⟩).2.val*(φ ⟨q,hq⟩).2.val=1:=Equiv.Perm.cycleType_eq_zero.mp<|Multiset.eq_zero_iff_forall_notMem.mpr fun d hd=>by
           have:=Equiv.Perm.two_le_of_mem_cycleType hd;have hd':d∈ zL (φ ⟨p,hp⟩).2 (φ ⟨q,hq⟩).2:=Multiset.mem_add.mpr (Or.inl hd);rw[h2,Multiset.mem_replicate] at hd';omega
         exact fun u hu=>congr_arg Subtype.val ((z8 _ _ ⟨u,hu⟩).mp (by rw[h4'];rfl))]
     push_cast;field_simp
   · rw[if_neg hrel,mul_zero];refine mul_eq_zero_of_right _ (sum_eq_zero fun S hS=>if_neg fun ⟨hp,hq,ho'⟩=>hrel ?_)
     let a:=(zd S ⟨p,hp⟩).1;let b:=(zd S ⟨q,hq⟩).1
     have h7:a≠b:=fun e=>hpq (kv fun u=>if hu:u∈ S then congr_arg (fun r:PM _=>(r.val ⟨u,hu⟩).1) e else (ho' u hu).symm)
     have h6:Fintype.card {w // w∈ S}=2*2:=by rw[Fintype.card_coe,(mem_powersetCard.mp hS).2]
     have h8:=eq_of_subset_of_card_le (s:=univ.filter fun r=>zj ({2}:Multiset ℕ) a r) (t:=univ.erase a)
       (fun r hr=>mem_erase.mpr ⟨by rintro rfl;have:=(mem_filter.mp hr).2;rw[zj,kd] at this;simpa [Multiset.count_replicate] using congr_arg (Multiset.count 2) this,mem_univ _⟩)
       (by rw[card_erase_of_mem (mem_univ _),card_univ,kI 2 h6,ho,zJ h6 {2},kM])
     rw[zy,km S ⟨p,hp⟩ ⟨q,hq⟩,
       (zy {2} _ _).mp (mem_filter.mp (h8.symm ▸ mem_erase.mpr ⟨h7.symm,mem_univ _⟩)).2,
       h5 (mem_powersetCard.mp hS).2 hp hq ho',hμ]
end CoreQMatMain
end
section
open Finset
section M1
open Finset Equiv Submodule
abbrev m1S:=@swap_apply_of_ne_of_ne
abbrev gZ:=@zF
abbrev g0:=@ka
abbrev li:=@qM
abbrev dS:=@kb
abbrev dZ:=@qg
abbrev ge:=@kg
abbrev bk:=@zu
abbrev d8:=@zv
abbrev fH:=@zC
abbrev gf:=@zZ
abbrev lj:=@kE
abbrev bG:=@qL
abbrev dT:=@qD
abbrev d9:=@pmCongr_apply_val
abbrev dm:=@jg
abbrev fz:=@kj
abbrev m1a:=@Subtype.ext
abbrev m1b:=@sum_congr
abbrev m1c:=@mul_le_mul_of_nonneg_left
abbrev m1d:=@mem_univ
abbrev m1e:=@mem_filter
abbrev m1f:=@mem_erase
abbrev m1g:=@mem_biUnion
abbrev m1h:=@subset_span
abbrev m1i:=@card_erase_of_mem
abbrev m1j:=@le_of_mul_le_mul_left
abbrev m1k:=@Matrix.mulVec_add
abbrev m1l:=@swap_apply_right
abbrev m1m:=@zf
abbrev m1o:=@swap_apply_left
abbrev m1p:=@Matrix.mulVec_smul
abbrev m1r:=@mul_sum
abbrev m1s:=@mem_image
abbrev m1t:=@smul_eq_mul
abbrev m1u:=@Nat.cast_sub
abbrev m1x:=@Matrix.mulVec_mulVec
abbrev m1y:=@dotProduct_comm
abbrev m1z:=@sum_add_distrib
abbrev m1C:=@mem_singleton
abbrev m1D:=@zx
abbrev m1G:=@congr_arg
abbrev m1H:=@symm_swap
abbrev m1I:=@sub_mem
abbrev m1L:=@bF
abbrev m1N:=@nsmul_eq_mul
abbrev m1O:=@sum_filter
abbrev m1Q:=@dotProduct_smul
abbrev m1R:=@disjoint_left
abbrev m1T:=@add_mem
abbrev m1U:=@eq_of_subset_of_card_le
abbrev m1V:=@card_image_of_injective
abbrev m1W:=@ky
abbrev m1Y:=@eq_or_ne
abbrev m1Z:=@smul_mem
abbrev m10:=@xn
abbrev m11:=@Perm.mul_apply
abbrev m12:=@congr_fun
abbrev m13:=@Subtype.val_injective
abbrev m18:=@Fintype.card_pos_iff
abbrev gw:=@Pi.smul_apply
abbrev f0:=@sum_le_sum
abbrev gG:=@Nat.cast_nonneg
abbrev g3:=@sum_sub_distrib
abbrev fA:=@sum_const
abbrev f3:=@card_univ
abbrev g4:=@kf
abbrev g5:=@qV
abbrev lN:=@Matrix.mulVec_neg
abbrev gg:=@sq_nonneg
abbrev fa:=@zX
abbrev fI:=@mem_insert
abbrev lk:=@qp
abbrev gx:=@sum_eq_single
abbrev lO:=@not_disjoint_iff
abbrev gH:=@Pi.add_apply
abbrev gy:=@Pi.sub_apply
abbrev lP:=@Perm.SameCycle.refl
section M1a
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma ll (m:ℕ):(zA (m+1):ℝ)=(2*(m:ℝ)+1)*(zA m:ℝ):=by rw[oddDF_succ];push_cast;ring
section M1g
variable {α:Type*} [Fintype α]
lemma lQ (x y:α->ℝ):(dotProduct x y)^2<=zc x*zc y:=by simpa[dotProduct,zc] using sum_mul_sq_le_sq_mul_sq univ x y
lemma lm {A:Matrix α α ℝ} {x:α->ℝ} {M:ℝ} (hM:0<=M) (hn:zc (A.mulVec x)<=M^2*zc x):-M*zc x<=zg A x/\zg A x<=M*zc x:=by
 have hsq:zg A x^2<=(M*zc x)^2:=le_trans (lQ x _) (by linarith[m1c hn (bk x)])
 constructor<;>nlinarith[mul_nonneg hM (bk x)]
lemma m17 {A:Matrix α α ℝ} {x:α->ℝ} {c:ℝ} (h:A.mulVec x=c•x):zg A x=c*zc x:=by rw[zg,h,m1Q,m1t,←d8]
lemma gI {A:Matrix α α ℝ} (hA:A.transpose=A) (W:Submodule ℝ (α->ℝ)) (hW:∀ x∈W,A.mulVec x∈W) {M:ℝ} (hM:0<=M) (hB:∀ x∈W,-M*zc x<=zg A x/\zg A x<=M*zc x) {x:α->ℝ} (hx:x∈W):zc (A.mulVec x)<=M^2*zc x:=by
 let u:=A.mulVec x;have hu:=hW x hx
 have h (c:ℝ):4*c*zc u<=M*(2*zc u+2*c^2*zc x):=by
  have h1:=(hB (u+c•x) (m1T hu (m1Z _ c hx))).2;have h2:=(hB (u-c•x) (m1I hu (m1Z _ c hx))).1
  have hp:zg A (u+c•x)-zg A (u-c•x)=4*c*zc u:=by
   simp only[zg,m1k,Matrix.mulVec_sub,m1p,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,smul_dotProduct,m1Q,m1t,fH hA x u]
   rw[show A.mulVec x=u from rfl,←d8];ring
  have hq:zc (u+c•x)+zc (u-c•x)=2*zc u+2*c^2*zc x:=by simp only[zc,gH,gy,gw,m1t,m1r,←m1z];exact m1b rfl fun _ _=>by ring
  nlinarith
 rcases eq_or_lt_of_le hM with rfl | hMp;· nlinarith[h 1,bk u]
 · nlinarith[h M]
lemma lR [DecidableEq α] {A:Matrix α α ℝ} (hA:A.transpose=A) (W:Submodule ℝ (α->ℝ)) (hW:∀ x∈W,A.mulVec x∈W) {c:ℝ} (hq:∀ x∈W,zg A x=c*zc x) {x:α->ℝ} (hx:x∈W):A.mulVec x=c•x:=by
 let B:Matrix α α ℝ:=A-c•1;have qJ:B.transpose=B:=by simp[B,hA]
 have hB (y):B.mulVec y=A.mulVec y-c•y:=by simp[B,Matrix.sub_mulVec,Matrix.smul_mulVec]
 have h0:=gI qJ W (fun y hy=>by rw[hB];exact m1I (hW y hy) (m1Z _ c hy)) le_rfl
  (fun y hy=>by have h0':zg B y=0:=(by have:=hq y hy;rw[zg] at this;rw[zg,hB,dotProduct_sub,m1Q,m1t,←d8];linarith);simp[h0']) hx
 exact sub_eq_zero.mp (hB x▸(g5 _).mp (le_antisymm (by linarith) (bk _)))
end M1g
lemma ln (r:ℕ) {n r':ℕ} (hc:Fintype.card V=2*n) (hr:r'<=r) (jj:r<=n) {A:Matrix (PM V) (PM V) ℝ} (qI:A.transpose=A) (hA:∀ y∈qw r,A.mulVec y∈qw r) {x:PM V->ℝ} (hx:x∈zm r'):∃ x1 xp,x1∈qw r/\x1∈zm r'/\xp∈zm r/\x=x1+xp/\zg A x=zg A x1+zg A xp/\zc x=zc x1+zc xp:=by
 obtain⟨x1,hx1,xp,jL,rfl⟩:=g4 (qw r) x;have hp:xp∈zm r:=(dT r xp).mpr jL;exact⟨x1,xp,hx1,by rw[show x1=(x1+xp)-xp by abel];exact m1I hx (li hc hr jj hp),hp,rfl,lj qI (qw r) hA hx1 jL,gf (by rw[m1y];exact jL x1 hx1)⟩
abbrev gJ (r:ℕ) {n r':ℕ} (hc:Fintype.card V=2*n) (hr:r'<=r) (jj:r<=n) (μ:Multiset ℕ) {x:PM V->ℝ} (hx:x∈zm r'):=
 ln r hc hr jj (dZ μ) (gZ hc jj (ge μ)) hx
lemma m1F {k m:ℕ} (hc:Fintype.card V=2*k) (hm:k=m+1) (e:xx V):Fintype.card {w:V // w∉e.1}=2*m:=by
 rw[Fintype.card_subtype_compl,Fintype.card_coe,e.2,hc];omega
lemma lS {k:ℕ} (hc:Fintype.card V=2*k) {c:ℝ} {f:PM V->ℝ} (hf:f=fun _=>c) (h0:f∈zm 0):c=0:=by
 have hs:=(bG f).mp h0;rw[hf,fA,f3,m1N,show (Fintype.card (PM V):ℝ)=(zA k:ℝ) by exact_mod_cast kI k hc] at hs;exact(mul_eq_zero.mp hs).resolve_left (ne_of_gt (m10 k))
lemma gK {α:Type*} [DecidableEq α] {s:Finset α} {a:α} (hs:s.card=2) (ha:a∈s):∃ b,b≠a/\s={a,b}:=by
 obtain⟨b,h⟩:=card_eq_one.mp (by rw[m1i ha,hs]:(s.erase a).card=1);exact⟨b,(m1f.mp (h▸mem_singleton_self b)).1,by rw[←insert_erase ha,h]⟩
def m1B (o:V) (v:{v:V // v≠o}):xx V:=⟨{o,v.1},card_pair v.2.symm⟩
open Classical in
lemma lp (o:V) (f:xx V->ℝ):∑ v:{v:V // v≠o},f (m1B o v)=∑ e∈univ.filter (fun e:xx V=>o∈e.1),f e:=
 sum_bij (fun v _=>m1B o v) (fun _ _=>m1e.mpr ⟨m1d _,by simp[m1B]⟩)
  (fun v1 _ v2 _ h=>m1a (by have h':({o,v1.1}:Finset V)={o,v2.1}:=m1G Subtype.val h;have hm:v1.1∈({o,v2.1}:Finset V):=(by rw[←h'];simp);simp at hm;exact hm.resolve_left v1.2))
  (fun e he=>let ⟨v,hv,h⟩:=gK e.2 (m1e.mp he).2;⟨⟨v,hv⟩,m1d _,m1a h.symm⟩) (fun _ _=>rfl)
open Classical in
lemma lT (f:xx V->ℝ):∑ o:V,∑ e∈univ.filter (fun e:xx V=>o∈e.1),f e=2*∑ e,f e:=by
 simp_rw[m1O];rw[sum_comm,m1r];exact m1b rfl fun e _=>by rw[←m1O,show univ.filter (·∈e.1)=e.1 by ext;simp,fA,m1N,e.2];norm_num
open Classical in
lemma f4 (e:xx V) (g:PM V->ℝ):∑ p':PM {w:V // w∉e.1},g ((zk e).symm p').1=∑ p,if z5 e.1 p then g p else 0:=by
 rw[←(zk e).sum_comp];simp only[symm_apply_apply];rw[←sum_subtype (univ.filter (fun p:PM V=>z5 e.1 p)) (fun _=>by simp) g,m1O]
lemma lq (o:V) (g:PM V->ℝ):∑ v:{v:V // v≠o},∑ p':PM {w:V // w∉(m1B o v).1},g ((zk (m1B o v)).symm p').1=∑ p,g p:=by
 classical
 simp_rw[f4];trans ∑ v:{v:V // v≠o},∑ p,if p.1 o=v.1 then g p else 0
 · exact m1b rfl fun v _=>m1b rfl fun p _=>by simp only[m1B,dm v.2.symm]
 · rw[sum_comm];exact m1b rfl fun p _=>by rw[gx (⟨p.1 o,qC p o⟩:{v:V // v≠o}) (fun _ _ h=>if_neg fun e=>h (m1a e.symm)) (fun h=>absurd (m1d _) h),if_pos rfl]
lemma lr (o:V) (x:PM V->ℝ):∑ v:{v:V // v≠o},zc (ze (m1B o v) x)=zc x:=by rw[zc,←lq o];rfl
def fB (e:xx V) {f:Finset V} (hf:f.card=2) (hd:Disjoint e.1 f):xx {w:V // w∉e.1}:=
 ⟨univ.filter (·.1∈f),by rw[card_bij (fun w _=>w.1) (fun _ hw=>(m1e.mp hw).2) (fun _ _ _ _ h=>m1a h) (fun u hu=>⟨⟨u,disjoint_right.mp hd hu⟩,m1e.mpr ⟨m1d _,hu⟩,rfl⟩),hf]⟩
lemma ls (e:xx V) {f:Finset V} (hf:f.card=2) (hd:Disjoint e.1 f) (p':PM {w:V // w∉e.1}):z5 f ((zk e).symm p').1↔z5 (fB e hf hd).1 p':=by
 simp only[z5,fB,m1e,m1d,true_and]
 have ho (w:{w:V // w∉e.1}):((zk e).symm p').1.1 w.1=(p'.1 w).1:=zK e.1 (vI e) p' w.2
 exact⟨fun h w hw=>ho w▸h w.1 hw,fun h u hu=>ho ⟨u,disjoint_right.mp hd hu⟩▸h ⟨u,_⟩ hu⟩
def m1w (e:xx V):zB V 1:=⟨{e.1},card_singleton _,fun _ h=>m1C.mp h▸e.2,by simp⟩
noncomputable def m1M:xx V≃zB V 1:=
 ⟨m1w,fun M=>let e:=(card_eq_one.mp M.2.1).choose;⟨e,M.2.2.1 e (by rw[(card_eq_one.mp M.2.1).choose_spec];exact mem_singleton_self _)⟩,
  fun e=>m1a (singleton_injective (card_eq_one.mp (m1w e).2.1).choose_spec.symm),fun M=>m1a (card_eq_one.mp M.2.1).choose_spec.symm⟩
omit [Fintype V] in
lemma m1X (e:xx V) (p:PM V):zP (m1w e) p↔z5 e.1 p:=by simp[zP,m1w]
lemma lt (e:xx V) (x:PM V->ℝ):xc 1 x (m1w e)=∑ p',ze e x p':=by
 classical
 simp only[xc,kU,m1X,ze,f4];exact m1b rfl fun _ _=>by split_ifs<;>ring
lemma lU {x1 xp:PM V->ℝ} (hp:xp∈zm 1):xc 1 (x1+xp)=xc 1 x1:=by ext M;have:=hp M;simp only[xc,gH,mul_add,m1z] at this ⊢;linarith
open Classical in
lemma m15 {x:PM V->ℝ} (hx:x∈zm 0) (v:V):∑ e∈univ.filter (fun e:xx V=>v∈e.1),xc 1 x (m1w e)=0:=by
 rw[←lp];simp_rw[lt];exact(lq v x).trans ((bG x).mp hx)
open Classical in
lemma lV {W:Type*} [Fintype W] [DecidableEq W] {n:ℕ} (hc:Fintype.card W=2*n) (hn:1<=n) (e:xx W):(∑ p,if z5 e.1 p then (1:ℝ) else 0)=(zA (n-1):ℝ):=by
 rw[←f4 e (fun _=>1),fA,f3,m1N,mul_one];exact_mod_cast kI (n-1) (m1F hc (by omega) e)
open Classical in
lemma mA {n:ℕ} (hc:Fintype.card V=2*n) (hn:2<=n) {x:PM V->ℝ} (hx:x∈zm 0):xc 1 ((xS 1).mulVec x)=((2*(n:ℝ)-2)*(zA (n-2):ℝ))•xc 1 x:=by
 ext M1;let e1:=m1M.symm M1;rw[←m1M.apply_symm_apply M1];obtain⟨u,v,_,ja⟩:=card_eq_two.mp e1.2;let B:xx V->ℝ:=fun e=>xc 1 x (m1w e);let o1:ℝ:=zA (n-1);let o2:ℝ:=zA (n-2)
 simp only[gw,m1t,xc,yo,gc];change ∑ p,kU (m1w e1) p*∑ M2,kU M2 p*xc 1 x M2=_
 rw[show (∑ p,kU (m1w e1) p*∑ M2,kU M2 p*xc 1 x M2)=∑ e2:xx V,(∑ p,kU (m1w e1) p*kU (m1w e2) p)*B e2 by
   simp_rw[m1r];rw[sum_comm,←m1M.sum_comp];exact m1b rfl fun _ _=>by rw[sum_mul];exact m1b rfl fun _ _=>by dsimp[B,m1M];ring]
 have ht (e2:xx V):(∑ p,kU (m1w e1) p*kU (m1w e2) p)=(if e1=e2 then o1+o2 else 0)+o2*(1-(if u∈e2.1 then 1 else 0)-(if v∈e2.1 then 1 else 0)):=by
  have heq:e1=e2↔u∈e2.1/\v∈e2.1:=⟨fun h=>by rw[←h,ja];simp,fun ⟨hu,hv⟩=>m1a (m1U (by rw[ja];exact insert_subset hu (singleton_subset_iff.mpr hv)) (by rw[e1.2,e2.2]))⟩
  have hdis:Disjoint e1.1 e2.1↔u∉e2.1/\v∉e2.1:=by rw[ja,disjoint_insert_left,disjoint_singleton_left]
  trans ∑ p,if z5 e1.1 p then (if z5 e2.1 p then (1:ℝ) else 0) else 0
  · exact m1b rfl fun _ _=>by simp only[kU,m1X];split_ifs<;>ring
  · by_cases hL:e1=e2
    · subst hL;obtain⟨hu,hv⟩:=heq.mp rfl;rw[m1b rfl fun p _=>show (if z5 e1.1 p then (if z5 e1.1 p then (1:ℝ) else 0) else 0)=if z5 e1.1 p then 1 else 0 by split_ifs<;>rfl,lV hc (by omega) e1];simp only[if_pos hu,if_pos hv];dsimp[o1,o2];ring
    · by_cases hd:Disjoint e1.1 e2.1
      · obtain⟨hu,hv⟩:=hdis.mp hd;simp only[if_neg hL,if_neg hu,if_neg hv]
        rw[←f4 e1];simp_rw[ls e1 e2.2 hd];rw[lV (m1F hc (by omega:n=n-1+1) e1) (by omega) (fB e1 e2.2 hd),show n-1-1=n-2 by omega];dsimp[o2];ring
      · rw[show (∑ p,if z5 e1.1 p then (if z5 e2.1 p then (1:ℝ) else 0) else 0)=0 from sum_eq_zero fun p _=>by
          split_ifs with h1 h2;· rcases lO.mp hd with ⟨w,hw1,hw2⟩;exact(hL (m1a ((fz e1.2 p h1 hw1).trans (fz e2.2 p h2 hw2).symm))).elim
          all_goals rfl]
        by_cases hu:u∈e2.1<;>by_cases hv:v∈e2.1<;>simp_all
 simp_rw[ht,add_mul,m1z]
 have jU:∑ e,B e=0:=by linarith[lT B,sum_eq_zero (s:=(univ:Finset V)) fun w _=>m15 hx w]
 have h0:∑ e2,o2*(1-(if u∈e2.1 then (1:ℝ) else 0)-(if v∈e2.1 then 1 else 0))*B e2=0:=by
  trans o2*(∑ e2,B e2-(∑ e2∈univ.filter (fun e:xx V=>u∈e.1),B e2)-∑ e2∈univ.filter (fun e:xx V=>v∈e.1),B e2)
  · simp_rw[m1O,←g3,m1r];exact m1b rfl fun _ _=>by split_ifs<;>ring
  · rw[jU,m15 hx u,m15 hx v];ring
 rw[gx e1 (fun _ _ h=>by simp[h.symm]) (fun h=>absurd (m1d _) h),if_pos rfl,h0,add_zero,
   show o1+o2=(2*(n:ℝ)-2)*o2 by dsimp[o1,o2];rw[show n-1=(n-2)+1 by omega,ll,m1u hn];push_cast;ring];rfl
end M1a
lemma vc {V:Type*} [Fintype V] [DecidableEq V] {n:ℕ} (hcard:Fintype.card V=2*n) (hn:2≤ n) {x:PM V→ℝ} (hx1:x∈ qw 1) (hx0:x∈ zm 0):zg (xS 1) x=(2*(n:ℝ)-2)*(zA (n-2):ℝ)*zc x:=by
 let C:ℝ:=(2*(n:ℝ)-2)*(zA (n-2):ℝ);let w:=(xS 1).mulVec x-C•x;have qK:(xS 1).mulVec x∈qw 1:=by
  rw[yo,show gc 1 x=∑ M:zB V 1,(xc 1 x M)•kU M by ext p;simp[gc,mul_comm]];exact sum_mem fun M _=>m1Z _ _ (m1h ⟨M,rfl⟩)
 have h0:w∈zm 1:=fun M=>by
  have h1:=m12 (mA hcard hn hx0) M;simp only[xc,w,gy,gw,m1t,mul_sub,g3] at h1 ⊢;rw[show ∑ p,kU M p*(C*x p)=C*∑ p,kU M p*x p by rw[m1r];exact m1b rfl fun _ _=>by ring,h1];ring
 exact m17 (sub_eq_zero.mp ((g5 w).mp (by rw[d8];exact(dT 1 w).mp h0 w (m1I qK (m1Z _ C hx1)))))
lemma yr {V:Type*} [Fintype V] [DecidableEq V] {n:ℕ} (hcard:Fintype.card V=2*n) (hn:2≤ n) {x:PM V→ℝ} (hx:x∈ zm 0):zg (xS 1) x≤(2*(n:ℝ)-2)*(zA (n-2):ℝ)*zc x:=by obtain⟨x1,xp,hx1,h10,hU,rfl,_,hj⟩:=ln 1 hcard (by omega) (by omega) (vt 1) (gZ hcard (by omega) (xC 1)) hx;have h0:0<=(2*(n:ℝ)-2)*(zA (n-2):ℝ):=mul_nonneg (by have:(2:ℝ)<=n:=(by exact_mod_cast hn);linarith) (le_of_lt (m10 (n-2)));rw[kX,lU hU,←kX,vc hcard hn hx1 h10,hj];nlinarith[bk xp]
section M1b
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma m16 {n:ℕ} (hc:Fintype.card V=2*n) (hn:3<=n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈μ,0<t) {τ':ℝ} (hτ:τ'<=1) {x:PM V->ℝ} (hx:x∈zm 0) (qT:∀ e:xx V,let ye:=fun p'=>ze e x p'-(∑ q',ze e x q')/(zA (n-1):ℝ)
      ye∈zm 0->zg (zO (μ.erase 1)) ye<=(zW (n-1) (μ.erase 1):ℝ)*τ'*zc ye) :
    (μ.count 1:ℝ)*zg (zO μ) x<=(zW (n-1) (μ.erase 1):ℝ)*((1-τ')*((2*(n:ℝ)-2)/(2*(n:ℝ)-3))+(n:ℝ)*τ')*zc x:=by
 let n':=n-1;let μ':=μ.erase 1;let V':ℝ:=zW n' μ';let O':ℝ:=zA n';let N:ℝ:=n
 have qo:(3:ℝ)<=N:=by dsimp[N];exact_mod_cast hn
 have ht (e:xx V):zg (zO μ') (ze e x)<=V'*(1-τ')*(xc 1 x (m1w e)^2/O')+V'*τ'*zc (ze e x):=by
  have h9:=m1F hc (by omega:n=n'+1) e;have jn:(Fintype.card (PM {w:V // w∉e.1}):ℝ)=O':=by dsimp[O'];exact_mod_cast kI n' h9
  have h6:O'≠0:=ne_of_gt (m10 n');let xe:=ze e x;let s:=∑ p',xe p';let c:ℝ:=s/O';let ye:=fun p'=>xe p'-c
  have jf:ye∈zm 0:=by rw[bG];simp[ye,jn,c,mul_div_cancel₀ s h6,s]
  have jK:xe=(fun _=>c)+ye:=by ext;simp[ye]
  have hj:zc xe=s^2/O'+zc ye:=by rw[jK,gf (by simp[dotProduct,←m1r,(bG ye).mp jf])];simp only[zc,fA,f3,m1N,jn,c];field_simp
  have jF:=x3 h9 μ' c
  have hG:zg (zO μ') xe=V'*(s^2/O')+zg (zO μ') ye:=by
   rw[jK,kH (dZ μ'),show dotProduct (fun _=>c) ((zO μ').mulVec ye)=0 by rw[fH (dZ μ'),jF];simp[dotProduct,←sum_mul,(bG ye).mp jf],
     show zg (zO μ') (fun _=>c)=V'*(s^2/O') by rw[zg,jF];simp only[dotProduct,fA,f3,m1N,jn,V',c];field_simp];ring
  have hih:=qT e jf;rw[hG,lt];change _<=V'*(1-τ')*(s^2/O')+V'*τ'*zc xe;rw[show zc ye=zc xe-s^2/O' by linarith] at hih;linarith
 have jX:(∑ e,xc 1 x (m1w e)^2/O')<=((2*N-2)/(2*N-3))*zc x:=by
  have jd:O'=(2*N-3)*(zA (n-2):ℝ):=by dsimp[O',N];rw[show n'=(n-2)+1 by omega,ll,m1u (by omega:2<=n)];push_cast;ring
  rw[←sum_div,jd,div_le_iff₀ (mul_pos (by linarith) (m10 (n-2))),show ∑ e,xc 1 x (m1w e)^2=zg (xS 1) x by rw[kX,zc,←m1M.sum_comp];rfl]
  have:2*N-3≠0:=by linarith
  exact le_trans (yr hc (by omega) hx) (le_of_eq (by field_simp;ring))
 have hm:=m1c jX (mul_nonneg (gG (zW n' μ')) (show 0<=1-τ' by linarith))
 calc (μ.count 1:ℝ)*zg (zO μ) x=∑ e,zg (zO μ') (ze e x):=(kh hc hsum hpos x).symm
  _<=∑ e,_:=f0 fun e _=>ht e
  _=V'*(1-τ')*(∑ e,xc 1 x (m1w e)^2/O')+V'*τ'*(N*zc x):=by rw[m1z,←m1r,←m1r,m1W hc x]
  _<=_:=by linarith
end M1b
lemma wM {V:Type u} [Fintype V] [DecidableEq V] {n:ℕ} (hcard:Fintype.card V=2*n) (hn:3≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (hr1:3≤ μ.count 1) (hIH:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*(n-1)→∀ y:PM W→ℝ,y∈ zm 0→ zg (zO (μ.erase 1)) y≤(zW (n-1) (μ.erase 1):ℝ)*(((2*((n-1:ℕ):ℝ)-1)*((μ.erase 1).count 1:ℝ)-((n-1:ℕ):ℝ))/(2*((n-1:ℕ):ℝ)*(((n-1:ℕ):ℝ)-1)))*zc y) {x:PM V→ℝ} (hx:x∈ zm 0):zg (zO μ) x≤(zW n μ:ℝ)*(((2*(n:ℝ)-1)*(μ.count 1:ℝ)-(n:ℝ))/(2*(n:ℝ)*((n:ℝ)-1)))*zc x:=by
 let n':=n-1;let r1:=μ.count 1;let r1':=(μ.erase 1).count 1;let N:ℝ:=n;let R:ℝ:=r1
 have h0:r1<=n:=by obtain⟨s,hs⟩:=Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp (le_refl r1));have:=m1G Multiset.sum hs;simp[hsum] at this;omega
 have hr1':r1'=r1-1:=by simp[r1',r1,Multiset.count_erase_self]
 have qo:(3:ℝ)<=N:=by dsimp[N];exact_mod_cast hn
 have hn':(n':ℝ)=N-1:=by rw[m1u (by omega:1<=n)];simp[N]
 have q4:(r1':ℝ)=R-1:=by rw[hr1',m1u (by omega:1<=r1)];simp[R]
 let τ':ℝ:=((2*(n':ℝ)-1)*(r1':ℝ)-(n':ℝ))/(2*(n':ℝ)*((n':ℝ)-1))
 have hτ:τ'<=1:=by have h1:(r1':ℝ)<=n':=(by exact_mod_cast (by omega:r1'<=n'));rw[div_le_one (by nlinarith)];nlinarith
 have hV:=m16 hcard hn hsum hpos hτ hx fun e hy=>hIH (m1F hcard (by omega) e) _ hy
 have jT:(1-τ')*((2*N-2)/(2*N-3))+N*τ'=N*(((2*N-1)*R-N)/(2*N*(N-1))):=by
  dsimp[τ'];rw[hn',q4];field_simp[show 2*N-3≠0 by linarith,show N-1-1≠0 by linarith,show N-1≠0 by linarith,show N≠0 by linarith];ring
 have q6:R*(zW n μ:ℝ)=N*(zW n' (μ.erase 1):ℝ):=by dsimp[R,N];exact_mod_cast xH (by omega:1<=n) hsum hpos
 rw[jT] at hV;refine m1j (a:=R) ?_ (by dsimp[R];exact_mod_cast (by omega:0<r1))
 calc R*zg (zO μ) x<=(N*(zW n' (μ.erase 1):ℝ))*(((2*N-1)*R-N)/(2*N*(N-1)))*zc x:=by linarith
  _=_:=by rw[←q6];ring
section M1c
variable {V:Type*} [Fintype V] [DecidableEq V]
open Classical in
noncomputable def m1n (o:V):Matrix (PM V) (PM V) ℝ:=fun p q=>if q.1 o≠p.1 o/\p=zq (swap (p.1 o) (q.1 o)) q then 1 else 0
open Classical in
noncomputable def m1K (o:V) (k:ℕ):Matrix (PM V) (PM V) ℝ:=fun p q=>if p.1 o=q.1 o/\zj ((k-1)::ₘ{1}) p q then 1 else 0
open Classical in
lemma m1A (o:V):(m1n o).transpose=m1n o:=by
 ext p q;simp only[Matrix.transpose_apply,m1n]
 have:(p.1 o≠q.1 o/\q=zq (swap (q.1 o) (p.1 o)) p)↔(q.1 o≠p.1 o/\p=zq (swap (p.1 o) (q.1 o)) q):=by
  rw[ne_comm,swap_comm];constructor<;>rintro⟨h,hq⟩<;>exact⟨h,by have:=m1G (zq (swap (p.1 o) (q.1 o))) hq;rw[this];exact kv fun w=>by simp[pmCongr_apply_val]⟩
 simp only[this]
open Classical in
lemma mB (o:V) (k:ℕ):(m1K o k).transpose=m1K o k:=by ext p q;simp only[Matrix.transpose_apply,m1K,eq_comm,yM]
omit [Fintype V] in
lemma m1P (p:PM V) (o:V):zq (swap (p.1 o) o) p=p:=kv fun w=>by
 simp only[d9,m1H,swap_apply_def];have:p.1 w=o↔w=p.1 o:=⟨fun h=>(fa p h).symm,fun h=>by rw[h,m1m]⟩;split_ifs<;>simp_all[m1m]
omit [Fintype V] in
lemma mC (p:PM V) {o w:V} (hX:w≠o) (q9:w≠p.1 o):zq (swap (p.1 o) w) p=zq (swap (p.1 w) o) p:=by
 have h1:p.1 w≠o:=fun h=>q9 (fa p h).symm;have h2:p.1 w≠p.1 o:=fun h=>hX (p.1.injective h);have h3:=qC p w;have h4:=qC p o
 refine kv fun t=>?_;simp only[d9,m1H]
 rcases m1Y t o with rfl | t1
 · rw[m1S h4.symm hX.symm,m1o,m1l,m1m,m1S h3.symm hX]
 · rcases m1Y t (p.1 o) with rfl | t2
   · rw[m1o,m1S h2.symm t1,m1S h2 h3,m1m,m1l]
   · rcases m1Y t w with rfl | t3
     · rw[m1l,m1m,m1S h4.symm hX.symm,m1S h3.symm hX,m1o]
     · rcases m1Y t (p.1 w) with rfl | t4
       · rw[m1S h2 h3,m1m,m1l,m1o,m1S h2.symm h4]
       · rw[m1S t2 t3,m1S t4 t1,m1S (fun h=>t1 (p.1.injective h)) (fun h=>t4 (by rw[←h,m1m])),m1S (fun h=>t3 (p.1.injective h)) (fun h=>t2 (by rw[←h,m1m]))]
lemma gh (o:V) (x:PM V->ℝ) (p:PM V):(m1n o).mulVec x p=∑ w∈(univ.erase o).erase (p.1 o),x (zq (swap (p.1 o) w) p):=by
 classical
 simp only[Matrix.mulVec,dotProduct,m1n,ite_mul,one_mul,zero_mul,←m1O]
 have hq (w:V) (hw:w≠o):(zq (swap (p.1 o) w) p).1 o=w:=by simp[m1S (qC p o).symm hw.symm]
 symm;refine sum_bij (fun w _=>zq (swap (p.1 o) w) p) (fun w hw=>?_) (fun w1 h1 w2 h2 he=>?_) (fun q hq=>?_) (fun _ _=>rfl)
 · simp only[m1f,m1d,and_true] at hw;exact m1e.mpr ⟨m1d _,by rw[hq w hw.2];exact hw.1,by rw[hq w hw.2];exact kv fun t=>by simp[pmCongr_apply_val]⟩
 · simp only[m1f,m1d,and_true] at h1 h2;rw[←hq w1 h1.2,←hq w2 h2.2,he]
 · obtain⟨h6,hpq⟩:=(m1e.mp hq).2;exact⟨q.1 o,m1f.mpr ⟨h6,m1f.mpr ⟨qC q o,m1d _⟩⟩,by have:=m1G (zq (swap (p.1 o) (q.1 o))) hpq;rw[this];exact kv fun t=>by simp[pmCongr_apply_val]⟩
lemma lW (o:V) (x:PM V->ℝ) (p:PM V):(m1n o).mulVec x p=(∑ z∈univ.erase o,x (zq (swap z o) p))-x p:=by
 rw[gh,←add_sum_erase _ _ (m1f.mpr ⟨qC p o,m1d _⟩),m1P,add_sub_cancel_left]
 exact sum_bij (fun w _=>p.1 w) (fun w hw=>by simp only[m1f,m1d,and_true] at hw ⊢;exact⟨fun h=>hw.2 (p.1.injective h),fun h=>hw.1 (fa p h).symm⟩)
  (fun _ _ _ _ h=>p.1.injective h) (fun z hz=>by simp only[m1f,m1d,and_true] at hz;exact⟨p.1 z,m1f.mpr ⟨fun h=>hz.2 (p.1.injective h),m1f.mpr ⟨fun h=>hz.1 (fa p h).symm,m1d _⟩⟩,m1m p z⟩)
  (fun w hw=>by simp only[m1f,m1d,and_true] at hw;rw[mC p hw.2 hw.1])
open Classical in
lemma m1E (o:V) (r:ℕ) {x:PM V->ℝ} (hx:x∈qw r):(m1n o).mulVec x∈qw r:=by
 have hp (π:Perm V) (y) (hy:y∈qw r):(fun p=>y (zq π p))∈qw r:=span_induction (by
  rintro _ ⟨M,rfl⟩;rw[show (fun p=>kU M (zq π p))=kU (kl π.symm M) by
   ext p;simp only[kU];have h:=kL π.symm M (zq π p)
   rw[show zq π.symm (zq π p)=p from kv fun w=>by simp[pmCongr_apply_val]] at h;simp only[h]];exact m1h ⟨_,rfl⟩)
  (zero_mem _) (fun _ _ _ _=>m1T) (fun c _ _=>m1Z _ c) hy
 rw[show (m1n o).mulVec x=(∑ z∈univ.erase o,fun p=>x (zq (swap z o) p))-x by ext p;simp[lW]];exact m1I (sum_mem fun _ _=>hp _ x hx) hx
lemma m1v (o:V) (r:ℕ) {x:PM V->ℝ} (hx:x∈zm r):(m1n o).mulVec x∈zm r:=by
 rw[dT] at hx ⊢;intro v hv;rw[m1y,fH (m1A o)];exact hx _ (m1E o r hv)
abbrev lu (r:ℕ) {n r':ℕ} (hc:Fintype.card V=2*n) (hr:r'<=r) (jj:r<=n) (o:V) {x:PM V->ℝ} (hx:x∈zm r'):=
 ln r hc hr jj (m1A o) (fun _=>m1E o r) hx
lemma lX {k:ℕ} (e:xx V) {p r:PM V} (hp:z5 e.1 p) (hr:z5 e.1 r):zj ((k-1)::ₘ{1}) p r↔zj {k-1} (zk e ⟨p,hp⟩) (zk e ⟨r,hr⟩):=by
 have h1:zL (zd e.1 ⟨p,hp⟩).1 (zd e.1 ⟨r,hr⟩).1=({1}:Multiset ℕ)+{1}:=by
  rw[xU e (zd e.1 ⟨p,hp⟩).1,xU e (zd e.1 ⟨r,hr⟩).1,zL,kd];simp[Fintype.card_coe,e.2,Multiset.replicate_succ]
 have qr:=km e.1 ⟨p,hp⟩ ⟨r,hr⟩;rw[h1] at qr
 have hc:((k-1)::ₘ({1}:Multiset ℕ))+((k-1)::ₘ{1})=(({1}:Multiset ℕ)+{1})+({k-1}+{k-1}):=by ext d;simp[Multiset.count_cons,Multiset.count_singleton];omega
 change zL p r=_↔zL (zd e.1 ⟨p,hp⟩).2 (zd e.1 ⟨r,hr⟩).2=_;rw[qr,hc];exact⟨add_left_cancel,fun h=>by rw[h]⟩
lemma lY {α:Type*} [Fintype α] [DecidableEq α] {τ:Perm α} {S:Finset α} (hS:∀ x∈S,τ x∈S) {a:α} (ha:a∈S):zs τ a⊆S:=by
 have qU:=m1U (image_subset_iff.mpr hS) (by rw[m1V _ τ.injective]);intro x hx;rcases (m1D τ a x).mp hx with ⟨i,rfl⟩
 refine Int.induction_on i (by simpa using ha) (fun m ih=>by rw[add_comm (m:ℤ) 1,zpow_add,zpow_one,m11];exact hS _ ih)
  (fun m ih=>by rw[show -(m:ℤ)-1=(-1)+-(m:ℤ) by omega,zpow_add,zpow_neg_one,m11];rw[←qU] at ih;rcases m1s.mp ih with ⟨y,hy,hyq⟩;rw[←hyq];simpa using hy)
lemma lv {m:ℕ} (a b:PM V) (u:V) (hr:zj {m} a b):(zs (a.1*b.1) u).card=m:=by
 have hQ:=kc a b (card_pos.mpr ⟨u,lk (a.1*b.1) u⟩);rw[(zy {m} a b).mp hr] at hQ
 have qi:1<=(zV (a.1*b.1) (zs (a.1*b.1) u).card).card:=card_pos.mpr ⟨zs (a.1*b.1) u,by simp only[zV,m1e,m1s,m1d,true_and];exact⟨⟨u,rfl⟩,trivial⟩⟩
 rw[hQ] at qi;by_contra h6;have:(({m}:Multiset ℕ)+{m}).count (zs (a.1*b.1) u).card=0:=by rw[Multiset.count_add,Multiset.count_singleton,if_neg h6]
 omega
open Classical in
lemma mD {k:ℕ} (hc:Fintype.card V=2*k) (hk:2<=k) (o:V) {p r:PM V} (j2:r.1 o=p.1 o) {w:V} (hX:w≠o) (q9:w≠p.1 o):zj {k} p (zq (swap (p.1 o) w) r)↔zj ((k-1)::ₘ{1}) p r:=by
 let v0:=p.1 o;have jJ:o≠v0:=(qC p o).symm;let e:xx V:=⟨{o,v0},card_pair jJ⟩
 have hp:z5 e.1 p:=(dm jJ p).mpr rfl;have hr:z5 e.1 r:=(dm jJ r).mpr j2;rw[lX e hp hr]
 have qX:=m1F hc (by omega:k=k-1+1) e;let p':=zk e ⟨p,hp⟩;let r':=zk e ⟨r,hr⟩
 let w':{x:V // x∉e.1}:=⟨w,by simp[e,v0,hX,q9]⟩;let q:=zq (swap v0 w) r;let s:=p.1*q.1;let s':=p'.1*r'.1;let O:=zs s' w'
 have hs'm (z) (hz:z∈O):s' z∈O:=(m1D s' w' _).mpr (((m1D s' w' _).mp hz).trans (Perm.sameCycle_apply_right.mpr (lP s' z)))
 have hs'w:=hs'm w' (lk s' w')
 have qt:s v0=(s' w').1:=by simp only[s,q,m11,d9,m1H,m1o];rw[m1S (fun h=>hX (r.1.injective (h.trans j2.symm))) (qC r w)];rfl
 have jI:s w=v0:=by simp only[s,q,m11,d9,m1H,m1l];rw[fa r j2,m1S jJ hX.symm]
 have hrw:r'.1 w'∉O:=fun h=>m1R.mp (zY p' r' w') h (m1s.mpr ⟨s' w',hs'w,by simp[s',m11,m1m]⟩)
 have qq (z) (hz:z∈O) (qc:z≠w'):s z.1=(s' z).1:=by
  simp only[s,q,m11,d9,m1H];rw[m1S (fun h=>z.2 (by simp[e,h])) (fun h=>qc (m1a h)),m1S (fun h=>z.2 (by simp[e,r.1.injective (h.trans j2.symm)])) (fun h=>hrw ((m1a (fa r h).symm:z=r'.1 w')▸hz))];rfl
 have jy:(s' w').1∈zs s v0:=by rw[←qt,m1D];exact⟨1,by simp⟩
 have q1:zs s v0=insert v0 (O.image Subtype.val):=Subset.antisymm
  (lY (fun x hx=>by
   rcases fI.mp hx with rfl | hP
   · exact mem_insert_of_mem (m1s.mpr ⟨s' w',hs'w,qt.symm⟩)
   · rcases m1s.mp hP with ⟨z,hz,rfl⟩;rcases m1Y z w' with rfl | qc
     · exact jI▸mem_insert_self _ _
     · exact mem_insert_of_mem (m1s.mpr ⟨s' z,hs'm z hz,(qq z hz qc).symm⟩)) (mem_insert_self _ _))
  (fun x hx=>by
   rcases fI.mp hx with rfl | hP;· exact lk s v0
   rcases m1s.mp hP with ⟨z,hz,rfl⟩
   have hl:=lY (τ:=s') (S:=O.filter (·.1∈zs s v0)) (fun t ht=>by
     rcases m1e.mp ht with ⟨qu,hts⟩;refine m1e.mpr ⟨hs'm t qu,?_⟩;rcases m1Y t w' with rfl | htw;· exact jy
     rw[m1D] at hts;rw[←qq t qu htw,m1D];exact hts.trans (Perm.sameCycle_apply_right.mpr (lP s t.1))) (m1e.mpr ⟨hs'w,jy⟩)
   rw[kw hs'w] at hl;exact(m1e.mp (hl hz)).2)
 have hcr:(zs s v0).card=O.card+1:=by rw[q1,card_insert_of_notMem (fun h=>by rcases m1s.mp h with ⟨z,_,hz⟩;exact z.2 (by simp[e,hz])),m1V _ m13]
 exact⟨fun h=>qs qX (by omega) p' r' w' (by have:=lv p q v0 h;change (zs s v0).card=k at this;change O.card=k-1;omega),
        fun h=>qs hc (by omega) p q v0 (by have:=lv p' r' w' h;change O.card=k-1 at this;change (zs s v0).card=k;omega)⟩
lemma gL {k:ℕ} (hc:Fintype.card V=2*k) (hk:2<=k) (o:V):zO {k}=m1K o k*m1n o/\zO {k}=m1n o*m1K o k:=by
 classical
 have h1:zO {k}=m1K o k*m1n o:=by
  ext p q;simp only[Matrix.mul_apply,m1K,m1n,zO]
  by_cases he:q.1 o=p.1 o
  · rw[if_neg fun h=>by have:=lv p q o h;rw[qW ((z8 p q o).mpr he),card_singleton] at this;omega]
    symm;refine sum_eq_zero fun r _=>?_
    by_cases hr:p.1 o=r.1 o/\zj ((k-1)::ₘ{1}) p r
    · rw[if_pos hr,if_neg fun h=>h.1 (he.trans hr.1)];ring
    · simp[hr]
  · let r0:=zq (swap (p.1 o) (q.1 o)) q
    have j2:r0.1 o=p.1 o:=by simp only[r0,d9,m1H];rw[m1S (qC p o).symm (qC q o).symm,m1l]
    have hqe:q=zq (swap (p.1 o) (q.1 o)) r0:=kv fun w=>by simp[r0]
    rw[gx r0]
    · have hH:=mD hc hk o j2 (qC q o) he;rw[←hqe] at hH
      by_cases jH:zj ((k-1)::ₘ{1}) p r0
      · rw[if_pos (hH.mpr jH),if_pos ⟨j2.symm,jH⟩,if_pos (by rw[j2];exact⟨he,rfl⟩),mul_one]
      · rw[if_neg (mt hH.mp jH),if_neg fun h=>jH h.2,zero_mul]
    · intro r _ h6;by_cases hr:p.1 o=r.1 o/\zj ((k-1)::ₘ{1}) p r;· rw[if_pos hr,if_neg fun h=>h6 (by rw[h.2,←hr.1])];ring
      · simp[hr]
    · exact fun h=>absurd (m1d r0) h
 exact⟨h1,by have h2:=m1G Matrix.transpose h1;rwa[dZ,Matrix.transpose_mul,m1A,mB] at h2⟩
omit [Fintype V] in
lemma lZ {P:V->Prop} (a b w:{x:V // P x}):(swap a b w).1=swap a.1 b.1 w.1:=by
 rcases m1Y w a with rfl | h1;· simp
 rcases m1Y w b with rfl | h2;· simp
 rw[m1S h1 h2,m1S (fun h=>h1 (m1a h)) (fun h=>h2 (m1a h))]
lemma mE {o:V} (e:{e:xx V // o∉e.1}) (p' q':PM {w:V // w∉e.1.1}):m1n ⟨o,e.2⟩ p' q'=m1n o ((zk e.1).symm p').1 ((zk e.1).symm q').1:=by
 classical
 let p:=(zk e.1).symm p';let q:=(zk e.1).symm q';let u0':{w:V // w∉e.1.1}:=⟨o,e.2⟩
 have j1 (w):(p'.1 w).1=p.1.1 w.1:=by rw[show p'=zk e.1 p from ((zk e.1).apply_symm_apply p').symm];rfl
 have ji (w):(q'.1 w).1=q.1.1 w.1:=by rw[show q'=zk e.1 q from ((zk e.1).apply_symm_apply q').symm];rfl
 simp only[m1n];have jv:(q'.1 u0'≠p'.1 u0'/\p'=zq (swap (p'.1 u0') (q'.1 u0')) q')↔(q.1.1 o≠p.1.1 o/\p.1=zq (swap (p.1.1 o) (q.1.1 o)) q.1):=by
  constructor<;>rintro⟨h6,j0⟩
  · refine⟨fun h=>h6 (m1a (by rw[j1,ji];exact h)),kv fun w=>?_⟩
    by_cases hw:w∈e.1.1
    · have q3:=q.2 w hw;simp only[d9,m1H]
      have hne (x) (hx:x∈e.1.1):swap (p.1.1 o) (q.1.1 o) x=x:=m1S (fun h=>(p'.1 u0').2 (j1 u0'▸h▸hx)) (fun h=>(q'.1 u0').2 (ji u0'▸h▸hx))
      rw[hne w hw,hne _ q3];have hm:q.1.1 w∈({w,p.1.1 w}:Finset V):=(Finset.ext_iff.mp (fz e.1.2 p.1 p.2 hw) _).mp q3;simp only[fI,m1C] at hm;exact(hm.resolve_left (qC q.1 w)).symm
    · simpa only[d9,m1H,lZ,j1,ji] using m1G (fun m:PM _=>(m.1 ⟨w,hw⟩).1) j0
  · exact⟨fun h=>h6 (by rw[←j1 u0',←ji u0',h]),kv fun w=>m1a (by simpa only[d9,m1H,lZ,j1,ji] using m1G (fun m:PM V=>m.1 w.1) j0)⟩
 dsimp only[p,q,u0'] at jv;simp only[jv]
open Classical in
lemma g6 {k:ℕ} (hc:Fintype.card V=2*k) (o:V) (x:PM V->ℝ):((k-2:ℕ):ℝ)*zg (m1n o) x=∑ e:{e:xx V // o∉e.1},zg (m1n (⟨o,e.2⟩:{w:V // w∉e.1.1})) (ze e.1 x):=by
 have h1 (e:{e:xx V // o∉e.1}):zg (m1n (⟨o,e.2⟩:{w:V // w∉e.1.1})) (ze e.1 x)=∑ p,∑ q,if z5 e.1.1 p/\z5 e.1.1 q then x p*(m1n o p q*x q) else 0:=by
  simp only[zg,dotProduct,Matrix.mulVec,m1r,ze]
  rw[m1b rfl fun p' _=>by simp_rw[mE e];exact f4 e.1 (fun q=>x ((zk e.1).symm p').1*(m1n o ((zk e.1).symm p').1 q*x q)),
    f4 e.1 (fun p=>∑ q,if z5 e.1.1 q then x p*(m1n o p q*x q) else 0)]
  exact m1b rfl fun p _=>by by_cases hp:z5 e.1.1 p<;>simp[hp]
 simp_rw[h1];rw[sum_comm];simp_rw[sum_comm (s:=(univ:Finset {e:xx V // o∉e.1}))];simp only[zg,dotProduct,Matrix.mulVec,m1r];refine m1b rfl fun p _=>m1b rfl fun q _=>?_
 by_cases hY:q.1 o≠p.1 o/\p=zq (swap (p.1 o) (q.1 o)) q
 · have hq:q=zq (swap (p.1 o) (q.1 o)) p:=by have:=m1G (zq (swap (p.1 o) (q.1 o))) hY.2;rw[this];exact kv fun w=>by simp[pmCongr_apply_val]
   have jG (a:V):({a,p.1 a}:Finset V)∈z9 p:=(zl p _).mpr ⟨card_pair (qC p a).symm,(dm (qC p a).symm p).mpr rfl⟩
   have hQ:(univ.filter (fun e:{e:xx V // o∉e.1}=>z5 e.1.1 p/\z5 e.1.1 q)).card=k-2:=by
    rw[show _=((z9 p).erase {o,p.1 o} |>.erase {q.1 o,p.1 (q.1 o)}).card from
      card_bij (fun e _=>e.1.1) (fun e he=>by
        rcases (m1e.mp he).2 with ⟨h1,h2⟩
        exact m1f.mpr ⟨fun h=>e.2 (by have:=h2 (q.1 o) (by rw[h];simp);rwa[m1m q] at this),m1f.mpr ⟨fun h=>e.2 (by rw[h];simp),(zl p _).mpr ⟨e.1.2,h1⟩⟩⟩)
        (fun _ _ _ _ h=>m1a (m1a h)) fun f hf=>by
        simp only[m1f,zl] at hf;rcases hf with ⟨hfb,hfo,jh,jE⟩
        have hu:o∉f:=fun h=>hfo (fz jh p jE h);have ha:p.1 o∉f:=fun h=>hfo (by rw[fz jh p jE h,m1m,pair_comm]);have hb:q.1 o∉f:=fun h=>hfb (fz jh p jE h)
        refine⟨⟨⟨f,jh⟩,hu⟩,m1e.mpr ⟨m1d _,jE,fun w hw=>?_⟩,rfl⟩
        have hpw:=jE w hw;change w∈f at hw;rw[hq];simp only[d9,m1H]
        rw[show swap (p.1 o) (q.1 o) w=w from m1S (fun h=>ha (h▸hw)) (fun h=>hb (h▸hw)),show swap (p.1 o) (q.1 o) (p.1 w)=p.1 w from m1S (fun h=>ha (h▸hpw)) (fun h=>hb (h▸hpw))];exact hpw]
    rw[m1i (m1f.mpr ⟨fun h=>by have hm:q.1 o∈({o,p.1 o}:Finset V):=(by rw[←h];simp);simp at hm;exact hm.elim (qC q o) hY.1,jG _⟩),m1i (jG o),xz hc p];omega
   rw[show m1n o p q=1 from if_pos hY,one_mul,←m1O,fA,m1N,hQ]
 · simp[m1n,hY]
open Classical in
lemma g7 {k:ℕ} (hc:Fintype.card V=2*k) (hk:1<=k) (o:V) (x:PM V->ℝ):∑ e:{e:xx V // o∉e.1},zc (ze e.1 x)=((k-1:ℕ):ℝ)*zc x:=by
 have jw:=sum_filter_add_sum_filter_not univ (fun e:xx V=>o∈e.1) (fun e=>zc (ze e x));rw[←lp,lr,m1W hc x] at jw;rw[←sum_subtype (univ.filter (fun e:xx V=>o∉e.1)) (fun _=>by simp) (fun e:xx V=>zc (ze e x)),m1u hk,Nat.cast_one];linarith
lemma lw {m:ℕ} (hc:Fintype.card V=2*(m+1)) (hm:2<=m) (o:V) {x:PM V->ℝ} {c:ℝ} (h:∀ e:{e:xx V // o∉e.1},zg (m1n (⟨o,e.2⟩:{w:V // w∉e.1.1})) (ze e.1 x)<=c*zc (ze e.1 x)):((m:ℝ)-1)*zg (m1n o) x<=c*(m:ℝ)*zc x:=by
 have hp:=g6 hc o x;have hn:=g7 hc (by omega) o x;rw[show ((m+1-2:ℕ):ℝ)=(m:ℝ)-1 by rw[show m+1-2=m-1 by omega,m1u (by omega:1<=m)];norm_num] at hp;rw[show ((m+1-1:ℕ):ℝ)=(m:ℝ) by norm_num] at hn;rw[hp,mul_assoc,←hn,m1r];exact f0 fun e _=>h e
lemma lx {m:ℕ} (hc:Fintype.card V=2*(m+1)) (hm:2<=m) (o:V) {x:PM V->ℝ} {c:ℝ} (h:∀ e:{e:xx V // o∉e.1},c*zc (ze e.1 x)<=zg (m1n (⟨o,e.2⟩:{w:V // w∉e.1.1})) (ze e.1 x)):c*(m:ℝ)*zc x<=((m:ℝ)-1)*zg (m1n o) x:=by
 have hp:=g6 hc o x;have hn:=g7 hc (by omega) o x;rw[show ((m+1-2:ℕ):ℝ)=(m:ℝ)-1 by rw[show m+1-2=m-1 by omega,m1u (by omega:1<=m)];norm_num] at hp;rw[show ((m+1-1:ℕ):ℝ)=(m:ℝ) by norm_num] at hn;rw[hp,mul_assoc,←hn,m1r];exact f0 fun e _=>h e
lemma l0 {k:ℕ} (o:V) (x:PM V->ℝ) (v:{v:V // v≠o}) (p:{p:PM V // z5 (m1B o v).1 p}):(m1K o k).mulVec x p.1=(zO {k-1}).mulVec (ze (m1B o v) x) (zk (m1B o v) p):=by
 classical
 let e:=m1B o v;let φ:=zk e;have hp:p.1.1 o=v.1:=(dm v.2.symm p.1).mp p.2;simp only[Matrix.mulVec,dotProduct,m1K,ze]
 rw[m1b rfl fun r _=>show (if p.1.1 o=r.1 o/\zj ((k-1)::ₘ{1}) p.1 r then (1:ℝ) else 0)*x r=if z5 e.1 r then (if p.1.1 o=r.1 o/\zj ((k-1)::ₘ{1}) p.1 r then 1 else 0)*x r else 0 by
   by_cases hre:z5 e.1 r
   · rw[if_pos hre]
   · rw[if_neg hre,if_neg fun h=>hre ((dm v.2.symm r).mpr (hp▸h.1.symm)),zero_mul],←f4 e]
 refine m1b rfl fun r' _=>?_;have hr:(φ.symm r').1.1 o=v.1:=(dm v.2.symm _).mp (φ.symm r').2
 have hH:=lX (k:=k) e p.2 (φ.symm r').2;rw[φ.apply_symm_apply] at hH;dsimp only[φ] at hr hH;simp only[zO,hp,hr,true_and,hH];rfl
lemma ly {k:ℕ} (o:V) (x:PM V->ℝ):zc ((m1K o k).mulVec x)=∑ v:{v:V // v≠o},zc ((zO {k-1}).mulVec (ze (m1B o v) x)):=by
 rw[zc,←lq o];exact m1b rfl fun v _=>m1b rfl fun p' _=>by
  rw[l0 o x v ((zk (m1B o v)).symm p'),(zk (m1B o v)).apply_symm_apply]
lemma lz {k:ℕ} (o:V) (c:ℝ) {x:PM V->ℝ} (hb:∀ v:{v:V // v≠o},(zO {k-1}).mulVec (ze (m1B o v) x)=c•ze (m1B o v) x):(m1K o k).mulVec x=c•x:=by
 ext p;let v:{v:V // v≠o}:=⟨p.1 o,qC p o⟩;rw[l0 o x v ⟨p,(dm v.2.symm p).mpr rfl⟩,hb v];simp[ze]
end M1c
section M1d
variable {V:Type*} [Fintype V] [DecidableEq V]
def dn (r:ℕ) (o:V):Submodule ℝ (PM V->ℝ):=span ℝ {f | ∃ M:zB V r,o∈M.1.biUnion id/\f=kU M}
lemma l1 {k r:ℕ} (hc:Fintype.card V=2*k) (hrk:r<k) (o:V) (S:Submodule ℝ (PM V->ℝ)) (qf:dn r o<=S) (qe:∀ y∈S,(m1n o).mulVec y∈S) {x:PM V->ℝ} (hx:x∈qw r) (ho:∀ w∈S,dotProduct x w=0):(m1n o).mulVec x=(2*(k:ℝ)-2-2*(r:ℝ))•x:=by
 let c:ℝ:=2*(k:ℝ)-2-2*(r:ℝ)
 have haw (M:zB V r):(m1n o).mulVec (kU M)=(∑ z∈univ.erase o,kU (kl (swap z o) M))-kU M:=by
  classical
  ext p;rw[lW,gy,Finset.sum_apply];refine m1G (·-kU M p) (m1b rfl fun z _=>?_)
  simp only[kU];have h:=kL (swap z o) M (zq (swap z o) p);rw[show zq (swap z o) (zq (swap z o) p)=p from kv fun w=>by simp[pmCongr_apply_val]] at h;simp only[h]
 have q0 (y) (hy:y∈qw r):(m1n o).mulVec y-c•y∈S:=span_induction (by
  rintro _ ⟨M,rfl⟩;by_cases hu:o∈M.1.biUnion id
  · have hm:kU M∈S:=qf (m1h ⟨M,hu,rfl⟩);exact m1I (qe _ hm) (m1Z _ c hm)
  · let U:=M.1.biUnion id;have hl:U⊆univ.erase o:=fun z hz=>m1f.mpr ⟨fun h=>hu (h▸hz),m1d _⟩
    have ha6 {z} (hz:z∉U):kl (swap z o) M=M:=m1a (by
     simp only[kl];conv_rhs=>rw[←image_id' (s:=M.1)]
     refine image_congr fun e he=>?_
     conv_rhs=>rw[←image_id' (s:=e)]
     exact image_congr fun w hw=>m1S (fun h=>hz (m1g.mpr ⟨e,he,by simpa[h] using hw⟩)) (fun h=>hu (m1g.mpr ⟨e,he,by simpa[h] using hw⟩)))
    have jY:∑ z∈(univ.erase o)\U,kU (kl (swap z o) M)=(((univ.erase o)\U).card:ℝ)•kU M:=by rw[m1b rfl fun z hz=>by rw[ha6 (mem_sdiff.mp hz).2],fA,←Nat.cast_smul_eq_nsmul ℝ]
    have qY:(((univ.erase o)\U).card:ℝ)=c+1:=by rw[card_sdiff_of_subset hl,m1i (m1d o),f3,hc,zM M,m1u (by omega),m1u (by omega)];dsimp[c];push_cast;ring
    rw[haw,←sum_sdiff hl,jY,qY,show ((c+1)•kU M+∑ z∈U,kU (kl (swap z o) M))-kU M-c•kU M=∑ z∈U,kU (kl (swap z o) M) by ext p;simp;ring]
    exact sum_mem fun z hz=>qf (m1h ⟨_,by rcases m1g.mp hz with ⟨e,he,qb⟩;exact m1g.mpr ⟨e.image (swap z o),m1s.mpr ⟨e,he,rfl⟩,m1s.mpr ⟨z,qb,m1o z o⟩⟩,rfl⟩))
  (by simp) (fun _ _ _ _ ha hb=>by rw[m1k,smul_add,add_sub_add_comm];exact m1T ha hb) (fun a _ _ ha=>by rw[m1p,smul_comm c a,←smul_sub];exact m1Z _ a ha) hy
 let d:=(m1n o).mulVec x-c•x
 have hdo (w) (hw:w∈S):dotProduct d w=0:=by simp only[d,sub_dotProduct,smul_dotProduct,m1t];rw[m1y ((m1n o).mulVec x) w,fH (m1A o),ho _ (qe w hw),ho w hw];ring
 exact sub_eq_zero.mp ((g5 d).mp (by rw[d8];exact hdo d (q0 x hx)))
open Classical in
noncomputable def fC (a b:V):PM V->ℝ:=fun p=>if p.1 a=b then 1 else 0
open Classical in
noncomputable def d3 (o v a b:V):PM V->ℝ:=fun p=>if p.1 o=v/\p.1 a=b then 1 else 0
omit [Fintype V] in
lemma bU {a b:V} (hab:a≠b):fC a b=kU (m1w ⟨{a,b},card_pair hab⟩):=by
 classical
 ext p;simp[fC,kU,m1X,dm hab]
lemma fJ {o v:V} (hov:o≠v):(m1n o).mulVec (fC o v)=(fun _=>1)-fC o v:=by
 classical
 ext p;rw[gh,gy];simp only[fC]
 have hq (w:V) (hw:w≠o):(zq (swap (p.1 o) w) p).1 o=w:=by simp[m1S (qC p o).symm hw.symm]
 rw[m1b rfl fun w hw=>by rw[hq w (m1f.mp (m1f.mp hw).2).1]]
 by_cases h:p.1 o=v
 · rw[if_pos h,sub_self];exact sum_eq_zero fun w hw=>if_neg fun he=>(m1f.mp hw).1 (h▸he)
 · rw[if_neg h,sub_zero,gx v (fun _ _ hn=>if_neg hn) (fun hn=>absurd (m1f.mpr ⟨Ne.symm h,m1f.mpr ⟨hov.symm,m1d _⟩⟩) hn),if_pos rfl]
lemma g8 (o:V):(fun _:PM V=>(1:ℝ))∈dn 1 o:=by
 classical
 rw[show (fun _:PM V=>(1:ℝ))=∑ v:{v:V // v≠o},kU (m1w (m1B o v)) by
  ext p;rw[Finset.sum_apply,show (∑ v:{v:V // v≠o},kU (m1w (m1B o v)) p)=∑ v:{v:V // v≠o},if p.1 o=v.1 then (1:ℝ) else 0 from m1b rfl fun v _=>by simp only[kU,m1X,m1B,dm v.2.symm],
    gx (⟨p.1 o,qC p o⟩:{v:V // v≠o}) (fun _ _ h=>if_neg fun e=>h (m1a e.symm)) (fun h=>absurd (m1d _) h),if_pos rfl]]
 exact sum_mem fun v _=>m1h ⟨_,m1g.mpr ⟨{o,v.1},by simp[m1w,m1B],by simp⟩,rfl⟩
omit [DecidableEq V] in
lemma l2 {A:Matrix (PM V) (PM V) ℝ} {v:ℝ} {S:Set (PM V->ℝ)} (hS:∀ f∈S,∃ c:ℝ,A.mulVec f+v•f=fun _=>c) {x:PM V->ℝ} (hx:x∈span ℝ S):∃ c:ℝ,A.mulVec x+v•x=fun _=>c:=
 span_induction hS ⟨0,by ext;simp⟩
  (fun _ _ _ _ ⟨c1,h1⟩ ⟨c2,h2⟩=>⟨c1+c2,by ext p;have:=m12 h1 p;have:=m12 h2 p;simp[m1k] at *;linarith⟩)
  (fun a _ _ ⟨c,h⟩=>⟨a*c,by ext p;have hp:=m12 h p;simp only[m1p,gH,gw,m1t] at hp ⊢;rw[mul_left_comm v a,←mul_add,hp]⟩) hx
lemma l3 (o:V) {x:PM V->ℝ} (hx:x∈dn 1 o):∃ c:ℝ,(m1n o).mulVec x+x=fun _=>c:=by
 simpa using l2 (v:=1) (by
  rintro _ ⟨M,hu,rfl⟩;rcases m1g.mp hu with ⟨e0,hC,hI⟩;obtain⟨v,hv,h7⟩:=gK (M.2.2.1 e0 hC) hI
  have hM:M=m1w ⟨{o,v},card_pair hv.symm⟩:=m1a (by rw[show M.1={e0} from eq_singleton_iff_unique_mem.mpr ⟨hC,fun e he=>by by_contra hn;have:=card_le_card (insert_subset hC (singleton_subset_iff.mpr he));rw[card_pair (Ne.symm hn),M.2.1] at this;omega⟩,h7];rfl)
  exact⟨1,by rw[one_smul,hM,←bU hv.symm,fJ hv.symm];ext p;simp⟩) hx
lemma lA (o:V) {x:PM V->ℝ} (hx:x∈dn 1 o):(m1n o).mulVec x∈dn 1 o:=by
 obtain⟨c,hc⟩:=l3 o hx;rw[show (m1n o).mulVec x=c•(fun _=>(1:ℝ))-x by ext p;have:=m12 hc p;simp at this ⊢;linarith];exact m1I (m1Z _ c (g8 o)) hx
lemma m14 {k:ℕ} (hc:Fintype.card V=2*k) (o:V) {x:PM V->ℝ} (hi:x∈dn 1 o) (hx0:x∈zm 0):(m1n o).mulVec x=-x:=by
 obtain⟨c,h⟩:=l3 o hi;have jV:=lS hc h (m1T (m1v o 0 hx0) hx0);ext p;have:=m12 h p;simp[jV] at this ⊢;linarith
open Classical in
lemma l4 {k:ℕ} (hc:Fintype.card V=2*k) (hk:2<=k) (o:V) {x:PM V->ℝ} (hx:x∈dn 1 o):(m1K o k).mulVec x=(zW (k-1) {k-1}:ℝ)•x:=lz o _ fun v=>by
 let e:=m1B o v
 have j9:∃ c:ℝ,ze e x=fun _=>c:=span_induction (by
  rintro _ ⟨M,hu,rfl⟩;let f:=m1M.symm M;have j6:M=m1w f:=(m1M.apply_symm_apply M).symm
  have huf:o∈f.1:=by rcases m1g.mp hu with ⟨g,hg,hug⟩;rw[j6] at hg;simp[m1w] at hg;rwa[←hg]
  by_cases jb:f=e
  · exact⟨1,funext fun p'=>by simp[ze,j6,jb,kU,m1X,((zk e).symm p').2]⟩
  · exact⟨0,funext fun p'=>by simp only[ze,j6,kU,m1X];exact if_neg fun h=>jb (m1a ((fz f.2 _ h huf).trans (fz e.2 _ ((zk e).symm p').2 (by simp[e,m1B])).symm))⟩)
  ⟨0,rfl⟩ (fun _ _ _ _ ⟨c1,h1⟩ ⟨c2,h2⟩=>⟨c1+c2,funext fun p'=>congr_arg₂ (·+·) (m12 h1 p') (m12 h2 p')⟩) (fun a _ _ ⟨c,h⟩=>⟨a*c,funext fun p'=>m1G (a*·) (m12 h p')⟩) hx
 obtain⟨c,h9⟩:=j9;rw[h9,x3 (m1F hc (by omega:k=k-1+1) e)];rfl
lemma dF {A:Matrix (PM V) (PM V) ℝ} (h:∀ p q,A p q=if q≠p then 1 else 0) (x:PM V->ℝ):A.mulVec x=fun p=>(∑ q,x q)-x p:=by
 ext p;simp only[Matrix.mulVec,dotProduct,h,ite_mul,one_mul,zero_mul,←m1O];rw[show univ.filter (·≠p)=univ.erase p by ext;simp,sum_erase_eq_sub (m1d p)]
lemma lB (hc:Fintype.card V=2*2) {x:PM V->ℝ} (hx:x∈zm 0):(zO {2}).mulVec x=-x:=by
 classical
 have hrel (p q:PM V):zj {2} p q↔q≠p:=by
  have hj:¬ zj {2} p p:=fun h=>by rw[zj,kd] at h;have:=m1G (fun s:Multiset ℕ=>s.count 2) h;simp[Multiset.count_replicate] at this
  have j0:=m1U (show univ.filter (fun r=>zj {2} p r)⊆univ.erase p from fun r hr=>m1f.mpr ⟨fun h=>hj (h▸(m1e.mp hr).2),m1d _⟩) (by rw[zJ hc {2} p,kM,m1i (m1d p),f3,kI 2 hc];rfl)
  simpa using Finset.ext_iff.mp j0 q
 rw[dF (fun p q=>by simp[zO,hrel])];ext p;simp[(bG x).mp hx]
lemma lC (hc:Fintype.card V=2*2) (o:V) (x:PM V->ℝ):zg (m1n o) x=(∑ p,x p)^2-zc x:=by
 classical
 have huniq (p1 p2:PM V) (h:p1.1 o=p2.1 o):p1=p2:=by
  let e:xx V:=⟨{o,p1.1 o},card_pair (qC p1 o).symm⟩
  have h1:z5 e.1 p1:=(dm (qC p1 o).symm p1).mpr rfl;have h2:z5 e.1 p2:=(dm (qC p1 o).symm p2).mpr h.symm
  have hc1:Fintype.card (PM {w:V // w∉e.1})=1:=kI 1 (m1F hc rfl e)
  exact m1G Subtype.val ((zk e).injective (Fintype.card_le_one_iff.mp hc1.le (zk e ⟨p1,h1⟩) (zk e ⟨p2,h2⟩)))
 have qS (p q:PM V):m1n o p q=if q≠p then 1 else 0:=by
  simp only[m1n];by_cases h6:q≠p
  · rw[if_pos h6,if_pos ⟨fun h=>h6 (huniq p q h.symm).symm,huniq p _ (by simp[m1S (qC p o).symm (qC q o).symm])⟩]
  · rw[if_neg h6,if_neg fun h=>h.1 (by rw[not_not.mp h6])]
 rw[zg,dF qS,dotProduct,zc];simp_rw[mul_sub,g3,←sum_mul,sq]
lemma mF:∀ {k:ℕ} {V:Type u} [Fintype V] [DecidableEq V],Fintype.card V=2*k->2<=k->∀ (o:V) (x:PM V->ℝ),-((k:ℝ)-1)*zc x<=zg (m1n o) x:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ hk;omega
 | succ m ih =>
  intro V _ _ hc hk o x;by_cases hm:m=1
  · subst hm;rw[lC hc o x];push_cast;linarith[gg (∑ p,x p)]
  · have qi:=lx hc (by omega) o (x:=x) (c:=-((m:ℝ)-1)) fun e=>ih (m1F hc rfl e.1) (by omega) ⟨o,e.2⟩ (ze e.1 x)
    have:(2:ℝ)<=m:=by exact_mod_cast (by omega:2<=m)
    exact m1j (by push_cast;linarith:((m:ℝ)-1)*(-(((m+1:ℕ):ℝ)-1)*zc x)<=((m:ℝ)-1)*zg (m1n o) x) (by linarith)
lemma mG:∀ {k:ℕ} {V:Type u} [Fintype V] [DecidableEq V],Fintype.card V=2*k->2<=k->∀ (o:V) {x:PM V->ℝ},x∈zm 0->zg (m1n o) x<=(2*(k:ℝ)-4)*zc x:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ hk;omega
 | succ m ih =>
  intro V _ _ hc hk o x hx;by_cases hm:m=1
  · subst hm;rw[lC hc o x,(bG x).mp hx];push_cast;linarith[bk x]
  · obtain⟨x1,xp,hx1,h10,hU,rfl,hG,hj⟩:=lu 1 hc (by omega) (by omega) o hx
    obtain⟨xW,hi,xR,h8,rfl⟩:=g4 (dn 1 o) x1;have j7:dn 1 o<=qw 1:=span_le.mpr (by rintro _ ⟨M,_,rfl⟩;exact m1h ⟨M,rfl⟩)
    have jP:xR∈zm 0:=by rw[bG];simpa[dotProduct] using h8 _ (g8 o)
    have j8:xW∈zm 0:=by rw[show xW=(xW+xR)-xR by abel];exact m1I h10 jP
    have jN:xR∈qw 1:=by rw[show xR=(xW+xR)-xW by abel];exact m1I hx1 (j7 hi)
    have h2m:(2:ℝ)<=m:=by exact_mod_cast (by omega:2<=m)
    have hq1:zg (m1n o) (xW+xR)<=(2*((m+1:ℕ):ℝ)-4)*zc (xW+xR):=by
     rw[lj (m1A o) (dn 1 o) (fun _=>lA o) hi h8,gf (by rw[m1y];exact h8 xW hi),show zg (m1n o) xW=-zc xW by rw[zg,m14 hc o hi j8,dotProduct_neg,←d8],
       m17 (l1 hc (by omega:1 < m+1) o (dn 1 o) le_rfl (fun _=>lA o) jN h8)];push_cast;nlinarith[bk xW]
    have q2:zg (m1n o) xp<=(2*((m+1:ℕ):ℝ)-4)*zc xp:=
     m1j (by have hle:=lw hc (by omega) o (c:=2*(m:ℝ)-4) fun e=>ih (m1F hc rfl e.1) (by omega) ⟨o,e.2⟩ (dS e.1 hU);push_cast;nlinarith[bk xp]:((m:ℝ)-1)*zg (m1n o) xp<=((m:ℝ)-1)*((2*((m+1:ℕ):ℝ)-4)*zc xp)) (by linarith)
    rw[hG,hj];linarith
lemma mH {V:Type u} [Fintype V] [DecidableEq V] {k:ℕ} (hc:Fintype.card V=2*k) (hk:3<=k) (o:V) {x:PM V->ℝ} (hx:x∈zm 0):zc ((m1n o).mulVec x)<=(2*(k:ℝ)-4)^2*zc x:=by
 have:(3:ℝ)<=k:=by exact_mod_cast hk
 exact gI (m1A o) (zm 0) (fun _=>m1v o 0) (by linarith) (fun y hy=>⟨by nlinarith[mF hc (by omega) o y,bk y],mG hc (by omega) o hy⟩) hx
lemma l5 {k:ℕ} (hc:Fintype.card V=2*k) (hk:1<=k):(fun _:PM V=>(1:ℝ))∈qw 1:=
 wt hc hk (m1h ⟨⟨(∅:Finset (Finset V)),by simp⟩,by ext p;simp[kU,zP]⟩)
lemma l6 {k:ℕ} (hc:Fintype.card V=2*k) (hk:2<=k) {x:PM V->ℝ} (hx1:x∈qw 1) (hx0:x∈zm 0):(zO {k}).mulVec x=-(zW (k-1) {k-1}:ℝ)•x:=by
 let v':ℝ:=zW (k-1) {k-1}
 obtain⟨c,h⟩:=l2 (A:=zO {k}) (v:=v') (by
  rintro _ ⟨M,rfl⟩;let e:=m1M.symm M;have jB:M=m1w e:=(m1M.apply_symm_apply M).symm;obtain⟨a,ha⟩:=card_pos.mp (by rw[e.2];omega:0<e.1.card)
  let c0:ℝ:=(∑ p,kU M p)/(zA k:ℝ);let f:=kU M-fun _=>c0;have jn:(Fintype.card (PM V):ℝ)=(zA k:ℝ):=by exact_mod_cast kI k hc
  have h6:(zA k:ℝ)≠0:=ne_of_gt (m10 k);have hf0:f∈zm 0:=by rw[bG];simp only[f,gy,g3,fA,f3,m1N,jn,c0];field_simp;ring
  have qh:f∈dn 1 a:=m1I (m1h ⟨M,m1g.mpr ⟨e.1,by rw[jB];simp[m1w],ha⟩,rfl⟩) (by convert m1Z (dn 1 a) c0 (g8 a) using 1;ext p;simp)
  have qH:(zO {k}).mulVec f=-v'•f:=by rw[(gL hc hk a).1,←m1x,m14 hc a qh hf0,lN,l4 hc hk a qh];simp[v',neg_smul]
  exact⟨((zW k {k}:ℝ)+v')*c0,by rw[show kU M=f+fun _=>c0 by ext p;simp[f],m1k,qH,x3 hc {k} c0];ext p;simp;ring⟩) hx1
 have jV:=lS hc h (m1T (g0 hc (by omega) (dZ _) (ge _) x hx0) (m1Z _ v' hx0));ext p;have:=m12 h p;simp[jV,v'] at this ⊢;linarith
lemma mI {k:ℕ} (hc:Fintype.card V=2*k) (hk:2<=k) (e:xx V) {x:PM V->ℝ} (hx:x∈qw 1):ze e x∈qw 1:=span_induction (by
 rintro _ ⟨M,rfl⟩;let f:=m1M.symm M;have j6:M=m1w f:=(m1M.apply_symm_apply M).symm
 classical
 by_cases jb:f=e
 · rw[show ze e (kU M)=fun _=>1 from funext fun p'=>by simp[ze,j6,jb,kU,m1X,((zk e).symm p').2]];exact l5 (m1F hc (by omega:k=k-1+1) e) (by omega)
 · by_cases hd:Disjoint e.1 f.1
   · rw[show ze e (kU M)=kU (m1w (fB e f.2 hd)) from funext fun p'=>by simp only[ze,j6,kU,m1X,ls e f.2 hd]];exact m1h ⟨_,rfl⟩
   · rw[show ze e (kU M)=0 from funext fun p'=>by simp only[ze,j6,kU,m1X,Pi.zero_apply];exact if_neg fun h=>let ⟨u,jk,hu2⟩:=lO.mp hd;jb (m1a ((fz f.2 _ h hu2).trans (fz e.2 _ ((zk e).symm p').2 jk).symm))];exact zero_mem _)
 (zero_mem _) (fun _ _ _ _=>m1T) (fun c _ _=>m1Z _ c) hx
end M1d
lemma vv {V:Type*} [Fintype V] [DecidableEq V] {k:ℕ} (hcard:Fintype.card V=2*k) (hk:2≤ k) {x:PM V→ℝ} (hx:x∈ zm 0):zc ((zO ({k}:Multiset ℕ)).mulVec x)≤((zW k {k}:ℝ)/(2*((k:ℝ)-1)))^2*zc x:=by
 induction k generalizing V with
 | zero=>omega
 | succ m ih =>
  by_cases hm:m=1
  · subst hm;rw[lB hcard hx,kM,show zc (-x)=zc x by simp[zc]];norm_num
  · let o:V:=Classical.choice (m18.mp (by omega));let vm:ℝ:=zW m {m}
    obtain⟨xW,hi,xP,hF,rfl⟩:=g4 (dn 1 o) x;have jo:xP∈zm 0:=by rw[bG];simpa[dotProduct] using hF _ (g8 o)
    have j8:xW∈zm 0:=by rw[show xW=(xW+xP)-xP by abel];exact m1I hx jo
    have ju:=gL hcard (by omega:2<=m+1) o
    have j4:(zO {m+1}).mulVec xW=-vm•xW:=by rw[ju.1,←m1x,m14 hcard o hi j8,lN,l4 hcard (by omega) o hi];simp[vm,neg_smul]
    have h0:zc ((zO {m+1}).mulVec xW)=vm^2*zc xW:=by rw[j4];simp only[zc,gw,m1t,m1r];exact m1b rfl fun _ _=>by ring
    have jc:zc ((zO {m+1}).mulVec xP)<=(vm/(2*((m:ℝ)-1)))^2*zc ((m1n o).mulVec xP):=by
     rw[ju.1,←m1x,ly o,←lr o,m1r]
     refine f0 fun v _=>ih (m1F hcard rfl _) (by omega) (by rw[bG,←lt];have h:=hF _ (lA o (m1h ⟨m1w (m1B o v),m1g.mpr ⟨{o,v.1},by simp[m1w,m1B],by simp⟩,rfl⟩));rw[←fH (m1A o),m1y] at h;simpa[xc,dotProduct,mul_comm] using h)
    have h1:zc ((zO {m+1}).mulVec xP)<=vm^2*zc xP:=by
     have:(2:ℝ)<=m:=by exact_mod_cast (by omega:2<=m)
     exact le_trans (le_trans jc (m1c (mH hcard (by omega) o jo) (gg _))) (le_of_eq (by push_cast;rw[show 2*((m:ℝ)+1)-4=2*((m:ℝ)-1) by ring];field_simp[show (m:ℝ)-1≠0 by linarith]))
    have jp:dotProduct ((zO {m+1}).mulVec xW) ((zO {m+1}).mulVec xP)=0:=by rw[fH (dZ _) _ xP,j4,m1p,j4,m1Q,m1Q,m1t,m1t,hF xW hi];ring
    have je:(zW (m+1) {m+1}:ℝ)/(2*(((m+1:ℕ):ℝ)-1))=vm:=by
     have jl:(zW (m+1) {m+1}:ℝ)=2*(m:ℝ)*vm:=by dsimp[vm];exact_mod_cast m1L (by omega:1<=m)
     have:(m:ℝ)≠0:=by exact_mod_cast (by omega:m≠0)
     rw[jl];push_cast;rw[show (m:ℝ)+1-1=m by ring];field_simp
    rw[m1k,gf jp,gf (by rw[m1y];exact hF xW hi),je];nlinarith
lemma vr {V:Type*} [Fintype V] [DecidableEq V] {k:ℕ} (hcard:Fintype.card V=2*k) (hk:2≤ k) {x:PM V→ℝ} (hx:x∈ zm 0) : -((zW k {k}:ℝ)/(2*((k:ℝ)-1)))*zc x≤ zg (zO ({k}:Multiset ℕ)) x∧zg (zO ({k}:Multiset ℕ)) x≤((zW k {k}:ℝ)/(2*((k:ℝ)-1)))*zc x:=
 lm (div_nonneg (gG _) (by have:(2:ℝ)<=k:=(by exact_mod_cast hk);linarith)) (vv hcard hk hx)
section M1e
variable {V:Type*} [Fintype V] [DecidableEq V]
def f5 (o:V):Submodule ℝ (PM V->ℝ):=qw 1⊔dn 2 o
omit [Fintype V] in
lemma c9 (o v a b:V):d3 o v a b=d3 o v b a:=by
 classical
 ext p;simp only[d3];exact if_congr (and_congr_right fun _=>⟨fa p,fa p⟩) rfl rfl
omit [Fintype V] in
lemma cO {o v a b:V} (hov:o≠v) (hoa:o≠a) (hob:o≠b) (hva:v≠a) (hvb:v≠b) (hab:a≠b):d3 o v a b∈dn 2 o:=by
 classical
 let e1:Finset V:={o,v};let e2:Finset V:={a,b}
 have hd:Disjoint e1 e2:=by simp[e1,e2,hoa.symm,hob.symm,hva.symm,hvb.symm]
 have hne:e1≠e2:=fun h=>by have hm:o∈e2:=(by rw[←h];simp[e1]);simp[e2,hoa,hob] at hm
 let M:zB V 2:=⟨{e1,e2},card_pair hne,fun g hg=>by rcases fI.mp hg with rfl | h;exact card_pair hov;rw[m1C.mp h];exact card_pair hab,
  fun _ h1 _ h2 hn=>by rcases fI.mp h1 with rfl | h1<;>rcases fI.mp h2 with rfl | h2;exact(hn rfl).elim;rw[m1C.mp h2];exact hd;rw[m1C.mp h1];exact hd.symm;exact(hn (by rw[m1C.mp h1,m1C.mp h2])).elim⟩
 exact m1h ⟨M,m1g.mpr ⟨e1,mem_insert_self _ _,by simp[e1]⟩,funext fun p=>by simp[d3,kU,zP,M,e1,e2,dm hov,dm hab]⟩
omit [Fintype V] in
lemma dG {o:V} {M:zB V 2} (hu:o∈M.1.biUnion id):∃ v a b,o≠v/\o≠a/\o≠b/\v≠a/\v≠b/\a≠b/\kU M=d3 o v a b:=by
 classical
 rcases m1g.mp hu with ⟨e0,hC,hI⟩;obtain⟨v,jm,h7⟩:=gK (M.2.2.1 e0 hC) hI;obtain⟨e1,jr,j5⟩:=gK M.2.1 hC
 have js:e1∈M.1:=by rw[j5];simp
 obtain⟨a,b,jS,he1⟩:=card_eq_two.mp (M.2.2.1 e1 js);have hD {p q:V} (hp:p∈e0) (hq:q∈e1):p≠q:=fun h=>m1R.mp (M.2.2.2 hC js jr.symm) hp (h▸hq)
 exact⟨v,a,b,jm.symm,hD hI (by rw[he1];simp),hD hI (by rw[he1];simp),hD (by rw[h7];simp) (by rw[he1];simp),hD (by rw[h7];simp) (by rw[he1];simp),jS,funext fun p=>by simp[kU,zP,d3,j5,h7,he1,dm jm.symm,dm jS]⟩
lemma dH {o v a b:V} (hov:o≠v) (hoa:o≠a) (hob:o≠b) (hva:v≠a) (hvb:v≠b) (hab:a≠b):(m1n o).mulVec (d3 o v a b)=fC a b-d3 o v a b+d3 o b a v+d3 o a v b:=by
 classical
 ext p;rw[gh];simp only[gH,gy,d3,fC]
 have hq (w:V) (hw:w≠o):(zq (swap (p.1 o) w) p).1 o=w:=by simp[m1S (qC p o).symm hw.symm]
 rw[m1b rfl fun w hw=>by rw[hq w (m1f.mp (m1f.mp hw).2).1]]
 by_cases hv:p.1 o=v
 · rw[sum_eq_zero fun w hw=>if_neg fun h=>(m1f.mp hw).1 (hv▸h.1),hv];simp[hva,hvb]
 · rw[gx v (fun _ _ hn=>if_neg fun h=>hn h.1) (fun hn=>absurd (m1f.mpr ⟨Ne.symm hv,m1f.mpr ⟨hov.symm,m1d _⟩⟩) hn)]
   simp only[true_and,d9,m1H,←(swap (p.1 o) v).eq_symm_apply]
   by_cases ha:p.1 o=a
   · rw[ha,m1o,m1S hab.symm hvb.symm];have hpa:p.1 a≠b:=fun h=>hob ((fa p ha).symm.trans h);simp[hpa,hab]
   · by_cases hb:p.1 o=b
     · rw[hb,m1S hab hva.symm,m1o];have hpa:p.1 a≠b:=fun h=>hoa ((fa p hb).symm.trans (fa p h));simp[hpa,hab.symm]
     · rw[m1S (Ne.symm ha) hva.symm,m1S (Ne.symm hb) hvb.symm];simp[hv,ha,hb]
lemma l7 (o:V) {x:PM V->ℝ} (hx:x∈f5 o):(m1n o).mulVec x∈f5 o:=by
 rcases mem_sup.mp hx with ⟨y,hy,z,hz,rfl⟩;rw[m1k]
 refine m1T (mem_sup_left (m1E o 1 hy)) (span_induction (by
  rintro _ ⟨M,hu,rfl⟩;obtain⟨v,a,b,hov,hoa,hob,hva,hvb,hab,hM⟩:=dG hu
  rw[hM,dH hov hoa hob hva hvb hab]
  exact m1T (m1T (m1I (mem_sup_left (bU hab▸m1h ⟨_,rfl⟩)) (mem_sup_right (cO hov hoa hob hva hvb hab))) (mem_sup_right (cO hob hoa hov hab.symm hvb.symm hva.symm))) (mem_sup_right (cO hoa hov hob hva.symm hab hvb)))
  (by rw[Matrix.mulVec_zero];exact zero_mem _) (fun _ _ _ _ ha hb=>by rw[m1k];exact m1T ha hb) (fun c _ _ ha=>by rw[m1p];exact m1Z _ c ha) hz)
lemma mJ (o:V) {x:PM V->ℝ} (hi:x∈f5 o) (hx1:x∈zm 1) : -2*zc x<=zg (m1n o) x/\zg (m1n o) x<=1*zc x:=by
 let P (y:PM V->ℝ):=(m1n o).mulVec ((m1n o).mulVec y)+(m1n o).mulVec y-(2:ℝ)•y
 have qd (a b):P (a+b)=P a+P b:=by simp only[P,m1k,smul_add];abel
 have qP (c:ℝ) (a):P (c•a)=c•P a:=by simp only[P,m1p,smul_comm (2:ℝ) c,smul_add,smul_sub]
 have qO (y) (hy:y∈f5 o):P y∈qw 1:=by
  rcases mem_sup.mp hy with ⟨a,ha,b,hb,rfl⟩;rw[qd]
  refine m1T (m1I (m1T (m1E o 1 (m1E o 1 ha)) (m1E o 1 ha)) (m1Z _ 2 ha)) (span_induction (by
   rintro _ ⟨M,hu,rfl⟩;obtain⟨v,a,b,hov,hoa,hob,hva,hvb,hab,hM⟩:=dG hu
   have h1:=dH hov hoa hob hva hvb hab
   have h2:=dH hob hoa hov hab.symm hvb.symm hva.symm
   have h3:=dH hoa hov hob hva.symm hab hvb
   rw[c9 o a b v] at h2;rw[c9 o b v a] at h3
   rw[show P (kU M)=(m1n o).mulVec (fC a b)+fC a v+fC v b by rw[hM];dsimp only[P];rw[h1];simp only[m1k,Matrix.mulVec_sub];rw[h1,h2,h3];ext p;simp;ring]
   exact m1T (m1T (m1E o 1 (bU hab▸m1h ⟨_,rfl⟩)) (bU hva.symm▸m1h ⟨_,rfl⟩)) (bU hvb▸m1h ⟨_,rfl⟩))
   (by simp[P]) (fun _ _ _ _ ha hb=>by rw[qd];exact m1T ha hb) (fun c _ _ ha=>by rw[qP];exact m1Z _ c ha) hb)
 have qN:P x=0:=(g5 (P x)).mp (by rw[d8];exact(dT 1 (P x)).mp (m1I (m1T (m1v o 1 (m1v o 1 hx1)) (m1v o 1 hx1)) (m1Z _ 2 hx1)) _ (qO x hi))
 let y:=(m1n o).mulVec x;have hd:zc y+zg (m1n o) x-2*zc x=0:=by
  have:=m1G (dotProduct x) qN;simp only[P,dotProduct_sub,dotProduct_add,m1Q,dotProduct_zero,m1t] at this;rwa[fH (m1A o) x y,←d8,←d8] at this
 have hn (c:ℝ):0<=zc y+2*c*zg (m1n o) x+c^2*zc x:=by
  have:=bk (y+c•x);rwa[show zc (y+c•x)=zc y+2*c*zg (m1n o) x+c^2*zc x by simp only[zc,zg,dotProduct,gH,gw,m1t,m1r,←m1z];exact m1b rfl fun _ _=>by dsimp[y];ring] at this
 constructor<;>nlinarith[hn (-1),hn 2]
lemma l8 {k:ℕ} (hc:Fintype.card V=2*k) (hk:4<=k) (o:V) {x:PM V->ℝ} (hP:x∈qw 2) (hx1:x∈zm 1) : -2*zc x<=zg (m1n o) x/\zg (m1n o) x<=(2*(k:ℝ)-6)*zc x:=by
 obtain⟨xW,hi,xR,h8,rfl⟩:=g4 (f5 o) x;have j7:f5 o<=qw 2:=sup_le (wt hc (by omega)) (span_le.mpr (by rintro _ ⟨M,_,rfl⟩;exact m1h ⟨M,rfl⟩));have jQ:xR∈zm 1:=(dT 1 xR).mpr fun v hv=>h8 v (mem_sup_left hv);have jR:xW∈zm 1:=by rw[show xW=(xW+xR)-xR by abel];exact m1I hx1 jQ
 have jO:xR∈qw 2:=by rw[show xR=(xW+xR)-xW by abel];exact m1I hP (j7 hi)
 have hW:=mJ o hi jR
 rw[lj (m1A o) (f5 o) (fun _=>l7 o) hi h8,gf (by rw[m1y];exact h8 xW hi),
   m17 (l1 hc (by omega:2 < k) o (f5 o) le_sup_right (fun _=>l7 o) jO h8)]
 have:(4:ℝ)<=k:=by exact_mod_cast hk
 constructor<;>(push_cast;nlinarith[bk xW,bk xR])
lemma l9 (hc:Fintype.card V=2*3) (o:V) {x:PM V->ℝ} (hx:x∈zm 1):(m1n o).mulVec x=(-2:ℝ)•x:=
 lR (m1A o) (zm 1) (fun _=>m1v o 1) (fun y hy=>by
  have hp:=g6 hc o y;have hn:=g7 hc (by omega) o y
  have ht (e:{e:xx V // o∉e.1}):zg (m1n (⟨o,e.2⟩:{w:V // w∉e.1.1})) (ze e.1 y)=-zc (ze e.1 y):=by
   rw[lC (m1F hc rfl e.1) ⟨o,e.2⟩,(bG _).mp (dS e.1 hy)];ring
  simp_rw[ht,sum_neg_distrib] at hp;rw[hn] at hp;norm_num at hp;linarith) hx
lemma ma (hc:Fintype.card V=2*4) (o:V) {x:PM V->ℝ} (hx:x∈zm 2):(m1n o).mulVec x=(-3:ℝ)•x:=
 lR (m1A o) (zm 2) (fun _=>m1v o 2) (fun y hy=>by
  have hp:=g6 hc o y;have hn:=g7 hc (by omega) o y
  have ht (e:{e:xx V // o∉e.1}):zg (m1n (⟨o,e.2⟩:{w:V // w∉e.1.1})) (ze e.1 y)=-2*zc (ze e.1 y):=
   m17 (l9 (m1F hc rfl e.1) ⟨o,e.2⟩ (dS e.1 hy))
  simp_rw[ht,←m1r] at hp;rw[hn] at hp;norm_num at hp;linarith) hx
lemma mK (hc:Fintype.card V=2*4) {x:PM V->ℝ} (hx:x∈zm 2):(zO {4}).mulVec x=(-6:ℝ)•x:=by
 let o:V:=Classical.choice (m18.mp (by omega))
 rw[(gL hc (by omega) o).2,←m1x,lz o 2 fun v=>by
  have jC:=m1F hc rfl (m1B o v);let u1:{w:V // w∉(m1B o v).1}:=Classical.choice (m18.mp (by rw[jC];omega))
  rw[(gL jC (by omega) u1).2,←m1x,lz u1 (-1) fun v'=>by rw[lB (m1F jC rfl _) (dS _ (dS _ hx))];simp,
    m1p,l9 jC u1 (dS _ hx),smul_smul];norm_num,m1p,ma hc o hx,smul_smul];norm_num
lemma mb (hc:Fintype.card V=2*4) (o:V) {x:PM V->ℝ} (hx:x∈zm 1) : -3*zc x<=zg (m1n o) x/\zg (m1n o) x<=3*zc x:=by
 obtain⟨x2,xp,hP,h21,hO,rfl,hG,hj⟩:=lu 2 hc (by omega) (by omega) o hx;have h2:=l8 hc le_rfl o hP h21;rw[hG,hj,m17 (ma hc o hO)];norm_num at h2;constructor<;>nlinarith[bk x2,bk xp]
lemma mL:∀ {k:ℕ} {V:Type u} [Fintype V] [DecidableEq V],Fintype.card V=2*k->5<=k->∀ (o:V) {x:PM V->ℝ},x∈zm 1→-(2*(k:ℝ)-6)*zc x<=zg (m1n o) x/\zg (m1n o) x<=(2*(k:ℝ)-6)*zc x:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ hk;omega
 | succ m ih =>
  intro V _ _ hc hk o x hx1
  obtain⟨x2,xp,hP,h21,hO,rfl,hG,hj⟩:=lu 2 hc (by omega) (by omega) o hx1
  have h2:=l8 hc (by omega) o hP h21
  have jL:-(2*((m+1:ℕ):ℝ)-6)*zc xp<=zg (m1n o) xp/\zg (m1n o) xp<=(2*((m+1:ℕ):ℝ)-6)*zc xp:=by
   by_cases hm:m=4
   · subst hm;have ql:=lx hc (by omega) o (c:=-3) fun e=>(mb (m1F hc rfl e.1) ⟨o,e.2⟩ (dS e.1 hO)).1
     have qj:=lw hc (by omega) o (c:=3) fun e=>(mb (m1F hc rfl e.1) ⟨o,e.2⟩ (dS e.1 hO)).2
     norm_num at ql qj ⊢;constructor<;>linarith
   · have ql:=lx hc (by omega) o (c:=-(2*(m:ℝ)-6)) fun e=>(ih (m1F hc rfl e.1) (by omega) ⟨o,e.2⟩ (dS e.1 hO)).1
     have qj:=lw hc (by omega) o (c:=2*(m:ℝ)-6) fun e=>(ih (m1F hc rfl e.1) (by omega) ⟨o,e.2⟩ (dS e.1 hO)).2
     have:(5:ℝ)<=m:=by exact_mod_cast (by omega:5<=m)
     exact⟨m1j (by push_cast;nlinarith[bk xp]:((m:ℝ)-1)*(-(2*((m+1:ℕ):ℝ)-6)*zc xp)<=((m:ℝ)-1)*zg (m1n o) xp) (by linarith),
            m1j (by push_cast;nlinarith[bk xp]:((m:ℝ)-1)*zg (m1n o) xp<=((m:ℝ)-1)*((2*((m+1:ℕ):ℝ)-6)*zc xp)) (by linarith)⟩
  have:(4:ℝ)<=m:=by exact_mod_cast (by omega:4<=m)
  rw[hG,hj];constructor<;>(push_cast at *;nlinarith[bk x2])
open Classical in
lemma mM {k:ℕ} (z:PM V->ℝ):∑ o:V,zc ((m1K o k).mulVec z)=2*∑ e:xx V,zc ((zO {k-1}).mulVec (ze e z)):=by
 simp_rw[ly,lp (f:=fun e=>zc ((zO {k-1}).mulVec (ze e z)))];exact lT _
def g9 (e:xx V) (f':xx {w:V // w∉e.1}):zB V 2:=
 let f:=f'.1.image Subtype.val
 have hd:Disjoint e.1 f:=m1R.mpr fun _ hu h=>by rcases m1s.mp h with ⟨w,_,rfl⟩;exact w.2 hu
 have h6:e.1≠f:=fun h=>by obtain⟨u,hu⟩:=card_pos.mp (by rw[e.2];omega:0 < e.1.card);exact m1R.mp hd hu (by rwa[←h])
 ⟨{e.1,f},card_pair h6,fun g hg=>by rcases fI.mp hg with rfl | h;exact e.2;rw[m1C.mp h,m1V _ m13,f'.2],
  fun _ h1 _ h2 h=>by rcases fI.mp h1 with rfl | h1<;>rcases fI.mp h2 with rfl | h2;exact(h rfl).elim;rw[m1C.mp h2];exact hd;rw[m1C.mp h1];exact hd.symm;exact(h (by rw[m1C.mp h1,m1C.mp h2])).elim⟩
open Classical in
lemma mN (z:PM V->ℝ):∑ e:xx V,zc (xc 1 (ze e z))=2*zg (xS 2) z:=by
 have h1 (e:xx V):zc (xc 1 (ze e z))=∑ M:zB V 2,if e.1∈M.1 then (xc 2 z M)^2 else 0:=by
  rw[zc,←m1M.sum_comp,←m1O]
  refine sum_bij (fun f' _=>g9 e f') (fun _ _=>m1e.mpr ⟨m1d _,mem_insert_self _ _⟩) (fun f1 _ f2 _ he=>by
   have hT (f':xx {w:V // w∉e.1}):e.1∉({f'.1.image Subtype.val}:Finset (Finset V)):=fun h=>by obtain⟨u,hu⟩:=card_pos.mp (by rw[e.2];omega:0 < e.1.card);rcases m1s.mp (by rw[←m1C.mp h];exact hu) with ⟨w,_,rfl⟩;exact w.2 hu
   have hs:=m1G (·.erase e.1) (m1G Subtype.val he);change ({e.1,f1.1.image Subtype.val}:Finset (Finset V)).erase e.1=({e.1,f2.1.image Subtype.val}:Finset (Finset V)).erase e.1 at hs
   rw[erase_insert (hT f1),erase_insert (hT f2)] at hs;exact m1a (image_injective m13 (singleton_injective hs)))
   (fun M hM=>by
    have jt:=(m1e.mp hM).2;obtain⟨f,jb,j5⟩:=gK M.2.1 jt;have jD:f∈M.1:=(by rw[j5];simp);have hd:=M.2.2.2 jt jD jb.symm;refine⟨fB e (M.2.2.1 f jD) hd,m1d _,m1a ?_⟩;change ({e.1,(fB e (M.2.2.1 f jD) hd).1.image Subtype.val}:Finset (Finset V))=M.1
    rw[show (fB e (M.2.2.1 f jD) hd).1.image Subtype.val=f by ext u;simp only[fB,m1s,m1e,m1d,true_and];exact⟨by rintro⟨w,hw,rfl⟩;exact hw,fun hu=>⟨⟨u,disjoint_right.mp hd hu⟩,hu,rfl⟩⟩,j5])
   fun f' _=>m1G (·^2) (by
    let f:=f'.1.image Subtype.val;have hd:Disjoint e.1 f:=m1R.mpr fun _ hu h=>by rcases m1s.mp h with ⟨w,_,rfl⟩;exact w.2 hu
    have jh:f.card=2:=(by rw[m1V _ m13,f'.2]);change ∑ p',kU (m1w f') p'*z ((zk e).symm p').1=∑ p,kU (g9 e f') p*z p;simp only[kU,m1X]
    rw[show (∑ p',(if z5 f'.1 p' then (1:ℝ) else 0)*z ((zk e).symm p').1)=∑ p',(if z5 f ((zk e).symm p').1 then (1:ℝ) else 0)*z ((zk e).symm p').1 from
      m1b rfl fun p' _=>by rw[ls e jh hd p',show fB e jh hd=f' from m1a (by ext w;simp[fB,f,w.2])],f4 e (fun p=>(if z5 f p then (1:ℝ) else 0)*z p)]
    exact m1b rfl fun p _=>by rw[show zP (g9 e f') p↔z5 e.1 p/\z5 f p by simp[zP,g9,f]];by_cases h1:z5 e.1 p<;>by_cases h2:z5 f p<;>simp[h1,h2])
 simp_rw[h1];rw[sum_comm,kX,zc,m1r];exact m1b rfl fun M _=>by
  rw[←m1O,fA,m1N,show (univ.filter (fun e:xx V=>e.1∈M.1)).card=2 by rw[card_bij (fun e _=>e.1) (fun _ he=>(m1e.mp he).2) (fun _ _ _ _ h=>m1a h) (fun f hf=>⟨⟨f,M.2.2.1 f hf⟩,m1e.mpr ⟨m1d _,hf⟩,rfl⟩),M.2.1]];norm_num
lemma lD:zW 4 {4}=48:=by rw[m1L (by omega:1<=3),m1L (by omega:1<=2),kM]
lemma mc:zW 5 {5}=384:=by rw[m1L (by omega:1<=4),lD]
abbrev lE:Prop:=∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*4 →
 ∀ y:PM W->ℝ,y∈qw 2->y∈zm 1->-(1/8:ℝ)*(zW 4 {4}:ℝ)*zc y<=zg (zO {4}) y/\zg (zO {4}) y<=(1/12:ℝ)*(zW 4 {4}:ℝ)*zc y
abbrev md:Prop:=∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*5 →
 ∀ y:PM W->ℝ,y∈qw 2->y∈zm 1->-(1/16:ℝ)*(zW 5 {5}:ℝ)*zc y<=zg (zO {5}) y/\zg (zO {5}) y<=(1/16:ℝ)*(zW 5 {5}:ℝ)*zc y
abbrev mO:Prop:=∀ {k:ℕ},6<=k->∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*k →
 ∀ y:PM W->ℝ,y∈zm 1->zg (xS 2) y<=(2*(k:ℝ)-4)*(2*(k:ℝ)-6)*(zA (k-4):ℝ)*zc y
end M1e
section M1u
variable {V:Type u} [Fintype V] [DecidableEq V]
lemma mP {k:ℕ} (hc:Fintype.card V=2*k) (hk:5<=k) (o:V) {x:PM V->ℝ} (hx:x∈zm 1):zc ((m1n o).mulVec x)<=(2*(k:ℝ)-6)^2*zc x:=
 gI (m1A o) (zm 1) (fun _=>m1v o 1) (by have:(5:ℝ)<=k:=(by exact_mod_cast hk);linarith) (fun _=>mL hc hk o) hx
lemma me {k:ℕ} (hc:Fintype.card V=2*k) (hk:5<=k) (o:V) {z:PM V->ℝ} (hz:z∈zm 1):zc ((zO {k}).mulVec z)<=(2*(k:ℝ)-6)^2*zc ((m1K o k).mulVec z):=by
 let w:=(zO {k}).mulVec z;have hnw:zc w=dotProduct ((m1n o).mulVec w) ((m1K o k).mulVec z):=by
  rw[d8];change dotProduct w ((zO {k}).mulVec z)=_;rw[(gL hc (by omega) o).2,←m1x,fH (m1A o),m1y]
 have hsq:zc w^2<=((2*(k:ℝ)-6)^2*zc w)*zc ((m1K o k).mulVec z):=
  le_trans (by rw[hnw];exact lQ _ _) (mul_le_mul_of_nonneg_right (mP hc hk o (g0 hc (by omega) (dZ _) (ge _) z hz)) (bk _))
 rcases eq_or_lt_of_le (bk w) with h0 | hp;· rw[←h0];exact mul_nonneg (gg _) (bk _)
 · exact m1j (by nlinarith:zc w*zc w<=zc w*((2*(k:ℝ)-6)^2*zc ((m1K o k).mulVec z))) hp
lemma mf (hc:Fintype.card V=2*4) (h4:lE.{u}) {x:PM V->ℝ} (hx:x∈zm 1) : -(1/8:ℝ)*(zW 4 {4}:ℝ)*zc x<=zg (zO {4}) x/\zg (zO {4}) x<=(1/12:ℝ)*(zW 4 {4}:ℝ)*zc x:=by
 obtain⟨x2,xp,hP,h21,hO,rfl,hG,hj⟩:=gJ 2 hc (by omega) (by omega) {4} hx;have h2:=h4 hc x2 hP h21;rw[hG,hj,m17 (mK hc hO)];rw[lD] at h2 ⊢;norm_num at h2 ⊢;constructor<;>nlinarith[bk xp]
lemma mQ (hc:Fintype.card V=2*5) (h4:lE.{u}) (h5:md.{u}) {x:PM V->ℝ} (hx:x∈zm 1):zc ((zO {5}).mulVec x)<=((zW 5 {5}:ℝ)/(2*((5:ℝ)+1)))^2*zc x:=by
 have hq (y:PM V->ℝ) (hy:y∈zm 1):-((1/16:ℝ)*(zW 5 {5}:ℝ))*zc y<=zg (zO {5}) y/\zg (zO {5}) y<=((1/16:ℝ)*(zW 5 {5}:ℝ))*zc y:=by
  obtain⟨y2,yp,hy2,h21,hO,rfl,hG,hj⟩:=gJ 2 hc (by omega) (by omega) {5} hy;have h2:=h5 hc y2 hy2 h21;let o:V:=Classical.choice (m18.mp (by omega));have ht:zc ((m1K o 5).mulVec yp)<=((1/8:ℝ)*(zW 4 {4}:ℝ))^2*zc yp:=by
   rw[ly o,←lr o,m1r]
   refine f0 fun v _=>gI (dZ _) (zm 1) (g0 (m1F hc rfl _) (by omega) (dZ _) (ge _))
    (by positivity) (fun w hw=>by have h:=mf (m1F hc rfl _) h4 hw;have:(0:ℝ)<=zW 4 {4}:=gG _;exact⟨by linarith,by nlinarith[bk w]⟩) (dS _ hO)
  have hp:=lm (by positivity) (calc zc ((zO {5}).mulVec yp)<=(2*(5:ℝ)-6)^2*(((1/8:ℝ)*(zW 4 {4}:ℝ))^2*zc yp):=le_trans (me hc le_rfl o (li hc (by omega) (by omega) hO)) (m1c ht (gg _))
    _=((1/16:ℝ)*(zW 5 {5}:ℝ))^2*zc yp:=by rw[lD,mc];ring)
  rw[hG,hj];constructor<;>linarith
 exact le_trans (gI (dZ {5}) (zm 1) (g0 hc (by omega) (dZ _) (ge _)) (by positivity) hq hx) (mul_le_mul_of_nonneg_right (by rw[mc];norm_num) (bk x))
end M1u
lemma mR (h4:lE.{u}) (h5:md.{u}) (hG2:mO.{u}):∀ {k:ℕ},5<=k->∀ {V:Type u} [Fintype V] [DecidableEq V],Fintype.card V=2*k→∀ {z:PM V->ℝ},z∈zm 1->zc ((zO {k}).mulVec z)<=((zW k {k}:ℝ)/(2*((k:ℝ)+1)))^2*zc z:=by
 intro k;induction k with
 | zero=>intro hk;omega
 | succ m ih =>
  intro hk V _ _ hc z hz;by_cases hm:m=4
  · subst hm;exact mQ hc h4 h5 hz
  · have qm:5<=m:=by omega
    have hmr:(5:ℝ)<=m:=by exact_mod_cast qm
    let k:=m+1;let K:ℝ:=k;let M:ℝ:=m;let vm:ℝ:=zW m {m};let w:=(zO {k}).mulVec z
    have jA:K=M+1:=by simp[K,M,k]
    have hsu:K*zc w<=(2*K-6)^2*∑ e:xx V,zc ((zO {m}).mulVec (ze e z)):=by
     have qF:(2*K)*zc w<=(2*K-6)^2*∑ o:V,zc ((m1K o k).mulVec z):=by
      rw[show (2*K)*zc w=∑ _:V,zc w by rw[fA,f3,m1N,show (Fintype.card V:ℝ)=2*K by dsimp only[K];exact_mod_cast hc],m1r]
      exact f0 fun o _=>me hc (by omega) o hz
     rw[mM z] at qF;change _<=(2*K-6)^2*∑ e:xx V,zc ((zO {k-1}).mulVec (ze e z));linarith
    let c1:ℝ:=1/(2*(K-2))^2;let c2:ℝ:=1/(2*K)^2;let r:ℝ:=4*(K-3)/(2*K-7);let F:ℝ:=(c1-c2)*r+c2*K
    have jW:0<=c1-c2:=sub_nonneg.mpr (one_div_le_one_div_of_le (by nlinarith) (by nlinarith))
    have hE (e:xx V):∃ s1:ℝ,zc ((zO {m}).mulVec (ze e z))<=vm^2*((c1-c2)*s1+c2*zc (ze e z))/\(2*K-4)*(zA (k-3):ℝ)*s1=zc (xc 1 (ze e z)):=by
     have h9:=m1F hc rfl e;obtain⟨z1,zp,j3,h10,hU,j0,_,hj⟩:=gJ 1 h9 (by omega) (by omega) {m} (dS e hz)
     refine⟨zc z1,?_,?_⟩
     · have hdA:dotProduct ((zO {m}).mulVec z1) ((zO {m}).mulVec zp)=0:=by rw[fH (dZ _) _ zp];exact(dT 1 zp).mp hU _ (gZ h9 (by omega) (ge _) _ (gZ h9 (by omega) (ge _) z1 j3))
       have h1:=vv h9 (by omega) h10;have h2:=ih qm h9 hU
       rw[show (vm/(2*(M-1)))^2=vm^2*c1 by dsimp only[c1];rw[jA,show M+1-2=M-1 by ring,div_pow,one_div,div_eq_mul_inv]] at h1
       rw[show (vm/(2*(M+1)))^2=vm^2*c2 by dsimp only[c2];rw[jA,div_pow,one_div,div_eq_mul_inv]] at h2
       rw[j0,m1k,gf hdA];rw[show zc zp=zc (ze e z)-zc z1 by linarith] at h2;rw[←j0];linarith
     · rw[j0,lU hU,←kX,vc h9 (by omega) j3 h10,show m-2=k-3 by omega];change _=(2*M-2)*_*_;rw[jA];ring
    choose s1 hs1 hB1 using hE
    have qQ:∑ e,s1 e<=r*zc z:=by
     have jd:(zA (k-3):ℝ)=(2*K-7)*(zA (k-4):ℝ):=by dsimp only[K];rw[show k-3=(k-4)+1 by omega,ll,m1u (by omega:4<=k)];push_cast;ring
     have hm1:((2*K-4)*(2*K-7)*(zA (k-4):ℝ))*∑ e,s1 e<=2*((2*K-4)*(2*K-6)*(zA (k-4):ℝ)*zc z):=
      calc _=∑ e,(2*K-4)*(zA (k-3):ℝ)*s1 e:=by rw[m1r];exact m1b rfl fun _ _=>by rw[jd];ring
       _=∑ e,zc (xc 1 (ze e z)):=m1b rfl fun e _=>hB1 e
       _=2*zg (xS 2) z:=mN z
       _<=_:=m1c (hG2 (by omega) hc z hz) (by norm_num)
     have:2*K-7≠0:=by linarith
     refine m1j (a:=(2*K-4)*(2*K-7)*(zA (k-4):ℝ)) ?_ (mul_pos (mul_pos (by linarith) (by linarith)) (m10 (k-4)))
     calc _<=_:=hm1
      _=_:=by dsimp only[r];field_simp;ring
    have hse:∑ e,zc ((zO {m}).mulVec (ze e z))<=vm^2*F*zc z:=
     calc _<=∑ e,_:=f0 fun e _=>hs1 e
      _=vm^2*((c1-c2)*(∑ e,s1 e)+c2*(K*zc z)):=by rw[←m1r,m1z,←m1r,←m1r,m1W hc z]
      _<=vm^2*((c1-c2)*(r*zc z)+c2*(K*zc z)):=m1c (add_le_add (m1c qQ jW) le_rfl) (gg _)
      _=_:=by dsimp only[F];ring
    have jx:(2*K-6)^2*F<=K*((K-1)/(K+1))^2:=by
     let d:ℝ:=K-6;have hd:0<=d:=by linarith
     have hK:K=d+6:=by dsimp only[d];ring
     have hp:0<=(4*d^7+128*d^6+1715*d^5+12512*d^4+53899*d^3+137586*d^2+192960*d+114480)/((d+4)^2*(d+6)^2*(d+7)^2*(2*d+5)):=by positivity
     rw[←sub_nonneg];refine le_trans hp (le_of_eq ?_);dsimp only[F,c1,c2,r];rw[hK,show d+6-2=d+4 by ring,show 2*(d+6)-7=2*d+5 by ring];field_simp;ring
    have je:((zW k {k}:ℝ)/(2*(K+1)))^2=vm^2*((K-1)/(K+1))^2:=by
     have jl:(zW k {k}:ℝ)=2*M*vm:=by dsimp only[M,vm];exact_mod_cast m1L (by omega:1<=m)
     have:M+1+1≠0:=by linarith
     rw[jl,jA];field_simp;ring
    rw[je];refine m1j (a:=K) ?_ (by linarith)
    calc K*zc w<=(2*K-6)^2*(vm^2*F*zc z):=le_trans hsu (m1c hse (gg _))
     _=vm^2*zc z*((2*K-6)^2*F):=by ring
     _<=vm^2*zc z*(K*((K-1)/(K+1))^2):=m1c jx (mul_nonneg (gg _) (bk _))
     _=_:=by ring
lemma v4 {V:Type u} [Fintype V] [DecidableEq V] {n:ℕ} (hcard:Fintype.card V=2*n) (hn:3≤ n) (hn4:n≠4) (hV2_4:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*4→∀ y:PM W→ℝ,y∈ qw 2→ y∈ zm 1→-(1/8:ℝ)*(zW 4 {4}:ℝ)*zc y≤ zg (zO {4}) y∧zg (zO {4}) y≤(1/12:ℝ)*(zW 4 {4}:ℝ)*zc y) (hV2_5:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*5→∀ y:PM W→ℝ,y∈ qw 2→ y∈ zm 1→-(1/16:ℝ)*(zW 5 {5}:ℝ)*zc y≤ zg (zO {5}) y∧zg (zO {5}) y≤(1/16:ℝ)*(zW 5 {5}:ℝ)*zc y) (hG2:∀ {k:ℕ},6≤ k→∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*k→∀ y:PM W→ℝ,y∈ zm 1→ zg (xS 2) y≤(2*(k:ℝ)-4)*(2*(k:ℝ)-6)*(zA (k-4):ℝ)*zc y) {x:PM V→ℝ} (hx:x∈ zm 0):zg (zO ((n-1) ::ₘ {1})) x≤(zW n ((n-1) ::ₘ {1}):ℝ)*(1/(2*(n:ℝ)))*zc x:=by
 let k:=n-1;let μ:Multiset ℕ:=k::ₘ{1};let N:ℝ:=n;let K:ℝ:=k;let vk:ℝ:=zW k {k};let T:ℝ:=1/(2*N);have qk:2<=k:=by omega
 have h0:μ.sum=n:=by simp[μ,k];omega
 have h1:∀ t∈μ,0 < t:=fun t ht=>by simp only[μ,Multiset.mem_cons,Multiset.mem_singleton] at ht;rcases ht with rfl | rfl<;>omega
 have hN:μ.count 1=1:=by simp[μ,show ¬((1:ℕ)=k) by omega]
 have hh:μ.erase 1={k}:=by rw[show μ=1::ₘ{k} from (Multiset.cons_swap 1 k 0).symm,Multiset.erase_cons_head]
 have jl:(zW n μ:ℝ)=N*vk:=by have h:=xH (by omega:1<=n) h0 h1;rw[hN,hh,one_mul] at h;dsimp only[N,vk,k];exact_mod_cast h
 have q7:0<=vk*T:=by dsimp only[vk,T,N];positivity
 obtain⟨x1,xp,hx1,h10,hU,rfl,hG,hj⟩:=gJ 1 hcard (by omega) (by omega) μ hx;have h8:zg (zO μ) x1<=(zW n μ:ℝ)*T*zc x1:=by
  have qo:(3:ℝ)<=(n:ℝ):=by exact_mod_cast hn
  have h2:K=N-1:=by dsimp only[K,N];rw[m1u (by omega:1<=n)];norm_num
  have hτ:-(1/(2*K-2))<=1:=by linarith[div_nonneg (show (0:ℝ)<=1 by norm_num) (show (0:ℝ)<=2*K-2 by linarith)]
  have h3:vk=(2*K-2)*(zW (k-1) {k-1}:ℝ):=by
   have h:(zW k {k}:ℝ)=2*((k-1:ℕ):ℝ)*(zW (k-1) {k-1}:ℝ):=(by exact_mod_cast (show k-1+1=k by omega)▸m1L (by omega:1<=k-1));rw[m1u (by omega:1<=k)] at h;dsimp only[vk,K];push_cast at h;linarith
  have hV:=m16 hcard hn h0 h1 hτ h10 fun e hy0=>by
   rw[hh];have h9:=m1F hcard (by omega:n=k+1) e;have qa:(fun p'=>ze e x1 p'-(∑ q',ze e x1 q')/(zA (n-1):ℝ))∈qw 1 :=
    m1I (mI hcard (by omega) e hx1) (by convert m1Z (qw 1) ((∑ q',ze e x1 q')/(zA (n-1):ℝ)) (l5 h9 (by omega)) using 1;ext p';simp)
   rw[m17 (l6 h9 qk qa hy0)];change -(zW (k-1) {k-1}:ℝ)*_<=vk*_*_;rw[show -(zW (k-1) {k-1}:ℝ)=vk*-(1/(2*K-2)) by rw[h3,mul_neg,mul_one_div,mul_comm (2*K-2),mul_div_cancel_right₀ _ (by linarith)]]
  rw[hN,hh,Nat.cast_one,one_mul,show (1 - -(1/(2*K-2)))*((2*N-2)/(2*N-3))+N*-(1/(2*K-2))=1/2 by
   rw[h2,show 2*(N-1)-2=2*(N-2) by ring];have:2*N-3≠0:=by linarith
   have:N-2≠0:=by linarith
   field_simp;ring] at hV
  have:N≠0:=by linarith
  calc zg (zO μ) x1<=vk*(1/2)*zc x1:=hV
   _=_:=by rw[jl];dsimp only[T];field_simp
 have q2:zg (zO μ) xp<=(zW n μ:ℝ)*T*zc xp:=by
  have hp:=kh hcard h0 h1 xp;rw[hN,hh,Nat.cast_one,one_mul] at hp
  calc zg (zO μ) xp=∑ e:xx V,zg (zO {k}) (ze e xp):=hp.symm
   _<=∑ e:xx V,vk*T*zc (ze e xp):=f0 fun e _=>by
     have h9:=m1F hcard (by omega:n=k+1) e;obtain⟨y1,yp,qa,h10,hp1',_,hqs',hns'⟩:=gJ 1 h9 (by omega) (by omega) {k} (dS e hU);have h5:zg (zO {k}) y1<=vk*T*zc y1:=by
      rw[m17 (l6 h9 qk qa h10)];have:(0:ℝ)<=zW (k-1) {k-1}:=gG _;nlinarith[bk y1]
     have h6:zg (zO {k}) yp<=vk*T*zc yp:=by
      by_cases hk2e:k=2
      · rw[hk2e] at h9 ⊢;rw[zg,lB h9 (li h9 (by omega) (by omega) hp1'),dotProduct_neg,←d8];nlinarith[bk yp]
      · by_cases hk4e:k=4
        · have h7:n=5:=by omega
          rw[hk4e] at h9 ⊢;have h4:=(mf h9 hV2_4 hp1').2;dsimp only[vk,T,N];rw[hk4e,h7];have:(0:ℝ)<=zW 4 {4}:=gG _;nlinarith[bk yp]
        · have qn:=mR hV2_4 hV2_5 hG2 (by omega) h9 hp1'
          rw[show (vk/(2*(K+1)))^2=(vk*T)^2 by rw[show K+1=N by dsimp only[K,N];exact_mod_cast (by omega:k+1=n)];dsimp only[T];ring] at qn;exact(lm q7 qn).2
     rw[hqs',hns'];linarith
   _=vk*T*(N*zc xp):=by rw[←m1r,m1W hcard xp]
   _=_:=by rw[jl];ring
 rw[hG,hj];linarith
end M1
end
section
open Finset
section M2
open Finset
abbrev m2E := @Subtype.ext
abbrev m2I := @mem_image
abbrev m2F := @mem_filter
abbrev m2D := @disjoint_left
abbrev m2C := @sum_congr
abbrev m2P := @zl
abbrev m2U := @mem_univ
abbrev m2W := @mem_powerset
abbrev m2B := @mem_biUnion
abbrev m2J := @card_image_of_injective
abbrev m2S := @Subtype.val_injective
def yO (m r:ℕ):ℕ:=∑ a∈ range (r+1),r.choose a*zA (r-a)*zA (m-2*r+a)
def dI (m r:ℕ):ℕ:=∑ a∈ range (r+1),r.choose a*zA (m-2*r+a)
def yZ (m r:ℕ):ℕ:=if m < 2*r then 0 else yO m r
def wY (m r:ℕ):ℤ:=
 if r=0 then (zA m:ℤ) else if m < 2*r then 0 else 2*(dI m r:ℤ)-(yO m r:ℤ)
lemma dU {m:ℕ} (hm:4≤ m):yZ m 2=(2*m-4)*(2*m-6)*zA (m-4):=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
 rw[yZ,if_neg (by omega),show 2*(4+k)-4=2*k+4 by omega,show 2*(4+k)-6=2*k+2 by omega]
 simp[yO,sum_range_succ];ring
lemma gi {α:Type*} [DecidableEq α] (s:Finset α) (f:ℕ→ℝ):∑ t∈ s.powerset,f t.card=∑ a∈ range (s.card+1),(s.card.choose a:ℝ)*f a:=by
 rw[← sum_fiberwise_of_maps_to (g:=card) fun _ h=>mem_range.mpr (Nat.lt_succ_of_le (card_le_card (m2W.mp h)))]
 refine m2C rfl fun a _ => ?_
 rw [show s.powerset.filter (card · = a) = s.powersetCard a by ext; simp [mem_powersetCard],
     m2C rfl fun _ h=>by rw[(mem_powersetCard.mp h).2],sum_const,nsmul_eq_mul,card_powersetCard]
abbrev cP {α:Type*} [DecidableEq α] (E:Finset (Finset α)):Prop:=
 (∀ e∈ E,e.card=2)∧(E:Set (Finset α)).PairwiseDisjoint id
section KMatBasic
variable {V:Type*} [DecidableEq V]
abbrev cQ {P:V→ Prop} (E:Finset (Finset {w:V // P w})):=E.image (image Subtype.val)
abbrev da (P:V→ Prop) [DecidablePred P] (E:Finset (Finset V)):=E.image (·.subtype P)
lemma gM {P:V→ Prop} {E:Finset (Finset {w:V // P w})} (h:cP E):(cQ E).card=E.card∧cP (cQ E):=
 ⟨m2J _ (image_injective m2S), fun _ he => by rcases m2I.mp he with ⟨g, hg, rfl⟩; exact (m2J g m2S).trans (h.1 g hg),
  fun _ h1 _ h2 hn=>by
   rcases m2I.mp (mem_coe.mp h1) with ⟨a,ha,rfl⟩;rcases m2I.mp (mem_coe.mp h2) with ⟨b,hb,rfl⟩
   exact m2D.mpr fun _ u v=>by rcases m2I.mp u with ⟨x,hx,rfl⟩;rcases m2I.mp v with ⟨y,hy,q⟩;exact m2D.mp (h.2 ha hb (by grind)) hx (m2S q ▸ hy)⟩
lemma fK {P:V→ Prop} [DecidablePred P] {E:Finset (Finset V)} (hP:∀ e∈ E,∀ u∈ e,P u) (h:cP E):cQ (da P E)=E∧(da P E).card=E.card∧cP (da P E):=by
 have h1 e (he:e∈ E):(e.subtype P).image Subtype.val=e:=by ext u;simp only[m2I,mem_subtype];exact ⟨by grind,fun hu=>⟨⟨u,hP e he _ hu⟩,hu,rfl⟩⟩
 have hm:cQ (da P E)=E:=by ext;simp only[m2I];grind
 exact ⟨hm, by rw [← m2J _ (image_injective m2S)]; exact congr_arg card hm,
   fun _ hg=>by rcases m2I.mp hg with ⟨e,he,rfl⟩;rw[← m2J _ m2S,h1 e he];exact h.1 e he,
   fun _ h1' _ h2' hn=>by rcases m2I.mp (mem_coe.mp h1') with ⟨a,ha,rfl⟩;rcases m2I.mp (mem_coe.mp h2') with ⟨b,hb,rfl⟩;exact m2D.mpr fun _ x y=>m2D.mp (h.2 ha hb (by grind)) (mem_subtype.mp x) (mem_subtype.mp y)⟩
noncomputable def wZ (m r:ℕ):Matrix (zB V r) (zB V r) ℝ:=by
 classical
 exact fun M F=>if F.val.biUnion id=M.val.biUnion id then
   ∑ a∈ range ((M.val ∩ F.val).card+1),((M.val ∩ F.val).card.choose a:ℝ)*(zA (m-2*r+a):ℝ) else 0
lemma bV (m r:ℕ):(wZ (V:=V) m r).transpose=wZ m r:=by
 classical
 ext M F;simp only[Matrix.transpose_apply,wZ,inter_comm F.1 M.1,eq_comm (a:=M.1.biUnion id)]
lemma db (m r:ℕ) (M F:zB V r):0≤ wZ m r M F:=by
 classical
 simp only[wZ];split_ifs
 · exact sum_nonneg fun _ _=>by positivity
 · exact le_rfl
lemma dV (m r:ℕ) (M:zB V r):wZ m r M M=(dI m r:ℝ):=by
 classical
 simp only[wZ,ite_true,inter_self,M.2.1,dI,Nat.cast_sum,Nat.cast_mul]
end KMatBasic
lemma gN {V:Type*} [Fintype V] [DecidableEq V] (e:xx V) (q:{p:PM V // z5 e.1 p}) (E:Finset (Finset {w:V // w∉ e.1})):cQ E⊆ z9 q.1↔E⊆ z9 (zk e q):=
 ⟨fun hs g hg=>by
   have h:=(m2P _ _).mp (hs (m2I.mpr ⟨g,hg,rfl⟩))
   refine (m2P _ _).mpr ⟨by rw[← m2J g m2S];exact h.1,fun w hw => ?_⟩
   rcases m2I.mp (h.2 w.1 (m2I.mpr ⟨w,hw,rfl⟩)) with ⟨z,hz,he⟩;rwa [show (zk e q).1 w=z from m2E he.symm],
  fun hs f hf=>by
   rcases m2I.mp hf with ⟨g,hg,rfl⟩;have h:=(m2P _ _).mp (hs hg)
   exact (m2P _ _).mpr ⟨(m2J _ m2S).trans h.1,fun _ hu=>by rcases m2I.mp hu with ⟨w,hw,rfl⟩;exact m2I.mpr ⟨_,h.2 w hw,rfl⟩⟩⟩
lemma gj {V:Type*} [Fintype V] [DecidableEq V] (E:Finset (Finset V)) {m:ℕ} (hc:Fintype.card V=2*m) (hE:cP E):(univ.filter (E⊆ z9 ·)).card=zA (m-E.card):=by
 generalize hn:E.card=n
 induction n generalizing V E m with
 | zero=>rw[card_eq_zero.mp hn];simp[kI m hc]
 | succ n ih =>
   classical
   obtain ⟨e,he⟩:=card_pos.mp (by omega:0 < E.card)
   let e0:xx V:=⟨e,hE.1 e he⟩;let φ:=zk e0
   have h1:Fintype.card {w:V // w∉ e}=2*(m-1):=by have:=card_le_univ e;rw[Fintype.card_subtype_compl,Fintype.card_coe,hE.1 e he,hc] at *;omega
   have hp:=fK (P:=(·∉ e)) (fun f hf u hu=>m2D.mp (hE.2 (mem_of_mem_erase hf) he (mem_erase.mp hf).1) hu)
     ⟨fun f hf=>hE.1 f (mem_of_mem_erase hf),hE.2.subset (coe_subset.mpr (erase_subset _ _))⟩
   have hiff (q:{p:PM V // z5 e p}):E.erase e⊆ z9 q.1↔da (·∉ e) (E.erase e)⊆ z9 (φ q):=by
     conv_lhs=>rw[← hp.1]
     exact gN e0 q _
   rw[← insert_erase he];trans (univ.filter (da (·∉ e) (E.erase e)⊆ z9 ·)).card
   · symm;refine card_bij (fun q _=>(φ.symm q).1)
       (fun q h=>m2F.mpr ⟨m2U _,insert_subset ((m2P _ _).mpr ⟨hE.1 e he,(φ.symm q).2⟩) ((hiff _).mpr (by simpa [φ] using (m2F.mp h).2))⟩)
       (fun a _ b _ h=>by simpa [φ] using congr_arg φ (m2E h:φ.symm a=φ.symm b))
       (fun q h=>by have h':=(m2F.mp h).2;have h0:=((m2P q e).mp (h' (mem_insert_self _ _))).2;exact ⟨φ ⟨q,h0⟩,m2F.mpr ⟨m2U _,(hiff ⟨q,h0⟩).mp ((subset_insert _ _).trans h')⟩,congr_arg Subtype.val (φ.symm_apply_apply _)⟩)
   · rw[ih _ h1 hp.2.2 (by rw[hp.2.1,card_erase_of_mem he,hn];omega),show m-1-n=m-(n+1) by omega]
section Spectral
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma lF {r:ℕ} {W:Finset V} (hW:W.card=2*r) {A:Finset (Finset V)} (hA:A∈ zz W):((zn W r).filter (A⊆ ·.1)).card=zA (r-A.card):=by
 classical
 have hA':=(zr W A).mp hA;have hV':Fintype.card {w:V // w∈ W}=2*r:=by rw[Fintype.card_coe,hW]
 have h0:=fK (fun e he u hu=>(hA'.1 e he).2 hu) ⟨fun e he=>(hA'.1 e he).1,hA'.2⟩
 rw[← h0.2.1,← gj (da (·∈ W) A) hV' h0.2.2];symm
 refine card_bij (fun q _ => (⟨cQ (z9 q), by have hp := gM ⟨fun e he => ((m2P q e).mp he).1, zI q⟩; exact ⟨hp.1.trans (xz hV' q), hp.2⟩⟩ : zB V r))
   (fun q hq=>by simp only[m2F,m2U,true_and,zn] at hq ⊢;exact ⟨fun _ he _ hu=>by rcases m2I.mp he with ⟨_,_,rfl⟩;rcases m2I.mp hu with ⟨w,_,rfl⟩;exact w.2,h0.1 ▸ image_subset_image hq⟩)
   (fun a _ b _ h=>by have h3:=image_injective (image_injective m2S) (congr_arg Subtype.val h);exact kv fun w=>((jg (qC a w).symm b).mp ((m2P b _).mp (h3 ▸ m2I.mpr ⟨w,m2U _,rfl⟩)).2).symm)
   (fun F hF=>by
     simp only[m2F,zn,m2U,true_and] at hF;have h1:=fK (fun e he u hu=>hF.1 e he hu) F.2.2
     obtain ⟨q,hq⟩:=card_pos.mp (by rw[gj _ hV' h1.2.2];exact vb _)
     have h2:=(eq_of_subset_of_card_le (m2F.mp hq).2 (by rw[h1.2.1,F.2.1,xz hV' q])).symm
     exact ⟨q,m2F.mpr ⟨m2U _,h2 ▸ image_subset_image hF.2⟩,m2E (by simp[h2,h1.1])⟩)
lemma gO {r:ℕ} (M:zB V r):univ.filter (fun F:zB V r=>F.1.biUnion id=M.1.biUnion id)=zn (M.1.biUnion id) r:=by
 classical
 ext F;simp only[m2F,m2U,true_and,zn]
 exact ⟨fun q e he u hu=>q ▸ m2B.mpr ⟨e,he,hu⟩,fun h=>z7 (zM M) (m2F.mpr ⟨m2U _,h⟩)⟩
lemma cR (m r:ℕ) (M:zB V r):∑ F:zB V r,wZ m r M F=(yO m r:ℝ):=by
 classical
 simp only[wZ];rw[← sum_filter,gO M]
 trans ∑ F∈ zn (M.1.biUnion id) r,∑ A∈ M.1.powerset,if A⊆ F.1 then (zA (m-2*r+A.card):ℝ) else 0
 · refine m2C rfl fun F _ => ?_;rw[← gi,← sum_filter];exact m2C (by ext;simp only[m2F,m2W,subset_inter_iff]) fun _ _=>rfl
 · rw[sum_comm]
   trans ∑ A∈ M.1.powerset,(zA (r-A.card):ℝ)*(zA (m-2*r+A.card):ℝ)
   · refine m2C rfl fun A hA => ?_;rw[← sum_filter,sum_const,nsmul_eq_mul];congr 1;have h0:=m2W.mp hA
     exact_mod_cast lF (zM M) ((zr _ _).mpr ⟨fun e he=>⟨M.2.2.1 e (h0 he),subset_biUnion_of_mem id (h0 he)⟩,M.2.2.2.subset (coe_subset.mpr h0)⟩)
   · rw[gi M.1 (fun a=>(zA (r-a):ℝ)*(zA (m-2*r+a):ℝ)),M.2.1];simp only[yO,Nat.cast_sum,Nat.cast_mul,mul_assoc]
lemma wN {m r:ℕ} (hcard:Fintype.card V=2*m) (hr1:1≤ r) (h2r:2*r≤ m) {x:PM V→ℝ} (hx:x∈ zm (r-1)):xc r ((xS r).mulVec x)=(wZ m r).mulVec (xc r x):=by
 classical
 ext M;set W:=M.1.biUnion id;have hW:W.card=2*r:=zM M;set c:=m-2*r
 have h2e (E:Finset (Finset V)) (hE:E⊆ M.1):(E.biUnion id).card=2*E.card:=by
   rw[card_biUnion fun _ h1 _ h2 hn=>M.2.2.2 (hE h1) (hE h2) hn];simp only[id_eq];rw[m2C rfl fun e he=>M.2.2.1 e (hE he),sum_const,smul_eq_mul,mul_comm]
 have h1:xc r ((xS r).mulVec x) M =
     ∑ A∈ M.1.powerset,(zA (c+A.card):ℝ)*∑ L∈ univ.filter (fun L:zB V r=>A⊆ L.1∧Disjoint (L.1.biUnion id) ((M.1 \ A).biUnion id)),xc r x L:=by
   rw[xc,yo];simp only[gc,kU,mul_sum];rw[sum_comm]
   rw[m2C rfl fun L _=>show (∑ p:PM V,(if zP M p then (1:ℝ) else 0)*((if zP L p then 1 else 0)*xc r x L)) =
         (if cP (L.1 ∪ M.1) then (zA (c+(M.1 ∩ L.1).card):ℝ) else 0)*xc r x L by
       simp_rw[← mul_assoc];rw[← sum_mul];congr 1
       trans ((univ.filter (L.1 ∪ M.1⊆ z9 ·)).card:ℝ)
       · rw[← sum_boole];exact m2C rfl fun p _=>by simp only[zw,union_subset_iff];split_ifs<;>simp_all
       · by_cases hpd:cP (L.1 ∪ M.1)
         · rw[if_pos hpd,gj _ hcard hpd];have:=card_union_add_card_inter L.1 M.1;have:(M.1 ∩ L.1).card≤ r:=(card_le_card inter_subset_left).trans_eq M.2.1;rw[L.2.1,M.2.1,inter_comm L.1 M.1] at *;congr 2;omega
         · rw[if_neg hpd,filter_eq_empty_iff.mpr fun p _ hp=>hpd ⟨fun e he=>((m2P p e).mp (hp he)).1,(zI p).subset (coe_subset.mpr hp)⟩,card_empty,Nat.cast_zero],
     ← sum_fiberwise_of_maps_to (g:=fun L:zB V r=>M.1 ∩ L.1) (t:=M.1.powerset) fun _ _=>m2W.mpr inter_subset_left]
   refine m2C rfl fun A hA => ?_;have h3:=m2W.mp hA
   rw[← sum_filter_of_ne (p:=fun L=>cP (L.1 ∪ M.1)) fun _ _ h=>by_contra fun hn=>h (by simp[hn])]
   have h7:(univ.filter (fun L:zB V r=>M.1 ∩ L.1=A)).filter (fun L=>cP (L.1 ∪ M.1)) =
       univ.filter (fun L:zB V r=>A⊆ L.1∧Disjoint (L.1.biUnion id) ((M.1 \ A).biUnion id)):=by
     ext L;simp only[m2F,m2U,true_and]
     refine ⟨fun ⟨hI,hpd⟩=>⟨hI ▸ inter_subset_right,m2D.mpr fun u hu1 hu2=>by
         rcases m2B.mp hu1 with ⟨e,he,h8⟩;rcases m2B.mp hu2 with ⟨f,hf,hc⟩
         exact m2D.mp (hpd.2 (mem_union_left _ he) (mem_union_right _ (mem_sdiff.mp hf).1) fun h=>(mem_sdiff.mp hf).2 (hI ▸ mem_inter.mpr ⟨(mem_sdiff.mp hf).1,h ▸ he⟩)) h8 hc⟩,
       fun ⟨h0,hd⟩=>⟨Subset.antisymm (fun e he=>by
         rcases mem_inter.mp he with ⟨ha,hh⟩;by_contra heA;obtain ⟨u,hu⟩:=card_pos.mp (by rw[M.2.2.1 e ha];omega)
         exact m2D.mp hd (m2B.mpr ⟨e,hh,hu⟩) (m2B.mpr ⟨e,mem_sdiff.mpr ⟨ha,heA⟩,hu⟩)) (subset_inter h3 h0),
         by rw [show L.1 ∪ M.1 = L.1 ∪ (M.1 \ A) by ext e; simp only [mem_union, mem_sdiff]; grind]
            refine ⟨fun e he=>(mem_union.mp he).elim (L.2.2.1 e) (fun h=>M.2.2.1 e (mem_sdiff.mp h).1),fun _ h1 _ h2 h6 => ?_⟩
            rcases mem_union.mp (mem_coe.mp h1) with h1 | h1<;>rcases mem_union.mp (mem_coe.mp h2) with h2 | h2
            · exact L.2.2.2 h1 h2 h6
            · exact hd.mono (subset_biUnion_of_mem id h1) (subset_biUnion_of_mem id h2)
            · exact (hd.mono (subset_biUnion_of_mem id h2) (subset_biUnion_of_mem id h1)).symm
            · exact M.2.2.2 (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1 h6⟩⟩
   rw[← h7];exact m2C rfl fun L hL=>by rw[(m2F.mp (m2F.mp hL).1).2,if_pos (m2F.mp hL).2]
 have h2 (A:Finset (Finset V)) (hA:A∈ M.1.powerset) :
     ∑ L∈ univ.filter (fun L:zB V r=>A⊆ L.1∧Disjoint (L.1.biUnion id) ((M.1 \ A).biUnion id)),xc r x L=∑ F∈(zn W r).filter (A⊆ ·.1),xc r x F:=by
   have h3:=m2W.mp hA;set U:=(M.1 \ A).biUnion id
   have hb:U.card=2*(r-A.card):=by rw[h2e _ sdiff_subset,card_sdiff_of_subset h3,M.2.1]
   trans ∑ S∈ U.powerset,(-1:ℝ)^S.card*∑ L∈ univ.filter (fun L:zB V r=>A⊆ L.1∧S⊆ L.1.biUnion id),xc r x L
   · rw [show univ.filter (fun L : zB V r => A ⊆ L.1 ∧ Disjoint (L.1.biUnion id) U) = (univ.filter (fun L : zB V r => A ⊆ L.1)).filter (fun L => Disjoint (L.1.biUnion id) U) by ext; simp, sum_filter]
     trans ∑ L∈ univ.filter (fun L:zB V r=>A⊆ L.1),∑ S∈ U.powerset,if S⊆ L.1.biUnion id then (-1:ℝ)^S.card*xc r x L else 0
     · refine m2C rfl fun L _ => ?_;rw[← sum_filter,← sum_mul,show U.powerset.filter (·⊆ L.1.biUnion id)=(L.1.biUnion id ∩ U).powerset by ext;simp only[m2F,m2W,subset_inter_iff];tauto,xq];simp only[disjoint_iff_inter_eq_empty];split_ifs<;>simp
     · rw[sum_comm];refine m2C rfl fun S _ => ?_;rw[mul_sum,← sum_filter];exact m2C (by ext;simp only[m2F,m2U,true_and]) fun _ _=>rfl
   · rw[sum_eq_single U]
     · rw[hb,pow_mul,neg_one_sq,one_pow,one_mul]
       have h4:W=A.biUnion id ∪ U:=by ext u;simp only[W,U,m2B,mem_union,mem_sdiff];grind
       refine m2C ?_ fun _ _=>rfl;ext L;simp only[m2F,m2U,true_and,zn]
       refine ⟨fun ⟨h0, hUL⟩ => ⟨fun e he u hu => (eq_of_subset_of_card_le (h4 ▸ union_subset (biUnion_subset_biUnion_of_subset_left id h0) hUL) (by rw [zM L, hW])) ▸ m2B.mpr ⟨e, he, hu⟩, h0⟩,
         fun ⟨hLW,h0⟩=>⟨h0,fun u hu=>(z7 hW (m2F.mpr ⟨m2U _,hLW⟩)).symm ▸ h4.symm ▸ mem_union_right _ hu⟩⟩
     · intro S hS h6;rw[mul_eq_zero];right;set W':=A.biUnion id ∪ S
       have h9:W'.card < 2*r:=by have:=h2e A h3;have:A.card≤ r:=(card_le_card h3).trans_eq M.2.1;have:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨m2W.mp hS,h6⟩);have:W'.card≤(A.biUnion id).card+S.card:=card_union_le _ _;omega
       let Fs:=univ.filter (fun L:zB V r=>A⊆ L.1∧S⊆ L.1.biUnion id)
       let g (p:PM V):ℝ:=∑ L∈ Fs,kU L p
       have hconst (p1 p2:PM V) (hres:zi W' p1=zi W' p2):g p1=g p2:=by
         obtain ⟨π,hπp,hπW⟩:=xB W' p1 p2 hres
         have hfwd (σ:Equiv.Perm V) (hσ:∀ w∈ W',σ w=w) {L:zB V r} (hL:L∈ Fs):kl σ L∈ Fs:=by
           rcases (m2F.mp hL).2 with ⟨h0,hi⟩
           refine m2F.mpr ⟨m2U _, fun e he => m2I.mpr ⟨e, h0 he, by ext u; simp only [m2I]; exact ⟨fun ⟨v, hv, q⟩ => by rw [← q, hσ v (mem_union_left _ (m2B.mpr ⟨e, he, hv⟩))]; exact hv, fun hu => ⟨u, hu, hσ u (mem_union_left _ (m2B.mpr ⟨e, he, hu⟩))⟩⟩⟩,
             fun u hu=>by rcases m2B.mp (hi hu) with ⟨e,he,h8⟩;exact m2B.mpr ⟨e.image σ,m2I.mpr ⟨e,he,rfl⟩,m2I.mpr ⟨u,h8,hσ u (mem_union_right _ hu)⟩⟩⟩
         have hmemF (L:zB V r):kl π L∈ Fs↔L∈ Fs:=
           ⟨fun h=>(kl π).symm_apply_apply L ▸ hfwd π.symm (fun w hw=>π.injective (by rw[π.apply_symm_apply,hπW w hw])) h,hfwd π hπW⟩
         have hre (q:PM V):g q=∑ L:zB V r,if L∈ Fs then kU L q else 0:=by simp only[g,← sum_filter,filter_mem_eq_inter,univ_inter]
         rw[hre,hre,← hπp];conv_rhs=>rw[← (kl π).sum_comp]
         exact m2C rfl fun L _=>by simp only[hmemF,kU,kL]
       let val (N:Finset (Finset V)):ℝ:=if h:∃ p:PM V,zi W' p=N then g (Classical.choose h) else 0
       have hg:g=∑ N∈ zz W',val N•xT W' N:=by
         ext p;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,xT]
         rw[sum_eq_single (zi W' p) (fun _ _ h=>by rw[if_neg h.symm,mul_zero]) (fun h=>absurd (z6 W' p) h),if_pos rfl,mul_one]
         dsimp only[val];rw[dif_pos ⟨p,rfl⟩];exact hconst p _ (Classical.choose_spec (⟨p,rfl⟩:∃ q:PM V,zi W' q=zi W' p)).symm
       rw[show ∑ L∈ Fs,xc r x L=dotProduct x g by simp only[xc,dotProduct,g,mul_sum];rw[sum_comm];exact m2C rfl fun _ _=>m2C rfl fun _ _=>mul_comm _ _,hg,dotProduct_sum]
       refine sum_eq_zero fun N hN => ?_;rw[dotProduct_smul,smul_eq_mul,mul_eq_zero];right
       simp only[dotProduct,vj W' hN,mul_sum];rw[sum_comm]
       refine sum_eq_zero fun N' hN' => ?_;have h5:=(m2F.mp hN').1;have:=qG h5
       obtain ⟨M',_,hM'⟩:=xr h5
       simp_rw[mul_left_comm (x _),← mul_sum,mul_comm (x _),hM']
       exact mul_eq_zero_of_right _ (qM hcard (by omega:N'.card≤ r-1) (by omega) hx M')
     · intro h;exact absurd (m2W.mpr Subset.rfl) h
 rw[h1,m2C rfl fun A hA=>congr_arg _ (h2 A hA)];simp_rw[mul_sum,sum_filter];rw[sum_comm]
 simp only[Matrix.mulVec,dotProduct,wZ,ite_mul,zero_mul];rw[← sum_filter,gO M]
 refine m2C rfl fun F _ => ?_;rw[← sum_filter,← sum_mul,← gi]
 congr 1;exact m2C (by ext;simp only[m2F,m2W,subset_inter_iff]) fun _ _=>rfl
lemma w0 {m r:ℕ} (hr1:1≤ r) (h2r:2*r≤ m) (y:zB V r→ℝ):(wY m r:ℝ)*zc y≤ zg (wZ m r) y∧zg (wZ m r) y≤(yZ m r:ℝ)*zc y:=by
 apply yL (bV m r) (wY m r:ℝ) (yZ m r:ℝ)<;>intro M <;>
   (have h:=cR (V:=V) m r M;rw[← add_sum_erase _ _ (m2U M)] at h;rw[m2C rfl fun F _=>abs_of_nonneg (db m r M F)])
 · rw[dV] at h ⊢;simp only[wY,if_neg (by omega:r≠0),if_neg (by omega:¬ m < 2*r)];push_cast;linarith
 · rw[h];simp only[yZ,if_neg (by omega:¬ m < 2*r),le_refl]
lemma ys {m r:ℕ} (hcard:Fintype.card V=2*m) (hr1:1≤ r) (h2r:2*r≤ m) {x:PM V→ℝ} (hx:x∈ qw r ⊓ zm (r-1)):(wY m r:ℝ)*zc x≤ zg (xS r) x∧zg (xS r) x≤(yZ m r:ℝ)*zc x:=
 x9 r (vt r)
   (fun v hv => ⟨zF hcard (by omega) (xC r) v hv.1,
     ka hcard (by omega) (vt r) (xC r) v hv.2⟩)
   (wZ m r) (wY m r:ℝ) (yZ m r:ℝ) (w0 hr1 h2r) (fun _ hv=>wN hcard hr1 h2r hv) x hx
lemma vM {m r:ℕ} (hcard:Fintype.card V=2*m) (hr1:1≤ r) (h2r:2*r≤ m) {x:PM V→ℝ} (hx:x∈ zm (r-1)):zg (xS r) x≤(yZ m r:ℝ)*zc x:=by
 obtain ⟨u,hu,v,hv,rfl⟩:=kf (qw r) x;have h0:=(qD r v).mpr hv
 have h1:u∈ zm (r-1):=by rw[show u=(u+v)-v by ext;simp];exact Submodule.sub_mem _ hx (qM hcard (by omega) (by omega) h0)
 have hq:=kE (vt r) (qw r) (zF hcard (by omega) (xC r)) hu hv
 have h2:zg (xS r) v=0:=by rw[kX,qV];ext;exact h0 _
 have hn:=zZ (u:=u) (v:=v) (by rw[dotProduct_comm];exact hv u hu)
 nlinarith [(ys hcard hr1 h2r ⟨hu,h1⟩).2,Nat.cast_nonneg (α:=ℝ) (yZ m r),zu v]
lemma v5 {m:ℕ} (hcard:Fintype.card V=2*m) {u:PM V→ℝ} (hu:u∈ qw 0):zg (xS 0) u=(zA m:ℝ)*zc u:=by
 obtain ⟨c,rfl⟩:∃ c:ℝ,u=fun _=>c:=Submodule.span_induction
   (fun _ ⟨M,h⟩=>⟨1,by subst h;ext;simp[kU,zP,card_eq_zero.mp M.2.1]⟩)
   ⟨0,rfl⟩ (fun _ _ _ _ ⟨a,h1⟩ ⟨b,h2⟩=>⟨a+b,by subst h1 h2;rfl⟩) (fun a _ _ ⟨c,h⟩=>⟨a*c,by subst h;rfl⟩) hu
 let M0:zB V 0:=⟨∅,by simp⟩
 rw[kX,zc,show (univ:Finset (zB V 0))={M0} by ext M;simp[Subtype.ext_iff,card_eq_zero.mp M.2.1,M0],sum_singleton]
 simp[xc,kU,zP,M0,zc,kI m hcard];ring
lemma w3 {m:ℕ} (hcard:Fintype.card V=2*m) (hm:4≤ m) {x:PM V→ℝ} (hx:x∈ zm 1):zg (xS 2) x≤((2*(m:ℝ)-4)*(2*(m:ℝ)-6)*(zA (m-4):ℝ))*zc x:=by
 have h:=vM hcard (by norm_num:1≤2) (by omega) hx;rw[dU hm] at h
 exact h.trans_eq (by push_cast [Nat.cast_sub (by omega:4≤2*m),Nat.cast_sub (by omega:6≤2*m)];ring)
lemma v6 {m r:ℕ} (hcard:Fintype.card V=2*m) (hr1:1≤ r) (x:PM V→ℝ):∑ e:xx V,zc (xc (r-1) (ze e x))=(r:ℝ)*zg (xS r) x:=by
 classical
 have _:=hcard
 trans ∑ e:xx V,∑ M∈ univ.filter (fun M:zB V r=>e.1∈ M.1),(xc r x M)^2
 · refine m2C rfl fun e _ => ?_;simp only[zc]
   have hdj (M':zB {w:V // w∉ e.1} (r-1)) f (hf:f∈ cQ M'.1):Disjoint e.1 f:=by rcases m2I.mp hf with ⟨_,_,rfl⟩;exact disjoint_right.mpr fun _ hu=>by rcases m2I.mp hu with ⟨w,_,rfl⟩;exact w.2
   have hnot (M':zB {w:V // w∉ e.1} (r-1)):e.1∉ cQ M'.1:=fun h=>by rcases card_pos.mp (by rw[e.2];omega) with ⟨u,hu⟩;exact m2D.mp (hdj M' e.1 h) hu hu
   let lift (M':zB {w:V // w∉ e.1} (r-1)):zB V r:=⟨insert e.1 (cQ M'.1),by
     have mp:=gM M'.2.2;exact ⟨by rw[card_insert_of_notMem (hnot M'),mp.1,M'.2.1];omega,fun f hf=>(mem_insert.mp hf).elim (· ▸ e.2) (mp.2.1 f),by rw[coe_insert];exact mp.2.2.insert fun f hf _=>hdj M' f hf⟩⟩
   refine sum_bij (fun M' _ => lift M') (fun _ _ => by simp [lift])
     (fun a _ b _ h=>by have h2:=congr_arg (·.erase e.1) (congr_arg Subtype.val h);simp only[lift,erase_insert (hnot a),erase_insert (hnot b)] at h2;exact m2E (image_injective (image_injective m2S) h2))
     (fun M hM=>by
       have hm:=(m2F.mp hM).2
       have hp:=fK (P:=(·∉ e.1)) (fun f hf u hu=>m2D.mp (M.2.2.2 (mem_erase.mp hf).2 hm (mem_erase.mp hf).1) hu) ⟨fun f hf=>M.2.2.1 f (mem_erase.mp hf).2,M.2.2.2.subset (coe_subset.mpr (erase_subset _ _))⟩
       exact ⟨⟨da (·∉ e.1) (M.1.erase e.1),by rw[hp.2.1,card_erase_of_mem hm,M.2.1],hp.2.2⟩,m2U _,m2E (by simp[lift,hp.1,insert_erase hm])⟩)
     (fun M' _=>by
       congr 1;simp only[xc,kU,ze];rw[← (zk e).sum_comp];simp only[Equiv.symm_apply_apply];symm
       rw[← sum_filter_of_ne (p:=z5 e.1) (fun p _ h=>by_contra fun hn=>h (by simp[show ¬ zP (lift M') p from fun hm=>hn (hm e.1 (mem_insert_self _ _))])),sum_subtype _ (p:=z5 e.1) fun _=>by simp]
       refine m2C rfl fun p _=>by congr 2;rw[zw,zw,← gN e p];simp[lift,insert_subset_iff,(m2P _ _).mpr ⟨e.2,p.2⟩])
 · simp_rw[sum_filter];rw[sum_comm,kX,zc,mul_sum]
   refine m2C rfl fun M _ => ?_;rw[← sum_filter,sum_const,nsmul_eq_mul];congr 1;norm_cast
   exact (card_bij (fun e _=>e.1) (fun _ h=>(m2F.mp h).2) (fun _ _ _ _ h=>m2E h) fun f hf=>⟨⟨f,M.2.2.1 f hf⟩,by simp[hf],rfl⟩).trans M.2.1
lemma vN {m k:ℕ} (hcard:Fintype.card V=2*m) (hkm:k≤ m) (x:PM V→ℝ):zg (xy m k) x≤ zc x:=by
 refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (Nat.choose_pos hkm))
 rw[← qv hcard hkm x,← q5 hcard hkm x]
 refine sum_le_sum fun S hS => ?_;rw[mem_powersetCard] at hS;set z:=zo S x
 have h4 := @xJ _ _ _ _ (xQ (n := k) (by rw [Fintype.card_coe, hS.2]))
   (xQ (n:=m-k) (by rw[Fintype.card_subtype_compl,Fintype.card_coe,hS.2,hcard];omega))
   0 0 Matrix.transpose_zero Matrix.transpose_zero 0 0 (fun _=>by simp) (fun _=>by simp) z
 linarith [h4.2.1,h4.2.2.1,zu (fun p=>p01 z p-p11 z p),zu (fun p=>z p-p10 z p-p01 z p+p11 z p)]
end Spectral
def xt (m r:ℕ):ℚ:=
 if r=0 then 0 else if m < 2*r then 1 else if wY (m-1) (r-1)≤0 then 1
 else min 1 (((r*yZ m r:ℕ):ℚ)/((m:ℚ)*(wY (m-1) (r-1):ℚ)))
lemma vg (m r:ℕ):0≤ xt m r∧xt m r≤1:=by
 unfold xt;split_ifs with h1 h2 h3
 · norm_num
 · norm_num
 · norm_num
 · have : (0 : ℚ) < (wY (m - 1) (r - 1) : ℚ) := by exact_mod_cast (not_le.mp h3)
   exact ⟨le_min (by norm_num) (div_nonneg (by positivity) (by positivity)),min_le_left _ _⟩
def kN:ℕ→ℕ→ℕ→ℚ
 | 0,_,_=>1
 | _+1,0,_=>0
 | r+1,m+1,k=>if m+1≤ k+r then 0 else let a:=xt (m+1) (r+1);(1-a)*kN (r+1) m k+a*kN r m k
lemma lG (k:ℕ):∀ m r:ℕ,(0≤ kN r m k∧kN r m k≤1)∧kN (r+1) m k≤ kN r m k:=by
 intro m;induction m with
 | zero=>intro r;cases r<;>simp[kN]
 | succ m ih =>
   have hb (s:ℕ):0≤ kN s (m+1) k∧kN s (m+1) k≤1:=by
     cases s with
     | zero=>simp[kN]
     | succ s =>
       simp only[kN];split_ifs
       · norm_num
       · have:=vg (m+1) (s+1);constructor<;>nlinarith [(ih (s+1)).1,(ih s).1]
   intro r;refine ⟨hb r,?_⟩
   cases r with
   | zero=>exact (hb 1).2
   | succ r =>
     simp only[kN];split_ifs with h1 h2
     · exact le_rfl
     · exact (hb (r+1)).1.trans (by simp[kN,h2])
     · omega
     · have:=vg (m+1) (r+2);have:=vg (m+1) (r+1);nlinarith [(ih (r+1)).2,(ih r).2]
lemma cq (r m k:ℕ):kN (r+1) m k≤ kN r m k:=(lG k m r).2
lemma bH {V:Type*} [Fintype V] [DecidableEq V] {m k r:ℕ} (hcard:Fintype.card V=2*m) (hk1:1≤ k) (hkm:k≤ m) (hr1:1≤ r) (hr_le:r-1≤ m) {x:PM V→ℝ} (hx:x∈ zm (r-1)):zg (xy m k) x≤(kN r m k:ℝ)*zc x:=by
 induction m generalizing V r with
 | zero=>omega
 | succ m ih =>
   obtain ⟨r',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:r≠0)
   by_cases hmk:m+1≤ k+r'
   · rw[show kN (r'+1) (m+1) k=0 by simp[kN,hmk],Rat.cast_zero,zero_mul,kz hcard hkm (by omega) hr_le (by omega) hx]
   · have hce (e : xx V) : Fintype.card {w : V // w ∉ e.1} = 2 * m := by rw [Fintype.card_subtype_compl, Fintype.card_coe, e.2, hcard]; omega
     choose u hu v hv huv using fun e:xx V=>kf (qw r') (ze e x)
     have hvp (e):v e∈ zm r':=(qD r' (v e)).mpr (hv e)
     have hup (hr':1≤ r') (e):u e∈ zm (r'-1):=by
       rw[show u e=ze e x-v e by rw[huv e];ext;simp]
       exact Submodule.sub_mem _ (kb e (show x∈ zm (r'-1+1) by rwa [Nat.sub_add_cancel hr'])) (qM (hce e) (Nat.sub_le r' 1) (by omega) (hvp e))
     set Su:=∑ e:xx V,zc (u e);set Sv:=∑ e:xx V,zc (v e);set M:ℝ:=((m+1:ℕ):ℝ)
     have hS:Su+Sv=M*zc x:=by rw[← ky hcard x,← sum_add_distrib];exact m2C rfl fun e _=>by rw[huv e,zZ (u:=u e) (v:=v e) (by rw[dotProduct_comm];exact hv e (u e) (hu e))]
     have h2:0≤ Sv:=sum_nonneg fun _ _=>zu _
     have h3:Su≤ M*(xt (m+1) (r'+1):ℝ)*zc x:=by
       unfold xt;simp only[Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel];split_ifs with hlt hlow<;>try (rw[Rat.cast_one,mul_one];linarith)
       have h4:(0:ℝ) < (wY m r':ℝ):=by exact_mod_cast (not_le.mp hlow)
       have h1:(wY m r':ℝ)*Su≤((r'+1:ℕ):ℝ)*zg (xS (r'+1)) x:=by
         rw[← v6 hcard (by omega:1≤ r'+1) x,mul_sum];refine sum_le_sum fun e _ => ?_
         have h5:zg (xS r') (u e)=zc (xc (r'+1-1) (ze e x)):=by
           rw[kX,Nat.add_sub_cancel];congr 1;rw[huv e];ext M';simp only[xc,Pi.add_apply,mul_add,sum_add_distrib,show ∑ p,kU M' p*v e p=0 from hvp e M',add_zero]
         rw[← h5];rcases Nat.eq_zero_or_pos r' with rfl | hr'
         · simp only[wY,ite_true,Int.cast_natCast];exact (v5 (hce e) (hu e)).symm.le
         · exact (ys (hce e) hr' (by omega) ⟨hu e,hup hr' e⟩).1
       rw[Rat.cast_min,mul_min_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (zu x),le_min_iff]
       refine ⟨by rw[Rat.cast_one,mul_one];linarith,?_⟩
       push_cast [M] at h1 ⊢
       rw[mul_div_assoc',mul_div_mul_left _ _ (by positivity),div_mul_eq_mul_div,le_div_iff₀ h4]
       nlinarith [vM hcard (by omega:1≤ r'+1) (not_lt.mp hlt) hx]
     have h0:M*zg (xy (m+1) k) x≤(kN r' m k:ℝ)*Su+(kN (r'+1) m k:ℝ)*Sv:=by
       rw[c8 hcard hk1 (by omega:k < m+1) x,Nat.add_sub_cancel,mul_sum,mul_sum,← sum_add_distrib];refine sum_le_sum fun e _ => ?_
       rw[huv e,kE (bS m k) (qw r') (zF (hce e) (by omega) (wL m k)) (hu e) (hv e)]
       refine add_le_add ?_ (ih (hce e) (by omega) (by omega) (by omega) (by simpa using hvp e))
       rcases Nat.eq_zero_or_pos r' with rfl | hr'
       · simpa [kN] using vN (hce e) (by omega) (u e)
       · exact ih (hce e) (by omega) hr' (by omega) (hup hr' e)
     rw[show Sv=M*zc x-Su by linarith] at h0
     refine le_of_mul_le_mul_left ?_ (by positivity:(0:ℝ) < M)
     simp only[kN,if_neg hmk];push_cast at h3 h0 ⊢;nlinarith [(Rat.cast_le (K:=ℝ)).mpr (cq r' m k)]
def yP:ℕ→ℕ→ℕ
 | 1,_=>1 | 2,k=>2*k+4 | 3,k=>4*k^2+20*k+20
 | 4,k=>8*k^3+72*k^2+184*k+128 | _,_=>1
def x4 (m r:ℕ):ℕ×ℕ:=
 if m < 2*r then (1,1) else let k:=m-2*r
 match r with
 | 1=>(2*k+2,(k+2)*(2*k+1))
 | 2=>(2*(2*k+2),(k+4)*(2*k+1))
 | 3=>(3*(2*k+6)*(2*k+4)*(2*k+2),(k+6)*yP 3 k*(2*k+1))
 | 4=>(4*(2*k+8)*(2*k+6)*(2*k+4)*(2*k+2),(k+8)*yP 4 k*(2*k+1))
 | _=>(0,1)
lemma gP {m r:ℕ} (hr1:1≤ r) (hr4:r≤4):0 < (x4 m r).2∧xt m r=min 1 (((x4 m r).1:ℚ)/((x4 m r).2:ℚ)):=by
 by_cases hlt:m < 2*r
 · simp[x4,xt,hlt,show r≠0 by omega]
 · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (not_lt.mp hlt);have:=vb k
   have hq:0 < (x4 (2*r+k) r).2:=by interval_cases r<;>simp only[x4,yP,if_neg hlt]<;>positivity
   let d s:=yP s k*(2*k+1)*zA k
   have hd:0 < d r:=by dsimp only[d];interval_cases r<;>simp only[yP]<;>positivity
   have hl:wY (2*r+k-1) (r-1)=(d r:ℤ):=by
     rcases eq_or_lt_of_le hr1 with rfl | hr2
     · rw[show 2*1+k-1=k+1 by omega];simp[wY,d,yP,oddDF_succ]
     · rw [wY, if_neg (by omega), if_neg (by omega), dI, yO, show 2 * r + k - 1 - 2 * (r - 1) = k + 1 by omega]
       interval_cases r<;>simp[d,yP,sum_range_succ]<;>ring
   have h0:r*yZ (2*r+k) r*(x4 (2*r+k) r).2=(x4 (2*r+k) r).1*((2*r+k)*d r):=by
     interval_cases r<;>rw[yZ,x4,if_neg hlt,if_neg hlt]<;>simp[d,yP,yO,sum_range_succ,show Nat.choose 4 2=6 by decide]<;>ring
   refine ⟨hq,?_⟩
   rw[xt,if_neg (by omega),if_neg hlt,hl,if_neg (by omega)];congr 1
   rw[div_eq_div_iff (by positivity) (by positivity)];exact_mod_cast h0
lemma wO {m r:ℕ} (hm:30≤ m) (hr1:1≤ r) (hr4:r≤4):(xt m r:ℝ)≤(r:ℝ)/((m:ℝ)-4/5):=by
 obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le hm;have ⟨hq,heq⟩:=gP (m:=30+t) hr1 hr4
 rw[heq,Rat.cast_min];refine (min_le_right _ _).trans ?_
 rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, show ((30 + t : ℕ) : ℝ) - 4 / 5 = ((146 + 5 * t : ℕ) : ℝ) / 5 by push_cast; ring,
     div_div_eq_mul_div,div_le_div_iff₀ (by exact_mod_cast hq) (by positivity),← sub_nonneg]
 have hs (a:ℕ) (ha:a≤30):30+t-a=30-a+t:=by omega
 interval_cases r<;>(simp only[x4,yP];rw[if_neg (by omega),hs _ (by omega)];push_cast;ring_nf;positivity)
def w4 {α:Type*} (x:ℕ) (f:ℕ→ α):α:=match x with | 0=>f 0 | n+1=>f (n+1)
lemma lH {α:Type*} (x:ℕ) (f:ℕ→ α):w4 x f=f x:=by cases x<;>rfl
def wu (m r a b:ℕ):ℕ:=
 let pq:=x4 m r;if pq.2≤ pq.1 then b else ((pq.2-pq.1)*a+pq.1*b+pq.2-1)/pq.2
lemma fL {m r a b:ℕ} {x y:ℚ} (hr1:1≤ r) (hr4:r≤4) (hx:x≤(a:ℚ)/100000) (hy:y≤(b:ℚ)/100000):(1-xt m r)*x+xt m r*y≤(wu m r a b:ℚ)/100000:=by
 have ⟨hq,heq⟩:=gP (m:=m) hr1 hr4;set p:=(x4 m r).1;set q:=(x4 m r).2;have h1:(0:ℚ) < q:=Nat.cast_pos.mpr hq;dsimp only[wu];rw[heq];split_ifs with hle
 · rw[min_eq_left ((one_le_div h1).mpr (Nat.cast_le.mpr hle))];linarith
 · have h2:p < q:=not_le.mp hle;have h0:(p:ℚ)/q≤1:=(div_le_one h1).mpr (Nat.cast_le.mpr h2.le)
   rw[min_eq_right h0];set N:=(q-p)*a+p*b
   have hN:(1-(p:ℚ)/q)*((a:ℚ)/100000)+(p:ℚ)/q*((b:ℚ)/100000)=(N:ℚ)/(q*100000):=by simp only[N];push_cast [Nat.cast_sub h2.le];field_simp
   have hd:(N:ℚ)≤(((N+q-1)/q:ℕ):ℚ)*q:=by exact_mod_cast (by have:=Nat.div_add_mod' (N+q-1) q;have:=Nat.mod_lt (N+q-1) hq;omega:N≤(N+q-1)/q*q)
   refine le_trans (show _≤(N:ℚ)/(q*100000) by nlinarith [show (0:ℚ)≤ p/q by positivity]) ?_
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith
def ko:ℕ→ℕ→ℕ×ℕ×ℕ×ℕ
 | 0,_=>(0,0,0,0)
 | m+1,k=>match ko m k with
   | (u1,u2,u3,u4)=>w4 u1 fun u1=>w4 u2 fun u2=>w4 u3 fun u3=>w4 u4 fun u4 =>
     (if m+1≤ k then 0 else wu (m+1) 1 u1 100000,if m+1≤ k+1 then 0 else wu (m+1) 2 u2 u1,
      if m+1≤ k+2 then 0 else wu (m+1) 3 u3 u2,if m+1≤ k+3 then 0 else wu (m+1) 4 u4 u3)
lemma yt (m k:ℕ):kN 1 m k≤((ko m k).1:ℚ)/100000∧kN 2 m k≤((ko m k).2.1:ℚ)/100000∧kN 3 m k≤((ko m k).2.2.1:ℚ)/100000∧kN 4 m k≤((ko m k).2.2.2:ℚ)/100000:=by
 induction m with
 | zero=>simp[kN,ko]
 | succ m ih =>
   simp only[ko,lH]
   refine ⟨?_,?_,?_,?_⟩<;>(simp only[kN,add_zero];split_ifs;· norm_num)
   · simpa using fL (by omega) (by omega) ih.1 (by norm_num:(1:ℚ)≤100000/100000)
   · exact fL (by omega) (by omega) ih.2.1 ih.1
   · exact fL (by omega) (by omega) ih.2.2.1 ih.2.1
   · exact fL (by omega) (by omega) ih.2.2.2 ih.2.2.1
lemma gQ:∀ k:Fin 29,let k':=k.1+2;match ko 30 k' with
 | (u1,u2,u3,u4)=>(k'+1≤30→ u1*146^1≤(5*(30-k'))^1*100000) ∧
     (k'+2≤30→ u2*146^2≤(5*(30-k'))^2*100000) ∧
     (k'+3≤30→ u3*146^3≤(5*(30-k'))^3*100000) ∧
     (k'+4≤30→ u4*146^4≤(5*(30-k'))^4*100000):=by decide
lemma yb {m r k:ℕ} (hm:30≤ m) (hr4:r≤4) (hk2:2≤ k) (hkr:k+r≤ m):(kN r m k:ℝ)≤(((m:ℝ)-(k:ℝ))/((m:ℝ)-4/5))^r:=by
 induction m,hm using Nat.le_induction generalizing r k with
 | base =>
   cases r with
   | zero=>simp[kN]
   | succ r' =>
     have h3:=gQ ⟨k-2,by omega⟩;simp only[show k-2+2=k by omega] at h3;have h4:=yt 30 k
     have hbd (d u:ℕ) (h1:kN d 30 k≤(u:ℚ)/100000) (h2:u*146^d≤(5*(30-k))^d*100000):(kN d 30 k:ℝ)≤(((30:ℝ)-k)/(30-4/5))^d:=by
       refine (Rat.cast_le.mpr h1).trans ?_
       rw [show ((30 : ℝ) - k) / (30 - 4 / 5) = ((5 * (30 - k) : ℕ) : ℝ) / 146 by push_cast [Nat.cast_sub (by omega : k ≤ 30)]; ring,
           div_pow,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,div_le_div_iff₀ (by norm_num) (by positivity)];exact_mod_cast h2
     have:r'≤3:=by omega
     interval_cases r'
     · exact hbd 1 _ h4.1 (h3.1 hkr)
     · exact hbd 2 _ h4.2.1 (h3.2.1 hkr)
     · exact hbd 3 _ h4.2.2.1 (h3.2.2.1 hkr)
     · exact hbd 4 _ h4.2.2.2 (h3.2.2.2 hkr)
 | succ m hm ih =>
   cases r with
   | zero=>simp[kN]
   | succ r' =>
     set α:ℝ:=(xt (m+1) (r'+1):ℝ);set y:ℝ:=((m:ℝ)-k)/((m:ℝ)-4/5);set M:ℝ:=((m+1:ℕ):ℝ)-4/5;set a:ℝ:=(((m+1:ℕ):ℝ)-k)/M
     have hb:(30:ℝ)≤ m:=Nat.cast_le.mpr hm;have hc:(2:ℝ)≤ k:=Nat.cast_le.mpr hk2;have he:(k:ℝ)≤ m:=Nat.cast_le.mpr (by omega)
     have hd:(0:ℝ) < (m:ℝ)-4/5:=by linarith
     have h5:0 < M:=by simp only[M];push_cast;linarith
     have h7:0≤ y:=div_nonneg (by linarith) hd.le;have hf:y≤1:=(div_le_one hd).mpr (by linarith)
     have hg:0≤ a:=div_nonneg (by push_cast;linarith) h5.le
     have hh:(kN (r'+1) m k:ℝ)≤ y^(r'+1):=if hle:k+(r'+1)≤ m then ih hr4 hk2 hle else by
       obtain ⟨m',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:m≠0);simp[kN,show m'+1≤ k+r' by omega];positivity
     have h8:y+(1-y)/M=a:=mul_right_cancel₀ h5.ne' (by
       rw[add_mul,div_mul_cancel₀ _ h5.ne',show a*M=((m+1:ℕ):ℝ)-k from div_mul_cancel₀ _ h5.ne']
       have h9:M=((m:ℝ)-4/5)+1:=by simp only[M];push_cast;ring
       push_cast;linear_combination div_mul_cancel₀ ((m:ℝ)-k) hd.ne'+y*h9)
     rw[show (kN (r'+1) (m+1) k:ℝ)=(1-α)*(kN (r'+1) m k:ℝ)+α*(kN r' m k:ℝ) by simp only[kN,if_neg (by omega:¬ m+1≤ k+r'),α];push_cast;ring]
     have ⟨h0,h1⟩:=vg (m+1) (r'+1);have h6:=wO (m:=m+1) (r:=r'+1) (by omega) (by omega) hr4
     have h1':(1-α)*(kN (r'+1) m k:ℝ)+α*(kN r' m k:ℝ)≤ y^r'*(y+α*(1-y)):=by
       have:(1-α)*y^(r'+1)+α*y^r'=y^r'*(y+α*(1-y)):=by rw[pow_succ];ring
       nlinarith [ih (r:=r') (by omega) hk2 (by omega),show 0≤ α from Rat.cast_nonneg.mpr h0,show α≤1 by simpa [α] using (Rat.cast_le (K:=ℝ)).mpr h1]
     have h2':y^r'*(y+α*(1-y))≤((r':ℝ)+1)*a*y^r'-(r':ℝ)*y^(r'+1):=by
       rw[show ((r':ℝ)+1)*a*y^r'-(r':ℝ)*y^(r'+1)=y^r'*(y+(((r'+1:ℕ):ℝ)/M)*(1-y)) by push_cast;linear_combination -(((r':ℝ)+1)*y^r')*h8]
       exact mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg h7 _)
     let P (n:ℕ):ℝ:=a^(n+1)+(n:ℝ)*y^(n+1)-((n:ℝ)+1)*a*y^n
     have ha:∀ n,0≤ P n:=fun n=>by
       induction n with
       | zero=>simp[P]
       | succ n ih=>rw[show P (n+1)=a*P n+((n:ℝ)+1)*y^n*(a-y)^2 by dsimp only[P];push_cast;ring];positivity
     have:=ha r';dsimp only[P] at this;linarith
end M2
end
section
open Finset
section Module3Body
open scoped BigOperators
open Finset
def vw (n:ℕ):ℕ:=if n % 2=0 then zA (n/2) else 0
lemma dq (n:ℕ):vw (2*n)=zA n:=by simp[vw]
lemma dc {α:Type*} (s:Finset α) (P:α→ Prop) [DecidablePred P] (c:ℝ) (f:α→ℝ):(∑ x∈ s,if P x then c*f x else 0)=c*∑ x∈ s,if P x then f x else 0:=by rw[mul_sum];exact sum_congr rfl fun _ _=>by split_ifs<;>ring
lemma bW {M:Type*} [AddCommMonoid M]:∀ (n:ℕ) (g:ℕ→ M),(∀ a≤2*n,a % 2=1→ g a=0) →
   ∑ a∈ range (2*n+1),g a=∑ t∈ range (n+1),g (2*t)
 | 0,_,_=>by simp
 | n+1,g,ho=>by
   rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ,
     sum_range_succ (n:=n+1),ho (2*n+1) (by omega) (by omega),add_zero,bW n g fun a h=>ho a (by omega),
     show 2*(n+1)=2*n+1+1 by omega]
lemma fb {M:Type*} [AddCommMonoid M] (r:ℕ) (F:ℕ→ M):∑ t∈ range (r+2),(r+1).choose t•F t=(∑ t∈ range (r+1),r.choose t•F t)+∑ t∈ range (r+1),r.choose t•F (t+1):=by
 rw[sum_range_succ',sum_range_succ (f:=fun t=>(r+1).choose (t+1)•F (t+1)),
   sum_range_succ' (f:=fun t=>r.choose t•F t),sum_range_succ (f:=fun t=>r.choose t•F (t+1))]
 simp only[Nat.choose_zero_right,Nat.choose_self,one_nsmul,Nat.choose_succ_succ,add_nsmul,sum_add_distrib];abel
lemma bX:∀ (r x N:ℕ),r≤ N →
   (∑ a∈ range (r+1),(-1:ℝ)^(r-a)*(r.choose a:ℝ)*((x+a).choose N:ℝ))=(x.choose (N-r):ℝ)
 | 0,_,_,_=>by simp
 | r+1,x,N,hrN=>by
   let F:=fun a=>(-1:ℝ)^(r+1-a)*((x+a).choose N:ℝ)
   have hs:=fb r F;simp only[nsmul_eq_mul] at hs
   have h1:(∑ a∈ range (r+1),(r.choose a:ℝ)*F a) = -(x.choose (N-r):ℝ):=by
     rw[← bX r x N (by omega),← sum_neg_distrib]
     exact sum_congr rfl fun a ha=>by have:=mem_range.mp ha;dsimp[F];rw[show r+1-a=r-a+1 by omega,pow_succ];ring
   have h2:(∑ a∈ range (r+1),(r.choose a:ℝ)*F (a+1))=((x+1).choose (N-r):ℝ):=by
     rw[← bX r (x+1) N (by omega)]
     exact sum_congr rfl fun a _=>by dsimp[F];rw[show r+1-(a+1)=r-a by omega,show x+(a+1)=x+1+a by omega];ring
   trans -(x.choose (N-r):ℝ)+((x+1).choose (N-r):ℝ)
   · rw[← h1,← h2,← hs];exact sum_congr rfl fun _ _=>by dsimp[F];ring
   · rw[show N-r=N-(r+1)+1 by omega,Nat.choose_succ_succ,Nat.cast_add];ring
lemma cS:∀ a:ℕ,(2*a).factorial=2^a*a.factorial*zA a
 | 0=>by simp
 | a+1=>by rw[show 2*(a+1)=2*a+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,cS a,Nat.factorial_succ,oddDF_succ,pow_succ];ring
lemma f6 {r t:ℕ} (htr:t≤ r):(2*r).choose (2*t)*zA t*zA (r-t)=r.choose t*zA r:=by
 apply Nat.eq_of_mul_eq_mul_left (by positivity:0 < 2^r*t.factorial*(r-t).factorial)
 have hp:2^r=2^t*2^(r-t):=by rw[← pow_add,Nat.add_sub_of_le htr]
 calc _ = (2 * r).choose (2 * t) * (2 * t).factorial * (2 * (r - t)).factorial := by rw [cS t, cS (r - t), hp]; ring
   _=(2*r).factorial:=by rw[← show 2*r-2*t=2*(r-t) by omega];exact Nat.choose_mul_factorial_mul_factorial (by omega)
   _=_:=by rw[cS r,← Nat.choose_mul_factorial_mul_factorial htr];ring
lemma cz:∀ (r a:ℕ),(∑ t∈ range (r+1),r.choose t*zA (r-t)*zA (a+t))=2^r*(a+r).descFactorial r*zA a
 | 0,_=>by simp
 | r+1,a=>by
   have hs:=fb r (fun t=>zA (r+1-t)*zA (a+t))
   simp only[smul_eq_mul] at hs;simp_rw[mul_assoc] at hs ⊢;rw[hs,← sum_add_distrib]
   trans 2*(a+r+1)*∑ t∈ range (r+1),r.choose t*(zA (r-t)*zA (a+t))
   · rw[mul_sum];refine sum_congr rfl fun t ht => ?_;have:=mem_range.mp ht
     rw [show r + 1 - t = r - t + 1 by omega, show r + 1 - (t + 1) = r - t by omega, show a + (t + 1) = a + t + 1 by omega,
       oddDF_succ,oddDF_succ,show 2*(a+r+1)=2*(r-t)+1+(2*(a+t)+1) by omega];ring
   · rw [show ∑ t ∈ range (r + 1), r.choose t * (zA (r - t) * zA (a + t)) = 2 ^ r * ((a + r).descFactorial r * zA a) by simpa [mul_assoc] using cz r a,
       pow_succ,show a+(r+1)=a+r+1 by omega,
       show 2*(a+r+1)*(2^r*((a+r).descFactorial r*zA a))=2^r*2*((a+r+1)*(a+r).descFactorial r*zA a) by ring,← Nat.succ_descFactorial_succ]
lemma cA {α ι:Type*} [Fintype α] (s:Finset ι) (f:ι→ α→ℝ) (ho:∀ i∈ s,∀ j∈ s,i≠j→ dotProduct (f i) (f j)=0):zc (∑ i∈ s,f i)=∑ i∈ s,zc (f i):=by
 rw[zv,sum_dotProduct]
 exact sum_congr rfl fun i hi=>by rw[dotProduct_sum,sum_eq_single i (fun j hj h=>ho i hi j hj h.symm) (fun h=>absurd hi h),zv]
lemma wv {α β γ:Type*} [Fintype α] [Fintype β] [Fintype γ] (P:α→ γ→ Prop) (Q:β→ γ→ Prop) [∀ a c,Decidable (P a c)] [∀ b c,Decidable (Q b c)] (f:α→ℝ) (g:β→ℝ):dotProduct (fun c=>∑ a,if P a c then f a else 0) (fun c=>∑ b,if Q b c then g b else 0)=∑ a,f a*∑ b,((univ.filter fun c=>P a c∧Q b c).card:ℝ)*g b:=by
 simp only[dotProduct]
 trans ∑ c,∑ a,∑ b,if P a c∧Q b c then f a*g b else 0
 · exact sum_congr rfl fun _ _=>by rw[sum_mul];exact sum_congr rfl fun _ _=>by rw[mul_sum];exact sum_congr rfl fun _ _=>by split_ifs<;>simp_all
 · rw[sum_comm];refine sum_congr rfl fun _ _ => ?_;rw[sum_comm,mul_sum];exact sum_congr rfl fun _ _=>by rw[← sum_filter,sum_const,nsmul_eq_mul];ring
section
variable {V:Type*} [Fintype V] [DecidableEq V]
abbrev vC (V:Type*) (j:ℕ):={S:Finset V // S.card=j}
lemma fc (S:Finset V) (p:PM V):zi S p⊆ z9 p:=filter_subset _ _
lemma bY {p:PM V} {A:Finset (Finset V)} (hA:A⊆ z9 p):(A.biUnion id).card=2*A.card:=by
 rw[card_biUnion fun _ h1 _ h2 hn=>zI p (hA h1) (hA h2) hn]
 simp only[id_eq];rw[sum_congr rfl fun e he=>((zl p e).mp (hA he)).1,sum_const,smul_eq_mul];ring
lemma f7 {W:Type*} [Fintype W] [DecidableEq W]:Fintype.card (PM W)=vw (Fintype.card W):=by
 unfold vw;by_cases h:Fintype.card W % 2=0
 · rw[if_pos h];exact kI _ (by omega)
 · rw[if_neg h];by_contra hne;obtain ⟨p⟩:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
   have:=bY (Subset.refl (z9 p));rw[wf,card_univ] at this;omega
open Classical in
lemma f8 {W:Type*} [Fintype W] [DecidableEq W] (A:Finset W) :
   Fintype.card {q:PM W // zh A q}=vw A.card*vw (Fintype.card W-A.card):=by rw[Fintype.card_congr (zd A),Fintype.card_prod,f7,f7,Fintype.card_subtype_compl,Fintype.card_coe]
lemma dr {S:Finset V} {p:PM V} (hS:zh S p):(zi S p).biUnion id=S:=by
 ext u;simp only[mem_biUnion,id_eq,zi,mem_filter]
 exact ⟨fun ⟨_,⟨_,h⟩,hu⟩=>h hu,fun hu=>⟨{u,p.val u},⟨mem_image.mpr ⟨u,mem_univ u,rfl⟩,
   fun z hz=>by rcases mem_insert.mp hz with rfl | hz;exacts [hu,mem_singleton.mp hz ▸ hS u hu]⟩,by simp⟩⟩
lemma ds {r:ℕ} {S:Finset V} (hSc:S.card=2*r) {p:PM V} (hS:zh S p):(zi S p).card=r:=by have:=bY (fc S p);rw[dr hS,hSc] at this;omega
open Classical in
lemma fd {r:ℕ} {S:Finset V} (hS:S.card=2*r) (p:PM V) :
   (if zh S p then (1:ℝ) else 0)=∑ M∈ zn S r,kU M p:=by
 by_cases hp:zh S p
 · rw[if_pos hp];have hm:=(zr S _).mp (z6 S p)
   let M0:zB V r:=⟨zi S p,ds hS hp,fun e he=>(hm.1 e he).1,hm.2⟩
   symm;rw[sum_eq_single M0]
   · simp[kU,(zw M0 p).mpr (fc S p)]
   · intro M hM h2;simp only[kU];rw[if_neg];intro h0;exact h2<|Subtype.ext <|
       eq_of_subset_of_card_le (fun e he=>mem_filter.mpr ⟨(zw M p).mp h0 he,(mem_filter.mp hM).2 e he⟩) (by rw[M.2.1,M0.2.1])
   · exact fun h=>absurd (mem_filter.mpr ⟨mem_univ _,fun e he=>(hm.1 e he).2⟩) h
 · rw[if_neg hp];symm;refine sum_eq_zero fun M hM => ?_;simp only[kU];rw[if_neg];intro h0;apply hp;intro u hu
   rw[← z7 hS hM] at hu ⊢;rcases mem_biUnion.mp hu with ⟨e,h1,h3⟩;exact mem_biUnion.mpr ⟨e,h1,h0 e h1 u h3⟩
open Classical in
noncomputable def bZ (k:ℕ) (x:PM V→ℝ):vC V (2*k)→ℝ:=fun S=>∑ p,if zh S.1 p then x p else 0
open Classical in
noncomputable def vG (k:ℕ) (y:vC V (2*k)→ℝ):PM V→ℝ:=fun p=>∑ S,if zh S.1 p then y S else 0
lemma cB (k:ℕ) (x:PM V→ℝ) (y:vC V (2*k)→ℝ):dotProduct (bZ k x) y=dotProduct x (vG k y):=by
 classical
 simp only[dotProduct,bZ,vG,sum_mul,mul_sum];rw[sum_comm];exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by split_ifs<;>ring
lemma bz (m k:ℕ) (x:PM V→ℝ):zg (xd m k) x=(1/((m.choose k:ℝ)*(zA k:ℝ)*(zA (m-k):ℝ)))*zc (bZ k x):=by
 classical
 have hp:∀ f:Finset V→ℝ,(∑ S∈(univ:Finset V).powersetCard (2*k),f S)=∑ S:vC V (2*k),f S.1:=fun f =>
   (sum_bij (fun S _=>S.1) (fun S _=>mem_powersetCard.mpr ⟨subset_univ _,S.2⟩) (fun _ _ _ _ h=>Subtype.ext h)
     (fun S h=>⟨⟨S,(mem_powersetCard.mp h).2⟩,mem_univ _,rfl⟩) (fun _ _=>rfl)).symm
 simp only[zg,dotProduct,Matrix.mulVec,xd,zc,bZ];simp_rw[hp,mul_sum,sum_mul,mul_sum]
 rw[sum_comm];conv_lhs=>arg 2;ext q;rw[sum_comm]
 rw[sum_comm];refine sum_congr rfl fun S _ => ?_;rw[sq,sum_mul,mul_sum,sum_comm]
 refine sum_congr rfl fun p _ => ?_;rw[mul_sum,mul_sum]
 exact sum_congr rfl fun q _=>by by_cases h1:zh S.1 p<;>by_cases h2:zh S.1 q<;>simp[h1,h2];ring
lemma fe (r:ℕ) (y:vC V (2*r)→ℝ):vG r y∈ qw r:=by
 classical
 rw[show vG r y=∑ S,y S•∑ M∈ zn S.1 r,kU M by
   ext p;simp only[vG,Finset.sum_apply,Pi.smul_apply,smul_eq_mul];exact sum_congr rfl fun S _=>by rw[← fd S.2 p];split_ifs<;>ring]
 exact Submodule.sum_mem _ fun _ _=>Submodule.smul_mem _ _<|Submodule.sum_mem _ fun M _=>Submodule.subset_span ⟨M,rfl⟩
lemma kA {m k:ℕ} {x:PM V→ℝ} (hx:x∈ zm k):zg (xd m k) x=0:=by
 classical
 rw[bz,show bZ k x=0 by
   ext S;simp only[bZ,Pi.zero_apply]
   trans ∑ p,(if zh S.1 p then (1:ℝ) else 0)*x p
   · exact sum_congr rfl fun _ _=>by split_ifs<;>ring
   · simp_rw[fd S.2,sum_mul];rw[sum_comm];exact sum_eq_zero fun M _=>hx M];simp[zc]
lemma xF {m k:ℕ} (hcard:Fintype.card V=2*m) (hk:k≤3) (hm3:3≤ m) {x:PM V→ℝ} (hx:x∈ zm 3):zg (xd m k) x=0:=
 kA (qM hcard hk hm3 hx)
noncomputable def f9 (j:ℕ) (f:vC V j→ℝ):vC V (j+1)→ℝ:=fun S=>∑ T,if T.1⊆ S.1 then f T else 0
noncomputable def gz (j:ℕ) (g:vC V (j+1)→ℝ):vC V j→ℝ:=fun R=>∑ S,if R.1⊆ S.1 then g S else 0
noncomputable def v7 (s j:ℕ) (f:vC V s→ℝ):vC V j→ℝ:=fun S=>∑ T,if T.1⊆ S.1 then f T else 0
def dJ:(s:ℕ)→(vC V s→ℝ)→ Prop | 0,_=>True | s+1,z=>gz s z=0
lemma dK (j:ℕ) (f:vC V j→ℝ) (g:vC V (j+1)→ℝ):dotProduct (f9 j f) g=dotProduct f (gz j g):=by simp only[dotProduct,f9,gz,sum_mul,mul_sum];rw[sum_comm];exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by split_ifs<;>ring
lemma cC (s:ℕ) (f:vC V s→ℝ):v7 s s f=f:=by ext S;simp only[v7];rw[sum_eq_single S (fun T _ hne=>if_neg fun h=>hne (Subtype.ext (eq_of_subset_of_card_le h (by rw[T.2,S.2])))) (fun h=>absurd (mem_univ S) h)];simp
lemma ff {s j:ℕ} (f:vC V s→ℝ):f9 j (v7 s j f)=((j+1-s:ℕ):ℝ)•v7 s (j+1) f:=by
 ext S;simp only[f9,v7,Pi.smul_apply,smul_eq_mul,mul_sum]
 trans ∑ R:vC V j,∑ T:vC V s,if T.1⊆ R.1∧R.1⊆ S.1 then f T else 0
 · exact sum_congr rfl fun R _=>by by_cases h:R.1⊆ S.1<;>simp[h]
 · rw[sum_comm];refine sum_congr rfl fun T _ => ?_
   by_cases hTS:T.1⊆ S.1
   · rw[if_pos hTS,← sum_filter,sum_const,nsmul_eq_mul];congr 1;norm_cast
     trans (S.1 \ T.1).card
     · symm; refine card_bij (fun u hu => ⟨S.1.erase u, by rw [card_erase_of_mem (mem_sdiff.mp hu).1, S.2]; omega⟩)
         (fun u hu=>mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨hTS,(mem_sdiff.mp hu).2⟩,erase_subset _ _⟩)
         (fun u1 h1 u2 _ heq=>by have hv:S.1.erase u1=S.1.erase u2:=congr_arg Subtype.val heq;by_contra hne;exact (mem_erase.mp (hv ▸ mem_erase.mpr ⟨hne,(mem_sdiff.mp h1).1⟩)).1 rfl)
         (fun R hR => by have ⟨hTR, hRS⟩ := (mem_filter.mp hR).2
                         obtain ⟨u,h0,h2⟩:=exists_mem_notMem_of_card_lt_card (s:=R.1) (t:=S.1) (by rw[R.2,S.2];omega)
                         exact ⟨u,mem_sdiff.mpr ⟨h0,fun huT=>h2 (hTR huT)⟩,Subtype.ext (eq_of_subset_of_card_le (subset_erase.mpr ⟨hRS,h2⟩) (by rw[card_erase_of_mem h0,S.2,R.2];omega)).symm⟩)
     · rw[card_sdiff_of_subset hTS,S.2,T.2]
   · rw[if_neg hTS,mul_zero];exact sum_eq_zero fun R _=>if_neg fun h=>hTS (Subset.trans h.1 h.2)
lemma fg:∀ (j:ℕ) (y:vC V j→ℝ),
   ∃ z:∀ s:ℕ,vC V s→ℝ,(∀ s≤ j,dJ s (z s))∧y=∑ s∈ range (j+1),v7 s j (z s)
 | 0,y=>⟨fun s=>if h:s=0 then fun S=>y ⟨S.1,S.2.trans h⟩ else 0,
     fun s hs=>by obtain rfl:s=0:=(by omega);trivial,by rw[sum_range_one,cC];ext;simp⟩
 | j+1,y=>by
   let Ul:(vC V j→ℝ) →ₗ[ℝ] (vC V (j+1)→ℝ):=
     ⟨⟨f9 j, fun _ _ => by ext; simp only [f9, Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by split_ifs <;> ring⟩,
      fun _ _=>by ext;simp[f9,dc]⟩
   obtain ⟨_,⟨w,rfl⟩,v,hv,hy⟩:=kf (LinearMap.range Ul) y
   obtain ⟨z,hz,hw⟩:=fg j w;let c:=fun s=>((j+1-s:ℕ):ℝ)
   let z':∀ s,vC V s→ℝ:=fun s=>if h:s=j+1 then fun S=>v ⟨S.1,S.2.trans h⟩ else c s•z s
   have hzl:z' (j+1)=v:=funext fun _=>by simp[z']
   refine ⟨z',fun s hs => ?_,?_⟩
   · by_cases h:s=j+1
     · subst h;rw[hzl];change gz j v=0;ext T
       have hd:dotProduct (f9 j (Pi.single T 1)) v=0:=by rw[dotProduct_comm];exact hv _ ⟨Pi.single T 1,rfl⟩
       rw[dK] at hd;simpa [dotProduct,Pi.single_apply] using hd
     · rw [show z' s = c s • z s by simp [z', h]]
       cases s with | zero=>trivial | succ s' =>
         change gz s' _=0;ext R;simp only[gz,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,dc]
         rw[show (∑ S:vC V (s'+1),if R.1⊆ S.1 then z (s'+1) S else 0)=0 from congr_fun (hz (s'+1) (by omega)) R,mul_zero]
   · rw[sum_range_succ,hzl,cC,hy,hw,map_sum];congr 1
     refine sum_congr rfl fun s hs => ?_;have:=mem_range.mp hs
     rw [show z' s = c s • z s by simp [z', show s ≠ j + 1 by omega],
       show v7 s (j+1) (c s•z s)=c s•v7 s (j+1) (z s) from funext fun _=>by simp[v7,dc],← ff (z s)];rfl
lemma dt {s:ℕ} {z:vC V s→ℝ} (hz:dJ s z) {A:Finset V} (hA:A.card < s):(∑ T:vC V s,if A⊆ T.1 then z T else 0)=0:=by
 cases s with | zero=>omega | succ s' =>
   have hU:=congr_arg (dotProduct · z) (ff (j:=s') (Pi.single (⟨A,rfl⟩:vC V A.card) (1:ℝ)))
   rw[dK,hz,dotProduct_zero,smul_dotProduct,smul_eq_mul] at hU
   have h0:=(mul_eq_zero.mp hU.symm).resolve_left (ne_of_gt (Nat.cast_pos.mpr (by omega:0 < s'+1-A.card)))
   trans dotProduct (v7 A.card (s'+1) (Pi.single (⟨A,rfl⟩:vC V A.card) (1:ℝ))) z
   · simp only[dotProduct];refine sum_congr rfl fun T _ => ?_
     rw[show v7 A.card (s'+1) (Pi.single (⟨A,rfl⟩:vC V A.card) (1:ℝ)) T=if A⊆ T.1 then 1 else 0 by
       simp only[v7,Pi.single_apply]
       rw[sum_eq_single (⟨A,rfl⟩:vC V A.card) (fun _ _ h=>by simp[h]) (fun h=>absurd (mem_univ _) h)];simp]
     split_ifs<;>ring
   · exact h0
lemma cT {s:ℕ} {z:vC V s→ℝ} (hz:dJ s z) {W:Finset V} (hW:W.card≤ s) (f:ℕ→ℝ):(∑ T,f (W ∩ T.1).card*z T)=if hE:W.card=s then (∑ a∈ range (s+1),(-1:ℝ)^(s-a)*(s.choose a:ℝ)*f a)*z ⟨W,hE⟩ else 0:=by
 have hB:∀ B⊆ W,(∑ T,if T.1 ∩ W=B then z T else 0)=if hE:W.card=s then (-1:ℝ)^(W \ B).card*z ⟨W,hE⟩ else 0:=fun B hBW=>by
   trans ∑ C∈(W \ B).powerset,(-1:ℝ)^C.card*∑ T,if B ∪ C⊆ T.1 then z T else 0
   · simp_rw[← dc];rw[sum_comm (s:=(W \ B).powerset)];refine sum_congr rfl fun T _ => ?_
     by_cases hBT:B⊆ T.1
     · have h0:T.1 ∩ W=B↔T.1 ∩ (W \ B) = ∅:=by
         simp only[Finset.ext_iff,mem_inter,mem_sdiff,notMem_empty,iff_false,not_and,not_not]
         exact ⟨fun h x hxT hxW=>(h x).mp ⟨hxT,hxW⟩,fun h x=>⟨fun ⟨hxT,hxW⟩=>h x hxT hxW,fun hxB=>⟨hBT hxB,hBW hxB⟩⟩⟩
       rw[← sum_filter,show (W \ B).powerset.filter (fun C=>B ∪ C⊆ T.1)=(T.1 ∩ (W \ B)).powerset by
           ext C;simp only[mem_filter,mem_powerset,union_subset_iff,hBT,true_and,subset_inter_iff];tauto,
         ← sum_mul,xq];simp only[← h0];split_ifs<;>ring
     · rw[if_neg fun (h:T.1 ∩ W=B)=>hBT (h ▸ inter_subset_left)]
       exact (sum_eq_zero fun C _=>if_neg fun h=>hBT (Subset.trans subset_union_left h)).symm
   · split_ifs with hE
     · rw[sum_eq_single (W \ B) (fun C hCm hne=>by
         rw[dt hz (by have:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hCm,hne⟩);have:=card_sdiff_of_subset hBW;rw[card_union_of_disjoint (disjoint_left.mpr fun _ hxB hxC=>(mem_sdiff.mp (mem_powerset.mp hCm hxC)).2 hxB)];omega),mul_zero])
         (fun h=>absurd (mem_powerset.mpr Subset.rfl) h),union_sdiff_of_subset hBW,
         sum_eq_single ⟨W,hE⟩ (fun T _ hne=>if_neg fun h=>hne (Subtype.ext (eq_of_subset_of_card_le h (by rw[T.2,hE])).symm)) (fun h=>absurd (mem_univ _) h),if_pos Subset.rfl]
     · exact sum_eq_zero fun C hCm=>by rw[dt hz (by have:=card_le_card (union_subset hBW (Subset.trans (mem_powerset.mp hCm) sdiff_subset));omega),mul_zero]
 trans ∑ B∈ W.powerset,f B.card*∑ T,if T.1 ∩ W=B then z T else 0
 · simp_rw[← dc];rw[sum_comm (s:=W.powerset)]
   exact sum_congr rfl fun T _=>by rw[inter_comm W T.1,sum_ite_eq W.powerset (T.1 ∩ W),if_pos (mem_powerset.mpr inter_subset_right)]
 · rw [sum_congr rfl fun B hBm => by rw [hB B (mem_powerset.mp hBm)]]; split_ifs with hE
   · rw [← sum_fiberwise_of_maps_to (g := card) (t := range (s + 1)) (fun B hBm => mem_range.mpr (by have := card_le_card (mem_powerset.mp hBm); omega)), sum_mul]
     refine sum_congr rfl fun a _ => ?_
     rw [← powersetCard_eq_filter, sum_congr rfl fun B hBm => by have ⟨hBs, hc⟩ := mem_powersetCard.mp hBm; rw [hc, card_sdiff_of_subset hBs, hE, hc],
       sum_const,card_powersetCard,hE,nsmul_eq_mul];ring
   · simp
lemma fh {m j:ℕ} (hcard:Fintype.card V=2*m) (hjm:j≤2*m) (A:Finset V):(univ.filter fun S:vC V j=>A⊆ S.1).card=(2*m-A.card).choose (2*m-j):=by
 have h:(univ.filter fun S:vC V j=>A⊆ S.1).card=(Aᶜ.powersetCard (2*m-j)).card:=
   card_bij (fun S _ => S.1ᶜ) (fun S hS => mem_powersetCard.mpr ⟨compl_subset_compl.mpr (mem_filter.mp hS).2, by rw [card_compl, hcard, S.2]⟩)
     (fun _ _ _ _ h=>Subtype.ext (compl_injective h))
     (fun B hB => by have ⟨hs, hc⟩ := mem_powersetCard.mp hB; exact ⟨⟨Bᶜ, by rw [card_compl, hcard, hc]; omega⟩,
       mem_filter.mpr ⟨mem_univ _,fun x hx=>mem_compl.mpr fun hxB=>mem_compl.mp (hs hxB) hx⟩,compl_compl B⟩)
 rw[h,card_powersetCard,card_compl,hcard]
lemma dd {m s s' j:ℕ} (hcard:Fintype.card V=2*m) (hjm:j≤2*m) (hne:s≠s') {z:vC V s→ℝ} {z':vC V s'→ℝ} (hz:dJ s z) (hz':dJ s' z'):dotProduct (v7 s j z) (v7 s' j z')=0:=by
 have h0:∀ {a b:ℕ},a < b→∀ {za:vC V a→ℝ} {zb:vC V b→ℝ},dJ b zb→ dotProduct (v7 a j za) (v7 b j zb)=0:=by
   intro a b h2 za zb h1;unfold v7;rw[wv];refine sum_eq_zero fun T1 _ => ?_
   simp_rw[← union_subset_iff,fh hcard hjm]
   rw[show (∑ T2:vC V b,(((2*m-(T1.1 ∪ T2.1).card).choose (2*m-j):ℕ):ℝ)*zb T2)=0 by
     trans ∑ T2:vC V b,(((2*m-(a+b-(T1.1 ∩ T2.1).card)).choose (2*m-j):ℕ):ℝ)*zb T2
     · exact sum_congr rfl fun T2 _=>by have:=card_union_add_card_inter T1.1 T2.1;rw[T1.2,T2.2] at this;rw[show (T1.1 ∪ T2.1).card=a+b-(T1.1 ∩ T2.1).card by omega]
     · rw[cT h1 (by rw[T1.2];omega) (fun d=>(((2*m-(a+b-d)).choose (2*m-j):ℕ):ℝ)),dif_neg (by rw[T1.2];omega)],mul_zero]
 rcases lt_or_gt_of_ne hne with h | h;exact h0 h hz';rw[dotProduct_comm];exact h0 h hz
lemma fM {m s j:ℕ} (hcard:Fintype.card V=2*m) (hsj:s≤ j) (hjm:s+j≤2*m) {z:vC V s→ℝ} (hz:dJ s z):zc (v7 s j z)=(((2*m-2*s).choose (j-s):ℕ):ℝ)*zc z:=by
 rw[zv];unfold v7;rw[wv];simp_rw[← union_subset_iff,fh (j:=j) hcard (by omega)]
 have h0:∀ T1:vC V s,(∑ T2:vC V s,(((2*m-(T1.1 ∪ T2.1).card).choose (2*m-j):ℕ):ℝ)*z T2) =
     (((2*m-2*s).choose (j-s):ℕ):ℝ)*z T1:=fun T1=>by
   trans ∑ T2:vC V s,(((2*m-2*s+(T1.1 ∩ T2.1).card).choose (2*m-j):ℕ):ℝ)*z T2
   · exact sum_congr rfl fun T2 _=>by
       have h1:=card_le_card (inter_subset_left (s₁:=T1.1) (s₂:=T2.1));have h2:=card_union_add_card_inter T1.1 T2.1;rw[T1.2] at h1 h2;rw[T2.2] at h2
       rw[show 2*m-(T1.1 ∪ T2.1).card=2*m-2*s+(T1.1 ∩ T2.1).card by omega]
   · rw [cT hz (le_of_eq T1.2) (fun d => (((2 * m - 2 * s + d).choose (2 * m - j) : ℕ) : ℝ)), dif_pos T1.2, bX s (2 * m - 2 * s) (2 * m - j) (by omega)]
     congr 1;norm_cast;rw[show 2*m-j-s=(2*m-2*s)-(j-s) by omega,Nat.choose_symm (by omega)]
 simp_rw[h0,zc,mul_sum,sq];exact sum_congr rfl fun _ _=>by ring
lemma ww (p:PM V) (T:Finset V):(T.filter fun v=>p.val v∈ T).card=2*(zi T p).card:=by
 rw[show T.filter (fun v=>p.val v∈ T)=(zi T p).biUnion id by
   ext v;simp only[mem_filter,mem_biUnion,id_eq,zi]
   exact ⟨fun ⟨hv, hpv⟩ => ⟨{v, p.val v}, ⟨mem_image.mpr ⟨v, mem_univ v, rfl⟩, fun z hz => by rcases mem_insert.mp hz with rfl | hz; exacts [hv, mem_singleton.mp hz ▸ hpv]⟩, by simp⟩,
     fun ⟨e,⟨he,hs⟩,hve⟩=>⟨hs hve,hs (((zl p e).mp he).2 v hve)⟩⟩,bY (fc T p)]
open Classical in
lemma fN {m k:ℕ} (hcard:Fintype.card V=2*m) (hkm:k≤ m) (p:PM V) (T:Finset V) :
   (univ.filter fun S:vC V (2*k)=>zh S.1 p∧T⊆ S.1).card=(m-(T.card-(zi T p).card)).choose (m-k):=by
 let Tp:=T ∪ T.image p.val
 have h3:∀ {A:Finset V},zh A p→ zh Aᶜ p:=fun hA u hu=>mem_compl.mpr fun h=>mem_compl.mp hu (zf p u ▸ hA _ h)
 have h5:zh Tp p:=fun u hu=>by
   rcases mem_union.mp hu with h | h;exact mem_union_right _ (mem_image_of_mem _ h)
   rcases mem_image.mp h with ⟨v,hv,rfl⟩;rw[zf];exact mem_union_left _ hv
 have h6:Tp.card=2*(T.card-(zi T p).card):=by
   have hi:T ∩ T.image p.val=T.filter fun v=>p.val v∈ T:=by
     ext v;simp only[mem_inter,mem_image,mem_filter]
     exact ⟨fun ⟨hv,u,hu,h⟩=>⟨hv,by rw[← h,zf];exact hu⟩,fun ⟨hv,hpv⟩=>⟨hv,p.val v,hpv,zf p v⟩⟩
   have h1:=card_union_add_card_inter T (T.image p.val);change Tp.card+_=_ at h1;rw[card_image_of_injective T p.val.injective,hi,ww] at h1
   have:2*(zi T p).card≤ T.card:=by rw[← ww];exact card_filter_le _ _
   omega
 have h1:(univ.filter fun S:vC V (2*k)=>zh S.1 p∧T⊆ S.1).card=((zi Tpᶜ p).powersetCard (m-k)).card:=by
   refine card_bij (fun S _=>zi S.1ᶜ p) ?_ (fun _ h1 _ h2 heq=>Subtype.ext<|compl_injective (by rw[← dr (h3 (mem_filter.mp h1).2.1),← dr (h3 (mem_filter.mp h2).2.1),heq])) ?_
   · intro S hS;have ⟨hSm,hTS⟩:=(mem_filter.mp hS).2
     have h7:S.1ᶜ⊆ Tpᶜ:=compl_subset_compl.mpr (union_subset hTS (image_subset_iff.mpr fun u hu=>hSm u (hTS hu)))
     exact mem_powersetCard.mpr ⟨fun e he=>mem_filter.mpr ⟨(mem_filter.mp he).1,Subset.trans (mem_filter.mp he).2 h7⟩,ds (by rw[card_compl,hcard,S.2];omega) (h3 hSm)⟩
   · intro B hB;have ⟨hBK,hBc⟩:=mem_powersetCard.mp hB;have h4:B⊆ z9 p:=Subset.trans hBK (fc Tpᶜ p);let U:=B.biUnion id
     have h9:zi U p=B:=by
       ext e;simp only[zi,mem_filter]
       refine ⟨fun ⟨he,heS⟩ => ?_,fun heB=>⟨h4 heB,fun u hu=>mem_biUnion.mpr ⟨e,heB,hu⟩⟩⟩
       obtain ⟨u,h0⟩:=card_pos.mp (by rw[((zl p e).mp he).1];omega)
       rcases mem_biUnion.mp (heS h0) with ⟨e',h8,h0'⟩
       rwa [of_not_not fun h=>disjoint_left.mp (zI p he (h4 h8) h) h0 h0']
     exact ⟨⟨Uᶜ, by rw [card_compl, hcard, bY h4, hBc]; omega⟩,
       mem_filter.mpr ⟨mem_univ _, h3 fun u hu => by rcases mem_biUnion.mp hu with ⟨e, he, h0⟩; exact mem_biUnion.mpr ⟨e, he, ((zl p e).mp (h4 he)).2 u h0⟩,
         Subset.trans subset_union_left (by simpa using compl_subset_compl.mpr (fun u hu=>by rcases mem_biUnion.mp hu with ⟨e,he,h0⟩;exact (mem_filter.mp (hBK he)).2 h0:U⊆ Tpᶜ))⟩,
       by change zi Uᶜᶜ p=B;rwa [compl_compl]⟩
 rw[h1,card_powersetCard,ds (r:=m-(T.card-(zi T p).card)) (by have:=card_le_univ Tp;rw[card_compl,hcard,h6] at *;omega) (h3 h5)]
lemma de {s t:ℕ} (ht:2*t≠s) {z:vC V s→ℝ} (hz:dJ s z) (p:PM V):∑ T,((zi T.1 p).card.choose t:ℝ)*z T=0:=by
 rcases lt_or_gt_of_ne ht with h | h
 · have h0:∀ T:vC V s,((zi T.1 p).card.choose t:ℝ)*z T =
       ∑ M∈(z9 p).powersetCard t,if M.biUnion id⊆ T.1 then z T else 0:=fun T=>by
     rw[← card_powersetCard,← sum_filter,sum_const,nsmul_eq_mul];congr 1;norm_cast;congr 1;ext M;simp only[mem_powersetCard,mem_filter,biUnion_subset,id_eq]
     exact ⟨fun ⟨hM,hc⟩=>⟨⟨Subset.trans hM (fc T.1 p),hc⟩,fun e he=>(mem_filter.mp (hM he)).2⟩,
       fun ⟨⟨hM,hc⟩,hsub⟩=>⟨fun e he=>mem_filter.mpr ⟨hM he,hsub e he⟩,hc⟩⟩
   simp_rw[h0];rw[sum_comm];exact sum_eq_zero fun M hM=>by
     have ⟨hMs,hMc⟩:=mem_powersetCard.mp hM;exact dt hz (by rw[bY hMs,hMc];omega)
 · exact sum_eq_zero fun T _=>by
     have hl:2*(zi T.1 p).card≤ T.1.card:=by rw[← ww];exact card_filter_le _ _
     rw[T.2] at hl;rw[Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
lemma dL {m k s:ℕ} (hcard:Fintype.card V=2*m) (hsm:s≤ m) (hkm:k≤ m) (z:vC V s→ℝ) (p:PM V):vG k (v7 s (2*k) z) p=∑ t∈ range (m-k+1),((m-s).choose (m-k-t):ℝ)*∑ T,((zi T.1 p).card.choose t:ℝ)*z T:=by
 classical
 simp only[vG,v7]
 trans ∑ S:vC V (2*k),∑ T,if zh S.1 p∧T.1⊆ S.1 then z T else 0
 · exact sum_congr rfl fun S _=>by by_cases h:zh S.1 p<;>simp[h]
 · rw[sum_comm]
   trans ∑ T,∑ t∈ range (m-k+1),((m-s).choose (m-k-t):ℝ)*(((zi T.1 p).card.choose t:ℝ)*z T)
   · refine sum_congr rfl fun T _ => ?_
     have hl:(zi T.1 p).card≤ s:=by have:=card_filter_le T.1 (fun v=>p.val v∈ T.1);rw[ww,T.2] at this;omega
     rw[← sum_filter,sum_const,nsmul_eq_mul,fN hcard hkm p T.1,T.2,
       show m-(s-(zi T.1 p).card)=(zi T.1 p).card+(m-s) by omega,
       Nat.add_choose_eq,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum,sum_mul]
     exact sum_congr rfl fun t _=>by push_cast;ring
   · rw[sum_comm];exact sum_congr rfl fun _ _=>by rw[mul_sum]
lemma fj {m k s:ℕ} (hcard:Fintype.card V=2*m) (hsm:s≤ m) (hkm:k≤ m) (hodd:s % 2=1) {z:vC V s→ℝ} (hz:dJ s z):vG k (v7 s (2*k) z)=0:=by ext p;simp only[Pi.zero_apply];rw[dL hcard hsm hkm z p];exact sum_eq_zero fun t _=>by rw[de (by omega) hz p,mul_zero]
lemma cD {m k r:ℕ} (hcard:Fintype.card V=2*m) (hrk:r≤ k) (h2k:2*k≤ m) {z:vC V (2*r)→ℝ} (hz:dJ (2*r) z):vG k (v7 (2*r) (2*k) z)=(((m-2*r).choose (k-r):ℕ):ℝ)•vG r z:=by
 classical
 ext p;simp only[Pi.smul_apply,smul_eq_mul];rw[dL hcard (by omega) (by omega) z p]
 rw[sum_eq_single r (fun t _ hne=>by rw[de (by omega) hz p,mul_zero]) (fun h=>absurd (mem_range.mpr (by omega)) h)]
 congr 1
 · norm_cast;rw[show m-k-r=(m-2*r)-(k-r) by omega,Nat.choose_symm (by omega)]
 · exact sum_congr rfl fun T _=>by
     have h1:2*(zi T.1 p).card≤ T.1.card:=by rw[← ww];exact card_filter_le _ _
     have h0:(zi T.1 p).card=r↔zh T.1 p:=by
       rw[← Nat.mul_right_inj (by omega:2≠0),← ww]
       have:(T.1.filter fun v=>p.val v∈ T.1).card=2*r↔(T.1.filter fun v=>p.val v∈ T.1)=T.1:=
         ⟨fun h=>eq_of_subset_of_card_le (filter_subset _ _) (by rw[h,T.2]),fun h=>by rw[h,T.2]⟩
       rw[this,filter_eq_self];rfl
     by_cases h:zh T.1 p
     · rw[if_pos h,h0.mpr h,Nat.choose_self,Nat.cast_one,one_mul]
     · rw[if_neg h,Nat.choose_eq_zero_of_lt (by have:=mt h0.mp h;rw[T.2] at h1;omega),Nat.cast_zero,zero_mul]
open Classical in
lemma df {r1 r2:ℕ} (T1:vC V (2*r1)) (T2:vC V (2*r2)) :
   (univ.filter fun p:PM V=>zh T1.1 p∧zh T2.1 p).card =
     vw (T1.1 ∩ T2.1).card*vw (2*r1-(T1.1 ∩ T2.1).card) *
       (vw (2*r2-(T1.1 ∩ T2.1).card)*vw (Fintype.card V-2*r1-(2*r2-(T1.1 ∩ T2.1).card))):=by
 let A1:Finset {u:V // u∈ T1.1}:=univ.filter fun u=>u.1∈ T2.1
 let A2:Finset {u:V // u∉ T1.1}:=univ.filter fun u=>u.1∈ T2.1
 let eS:{p:PM V // zh T1.1 p∧zh T2.1 p} ≃
     {q:PM {u:V // u∈ T1.1} // zh A1 q}×{q:PM {u:V // u∉ T1.1} // zh A2 q}:=
   { toFun:=fun p=>let pq:=zd T1.1 ⟨p.1,p.2.1⟩
       (⟨pq.1,fun u hu=>mem_filter.mpr ⟨mem_univ _,p.2.2 u.1 (mem_filter.mp hu).2⟩⟩,
        ⟨pq.2,fun u hu=>mem_filter.mpr ⟨mem_univ _,p.2.2 u.1 (mem_filter.mp hu).2⟩⟩)
     invFun:=fun q=>let p:=(zd T1.1).symm (q.1.1,q.2.1)
       ⟨p.1,p.2,fun u hu=>by
         by_cases huT:u∈ T1.1
         · rw[z0 _ _ _ huT];exact (mem_filter.mp (q.1.2 ⟨u,huT⟩ (mem_filter.mpr ⟨mem_univ _,hu⟩))).2
         · rw[zK _ _ _ huT];exact (mem_filter.mp (q.2.2 ⟨u,huT⟩ (mem_filter.mpr ⟨mem_univ _,hu⟩))).2⟩
     left_inv:=fun p=>Subtype.ext (by dsimp;exact congr_arg Subtype.val ((zd T1.1).symm_apply_apply ⟨p.1,p.2.1⟩))
     right_inv:=fun q=>have h:=(zd T1.1).apply_symm_apply (q.1.1,q.2.1);Prod.ext (Subtype.ext (congr_arg Prod.fst h)) (Subtype.ext (congr_arg Prod.snd h)) }
 have h0:A1.card=(T1.1 ∩ T2.1).card:=card_bij (fun u _=>u.1) (fun u hu=>mem_inter.mpr ⟨u.2,(mem_filter.mp hu).2⟩) (fun _ _ _ _ h=>Subtype.ext h)
   (fun u hu=>⟨⟨u,(mem_inter.mp hu).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hu).2⟩,rfl⟩)
 have h1:A2.card=2*r2-(T1.1 ∩ T2.1).card:=by
   have hb:A2.card=(T2.1 \ T1.1).card:=card_bij (fun u _=>u.1) (fun u hu=>mem_sdiff.mpr ⟨(mem_filter.mp hu).2,u.2⟩) (fun _ _ _ _ h=>Subtype.ext h)
     (fun u hu=>⟨⟨u,(mem_sdiff.mp hu).2⟩,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hu).1⟩,rfl⟩)
   have:=card_sdiff_add_card_inter T2.1 T1.1;rw[T2.2,inter_comm] at this;omega
 rw[← Fintype.card_subtype,Fintype.card_congr eS,Fintype.card_prod,f8 A1,f8 A2,Fintype.card_subtype_compl,Fintype.card_coe,T1.2,h0,h1]
lemma dg {r1 r2:ℕ} (hne:r1≠r2) {z1:vC V (2*r1)→ℝ} {z2:vC V (2*r2)→ℝ} (hz1:dJ (2*r1) z1) (hz2:dJ (2*r2) z2):dotProduct (vG r1 z1) (vG r2 z2)=0:=by
 classical
 have h0:∀ {a b:ℕ} (h1:a < b) {za:vC V (2*a)→ℝ} {zb:vC V (2*b)→ℝ},dJ (2*b) zb→ dotProduct (vG a za) (vG b zb)=0:=by
   intro a b h1 za zb h2;unfold vG;rw[wv];refine sum_eq_zero fun T1 _ => ?_
   simp_rw [df T1]; rw [cT h2 (by rw [T1.2]; omega)
     (fun d=>((vw d*vw (2*a-d)*(vw (2*b-d)*vw (Fintype.card V-2*a-(2*b-d))):ℕ):ℝ)),dif_neg (by rw[T1.2];omega),mul_zero]
 rcases lt_or_gt_of_ne hne with h | h;exact h0 h hz2;rw[dotProduct_comm];exact h0 h hz1
lemma fO {m r:ℕ} (hcard:Fintype.card V=2*m) (h2r:2*r≤ m) {z:vC V (2*r)→ℝ} (hz:dJ (2*r) z):zc (vG r z)=((zA r*2^r*(m-r).descFactorial r*zA (m-2*r):ℕ):ℝ)*zc z:=by
 classical
 let f:ℕ→ℝ:=fun d=>((vw d*vw (2*r-d)*(vw (2*r-d)*vw (2*m-2*r-(2*r-d))):ℕ):ℝ)
 rw[zv];unfold vG;rw[wv]
 have h0:∀ T1,(∑ T2,((univ.filter fun p:PM V=>zh T1.1 p∧zh T2.1 p).card:ℝ)*z T2) =
     ((zA r*2^r*(m-r).descFactorial r*zA (m-2*r):ℕ):ℝ)*z T1:=fun T1=>by
   simp_rw[df T1,hcard];rw[cT hz (le_of_eq T1.2) f,dif_pos T1.2];congr 1
   rw[bW r _ fun a _ ho=>by simp[f,vw,ho]]
   trans ∑ t∈ range (r+1),(((2*r).choose (2*t)*(zA t*zA (r-t)^2*zA (m-2*r+t)):ℕ):ℝ)
   · refine sum_congr rfl fun t ht => ?_;have:=mem_range.mp ht
     rw[show (-1:ℝ)^(2*r-2*t)=1 by rw[show 2*r-2*t=2*(r-t) by omega,pow_mul];norm_num,one_mul]
     dsimp[f];rw[show 2*r-2*t=2*(r-t) by omega,show 2*m-2*r-2*(r-t)=2*(m-2*r+t) by omega,dq,dq,dq];push_cast;ring
   · norm_cast
     rw[show (∑ t∈ range (r+1),(2*r).choose (2*t)*(zA t*zA (r-t)^2*zA (m-2*r+t))) =
         zA r*∑ t∈ range (r+1),r.choose t*zA (r-t)*zA (m-2*r+t) by
       rw[mul_sum];exact sum_congr rfl fun t ht=>by
         have:=f6 (Nat.lt_succ_iff.mp (mem_range.mp ht))
         calc _ = ((2 * r).choose (2 * t) * zA t * zA (r - t)) * zA (r - t) * zA (m - 2 * r + t) := by ring
           _=_:=by rw[this];ring,cz,show m-2*r+r=m-r by omega];ring
 simp_rw[h0,zc,mul_sum,sq];exact sum_congr rfl fun _ _=>by ring
lemma fk {r n:ℕ} (hrn:r≤ n):n.descFactorial r*zA (n-r)*zA r≤ r.factorial*zA n:=by
 induction n,hrn using Nat.le_induction with
 | base=>simp[Nat.descFactorial_self]
 | @succ n hrn ih =>
   apply Nat.le_of_mul_le_mul_right _ (by omega:0 < n+1-r)
   have hd:(n+1).descFactorial r*(n+1-r)=(n+1)*n.descFactorial r:=by rw[mul_comm,← Nat.descFactorial_succ,Nat.succ_descFactorial_succ]
   have hi:(n+1)*(2*(n-r)+1)≤(n+1-r)*(2*n+1):=by
     have:(n+1)*(2*(n-r)+1)+r=(n+1-r)*(2*n+1):=by zify [hrn,(by omega:r≤ n+1)];ring
     omega
   calc _ = ((n + 1).descFactorial r * (n + 1 - r)) * zA ((n - r) + 1) * zA r := by rw [← show n + 1 - r = n - r + 1 by omega]; ring
     _=((n+1)*(2*(n-r)+1))*(n.descFactorial r*zA (n-r)*zA r):=by rw[hd,oddDF_succ];ring
     _≤((n+1-r)*(2*n+1))*(r.factorial*zA n):=Nat.mul_le_mul hi ih
     _=_:=by rw[oddDF_succ];ring
lemma gk {m r:ℕ} (hr4:4≤ r) (h2r:2*r≤ m):35*m.choose 4*(2^r*r.factorial)≤128*(zA r*m.choose r):=by
 induction r,hr4 using Nat.le_induction with
 | base=>rw[show 2^4*Nat.factorial 4=384 by decide,show zA 4=105 by decide];linarith
 | @succ r hr4 ih =>
   apply Nat.le_of_mul_le_mul_right _ (by omega:0 < r+1)
   have hi:2*(r+1)^2≤(2*r+1)*(m-r):=le_trans (by nlinarith) (Nat.mul_le_mul_left (2*r+1) (by omega:r+2≤ m-r))
   calc _ = (2 * (r + 1) ^ 2) * (35 * m.choose 4 * (2 ^ r * r.factorial)) := by rw [pow_succ, Nat.factorial_succ]; ring
     _≤((2*r+1)*(m-r))*(128*(zA r*m.choose r)):=Nat.mul_le_mul hi (ih (by omega))
     _=128*((2*r+1)*zA r)*(m.choose r*(m-r)):=by ring
     _=_:=by rw[← Nat.choose_succ_right_eq m r,← oddDF_succ];ring
lemma fl {m k r:ℕ} (hr4:4≤ r) (hrk:r≤ k) (h2k:2*k≤ m):((m-2*r).choose (k-r):ℝ)^2*((zA r*2^r*(m-r).descFactorial r*zA (m-2*r):ℕ):ℝ)≤((m.choose k:ℝ)*zA k*zA (m-k))*(128/(35*(m.choose 4:ℝ)))*((2*m-4*r).choose (2*k-2*r):ℝ):=by
 set a:=m-2*r;set b:=k-r;set d:=m-k-r;set F:=r.factorial;set O:=zA r;set c4:=m.choose 4;set C2:=(2*m-4*r).choose (2*k-2*r);set P:=m.choose k*zA k*zA (m-k);set L:=a.choose b^2*(O*2^r*(m-r).descFactorial r*zA a)
 have hN:35*c4*L≤128*(P*C2):=by
   apply Nat.le_of_mul_le_mul_right _ (by have:=vb r;have:=Nat.factorial_pos r;have:=Nat.choose_pos (by omega:r≤ m);positivity:0 < O*F*m.choose r)
   have h1:C2*zA b*zA d=a.choose b*zA a:=by
     rw[show C2=(2*a).choose (2*b) by dsimp[C2];rw[show 2*m-4*r=2*a by omega,show 2*k-2*r=2*b by omega],← show a-b=d by omega];exact f6 (by omega)
   have h2:a.choose b*(m-r).descFactorial r*F*m.choose r=m.choose k*k.descFactorial r*(m-k).descFactorial r:=by
     apply Nat.eq_of_mul_eq_mul_right (by positivity:0 < b.factorial*d.factorial)
     calc _ = (a.choose b * b.factorial * (a - b).factorial) * (m - r).descFactorial r * (m.choose r * F) := by rw [show a - b = d by omega]; ring
       _=m.choose r*F*(m-r).factorial:=by rw[Nat.choose_mul_factorial_mul_factorial (by omega),show a=m-r-r by omega,Nat.factorial_mul_descFactorial (by omega)];ring
       _=m.choose k*k.factorial*(m-k).factorial:=by rw[Nat.choose_mul_factorial_mul_factorial (by omega),Nat.choose_mul_factorial_mul_factorial (by omega)]
       _=_:=by rw[← Nat.factorial_mul_descFactorial hrk,← Nat.factorial_mul_descFactorial (by omega:r≤ m-k)];ring
   calc _ = (35 * c4 * 2 ^ r) * (a.choose b * zA a) * (a.choose b * (m - r).descFactorial r * F * m.choose r) * O ^ 2 := by dsimp [L]; ring
     _=(35*c4*2^r*C2*m.choose k)*((k.descFactorial r*zA b*O)*((m-k).descFactorial r*zA d*O)):=by rw[← h1,h2];ring
     _≤(35*c4*2^r*C2*m.choose k)*((F*zA k)*(F*zA (m-k))):=Nat.mul_le_mul_left _ (Nat.mul_le_mul (fk hrk) (fk (by omega:r≤ m-k)))
     _=(35*c4*(2^r*F))*(C2*P*F):=by dsimp[P];ring
     _≤(128*(O*m.choose r))*(C2*P*F):=Nat.mul_le_mul_right _ (gk hr4 (by omega))
     _=_:=by ring
 have hR:((35*c4*L:ℕ):ℝ)≤((128*(P*C2):ℕ):ℝ):=by exact_mod_cast hN
 rw [show ((m.choose k : ℝ) * zA k * zA (m - k)) * (128 / (35 * (c4 : ℝ))) * (C2 : ℝ) = (128 * ((P : ℝ) * C2)) / (35 * c4) by dsimp [P]; push_cast; ring,
   le_div_iff₀ (by have:=Nat.choose_pos (by omega:4≤ m);positivity:(0:ℝ) < 35*c4)]
 dsimp[L] at hR;push_cast at hR ⊢;linarith
lemma xL {m k:ℕ} (hcard:Fintype.card V=2*m) (hk4:4≤ k) (h2k:2*k≤ m) {x:PM V→ℝ} (hx:x∈ zm 3):zg (xd m k) x≤(128/(35*(m.choose 4:ℝ)))*zc x:=by
 classical
 let c:ℝ:=m.choose k*zA k*zA (m-k);let B:ℝ:=128/(35*(m.choose 4:ℝ));let S:=Icc 4 k
 have h5:0 < c:=by have:=Nat.choose_pos (by omega:k≤ m);have:=vb k;have:=vb (m-k);positivity
 let y:=bZ k x;obtain ⟨z,hz,hy⟩:=fg (2*k) y
 let w:=fun s=>v7 s (2*k) (z s);let u:=fun r=>vG k (w (2*r))
 have h6:∀ s1≤2*k,∀ s2≤2*k,s1≠s2→ dotProduct (w s1) (w s2)=0:=fun _ h1 _ h2 h=>dd hcard (by omega) h (hz _ h1) (hz _ h2)
 have h4:∀ s≤2*k,(s % 2=1∨s≤7)→ w s=0:=fun s hs h=>by
   rw[← qV,← show dotProduct y (w s)=zc (w s) by
     rw[hy,sum_dotProduct,sum_eq_single s (fun s' hs' h=>h6 s' (Nat.lt_succ_iff.mp (mem_range.mp hs')) s hs h) (fun h=>absurd (mem_range.mpr (by omega)) h),zv],cB]
   by_cases hodd:s % 2=1
   · rw[fj hcard (by omega) (by omega) hodd (hz s hs),dotProduct_zero]
   · obtain ⟨r, rfl⟩ : ∃ r, s = 2 * r := ⟨s / 2, by omega⟩
     rw [cD hcard (by omega) h2k (hz (2 * r) hs), dotProduct_smul, smul_eq_mul,
       (qD 3 x).mp hx _ (vH hcard (by omega:r≤3) (by omega) (fe r (z (2*r)))),mul_zero]
 have h7:y=∑ r∈ S,w (2*r):=by
   rw[hy,bW k w fun s hs ho=>h4 s hs (.inl ho),
     ← sum_filter_of_ne (p:=(4≤ ·)) fun r hr hne=>by by_contra h;exact hne (h4 (2*r) (by have:=mem_range.mp hr;omega) (.inr (by omega)))]
   congr 1;ext r;simp only[S,mem_filter,mem_range,mem_Icc];omega
 have h9:zc y=∑ r∈ S,zc (w (2*r)):=h7 ▸ cA S _ fun _ h1 _ h2 hne=>h6 _ (by have:=mem_Icc.mp h1;omega) _ (by have:=mem_Icc.mp h2;omega) (by omega)
 have h3:∀ r∈ S,u r=((m-2*r).choose (k-r):ℝ)•vG r (z (2*r)):=fun r hr=>cD hcard (mem_Icc.mp hr).2 h2k (hz _ (by have:=mem_Icc.mp hr;omega))
 have ha:zc (vG k y)≤(c*B)*zc y:=by
   rw [show vG k y = ∑ r ∈ S, u r by ext p; simp only [vG, h7, Finset.sum_apply, ← sum_filter]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_filter _ _,
     cA S u fun r1 h1 r2 h2 hne=>by
       rw[h3 r1 h1,h3 r2 h2,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
         dg hne (hz _ (by have:=mem_Icc.mp h1;omega)) (hz _ (by have:=mem_Icc.mp h2;omega)),mul_zero,mul_zero],h9,mul_sum]
   refine sum_le_sum fun r hr => ?_;have h8:=mem_Icc.mp hr
   rw [h3 r hr, show zc (((m - 2 * r).choose (k - r) : ℝ) • vG r (z (2 * r))) = ((m - 2 * r).choose (k - r) : ℝ) ^ 2 * zc (vG r (z (2 * r))) by simp [zc, mul_pow, ← mul_sum],
     fO hcard (by omega) (hz (2 * r) (by omega)), show zc (w (2 * r)) = ((2 * m - 4 * r).choose (2 * k - 2 * r) : ℝ) * zc (z (2 * r)) by
       simpa [w,show 2*m-2*(2*r)=2*m-4*r by omega] using fM hcard (by omega) (by omega) (hz (2*r) (by omega)),← mul_assoc,← mul_assoc]
   exact mul_le_mul_of_nonneg_right (fl h8.1 h8.2 h2k) (zu _)
 have hb:zc y^2≤ zc y*((c*B)*zc x):=
   calc zc y ^ 2 = dotProduct x (vG k y) ^ 2 := by rw [zv, cB]
     _≤ zc x*zc (vG k y):=by simpa [dotProduct,zc] using sum_mul_sq_le_sq_mul_sq univ x (vG k y)
     _≤ zc x*((c*B)*zc y):=mul_le_mul_of_nonneg_left ha (zu _)
     _=_:=by ring
 rw[bz];change (1/c)*zc y≤ B*zc x;rw[one_div_mul_eq_div,div_le_iff₀ h5]
 rcases eq_or_lt_of_le (zu y) with h0 | hp
 · rw[← h0];exact mul_nonneg (mul_nonneg (by positivity) (zu _)) (le_of_lt h5)
 · nlinarith
end
end Module3Body
end
section
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
noncomputable def zU (n:ℕ) (r1:ℕ):ℝ:=
 ((2*(n:ℝ)-1)*(r1:ℝ)-(n:ℝ))/(2*(n:ℝ)*((n:ℝ)-1))
lemma w5 {a:ℕ} (hcard:Fintype.card V=2*a) {u v:V} (huv:u≠v):Fintype.card {w:V // w≠u∧w≠v}=2*(a-1):=by
 have h1:Fintype.card {w:V // w≠u∧w≠v}=(({u,v}:Finset V)ᶜ:Finset V).card:=by
   rw[← Fintype.card_coe];exact Fintype.card_congr (Equiv.subtypeEquivRight fun _=>by simp)
 have h2:2≤ Fintype.card V:=card_pair huv ▸ card_le_univ ({u,v}:Finset V);rw[h1,card_compl,card_pair huv,hcard];omega
lemma yv {n r:ℕ} (hcard:Fintype.card V=2*n) (hr1:1≤ r) (hrn:r≤ n) (μ:Multiset ℕ) (L:Matrix (zB V r) (zB V r) ℝ) (hblock:∀ M F:zB V r,M.val.biUnion id≠F.val.biUnion id→ L M F=0) (hcoeff:∀ (M:zB V r) {F:zB V r},F∈ zn (M.val.biUnion id) r→(∑ N∈(zz (M.val.biUnion id)).filter (fun N=>N⊆ F.val),(-1:ℝ)^(r-N.card)*vf (zO μ) M N)=L M F) (lo hi:ℝ) (hW:∀ W∈(univ:Finset V).powersetCard (2*r),∀ y:zB V r→ℝ,lo*(∑ M∈ zn W r,y M^2)≤(∑ M∈ zn W r,y M*∑ F∈ zn W r,L M F*y F)∧(∑ M∈ zn W r,y M*∑ F∈ zn W r,L M F*y F)≤ hi*(∑ M∈ zn W r,y M^2)) {x:PM V→ℝ} (hx:x∈ qw r) (hxp:x∈ zm (r-1)):lo*zc x≤ zg (zO μ) x∧zg (zO μ) x≤ hi*zc x:=by
 classical
 refine x9 r (qg μ)
   (fun z hz=>⟨zF hcard hrn (kg μ) z hz.1,
     ka hcard (by omega) (qg μ) (kg μ) z hz.2⟩) L lo hi (fun y => ?_) (fun z hz => ?_) x ⟨hx,hxp⟩
 · have h0:∀ M∈(univ:Finset (zB V r)),M.val.biUnion id∈(univ:Finset V).powersetCard (2*r):=
     fun M _=>mem_powersetCard.mpr ⟨subset_univ _,zM M⟩
   have h1:∀ W∈(univ:Finset V).powersetCard (2*r),(univ:Finset (zB V r)).filter (fun M=>M.val.biUnion id=W)=zn W r:=fun W hWm=>by
     ext M;simp only[mem_filter,mem_univ,true_and,zn]
     exact ⟨fun h e he=>h ▸ subset_biUnion_of_mem id he,fun hs=>z7 (mem_powersetCard.mp hWm).2 (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩
   have h2:zc y=∑ W∈(univ:Finset V).powersetCard (2*r),∑ M∈ zn W r,y M^2:=by
     rw[zc,← sum_fiberwise_of_maps_to h0];exact sum_congr rfl fun W hWm=>by rw[h1 W hWm]
   have h3:zg L y=∑ W∈(univ:Finset V).powersetCard (2*r),∑ M∈ zn W r,y M*∑ F∈ zn W r,L M F*y F:=by
     simp only[zg,dotProduct,Matrix.mulVec];rw[← sum_fiberwise_of_maps_to h0]
     refine sum_congr rfl fun W hWm=>by
       rw[h1 W hWm];refine sum_congr rfl fun M hM=>congr_arg (y M * ·) (by
         rw[← sum_subset (subset_univ (zn W r))]
         exact fun F _ hFn=>by rw[hblock M F fun h=>hFn (by rw[← h1 W hWm];exact mem_filter.mpr ⟨mem_univ _,h.symm.trans (z7 (mem_powersetCard.mp hWm).2 hM)⟩),zero_mul])
   rw[h2,h3,mul_sum,mul_sum];exact ⟨sum_le_sum fun W hWm=>(hW W hWm y).1,sum_le_sum fun W hWm=>(hW W hWm y).2⟩
 · ext M
   rw[kW hcard hr1 hrn (qg μ) (kg μ) hz M,sum_congr rfl fun F hF=>by rw[hcoeff M hF]]
   simp only[Matrix.mulVec,dotProduct];symm;rw[← sum_subset (subset_univ (zn (M.val.biUnion id) r))]
   exact fun F _ hFn=>by rw[hblock M F fun h=>hFn (mem_filter.mpr ⟨mem_univ _,fun e he=>h ▸ subset_biUnion_of_mem id he⟩),zero_mul]
lemma yd (m d:ℕ) (hd:d≤ m):(2*m).descFactorial (2*d)*zA (m-d)=2^d*m.descFactorial d*zA m:=by
 induction d with
 | zero=>simp
 | succ k ih =>
   have h0:zA (m-k)=(2*(m-(k+1))+1)*zA (m-(k+1)):=by rw[show m-k=(m-(k+1))+1 by omega,oddDF_succ]
   rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.descFactorial_succ, Nat.descFactorial_succ,
     show 2*m-(2*k+1)=2*(m-(k+1))+1 by omega,show 2*m-2*k=2*(m-k) by omega]
   calc (2*(m-(k+1))+1)*((2*(m-k))*(2*m).descFactorial (2*k))*zA (m-(k+1))
       = (2*(m-k))*((2*m).descFactorial (2*k)*zA (m-k)):=by rw[h0];ring
     _=(2*(m-k))*(2^k*m.descFactorial k*zA m):=by rw[ih (by omega)]
     _=2^(k+1)*m.descFactorial (k+1)*zA m:=by rw[pow_succ,Nat.descFactorial_succ];ring
lemma w6:∀ (s:ℕ) {V:Type*} [Fintype V] [DecidableEq V] (a:ℕ) (S:Finset V),Fintype.card V=2*a→ S.card=s→ s≤ a→(univ.filter fun p:PM V=>∀ w∈ S,p.val w∉ S).card=(2*a-s).descFactorial s*zA (a-s):=by
 intro s;induction s with
 | zero=>intro V _ _ a S h0 hS _;rw[card_eq_zero.mp hS];simp[kI a h0]
 | succ k ih =>
   intro V _ _ a S h0 hS h9;classical
   obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < S.card)
   have h6:(S.erase u).card=k:=by rw[card_erase_of_mem hu,hS];omega
   let good (v:V):=univ.filter fun p:PM V=>(∀ w∈ S,p.val w∉ S)∧p.val u=v
   have h2:(univ.filter fun p:PM V=>∀ w∈ S,p.val w∉ S).card=∑ v∈ Sᶜ,(good v).card:=by
     simp_rw[good,card_filter];rw[sum_comm];refine sum_congr rfl fun p _ => ?_
     by_cases hp:∀ w∈ S,p.val w∉ S
     · rw[if_pos hp,sum_congr rfl fun x _=>if_congr (and_iff_right hp) rfl rfl,sum_ite_eq,if_pos (mem_compl.mpr (hp u hu))]
     · rw[if_neg hp];symm;exact sum_eq_zero fun _ _=>by simp[hp]
   have h3:∀ v∈ Sᶜ,(good v).card=(2*(a-1)-k).descFactorial k*zA ((a-1)-k):=fun v hv=>by
     have h5:v∉ S:=mem_compl.mp hv;have h1:u≠v:=fun h=>h5 (h ▸ hu)
     let S'':Finset {w:V // w≠u∧w≠v}:=univ.filter fun w=>w.val∈ S.erase u
     have h4:S''.card=k:=h6 ▸ card_bij (fun w _=>w.val) (fun _ hw=>(mem_filter.mp hw).2)
       (fun _ _ _ _ h=>Subtype.ext h) (fun w hw=>⟨⟨w,(mem_erase.mp hw).1,fun h=>h5 (h ▸ (mem_erase.mp hw).2)⟩,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩)
     have h7:(good v).card=(univ.filter fun p':PM {w:V // w≠u∧w≠v}=>∀ w∈ S'',p'.val w∉ S'').card:=
       card_bij (fun p hp=>zS h1 ⟨p,(mem_filter.mp hp).2.2⟩)
         (fun p hp=>mem_filter.mpr ⟨mem_univ _,fun w hw hm=>(mem_filter.mp hp).2.1 w.val (mem_erase.mp (mem_filter.mp hw).2).2 (mem_erase.mp (mem_filter.mp hm).2).2⟩)
         (fun _ _ _ _ h=>congr_arg Subtype.val ((zS h1).injective h))
         (fun p' hp'=>⟨qx h1 p',mem_filter.mpr ⟨mem_univ _,fun w hw hm=>by
           by_cases hwu:w=u
           · subst hwu;rw[zR] at hm;exact h5 hm
           · have h8:w≠v:=fun h=>h5 (h ▸ hw)
             rw[kn h1 p' ⟨w,hwu,h8⟩] at hm
             exact (mem_filter.mp hp').2 ⟨w,hwu,h8⟩ (mem_filter.mpr ⟨mem_univ _,mem_erase.mpr ⟨hwu,hw⟩⟩)
               (mem_filter.mpr ⟨mem_univ _,mem_erase.mpr ⟨(p'.val ⟨w,hwu,h8⟩).property.1,hm⟩⟩),
           zR h1 p'⟩,(zS h1).apply_symm_apply p'⟩)
     rw[h7];exact ih (a-1) S'' (w5 h0 h1) h4 (by omega)
   rw[h2,sum_congr rfl h3,sum_const,smul_eq_mul,card_compl,h0,hS,
     show (a-1)-k=a-(k+1) by omega,show 2*a-(k+1)=(2*(a-1)-k)+1 by omega,Nat.succ_descFactorial_succ];ring
lemma yD:∀ (k:ℕ) {V:Type*} [Fintype V] [DecidableEq V] (a:ℕ) (W:Finset V) (N:Finset (Finset V)),Fintype.card V=2*a→ N∈ zz W→ N.card=k→ W.card≤ a+k→(univ.filter fun p:PM V=>zi W p=N).card=(2*a-W.card).descFactorial (W.card-2*k)*zA (a+k-W.card):=by
 intro k;induction k with
 | zero =>
   intro V _ _ a W N h7 _ hl hg;rw[card_eq_zero.mp hl];simp only[Nat.mul_zero,Nat.sub_zero,Nat.add_zero]
   rw[show (univ.filter fun p:PM V=>zi W p = ∅)=univ.filter fun p:PM V=>∀ w∈ W,p.val w∉ W by
     ext p;simp only[mem_filter,mem_univ,true_and]
     exact ⟨fun h w hw hpw => notMem_empty ({w, p.val w}) (by rw [← h]; exact mem_filter.mpr ⟨mem_image.mpr ⟨w, mem_univ _, rfl⟩,
         fun z hz=>by simp at hz;rcases hz with rfl | rfl<;>assumption⟩),
       fun h=>eq_empty_iff_forall_notMem.mpr fun e he=>by
         rcases mem_image.mp (mem_filter.mp he).1 with ⟨u,_,rfl⟩;exact h u ((mem_filter.mp he).2 (by simp)) ((mem_filter.mp he).2 (by simp))⟩]
   exact w6 W.card a W h7 rfl hg
 | succ k' ih =>
   intro V _ _ a W N h7 hf hl hg;classical
   obtain ⟨e0,hh⟩:=card_pos.mp (by omega:0 < N.card)
   have hf':=(zr W N).mp hf;have h8:=hf'.1 e0 hh
   rcases card_eq_two.mp h8.1 with ⟨u,v,h4,rfl⟩
   let V':={w:V // w≠u∧w≠v};let lift:Finset V→ Finset V':=fun s=>univ.filter fun w:V'=>w.val∈ s
   let W':=lift W;let N':Finset (Finset V'):=(N.erase {u,v}).image lift;have hq:2≤ W.card:=card_pair h4 ▸ card_le_card h8.2
   have hn:W'.card=W.card-2:=by
     rw[show W'.card=(W \ {u,v}).card from card_bij (fun w _=>w.val)
       (fun w hw=>mem_sdiff.mpr ⟨(mem_filter.mp hw).2,by simp[w.property.1,w.property.2]⟩)
       (fun _ _ _ _ h=>Subtype.ext h)
       (fun w hw => by rcases mem_sdiff.mp hw with ⟨h1, h2⟩; simp only [mem_insert, mem_singleton, not_or] at h2
                       exact ⟨⟨w,h2.1,h2.2⟩,mem_filter.mpr ⟨mem_univ _,h1⟩,rfl⟩),card_sdiff_of_subset h8.2,card_pair h4]
   have h0:∀ e:Finset V,Disjoint e {u,v}→(lift e).image Subtype.val=e:=fun e hd=>by
     ext w;simp only[lift,mem_image,mem_filter,mem_univ,true_and]
     exact ⟨fun ⟨_,hx,hx'⟩=>hx' ▸ hx,fun hw=>by
       have hb:=disjoint_left.mp hd hw;simp only[mem_insert,mem_singleton,not_or] at hb;exact ⟨⟨w,hb.1,hb.2⟩,hw,rfl⟩⟩
   have h6:∀ e∈ N.erase {u,v},(lift e).image Subtype.val=e:=fun e he=>h0 e (hf'.2 (mem_erase.mp he).2 hh (mem_erase.mp he).1)
   have hj:N'.card=k':=by
     rw [card_image_of_injOn fun e1 h1 e2 h2 h => by have := congr_arg (image Subtype.val) h; rwa [h6 e1 h1, h6 e2 h2] at this,
       card_erase_of_mem hh,hl];omega
   have hN'W':N'∈ zz W':=(zr W' N').mpr
     ⟨fun e' he' => by rcases mem_image.mp he' with ⟨e, he, rfl⟩
                       exact ⟨by rw [← card_image_of_injective _ Subtype.val_injective, h6 e he]; exact (hf'.1 e (mem_erase.mp he).2).1,
                              fun w hw=>mem_filter.mpr ⟨mem_univ _,(hf'.1 e (mem_erase.mp he).2).2 (mem_filter.mp hw).2⟩⟩,
      fun e1' h1 e2' h2 hne=>by
        rcases mem_image.mp (mem_coe.mp h1) with ⟨e1,hi,rfl⟩;rcases mem_image.mp (mem_coe.mp h2) with ⟨e2,ho,rfl⟩
        change Disjoint _ _;rw[disjoint_left]
        exact fun w hw1 hw2=>disjoint_left.mp (hf'.2 (mem_erase.mp hi).2 (mem_erase.mp ho).2 fun h=>hne (by rw[h])) (mem_filter.mp hw1).2 (mem_filter.mp hw2).2⟩
   have h5:∀ (p:PM V) (hp:p.val u=v),zi W p=N↔zi W' (zS h4 ⟨p,hp⟩)=N':=fun p hp=>by
     let p':=zS h4 ⟨p,hp⟩
     have h3:∀ e':Finset V',e'∈ zi W' p'↔e'.image Subtype.val∈(zi W p).erase {u,v}:=fun e'=>by
       simp only[zi,mem_filter,mem_erase,zl]
       exact ⟨fun ⟨⟨hc, hedge⟩, hsub⟩ => ⟨fun heq => by rcases mem_image.mp (heq ▸ (by simp : u ∈ ({u, v} : Finset V))) with ⟨w, _, hw⟩; exact w.property.1 hw,
         ⟨by rw[card_image_of_injective _ Subtype.val_injective];exact hc,fun x hx=>by rcases mem_image.mp hx with ⟨w,hw,rfl⟩;exact mem_image.mpr ⟨p'.val w,hedge w hw,rfl⟩⟩,
         fun x hx=>by rcases mem_image.mp hx with ⟨w,hw,rfl⟩;exact (mem_filter.mp (hsub hw)).2⟩,
         fun ⟨_, ⟨hc, hedge⟩, hsub⟩ => ⟨⟨by rwa [card_image_of_injective _ Subtype.val_injective] at hc,
           fun w hw=>by rcases mem_image.mp (hedge w.val (mem_image.mpr ⟨w,hw,rfl⟩)) with ⟨z,hz,hzeq⟩;exact (Subtype.ext hzeq.symm:p'.val w=z) ▸ hz⟩,
           fun w hw=>mem_filter.mpr ⟨mem_univ _,hsub (mem_image.mpr ⟨w,hw,rfl⟩)⟩⟩⟩
     constructor
     · intro h9;ext e';rw[h3,h9];simp only[N',mem_image]
       exact ⟨fun he=>⟨e'.image Subtype.val,he,by ext w;simp[lift,Subtype.val_injective.eq_iff]⟩,fun ⟨e,he,heq⟩=>heq ▸ by rwa [h6 e he]⟩
     · intro h9'
       have ha:({u,v}:Finset V)∈ zi W p:=mem_filter.mpr ⟨(zl p _).mpr ⟨card_pair h4,(jg h4 p).mpr hp⟩,h8.2⟩
       ext e;by_cases he:e={u,v}
       · subst he;exact iff_of_true ha hh
       · refine ⟨fun hm => ?_, fun hm => (mem_erase.mp ((h6 e (mem_erase.mpr ⟨he, hm⟩)) ▸ (h3 _).mp (by rw [h9']; exact mem_image.mpr ⟨e, mem_erase.mpr ⟨he, hm⟩, rfl⟩))).2⟩
         have hd:=((zr W _).mp (z6 W p)).2 hm ha he
         rcases mem_image.mp (h9' ▸ (h3 _).mpr (by rw[h0 e hd];exact mem_erase.mpr ⟨he,hm⟩)) with ⟨e1,hi,he1eq⟩
         have h1:=congr_arg (image Subtype.val) he1eq;rw[h6 e1 hi,h0 e hd] at h1;exact h1 ▸ (mem_erase.mp hi).2
   have hk:(univ.filter fun p:PM V=>zi W p=N).card=(univ.filter fun p':PM V'=>zi W' p'=N').card:=
     card_bij (fun p hp=>zS h4 ⟨p,(jg h4 p).mp ((zl p _).mp (mem_filter.mp ((mem_filter.mp hp).2.symm ▸ hh)).1).2⟩)
       (fun p hp=>mem_filter.mpr ⟨mem_univ _,(h5 p _).mp (mem_filter.mp hp).2⟩)
       (fun _ _ _ _ h=>congr_arg Subtype.val ((zS h4).injective h))
       (fun p' hp'=>⟨qx h4 p',mem_filter.mpr ⟨mem_univ _,(h5 _ (zR h4 p')).mpr
         (by rw[show zS h4 ⟨qx h4 p',zR h4 p'⟩=p' from (zS h4).apply_symm_apply p'];exact (mem_filter.mp hp').2)⟩,
         (zS h4).apply_symm_apply p'⟩)
   have hr:1≤ a:=by have:=card_le_univ W;omega
   rw [hk, ih (a - 1) W' N' (w5 h7 h4) hN'W' hj (by omega),
     show 2*(a-1)-W'.card=2*a-W.card by omega,show W'.card-2*k'=W.card-2*(k'+1) by omega,
     show a-1+k'-W'.card=a+(k'+1)-W.card by omega]
lemma vl {n r:ℕ} (hcard:Fintype.card V=2*n) (hr:2*r≤ n) {W:Finset V} (hW:W.card=2*r) {N:Finset (Finset V)} (hN:N∈ zz W):(univ.filter fun p:PM V=>zi W p=N).card=2^(r-N.card)*(n-r).descFactorial (r-N.card)*zA (n-r):=by
 have h0:N.card≤ r:=by have:=qG hN;omega
 rw [yD N.card n W N hcard hN rfl (by omega), hW, show 2 * n - 2 * r = 2 * (n - r) by omega,
   show 2*r-2*N.card=2*(r-N.card) by omega,show n+N.card-2*r=(n-r)-(r-N.card) by omega]
 exact yd (n-r) (r-N.card) (by omega)
lemma ku {r:ℕ} (M:zB V r) (p:PM V):zP M p↔zi (M.val.biUnion id) p=M.val:=by
 have h0:M.val∈ zz (M.val.biUnion id):=(zr _ _).mpr ⟨fun e he=>⟨M.property.2.1 e he,subset_biUnion_of_mem id he⟩,M.property.2.2⟩
 rw[zw,zT h0 p]
 refine ⟨fun hsub=>(eq_of_subset_of_card_le hsub ?_).symm,fun h=>le_of_eq h.symm⟩
 have h1:=qG (z6 (M.val.biUnion id) p);rw[zM M] at h1;rw[M.property.1];omega
noncomputable def kp (μ:Multiset ℕ) (p0:PM V) (W:Finset V) (N:Finset (Finset V)):ℝ:=by classical exact ((univ.filter fun q:PM V=>zj μ p0 q∧zi W q=N).card:ℝ)
noncomputable def zD (μ:Multiset ℕ) (p0:PM V) (N:Finset (Finset V)):ℝ:=by classical exact ((univ.filter fun q:PM V=>zj μ p0 q∧N⊆ z9 q).card:ℝ)
lemma vn {n r:ℕ} (hcard:Fintype.card V=2*n) (hr:2*r≤ n) (M:zB V r):∃ p:PM V,zP M p:=by
 classical
 have hc:=vl hcard hr (zM M)
   ((zr _ _).mpr ⟨fun e he=>⟨M.property.2.1 e he,subset_biUnion_of_mem id he⟩,M.property.2.2⟩)
 rw[M.property.1,Nat.sub_self,pow_zero,Nat.descFactorial_zero,one_mul,one_mul] at hc
 obtain ⟨p,hp⟩:=card_pos.mp (hc.symm ▸ vb (n-r))
 exact ⟨p,(ku M p).mpr (mem_filter.mp hp).2⟩
lemma kY {W:Finset V} {π:Equiv.Perm V} (hπ:∀ x,π x∈ W↔x∈ W) (q:PM V):zi W (zq π q)=(zi W q).image (image π):=by
 ext e;simp only[zi,mem_image,mem_filter,zl]
 have h2:(e.image π.symm).image π=e:=by ext x;simp[mem_image]
 constructor
 · rintro ⟨⟨hc,h0⟩,h1⟩
   exact ⟨e.image π.symm, ⟨⟨by rw [card_image_of_injective _ π.symm.injective, hc], (xj π _ q).mp (h2.symm ▸ h0)⟩,
     fun x hx=>by rcases mem_image.mp hx with ⟨y,hy,rfl⟩;exact (hπ _).mp (by simpa using h1 hy)⟩,h2⟩
 · rintro ⟨e',⟨⟨hc,h0⟩,h1⟩,rfl⟩
   exact ⟨⟨by rw [card_image_of_injective _ π.injective, hc], (xj π e' q).mpr h0⟩,
     fun x hx=>by rcases mem_image.mp hx with ⟨y,hy,rfl⟩;exact (hπ y).mpr (h1 hy)⟩
lemma vh {n r:ℕ} (hcard:Fintype.card V=2*n) (hr:2*r≤ n) (μ:Multiset ℕ) (M:zB V r) (p0:PM V) (hp0:zP M p0) {N:Finset (Finset V)} (hN:N∈ zz (M.val.biUnion id)):vf (zO μ) M N=kp μ p0 (M.val.biUnion id) N/((2^(r-N.card)*(n-r).descFactorial (r-N.card):ℕ):ℝ):=by
 classical
 let W:=M.val.biUnion id;have h3:W.card=2*r:=zM M
 have hf:N.card≤ r:=by have:=qG hN;rw[zM M] at this;omega
 have h4:=vl hcard hr h3 hN
 have h0:0 < 2^(r-N.card)*(n-r).descFactorial (r-N.card):=Nat.mul_pos (by positivity) (Nat.descFactorial_pos.mpr (by omega))
 obtain ⟨p1,hd⟩:=card_pos.mp (h4.symm ▸ Nat.mul_pos h0 (vb (n-r)))
 have hb:∃ p:PM V,zi (M.val.biUnion id) p=N:=⟨p1,(mem_filter.mp hd).2⟩
 have h5:∑ p∈ univ.filter (fun p:PM V=>zi W p=N),∑ q:PM V,(if zj μ p q∧zP M q then (1:ℝ) else 0) =
     ((univ.filter fun p:PM V=>zi W p=N).card:ℝ)*vf (zO μ) M N:=by
   rw[sum_congr rfl fun p hp => ?_,sum_const,nsmul_eq_mul]
   have hc:((zO μ).mulVec (kU M)) p=∑ q:PM V,if zj μ p q∧zP M q then (1:ℝ) else 0:=by
     simp only[Matrix.mulVec,dotProduct,zO,kU];exact sum_congr rfl fun q _=>by by_cases h1:zj μ p q<;>by_cases h2:zP M q<;>simp[h1,h2]
   rw[← hc];simp only[vf,dif_pos hb];exact kF (kg μ) M ((mem_filter.mp hp).2.trans (Classical.choose_spec hb).symm)
 have h6:∀ {π:Equiv.Perm V},(∀ w∈ W,π w=w)→∀ p:PM V,zi W (zq π p)=zi W p:=fun {π} hπ p=>by
   rw[kY (fun x=>⟨fun h=>(π.injective (hπ (π x) h)) ▸ h,fun h=>(hπ x h).symm ▸ h⟩)]
   have h7:∀ e'∈ zi W p,e'.image π=e':=fun e' he'=>by
     ext u;simp only[mem_image]
     exact ⟨fun ⟨v,hv,hvu⟩=>hvu ▸ (hπ v ((mem_filter.mp he').2 hv)).symm ▸ hv,fun hu=>⟨u,hu,hπ u ((mem_filter.mp he').2 hu)⟩⟩
   ext e;simp only[mem_image]
   exact ⟨fun ⟨e',he',ha⟩=>ha ▸ (h7 e' he').symm ▸ he',fun he=>⟨e,he,h7 e he⟩⟩
 have h8:∑ p∈ univ.filter (fun p:PM V=>zi W p=N),∑ q:PM V,(if zj μ p q∧zP M q then (1:ℝ) else 0) =
     (zA (n-r):ℝ)*kp μ p0 W N:=by
   have h1:(∑ p∈ univ.filter (fun p:PM V=>zi W p=N),∑ q:PM V,if zj μ p q∧zP M q then (1:ℝ) else 0) =
       ∑ q∈ univ.filter (fun q:PM V=>zP M q),((univ.filter fun p:PM V=>zj μ q p∧zi W p=N).card:ℝ):=by
     have h9:(∑ p∈ univ.filter (fun p:PM V=>zi W p=N),∑ q:PM V,if zj μ p q∧zP M q then (1:ℝ) else 0) =
         ∑ p:PM V,∑ q:PM V,if zi W p=N∧zj μ p q∧zP M q then (1:ℝ) else 0:=by
       rw[sum_filter];exact sum_congr rfl fun p _=>by by_cases hp:zi W p=N<;>simp[hp]
     rw[h9,sum_comm,sum_filter];refine sum_congr rfl fun q _ => ?_
     by_cases hq:zP M q
     · simp only[hq,and_true,ite_true,card_filter,Nat.cast_sum]
       exact sum_congr rfl fun p _=>by rw[yM μ q p];by_cases h1:zi W p=N<;>by_cases h2:zj μ p q<;>simp[h1,h2]
     · simp[hq]
   rw[h1,sum_congr rfl fun q hq => ?_,sum_const,nsmul_eq_mul]
   · congr 1
     rw [show (univ.filter fun q : PM V => zP M q) = univ.filter fun q : PM V => zi W q = M.val by ext; simp [ku, W],
       vl hcard hr h3 ((zr _ _).mpr ⟨fun e he=>⟨M.property.2.1 e he,subset_biUnion_of_mem id he⟩,M.property.2.2⟩),
       M.property.1,Nat.sub_self,pow_zero,Nat.descFactorial_zero,one_mul,one_mul]
   · simp only[kp];congr 1
     obtain ⟨π,hπq,hπW⟩:=xB W q p0 ((ku M q).mp (mem_filter.mp hq).2 |>.trans ((ku M p0).mp hp0).symm)
     exact card_bij (fun p _=>zq π p)
       (fun p hp=>by simp only[mem_filter,mem_univ,true_and] at hp ⊢;exact ⟨by rw[← hπq,ki];exact hp.1,by rw[h6 hπW];exact hp.2⟩)
       (fun _ _ _ _ h=>(zq π).injective h)
       (fun p hp => by simp only [mem_filter, mem_univ, true_and] at hp
                       exact ⟨(zq π).symm p, mem_filter.mpr ⟨mem_univ _, by rw [← ki π, hπq, (zq π).apply_symm_apply]; exact hp.1,
                         by rw[c6,h6 (fun w hw=>π.symm_apply_eq.mpr (hπW w hw).symm)];exact hp.2⟩,(zq π).apply_symm_apply p⟩)
 have ha:=h5.symm.trans h8;rw[h4,Nat.cast_mul] at ha;rw[eq_div_iff (Nat.cast_ne_zero.mpr (ne_of_gt h0))]
 exact mul_right_cancel₀ (ne_of_gt (xn (n-r))) (by linarith)
lemma x5 (μ:Multiset ℕ):μ.count 1+2*μ.count 2+3*μ.count 3≤ μ.sum:=by
 induction μ using Multiset.induction with
 | empty=>simp
 | cons a s ih=>simp only[Multiset.count_cons,Multiset.sum_cons];split_ifs<;>omega
omit [Fintype V] [DecidableEq V] in
lemma w7 (σ:Equiv.Perm V) {u:V} {k:ℕ} (hk:0 < k) (hper:(σ^k) u=u) (i:ℤ):(σ^i) u=(σ^(i % (k:ℤ)).toNat) u:=by
 have h0:∀ n:ℕ,(σ^(k*n)) u=u:=fun n=>by
   induction n with | zero=>simp | succ t ih=>rw[Nat.mul_succ,pow_add,Equiv.Perm.mul_apply,hper,ih]
 have h2:∀ m:ℤ,(σ^((k:ℤ)*m)) u=u:=fun m=>by
   cases m with
   | ofNat n=>change (σ^((k*n:ℕ):ℤ)) u=u;rw[zpow_natCast];exact h0 n
   | negSucc n =>
     have h1:(σ^(k*(n+1))) ((σ^((k:ℤ)*Int.negSucc n)) u)=u:=by
       rw[← zpow_natCast,← Equiv.Perm.mul_apply,← zpow_add,
         show ((k*(n+1):ℕ):ℤ)+(k:ℤ)*Int.negSucc n=0 by rw[Int.negSucc_eq];push_cast;ring,zpow_zero,Equiv.Perm.one_apply]
     exact (σ^(k*(n+1))).injective (h1.trans (h0 (n+1)).symm)
 conv_lhs=>rw[← Int.mul_ediv_add_emod i k]
 rw[add_comm,zpow_add,Equiv.Perm.mul_apply,h2,← zpow_natCast,Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))]
open Classical in
lemma vO (σ:Equiv.Perm V) {k:ℕ} (hk:2≤ k) :
   (univ.filter fun u:V=>(∀ j,0 < j→ j < k→(σ^j) u≠u)∧(σ^k) u=u).card=k*σ.cycleType.count k:=by
 have hr:((σ.cycleFactorsFinset.filter fun c=>c.support.card=k).biUnion fun c=>c.support).card=k*σ.cycleType.count k:=by
   rw[card_biUnion]
   · rw[sum_congr rfl fun c hc=>(mem_filter.mp hc).2,sum_const,smul_eq_mul,mul_comm]
     congr 1;rw[Equiv.Perm.CycleType.count_def,← Fintype.card_coe]
     exact Fintype.card_congr ⟨fun ⟨c,hc⟩=>⟨⟨c,(mem_filter.mp hc).1⟩,(mem_filter.mp hc).2⟩,fun ⟨⟨c,hn⟩,ho⟩=>⟨c,mem_filter.mpr ⟨hn,ho⟩⟩,fun _=>rfl,fun _=>rfl⟩
   · intro c1 hn c2 ho hg
     have hd:=σ.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hn).1 (mem_filter.mp ho).1 hg;change Disjoint c1.support c2.support;rw[disjoint_left]
     exact fun u hu1 hu2=>(hd u).elim (Equiv.Perm.mem_support.mp hu1) (Equiv.Perm.mem_support.mp hu2)
 rw[← hr];congr 1;ext u;simp only[mem_filter,mem_univ,true_and,mem_biUnion]
 have h2:∀ (τ:Equiv.Perm V) {a:V},τ a≠a→∀ j:ℕ,τ ((τ^j) a)≠(τ^j) a:=fun τ _ hg j h =>
   hg ((τ^j).injective (by rw[← Equiv.Perm.mul_apply,← pow_succ,pow_succ',Equiv.Perm.mul_apply,h]))
 have h0:∀ (τ:Equiv.Perm V) {a:V} {m:ℕ},(∀ j,0 < j→ j < m→(τ^j) a≠a)→ Set.InjOn (fun j:ℕ=>(τ^j) a) (range m:Set ℕ):=
   fun τ a m hm i hi j hj heq=>by
     dsimp only at heq;have hi':=mem_range.mp hi;have hj':=mem_range.mp hj
     rcases lt_trichotomy i j with hlt | rfl | hgt
     · exact absurd ((τ^i).injective (by rw[← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le hlt.le,heq])) (hm (j-i) (by omega) (by omega))
     · rfl
     · exact absurd ((τ^j).injective (by rw[← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le hgt.le,heq.symm])) (hm (i-j) (by omega) (by omega))
 constructor
 · rintro ⟨hf,hp⟩
   have h1:σ u≠u:=by simpa using hf 1 (by omega) (by omega)
   let c:=σ.cycleOf u
   have ha:c.support=(range k).image fun j=>(σ^j) u:=by
     ext x;simp only[mem_image,mem_range]
     exact ⟨fun hx => by rcases (Equiv.Perm.mem_support_cycleOf_iff.mp hx).1 with ⟨i, rfl⟩
                         exact ⟨(i % (k:ℤ)).toNat,by have:=Int.emod_lt_of_pos i (by omega:(0:ℤ) < k);omega,(w7 σ (by omega) hp i).symm⟩,
            fun ⟨j,_,hx⟩=>hx ▸ Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨⟨j,by simp⟩,Equiv.Perm.mem_support.mpr h1⟩⟩
   exact ⟨c,⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr h1),
     by rw[ha,card_image_of_injOn (h0 σ hf),card_range]⟩,
     Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl σ u,Equiv.Perm.mem_support.mpr h1⟩⟩
 · rintro ⟨c,⟨h9,h6⟩,h8⟩
   have ⟨hc_cyc,hc_eq⟩:=Equiv.Perm.mem_cycleFactorsFinset_iff.mp h9;have h3:=Equiv.Perm.mem_support.mp h8
   have h5:∀ j:ℕ,(σ^j) u=(c^j) u:=fun j=>by
     induction j with | zero=>rfl | succ t ih=>rw[pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply,ih,← hc_eq _ (Equiv.Perm.mem_support.mpr (h2 c h3 t))]
   have h4:∀ j,0 < j→ j < k→(c^j) u≠u:=fun j he hjk hperj=>by
     have hh:c.support⊆(range j).image fun t=>(c^t) u:=fun x hx=>by
       rcases hc_cyc.sameCycle h3 (Equiv.Perm.mem_support.mp hx) with ⟨i,rfl⟩
       exact mem_image.mpr ⟨(i % (j:ℤ)).toNat,mem_range.mpr (by have:=Int.emod_lt_of_pos i (by omega:(0:ℤ) < j);omega),(w7 c he hperj i).symm⟩
     have hs:=card_le_card hh;have hl:=card_image_le (f:=fun t=>(c^t) u) (s:=range j);rw[h6] at hs;rw[card_range] at hl;omega
   have h7:(range k).image (fun j=>(c^j) u)=c.support:=
     eq_of_subset_of_card_le (fun x hx => by rcases mem_image.mp hx with ⟨j, _, rfl⟩; exact Equiv.Perm.mem_support.mpr (h2 c h3 j))
       (by rw[h6,card_image_of_injOn (h0 c h4),card_range])
   rcases mem_image.mp (h7.symm ▸ Equiv.Perm.mem_support.mpr (h2 c h3 k)) with ⟨j,hj,hq⟩
   have hb:=mem_range.mp hj
   have he:j=0:=by by_contra hg;exact h4 (k-j) (by omega) (by omega) ((c^j).injective (by rw[← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le hb.le,hq]))
   exact ⟨fun j he hjk=>by rw[h5];exact h4 j he hjk,by rw[h5,← hq,he];rfl⟩
lemma xV {μ:Multiset ℕ} {p0 q:PM V} (hrel:zj μ p0 q):(univ.filter fun u:V=>(p0.val*q.val) u≠u∧(p0.val*q.val) ((p0.val*q.val) u)=u).card=4*μ.count 2:=by
 have h1:=vO (p0.val*q.val) (k:=2) (le_refl 2)
 have hf:(univ.filter fun u:V=>(p0.val*q.val) u≠u∧(p0.val*q.val) ((p0.val*q.val) u)=u).card =
     (by classical exact (univ.filter fun u:V=>(∀ j,0 < j→ j < 2→((p0.val*q.val)^j) u≠u)∧((p0.val*q.val)^2) u=u).card):=by
   congr 1;ext u;simp only[mem_filter,mem_univ,true_and];simp only[pow_two,Equiv.Perm.mul_apply]
   exact ⟨fun ⟨h1,h2⟩=>⟨fun j _ _=>by cases (show j=1 by omega);simpa using h1,h2⟩,fun ⟨h1,h2⟩=>⟨by simpa using h1 1 (by omega) (by omega),h2⟩⟩
 rw[hf,h1];have hc:=congr_arg (Multiset.count 2) hrel;simp only[Multiset.count_add,Multiset.count_replicate,show ¬(1=2) by decide,↓reduceIte,add_zero] at hc;omega
lemma wi {μ:Multiset ℕ} {p0 q:PM V} (hrel:zj μ p0 q):(univ.filter fun u:V=>(p0.val*q.val) u≠u∧(p0.val*q.val) ((p0.val*q.val) u)≠u∧(p0.val*q.val) ((p0.val*q.val) ((p0.val*q.val) u))=u).card=6*μ.count 3:=by
 have h1:=vO (p0.val*q.val) (k:=3) (by omega)
 have hf:(univ.filter fun u:V=>(p0.val*q.val) u≠u∧(p0.val*q.val) ((p0.val*q.val) u)≠u ∧
     (p0.val*q.val) ((p0.val*q.val) ((p0.val*q.val) u))=u).card =
     (by classical exact (univ.filter fun u:V=>(∀ j,0 < j→ j < 3→((p0.val*q.val)^j) u≠u)∧((p0.val*q.val)^3) u=u).card):=by
   congr 1;ext u;simp only[mem_filter,mem_univ,true_and];simp only[pow_succ,pow_zero,one_mul,Equiv.Perm.mul_apply]
   exact ⟨fun ⟨h1, h2, h3⟩ => ⟨fun j hj0 hj3 => by interval_cases j <;> simp_all [pow_two, Equiv.Perm.mul_apply], h3⟩,
          fun ⟨h1,h2⟩=>⟨by simpa using h1 1 (by omega) (by omega),by simpa [pow_two,Equiv.Perm.mul_apply] using h1 2 (by omega) (by omega),h2⟩⟩
 rw[hf,h1];have hc:=congr_arg (Multiset.count 3) hrel;simp only[Multiset.count_add,Multiset.count_replicate,show ¬(1=3) by decide,↓reduceIte,add_zero] at hc;omega
def zE (p0:PM V) (k:ℕ):Finset (Fin k→ V):=
 univ.filter fun u=>∀ i j:Fin k,i≠j→ u i≠u j∧u i≠p0.val (u j)
lemma zH (p0:PM V) (k:ℕ) (u:Fin k→ V):u∈ zE p0 k↔∀ i j:Fin k,i≠j→ u i≠u j∧u i≠p0.val (u j):=by simp[zE]
lemma bl {k:ℕ} (p0:PM V) {u u':Fin k→ V} (hu:u∈ zE p0 k) (hu':u'∈ zE p0 k):∃ π:Equiv.Perm V,zq π p0=p0∧∀ i:Fin k,π (u i)=u' i:=by
 have mk:∀ (v:Fin k→ V),v∈ zE p0 k →
     let g:Fin k×Bool→ V:=fun ib=>if ib.2 then p0.val (v ib.1) else v ib.1
     Function.Injective g∧(∀ ib,p0.val (g ib)=g (ib.1,!ib.2))∧(∀ w,w∈ univ.image g↔p0.val w∈ univ.image g):=fun v hv=>by
   rw[zH] at hv
   refine ⟨?_,fun ⟨i,b⟩=>by cases b<;>simp[zf],?_⟩
   · rintro ⟨i,b1⟩ ⟨j,b2⟩ h;cases b1<;>cases b2<;>simp only[Bool.false_eq_true,↓reduceIte] at h
     · exact (eq_or_ne i j).elim (fun e=>e ▸ rfl) (fun hij=>absurd h (hv i j hij).1)
     · exact (eq_or_ne i j).elim (fun e=>absurd (e ▸ h).symm (qC p0 (v j))) (fun hij=>absurd h (hv i j hij).2)
     · exact (eq_or_ne i j).elim (fun e=>absurd (e ▸ h) (qC p0 (v j))) (fun hij=>absurd h.symm (hv j i (Ne.symm hij)).2)
     · exact (eq_or_ne i j).elim (fun e=>e ▸ rfl) (fun hij=>absurd (p0.val.injective h) (hv i j hij).1)
   · have hf:∀ w∈ univ.image (fun ib:Fin k×Bool=>if ib.2 then p0.val (v ib.1) else v ib.1),
         p0.val w∈ univ.image (fun ib:Fin k×Bool=>if ib.2 then p0.val (v ib.1) else v ib.1):=fun w hw=>by
       rcases mem_image.mp hw with ⟨⟨i,b⟩,_,rfl⟩;exact mem_image.mpr ⟨(i,!b),mem_univ _,by cases b<;>simp[zf]⟩
     exact fun w=>⟨hf w,fun h=>by rw[← zf p0 w];exact hf _ h⟩
 obtain ⟨h1,h2,h0⟩:=mk u hu;obtain ⟨h3,h4,h5⟩:=mk u' hu'
 let g1:Fin k×Bool→ V:=fun ib=>if ib.2 then p0.val (u ib.1) else u ib.1
 let g2:Fin k×Bool→ V:=fun ib=>if ib.2 then p0.val (u' ib.1) else u' ib.1
 let e1:Fin k×Bool≃{w:V // w∈ univ.image g1}:=Equiv.ofBijective (fun ib=>⟨g1 ib,mem_image_of_mem _ (mem_univ _)⟩)
   ⟨fun _ _ h=>h1 (congr_arg Subtype.val h),fun ⟨_,hw⟩=>by rcases mem_image.mp hw with ⟨ib,_,rfl⟩;exact ⟨ib,rfl⟩⟩
 let e2:Fin k×Bool≃{w:V // w∈ univ.image g2}:=Equiv.ofBijective (fun ib=>⟨g2 ib,mem_image_of_mem _ (mem_univ _)⟩)
   ⟨fun _ _ h=>h3 (congr_arg Subtype.val h),fun ⟨_,hw⟩=>by rcases mem_image.mp hw with ⟨ib,_,rfl⟩;exact ⟨ib,rfl⟩⟩
 let f:=e1.symm.trans e2
 obtain ⟨π,hπp,hπS⟩:=kO p0 p0 _ _ h0 h5 f fun w=>by
   obtain ⟨ib,rfl⟩:=e1.surjective w
   rw[show (⟨p0.val (e1 ib).val,(h0 (e1 ib).val).mp (e1 ib).property⟩:{w:V // w∈ univ.image g1})=e1 (ib.1,!ib.2) from Subtype.ext (h2 ib)];simp only[f,Equiv.trans_apply,Equiv.symm_apply_apply];exact h4 ib
 exact ⟨π,hπp,fun i=>by rw[hπS (u i) (mem_image.mpr ⟨(i,false),mem_univ _,rfl⟩)];change (f (e1 (i,false))).val=g2 (i,false);simp[f];rfl⟩
omit [Fintype V] [DecidableEq V] in
lemma q8 (p0:PM V) {π:Equiv.Perm V} (hπ:zq π p0=p0) (u:V):π (p0.val u)=p0.val (π u):=by
 simpa [pmCongr_apply_val] using congr_arg (fun m:PM V=>m.val (π u)) hπ
omit [Fintype V] [DecidableEq V] in
lemma xg (p:PM V) {a b:V} (h:a≠p.val b):b≠p.val a:=fun hab=>h (zX p hab.symm).symm
lemma kD (p0:PM V) (a b:V):(![a,b]:Fin 2→ V)∈ zE p0 2↔a≠b∧a≠p0.val b:=by
 rw[zH];refine ⟨fun h=>h 0 1 (by decide),fun ⟨h1,h2⟩ i j hij => ?_⟩
 fin_cases i<;>fin_cases j<;>first | exact absurd rfl hij | exact ⟨h1,h2⟩ | exact ⟨h1.symm,xg p0 h2⟩
lemma qy (p0:PM V) (a b c:V):(![a,b,c]:Fin 3→ V)∈ zE p0 3↔a≠b∧a≠p0.val b∧a≠c∧a≠p0.val c∧b≠c∧b≠p0.val c:=by
 rw[zH]
 refine ⟨fun h => ⟨(h 0 1 (by decide)).1, (h 0 1 (by decide)).2, (h 0 2 (by decide)).1, (h 0 2 (by decide)).2, (h 1 2 (by decide)).1, (h 1 2 (by decide)).2⟩,
   fun ⟨hab,hapb,hac,hapc,hbc,hbpc⟩ i j hij => ?_⟩
 fin_cases i<;>fin_cases j<;>(first | exact absurd rfl hij | exact ⟨hab,hapb⟩ | exact ⟨hac,hapc⟩ | exact ⟨hbc,hbpc⟩ | exact ⟨hab.symm,xg p0 hapb⟩ | exact ⟨hac.symm,xg p0 hapc⟩ | exact ⟨hbc.symm,xg p0 hbpc⟩)
lemma xa (p0:PM V) {C:Finset V} {m:ℕ} (hC:C.card=2*m) (hinv:∀ a∈ C,p0.val a∈ C):∀ k:ℕ,((zE p0 k).filter fun u=>∀ i:Fin k,u i∈ C).card=2^k*m.descFactorial k:=by
 intro k;induction k with
 | zero =>
   rw[show (zE p0 0).filter (fun u=>∀ i:Fin 0,u i∈ C)=univ by ext;simp[zE],card_univ,Fintype.card_fun,Fintype.card_fin];simp
 | succ k ih =>
   let Fk:=(zE p0 k).filter fun u=>∀ i:Fin k,u i∈ C
   let rem (u:Fin k→ V):=C \ (univ.biUnion fun i:Fin k=>({u i,p0.val (u i)}:Finset V))
   have h2:((zE p0 (k+1)).filter fun u=>∀ i:Fin (k+1),u i∈ C).card=∑ u∈ Fk,(rem u).card:=by
     rw[← card_sigma]
     refine card_bij (fun w _=>⟨fun i:Fin k=>w i.castSucc,w (Fin.last k)⟩) ?_ ?_ ?_
     · intro w hw;simp only[mem_filter,zH] at hw
       simp only[mem_sigma,Fk,rem,mem_filter,zH,mem_sdiff,mem_biUnion,mem_univ,true_and,mem_insert,mem_singleton,not_exists,not_or]
       exact ⟨⟨fun i j hij=>hw.1 _ _ ((Fin.castSucc_injective k).ne hij),fun i=>hw.2 _⟩,
         hw.2 _,fun i=>⟨(hw.1 _ _ (Fin.castSucc_lt_last i).ne').1,(hw.1 _ _ (Fin.castSucc_lt_last i).ne').2⟩⟩
     · intro w1 _ w2 _ h1
       have hf:(fun i:Fin k=>w1 i.castSucc)=(fun i:Fin k=>w2 i.castSucc):=congr_arg Sigma.fst h1
       have hl:w1 (Fin.last k)=w2 (Fin.last k):=by simpa [hf] using (Sigma.mk.inj_iff.mp h1).2
       ext i;exact Fin.lastCases hl (fun j=>congr_fun hf j) i
     · rintro ⟨u,c⟩ h0
       simp only[mem_sigma,Fk,rem,mem_filter,zH,mem_sdiff,mem_biUnion,mem_univ,true_and,mem_insert,mem_singleton,not_exists,not_or] at h0
       refine ⟨Fin.snoc u c,mem_filter.mpr ⟨(zH p0 _ _).mpr fun i j hij => ?_,
         fun i=>Fin.lastCases (by simpa using h0.2.1) (fun j=>by simpa using h0.1.2 j) i⟩,
         Sigma.ext (funext fun i=>by simp) (heq_of_eq (by simp))⟩
       refine Fin.lastCases (Fin.lastCases (fun h => absurd rfl h) (fun j _ => by simpa using h0.2.2 j) j)
         (fun i => Fin.lastCases (fun _ => by simpa using ⟨Ne.symm (h0.2.2 i).1, xg p0 (h0.2.2 i).2⟩)
           (fun j hij'=>by simpa using h0.1.1 i j fun h1=>hij' (congr_arg Fin.castSucc h1)) j) i hij
   have h3:∀ u∈ Fk,(rem u).card=2*m-2*k:=fun u hu=>by
     have ⟨hvu,huC⟩:=mem_filter.mp hu;rw[zH] at hvu
     have h6:(univ.biUnion fun i:Fin k=>({u i,p0.val (u i)}:Finset V)).card=2*k:=by
       rw[card_biUnion fun i _ j _ hij=>by
         rw[Function.onFun,disjoint_left];intro x h4 h5;simp only[mem_insert,mem_singleton] at h4 h5
         rcases h4 with rfl | rfl<;>rcases h5 with h | h
         · exact (hvu i j hij).1 h
         · exact (hvu i j hij).2 h
         · exact (hvu j i hij.symm).2 h.symm
         · exact (hvu i j hij).1 (p0.val.injective h),
         sum_congr rfl fun i _=>card_pair (qC p0 (u i)).symm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
     rw[card_sdiff_of_subset (biUnion_subset.mpr fun i _ x hx=>by
       simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl;exact huC i;exact hinv _ (huC i)),hC,h6]
   rw[h2,sum_congr rfl h3,sum_const,smul_eq_mul,ih,pow_succ,Nat.descFactorial_succ,show 2*m-2*k=2*(m-k) by omega];ring
def gl {k:ℕ} (p0:PM V) {u:Fin k→ V} (hu:u∈ zE p0 k):Fin (2*k) ↪ V:=
 ⟨fun i => if i.val % 2 = 0 then u ⟨i.val / 2, by omega⟩ else p0.val (u ⟨i.val / 2, by omega⟩), fun i j hij => by
   rw[zH] at hu;dsimp only at hij
   have hq:∀ {a b:Fin k},u a=u b→ a=b:=fun {a b} h=>by by_contra hne;exact (hu a b hne).1 h
   have hqp:∀ {a b:Fin k},u a=p0.val (u b)→ False:=fun {a b} h =>
     (eq_or_ne a b).elim (fun e=>qC p0 (u b) (e ▸ h).symm) (fun hne=>(hu a b hne).2 h)
   split_ifs at hij with hi hj hj
   · have:i.val/2=j.val/2:=congr_arg Fin.val (hq hij);exact Fin.ext (by omega)
   · exact (hqp hij).elim
   · exact (hqp hij.symm).elim
   · have:i.val/2=j.val/2:=congr_arg Fin.val (hq (p0.val.injective hij));exact Fin.ext (by omega)⟩
lemma w8 {k:ℕ} (p0:PM V) {u:Fin k→ V} (hu:u∈ zE p0 k):(univ.image fun i:Fin k=>({u i,p0.val (u i)}:Finset V)).biUnion id=univ.image (gl p0 hu):=by
 ext x;simp only[mem_biUnion,mem_image,mem_univ,true_and,id_eq];constructor
 · rintro ⟨_,⟨j,rfl⟩,hx⟩;simp only[mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl
   · exact ⟨⟨2*j.val,by omega⟩,by change (if (2*j.val) % 2=0 then _ else _)=_;simp⟩
   · exact ⟨⟨2*j.val+1,by omega⟩,by change (if (2*j.val+1) % 2=0 then _ else _)=_;simp[show (2*j.val+1)/2=j.val by omega]⟩
 · rintro ⟨i, rfl⟩; refine ⟨_, ⟨⟨i.val / 2, by omega⟩, rfl⟩, ?_⟩
   change (if i.val % 2=0 then u ⟨i.val/2,by omega⟩ else p0.val (u ⟨i.val/2,by omega⟩))∈ _;split_ifs<;>simp
lemma yE {n:ℕ} (hcard:Fintype.card V=2*n) (p0:PM V):(zE p0 2).card=8*n.choose 2:=by
 have h:=xa p0 (C:=univ) (by rw[card_univ,hcard]) (fun _ _=>mem_univ _) 2
 rw[filter_true_of_mem fun _ _ _=>mem_univ _,Nat.descFactorial_eq_factorial_mul_choose] at h;norm_num at h;linarith
lemma x6 {n:ℕ} (hcard:Fintype.card V=2*n) (p0:PM V):(zE p0 3).card=48*n.choose 3:=by
 have h:=xa p0 (C:=univ) (by rw[card_univ,hcard]) (fun _ _=>mem_univ _) 3
 rw[filter_true_of_mem fun _ _ _=>mem_univ _,Nat.descFactorial_eq_factorial_mul_choose] at h;norm_num at h;linarith
lemma yQ {n k:ℕ} (hcard:Fintype.card V=2*n) (μ:Multiset ℕ) (p0:PM V) (P:PM V→(Fin k→ V)→ Prop) [∀ q,DecidablePred (P q)] [DecidablePred (zj μ p0)] (hP_inv:∀ (π:Equiv.Perm V) (q:PM V) (u:Fin k→ V),zq π p0=p0→(P (zq π q) (π ∘ u)↔P q u)) (u0:Fin k→ V) (hu0:u0∈ zE p0 k) (c:ℕ) (hc:∀ q:PM V,zj μ p0 q→((zE p0 k).filter fun u=>P q u).card=c):((zE p0 k).card:ℝ)*((univ.filter fun q:PM V=>zj μ p0 q∧P q u0).card:ℝ)=(zW n μ:ℝ)*(c:ℝ):=by
 have h1:∀ u∈ zE p0 k,(univ.filter fun q:PM V=>zj μ p0 q∧P q u).card =
     (univ.filter fun q:PM V=>zj μ p0 q∧P q u0).card:=fun u hu=>by
   obtain ⟨π,hπp,hπu⟩:=bl p0 hu hu0;have h0:π ∘ u=u0:=funext hπu
   refine card_bij (fun q _=>zq π q)
     (fun q hq=>by simp only[mem_filter,mem_univ,true_and] at hq ⊢;exact ⟨by rw[← hπp,ki];exact hq.1,by rw[← h0,hP_inv π q u hπp];exact hq.2⟩)
     (fun _ _ _ _ h=>(zq π).injective h)
     (fun q hq => by simp only [mem_filter, mem_univ, true_and] at hq
                     exact ⟨(zq π).symm q, mem_filter.mpr ⟨mem_univ _, by rw [← ki π, hπp, (zq π).apply_symm_apply]; exact hq.1,
                       by rw[← hP_inv π ((zq π).symm q) u hπp,(zq π).apply_symm_apply,h0];exact hq.2⟩,(zq π).apply_symm_apply q⟩)
 have h2:(zE p0 k).card*(univ.filter fun q:PM V=>zj μ p0 q∧P q u0).card=zW n μ*c:=by
   calc (zE p0 k).card*(univ.filter fun q:PM V=>zj μ p0 q∧P q u0).card
       = ∑ u∈ zE p0 k,(univ.filter fun q:PM V=>zj μ p0 q∧P q u).card:=by rw[sum_congr rfl h1,sum_const,smul_eq_mul]
     _=∑ q:PM V,∑ u∈ zE p0 k,if zj μ p0 q∧P q u then 1 else 0:=by simp_rw[card_filter];rw[sum_comm]
     _=∑ q∈ univ.filter (zj μ p0),((zE p0 k).filter (P q)).card:=by
         rw[sum_filter];refine sum_congr rfl fun q _ => ?_
         by_cases hr:zj μ p0 q
         · rw[if_pos hr,card_filter];exact sum_congr rfl fun _ _=>by simp[hr]
         · rw[if_neg hr];exact sum_eq_zero fun _ _=>by simp[hr]
     _=zW n μ*c:=by
         rw[sum_congr rfl fun q hq=>hc q (mem_filter.mp hq).2,sum_const,smul_eq_mul];congr 1
         classical
         convert zJ hcard μ p0
 exact_mod_cast h2
lemma yR {n k:ℕ} (hcard:Fintype.card V=2*n) {μ:Multiset ℕ} (p0:PM V) (N:Finset (Finset V)) (P:PM V→(Fin k→ V)→ Prop) [∀ q,DecidablePred (P q)] (hP:∀ (π:Equiv.Perm V) (q:PM V) (u:Fin k→ V),zq π p0=p0→(P (zq π q) (π ∘ u)↔P q u)) (u0:Fin k→ V) (hu0:u0∈ zE p0 k) (hiff:∀ q:PM V,N⊆ z9 q↔P q u0) (s t D x:ℕ) (hs:0 < s) (ht:0 < t) (hD:0 < D) (hvt:(zE p0 k).card=s*t*D) (hc:∀ q:PM V,zj μ p0 q→((zE p0 k).filter fun u=>P q u).card=s*x):zD μ p0 N=(zW n μ:ℝ)*((x:ℝ)/((t:ℝ)*(D:ℝ))):=by
 classical
 have h3:=yQ hcard μ p0 P hP u0 hu0 (s*x) hc
 have h1:(univ.filter fun q:PM V=>zj μ p0 q∧N⊆ z9 q).card =
     (univ.filter fun q:PM V=>zj μ p0 q∧P q u0).card:=by
   convert congr_arg card (show (univ.filter fun q:PM V=>zj μ p0 q∧N⊆ z9 q)=univ.filter fun q:PM V=>zj μ p0 q∧P q u0 by ext q;simp only[mem_filter,mem_univ,true_and,hiff])
 have h0:((zE p0 k).card:ℝ)≠0:=by rw[hvt];positivity
 have h2:(t:ℝ)*(D:ℝ)≠0:=by positivity
 simp only[zD];rw[h1];apply mul_left_cancel₀ h0;rw[h3,← mul_assoc,mul_comm ((zE p0 k).card:ℝ),mul_assoc];congr 1;rw[hvt];push_cast;field_simp
lemma zN {u v:V} (huv:u≠v) (q:PM V):({u,v}:Finset V)∈ z9 q↔q.val u=v:=by rw[zl,jg huv];exact and_iff_right (card_pair huv)
lemma xM (p0 q:PM V) {a b:V} (ha:q.val a=p0.val a) (hb:q.val b≠p0.val b):(![a,b,q.val b]:Fin 3→ V)∈ zE p0 3:=by
 have h1:a≠b:=fun h=>hb (h ▸ ha)
 have h0:a≠p0.val b:=fun h=>hb ((zX q (by rw[ha,h,zf])).trans h)
 exact (qy p0 a b (q.val b)).mpr ⟨h1,h0,fun h=>h0 (zX p0 (ha.symm.trans (zX q h.symm))).symm,
   fun h=>h1 (q.val.injective (ha.trans (zX p0 h.symm))),(qC q b).symm,xg p0 hb⟩
lemma yw {n k:ℕ} (hcard:Fintype.card V=2*n) (hn:k≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (p0:PM V) {u:Fin k→ V} (hu:u∈ zE p0 k):zD μ p0 (univ.image fun i=>({u i,p0.val (u i)}:Finset V))=(zW n μ:ℝ)*(((μ.count 1).choose k:ℝ)/(n.choose k:ℝ)):=by
 have h0:(zE p0 k).card=(2^k*k.factorial)*1*n.choose k:=by
   have h:=xa p0 (C:=univ) (by rw[card_univ,hcard]) (fun _ _=>mem_univ _) k
   rw[filter_true_of_mem fun _ _ _=>mem_univ _,Nat.descFactorial_eq_factorial_mul_choose] at h;rw[h];ring
 simpa only [Nat.cast_one,one_mul] using yR hcard p0 _ (fun q (v:Fin k→ V)=>∀ i,q.val (v i)=p0.val (v i))
   (fun π q v hπ=>by simp only[Function.comp_apply,pmCongr_apply_val,π.symm_apply_apply,← q8 p0 hπ,π.injective.eq_iff])
   u hu (fun q=>by simp[image_subset_iff,zN (qC p0 _).symm])
   (2 ^ k * k.factorial) 1 (n.choose k) ((μ.count 1).choose k) (by positivity) (by omega) (Nat.choose_pos hn) h0 fun q hrel => by
     let C:=univ.filter fun v:V=>q.val v=p0.val v
     have h:=xa p0 (kC hcard hsum hpos hrel) (fun a ha=>by simp only[mem_filter,mem_univ,true_and] at ha ⊢;rw[zf];exact zX q ha) k
     rw [show ((zE p0 k).filter fun v => ∀ i, v i ∈ C) = (zE p0 k).filter fun v => ∀ i, q.val (v i) = p0.val (v i) by ext; simp [C],
       Nat.descFactorial_eq_factorial_mul_choose] at h;rw[h];ring
lemma vJ {n:ℕ} (hcard:Fintype.card V=2*n) (hn:1≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (p0:PM V) (u0:V):zD μ p0 {{u0,p0.val u0}}=(zW n μ:ℝ)*((μ.count 1:ℝ)/(n:ℝ)):=by
 have h:=yw hcard hn hsum hpos p0 (u := ![u0]) ((zH p0 1 _).mpr fun i j hij=>absurd (Subsingleton.elim i j) hij)
 rw [show (univ.image fun i : Fin 1 => ({![u0] i, p0.val (![u0] i)} : Finset V)) = {{u0, p0.val u0}} by ext; simp,
   Nat.choose_one_right,Nat.choose_one_right] at h;exact h
lemma vd {n:ℕ} (hcard:Fintype.card V=2*n) (hn:2≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (p0:PM V) {u0 u1:V} (h01:u0≠u1) (h01p:u0≠p0.val u1):zD μ p0 {{u0,u1}}=(zW n μ:ℝ)*(((n-μ.count 1:ℕ):ℝ)/(4*(n.choose 2:ℝ))):=by
 simpa only [Nat.cast_ofNat] using yR hcard p0 _ (fun q (u:Fin 2→ V)=>q.val (u 0)=u 1)
   (fun π q u _=>by simp only[Function.comp_apply,pmCongr_apply_val,π.symm_apply_apply,π.injective.eq_iff])
   ![u0,u1] ((kD p0 u0 u1).mpr ⟨h01,h01p⟩) (fun q=>by simp[zN h01])
   2 4 (n.choose 2) (n - μ.count 1) (by omega) (by omega) (Nat.choose_pos hn) (yE hcard p0) fun q hrel => by
     have h2:(univ.filter fun v:V=>q.val v≠p0.val v).card=2*(n-μ.count 1):=by
       rw [show (univ.filter fun v : V => q.val v ≠ p0.val v) = (univ.filter fun v : V => q.val v = p0.val v)ᶜ by ext; simp,
           card_compl,hcard,kC hcard hsum hpos hrel];omega
     rw[← h2]
     exact card_bij (fun u _=>u 0)
       (fun u hu=>by simp only[mem_filter,zH,mem_univ,true_and] at hu ⊢;rw[hu.2];exact (hu.1 1 0 (by decide)).2)
       (fun u1' hu1' u2' hu2' h0=>by
         have h1:u1' 1=u2' 1:=by rw[← (mem_filter.mp hu1').2,← (mem_filter.mp hu2').2,h0]
         ext i;fin_cases i<;>assumption)
       (fun v hv=>⟨![v,q.val v],mem_filter.mpr ⟨(kD p0 v (q.val v)).mpr ⟨(qC q v).symm,xg p0 (mem_filter.mp hv).2⟩,rfl⟩,rfl⟩)
lemma wj {n:ℕ} (hcard:Fintype.card V=2*n) (hn:2≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (p0:PM V) {u0 u1:V} (h01:u0≠u1) (h01p:u0≠p0.val u1):zD μ p0 {{u0,p0.val u0},{u1,p0.val u1}}=(zW n μ:ℝ)*(((μ.count 1).choose 2:ℝ)/(n.choose 2:ℝ)):=by
 have h:=yw hcard hn hsum hpos p0 ((kD p0 u0 u1).mpr ⟨h01,h01p⟩)
 rwa [show (univ.image fun i:Fin 2=>({![u0,u1] i,p0.val (![u0,u1] i)}:Finset V))={{u0,p0.val u0},{u1,p0.val u1}} by ext;simp[Fin.exists_fin_two,eq_comm]] at h
lemma yf {n:ℕ} (hcard:Fintype.card V=2*n) (hn:2≤ n) {μ:Multiset ℕ} (p0:PM V) {u0 u1:V} (h01:u0≠u1) (h01p:u0≠p0.val u1):zD μ p0 {{u0,u1},{p0.val u0,p0.val u1}}=(zW n μ:ℝ)*((μ.count 2:ℝ)/(2*(n.choose 2:ℝ))):=by
 have h3:p0.val u0≠p0.val u1:=fun h=>h01 (p0.val.injective h)
 simpa only [Nat.cast_ofNat] using yR hcard p0 _ (fun q (u:Fin 2→ V)=>q.val (u 0)=u 1∧q.val (p0.val (u 0))=p0.val (u 1))
   (fun π q u hπ=>by simp only[Function.comp_apply,pmCongr_apply_val,← q8 p0 hπ,π.symm_apply_apply,π.injective.eq_iff])
   ![u0,u1] ((kD p0 u0 u1).mpr ⟨h01,h01p⟩)
   (fun q=>by simp[insert_subset_iff,zN h01,zN h3])
   4 2 (n.choose 2) (μ.count 2) (by omega) (by omega) (Nat.choose_pos hn) (yE hcard p0) fun q hrel => by
     rw[← xV hrel]
     exact card_bij (fun u _=>u 0)
       (fun u hu => by have ⟨hv, h1, h2⟩ := mem_filter.mp hu
                       exact mem_filter.mpr ⟨mem_univ _, by rw [Equiv.Perm.mul_apply, h1]; exact ((zH p0 2 u).mp hv 0 1 (by decide)).2.symm,
                         by simp only[Equiv.Perm.mul_apply,h1,zX q h2,zf]⟩)
       (fun u1' hu1' u2' hu2' h0=>by
         have h1:u1' 1=u2' 1:=by rw[← (mem_filter.mp hu1').2.1,← (mem_filter.mp hu2').2.1,h0]
         ext i;fin_cases i<;>assumption)
       (fun v hv => by have ⟨h1, h2⟩ := (mem_filter.mp hv).2; simp only [Equiv.Perm.mul_apply] at h1 h2
                       have h4:q.val v≠p0.val v:=fun h=>h1 (by rw[h,zf])
                       exact ⟨![v,q.val v],mem_filter.mpr ⟨(kD p0 v (q.val v)).mpr ⟨(qC q v).symm,xg p0 h4⟩,rfl,
                         zX q (by have:=congr_arg p0.val h2;rwa [zf] at this)⟩,rfl⟩)
lemma b6 {n:ℕ} (hcard:Fintype.card V=2*n) (hn:3≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (p0:PM V) {u0 u1 u2:V} (hu:(![u0,u1,u2]:Fin 3→ V)∈ zE p0 3):zD μ p0 {{u0,p0.val u0},{u1,u2}}=(zW n μ:ℝ)*(((μ.count 1*(n-μ.count 1):ℕ):ℝ)/(12*(n.choose 3:ℝ))):=by
 have h3:u1≠u2:=((qy p0 u0 u1 u2).mp hu).2.2.2.2.1
 simpa only [Nat.cast_ofNat] using yR hcard p0 _ (fun q (u:Fin 3→ V)=>q.val (u 0)=p0.val (u 0)∧q.val (u 1)=u 2)
   (fun π q u hπ=>by simp only[Function.comp_apply,pmCongr_apply_val,π.symm_apply_apply,← q8 p0 hπ,π.injective.eq_iff])
   ![u0,u1,u2] hu (fun q=>by simp[insert_subset_iff,zN (qC p0 u0).symm,zN h3])
   4 12 (n.choose 3) (μ.count 1 * (n - μ.count 1)) (by omega) (by omega) (Nat.choose_pos hn) (x6 hcard p0) fun q hrel => by
     let C:=univ.filter fun v:V=>q.val v=p0.val v;let D:=univ.filter fun v:V=>q.val v≠p0.val v
     have hC:=kC hcard hsum hpos hrel
     have hD:D.card=2*(n-μ.count 1):=by rw[show D=Cᶜ by ext;simp[C,D],card_compl,hcard,hC];omega
     rw[show 4*(μ.count 1*(n-μ.count 1))=(C ×ˢ D).card by rw[card_product,hC,hD];ring]
     exact card_bij (fun u _=>(u 0,u 1))
       (fun u hu => by simp only [mem_filter, zH] at hu
                       exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu.2.1⟩,mem_filter.mpr ⟨mem_univ _,by rw[hu.2.2];exact (hu.1 2 1 (by decide)).2⟩⟩)
       (fun u1' hu1' u2' hu2' heq=>by
         have h0:u1' 0=u2' 0:=congr_arg Prod.fst heq;have h1:u1' 1=u2' 1:=congr_arg Prod.snd heq
         have h2:u1' 2=u2' 2:=by rw[← (mem_filter.mp hu1').2.2,← (mem_filter.mp hu2').2.2,h1]
         ext i;fin_cases i<;>assumption)
       (fun ⟨a, b⟩ hab => by simp only [mem_product, C, D, mem_filter, mem_univ, true_and] at hab
                             exact ⟨![a,b,q.val b],mem_filter.mpr ⟨xM p0 q hab.1 hab.2,hab.1,rfl⟩,rfl⟩)
lemma cr {n:ℕ} (hcard:Fintype.card V=2*n) (hn:3≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (p0:PM V) {u0 u1 u2:V} (hu:(![u0,u1,u2]:Fin 3→ V)∈ zE p0 3):zD μ p0 {{u0,u1},{p0.val u1,u2}}=(zW n μ:ℝ)*(((n-μ.count 1-2*μ.count 2:ℕ):ℝ)/(24*(n.choose 3:ℝ))):=by
 have h3:=(qy p0 u0 u1 u2).mp hu;have h4:p0.val u1≠u2:=(xg p0 h3.2.2.2.2.2).symm
 simpa only [Nat.cast_ofNat] using yR hcard p0 _ (fun q (u:Fin 3→ V)=>q.val (u 1)=u 0∧q.val (p0.val (u 1))=u 2)
   (fun π q u hπ=>by simp only[Function.comp_apply,pmCongr_apply_val,← q8 p0 hπ,π.symm_apply_apply,π.injective.eq_iff])
   ![u0, u1, u2] hu (fun q => by simp only [insert_subset_iff, singleton_subset_iff, zN h3.1, zN h4,
       Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];exact ⟨fun ⟨h1,h2⟩=>⟨zX q h1,h2⟩,fun ⟨h1,h2⟩=>⟨zX q h1,h2⟩⟩)
   2 24 (n.choose 3) (n - μ.count 1 - 2 * μ.count 2) (by omega) (by omega) (Nat.choose_pos hn) (x6 hcard p0) fun q hrel => by
     let σ:=p0.val*q.val
     let S1:=univ.filter fun v:V=>σ v=v;let S2:=univ.filter fun v:V=>σ v≠v∧σ (σ v)=v
     let S3:=univ.filter fun v:V=>σ v≠v∧σ (σ v)≠v
     have h6:S1.card=2*μ.count 1:=by
       rw[show S1=univ.filter fun v:V=>q.val v=p0.val v by ext v;simp only[S1,σ,mem_filter,mem_univ,true_and];exact z8 p0 q v]
       exact kC hcard hsum hpos hrel
     have h7:S3.card=2*(n-μ.count 1-2*μ.count 2):=by
       rw [show S3 = (S1 ∪ S2)ᶜ by ext v; simp only [S3, S1, S2, mem_filter, mem_compl, mem_union, mem_univ, true_and, not_or, not_and]; tauto,
         card_compl,card_union_of_disjoint (disjoint_left.mpr fun v h1 h2=>(mem_filter.mp h2).2.1 (mem_filter.mp h1).2),h6,xV hrel,hcard]
       have:=x5 μ;omega
     rw[← h7]
     exact card_bij (fun u _=>u 1)
       (fun u hu => by have ⟨hv, h1, h2⟩ := mem_filter.mp hu
                       refine mem_filter.mpr ⟨mem_univ _,fun h=>((zH p0 3 u).mp hv 0 1 (by decide)).2 (zX p0 (by simpa [σ,h1] using h)).symm,fun h => ?_⟩
                       simp only[σ,Equiv.Perm.mul_apply,h1] at h
                       have h8:q.val (p0.val (u 0))=p0.val (u 1):=by have:=congr_arg p0.val h;rwa [zf] at this
                       exact ((zH p0 3 u).mp hv 0 2 (by decide)).2 (zX p0 (by rw[← h2,← h8,zf])).symm)
       (fun u1' hu1' u2' hu2' h1=>by
         have h0:u1' 0=u2' 0:=by rw[← (mem_filter.mp hu1').2.1,← (mem_filter.mp hu2').2.1,h1]
         have h2:u1' 2=u2' 2:=by rw[← (mem_filter.mp hu1').2.2,← (mem_filter.mp hu2').2.2,h1]
         ext i;fin_cases i<;>assumption)
       (fun v hv => by have ⟨h1, h2⟩ := (mem_filter.mp hv).2; simp only [σ, Equiv.Perm.mul_apply] at h1 h2
                       have h5:q.val v≠p0.val v:=fun h=>h1 (by rw[h,zf])
                       exact ⟨![q.val v,v,q.val (p0.val v)],mem_filter.mpr ⟨(qy p0 _ _ _).mpr
                         ⟨qC q v,h5,fun h=>qC p0 v (q.val.injective h).symm,
                          fun h=>h2 (by rw[zX p0 h.symm,zf,zf]),
                          Ne.symm (fun h=>h5 (zX q h)),xg p0 (qC q (p0.val v))⟩,rfl,rfl⟩,rfl⟩)
lemma cs {n:ℕ} (hcard:Fintype.card V=2*n) (hn:3≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (p0:PM V) {u0 u1 u2:V} (hu:(![u0,u1,u2]:Fin 3→ V)∈ zE p0 3):zD μ p0 {{u0,p0.val u0},{u1,p0.val u1},{u2,p0.val u2}}=(zW n μ:ℝ)*(((μ.count 1).choose 3:ℝ)/(n.choose 3:ℝ)):=by
 have h:=yw hcard hn hsum hpos p0 hu
 rwa [show (univ.image fun i:Fin 3=>({![u0,u1,u2] i,p0.val (![u0,u1,u2] i)}:Finset V))={{u0,p0.val u0},{u1,p0.val u1},{u2,p0.val u2}} by ext;simp[Fin.exists_fin_succ,eq_comm]] at h
lemma b7 {n:ℕ} (hcard:Fintype.card V=2*n) (hn:3≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (p0:PM V) {u0 u1 u2:V} (hu:(![u0,u1,u2]:Fin 3→ V)∈ zE p0 3):zD μ p0 {{u0,p0.val u0},{u1,u2},{p0.val u1,p0.val u2}}=(zW n μ:ℝ)*(((μ.count 1*μ.count 2:ℕ):ℝ)/(6*(n.choose 3:ℝ))):=by
 have h5:u1≠u2:=((qy p0 u0 u1 u2).mp hu).2.2.2.2.1;have h4:p0.val u1≠p0.val u2:=fun h=>h5 (p0.val.injective h)
 simpa only [Nat.cast_ofNat] using yR hcard p0 _ (fun q (u:Fin 3→ V)=>q.val (u 0)=p0.val (u 0)∧q.val (u 1)=u 2∧q.val (p0.val (u 1))=p0.val (u 2))
   (fun π q u hπ=>by simp only[Function.comp_apply,pmCongr_apply_val,← q8 p0 hπ,π.symm_apply_apply,π.injective.eq_iff])
   ![u0,u1,u2] hu (fun q=>by simp[insert_subset_iff,zN (qC p0 u0).symm,zN h5,zN h4])
   8 6 (n.choose 3) (μ.count 1 * μ.count 2) (by omega) (by omega) (Nat.choose_pos hn) (x6 hcard p0) fun q hrel => by
     let C:=univ.filter fun v:V=>q.val v=p0.val v;let S2:=univ.filter fun v:V=>(p0.val*q.val) v≠v∧(p0.val*q.val) ((p0.val*q.val) v)=v
     rw[show 8*(μ.count 1*μ.count 2)=(C ×ˢ S2).card by rw[card_product,kC hcard hsum hpos hrel,xV hrel];ring]
     exact card_bij (fun u _=>(u 0,u 1))
       (fun u hu => by have ⟨hv, h1, h2, h3⟩ := mem_filter.mp hu
                       exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,mem_filter.mpr ⟨mem_univ _,
                         by rw[Equiv.Perm.mul_apply,h2];exact ((zH p0 3 u).mp hv 1 2 (by decide)).2.symm,
                         by simp only[Equiv.Perm.mul_apply,h2,zX q h3,zf]⟩⟩)
       (fun u1' hu1' u2' hu2' heq=>by
         have h0:u1' 0=u2' 0:=congr_arg Prod.fst heq;have h1:u1' 1=u2' 1:=congr_arg Prod.snd heq
         have h2:u1' 2=u2' 2:=by rw[← (mem_filter.mp hu1').2.2.1,← (mem_filter.mp hu2').2.2.1,h1]
         ext i;fin_cases i<;>assumption)
       (fun ⟨a,b⟩ hab=>by
         have ha:=(mem_filter.mp (mem_product.mp hab).1).2;have ⟨hb1,hb2⟩:=(mem_filter.mp (mem_product.mp hab).2).2;simp only[Equiv.Perm.mul_apply] at hb1 hb2
         exact ⟨![a, b, q.val b], mem_filter.mpr ⟨xM p0 q ha (fun h => hb1 (by rw [h, zf])), ha, rfl,
           zX q (by have:=congr_arg p0.val hb2;rwa [zf] at this)⟩,rfl⟩)
lemma ct {n:ℕ} (hcard:Fintype.card V=2*n) (hn:3≤ n) {μ:Multiset ℕ} (p0:PM V) {u0 u1 u2:V} (hu:(![u0,u1,u2]:Fin 3→ V)∈ zE p0 3):zD μ p0 {{u0,u1},{p0.val u1,u2},{p0.val u2,p0.val u0}}=(zW n μ:ℝ)*((μ.count 3:ℝ)/(8*(n.choose 3:ℝ))):=by
 have h4:=(qy p0 u0 u1 u2).mp hu
 have h5:p0.val u1≠u2:=(xg p0 h4.2.2.2.2.2).symm;have h6:p0.val u2≠p0.val u0:=fun h=>h4.2.2.1 (p0.val.injective h).symm
 simpa only [Nat.cast_ofNat] using yR hcard p0 _ (fun q (u:Fin 3→ V)=>q.val (u 0)=u 1∧q.val (p0.val (u 1))=u 2∧q.val (p0.val (u 2))=p0.val (u 0))
   (fun π q u hπ=>by simp only[Function.comp_apply,pmCongr_apply_val,← q8 p0 hπ,π.symm_apply_apply,π.injective.eq_iff])
   ![u0,u1,u2] hu (fun q=>by simp[insert_subset_iff,zN h4.1,zN h5,zN h6])
   6 8 (n.choose 3) (μ.count 3) (by omega) (by omega) (Nat.choose_pos hn) (x6 hcard p0) fun q hrel => by
     rw[← wi hrel]
     exact card_bij (fun u _=>u 0)
       (fun u hu => by have ⟨hv, h1, h2, h3⟩ := mem_filter.mp hu
                       exact mem_filter.mpr ⟨mem_univ _,
                         by simp only[Equiv.Perm.mul_apply,h1];exact ((zH p0 3 u).mp hv 0 1 (by decide)).2.symm,
                         by simp only[Equiv.Perm.mul_apply,h1,h2];exact ((zH p0 3 u).mp hv 0 2 (by decide)).2.symm,
                         by simp only[Equiv.Perm.mul_apply,h1,h2,h3,zf]⟩)
       (fun u1' hu1' u2' hu2' h0=>by
         have h1:u1' 1=u2' 1:=by rw[← (mem_filter.mp hu1').2.1,← (mem_filter.mp hu2').2.1,h0]
         have h2:u1' 2=u2' 2:=by rw[← (mem_filter.mp hu1').2.2.1,← (mem_filter.mp hu2').2.2.1,h1]
         ext i;fin_cases i<;>assumption)
       (fun v hv => by have ⟨h1, h2, h3⟩ := (mem_filter.mp hv).2; simp only [Equiv.Perm.mul_apply] at h1 h2 h3
                       let v1:=q.val v;let v2:=q.val (p0.val v1)
                       exact ⟨![v,v1,v2],mem_filter.mpr ⟨(qy p0 v v1 v2).mpr
                         ⟨(qC q v).symm, h1.symm, fun h => qC p0 v1 (by rw [h, zf] : q.val v = p0.val v1).symm,
                          h2.symm,fun h=>h1 (q.val.injective h).symm,fun h=>qC q (p0.val v1) (zX p0 h.symm).symm⟩,
                         rfl,rfl,by have:=congr_arg p0.val h3;rwa [zf] at this⟩,rfl⟩)
lemma kk (μ:Multiset ℕ) (p0:PM V) (W:Finset V) {N:Finset (Finset V)} (hN:N∈ zz W):zD μ p0 N=∑ N'∈(zz W).filter (fun N'=>N⊆ N'),kp μ p0 W N':=by
 classical
 simp only[zD,kp,← Nat.cast_sum];congr 1
 simp_rw[card_filter];rw[sum_comm]
 refine sum_congr rfl fun q _ => ?_
 by_cases hrel:zj μ p0 q
 · by_cases hsub:N⊆ z9 q
   · rw[if_pos ⟨hrel,hsub⟩]
     have h0:zi W q∈(zz W).filter (fun N'=>N⊆ N'):=
       mem_filter.mpr ⟨z6 W q,(zT hN q).mp hsub⟩
     rw[sum_eq_single (zi W q)
       (fun _ _ hne=>if_neg fun h=>hne h.2.symm) (fun hnot=>absurd h0 hnot),if_pos ⟨hrel,rfl⟩]
   · rw[if_neg (fun h=>hsub h.2)];symm
     exact sum_eq_zero fun N' hN'=>if_neg fun ⟨_,hres⟩ =>
       hsub ((zT hN q).mpr (hres ▸ (mem_filter.mp hN').2))
 · rw[if_neg (fun h=>hrel h.1)];symm
   exact sum_eq_zero fun _ _=>if_neg fun h=>hrel h.1
lemma vY {n:ℕ} (hcard:Fintype.card V=2*n) (hn:2≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) {x:PM V→ℝ} (hx1:x∈ qw 1) (hx0:x∈ zm 0):zg (zO μ) x=(zW n μ:ℝ)*zU n (μ.count 1)*zc x:=by
 classical
 let lam:ℝ:=(zW n μ:ℝ)*zU n (μ.count 1)
 let L:Matrix (zB V 1) (zB V 1) ℝ:=fun M F=>if M=F then lam else 0
 have ⟨hlo, hhi⟩ := yv hcard (le_refl 1) (by omega) μ L
   (fun M F h=>if_neg fun h'=>h (by subst h';rfl)) (fun M F hF => ?_) lam lam (fun W _ y => ?_) hx1 hx0
 · exact le_antisymm hhi hlo
 · obtain ⟨p0, h8⟩ := vn hcard (by omega : 2 * 1 ≤ n) M
   rcases card_eq_one.mp M.property.1 with ⟨e,h2⟩
   rcases card_eq_two.mp (M.property.2.1 e (h2.symm ▸ by simp)) with ⟨u,v,h4,rfl⟩
   have hv:p0.val u=v:=(jg h4 p0).mp (h8 _ (h2.symm ▸ by simp))
   have hW:M.val.biUnion id={u,v}:=by rw[h2];simp
   have hc:F=M:=Subtype.ext<|by
     rcases card_eq_one.mp F.property.1 with ⟨f,h9⟩
     have h5 : f = {u, v} := eq_of_subset_of_card_le (hW ▸ (mem_filter.mp hF).2 f (h9.symm ▸ by simp))
       (by rw[F.property.2.1 f (h9.symm ▸ by simp),card_pair h4])
     rw[h9,h5,h2]
   have h3:zz (M.val.biUnion id)={∅,M.val}:=by
     ext N;rw[hW,h2];simp only[mem_insert,mem_singleton,zr]
     refine ⟨fun ⟨h1,_⟩=>subset_singleton_iff.mp fun f hf=>mem_singleton.mpr (eq_of_subset_of_card_le (h1 f hf).2 (by rw[(h1 f hf).1,card_pair h4])),?_⟩
     rintro (rfl | rfl)
     · exact ⟨fun _ h=>by simp at h,by simp⟩
     · exact ⟨fun f hf=>by rw[mem_singleton.mp hf];exact ⟨card_pair h4,subset_rfl⟩,by simp⟩
   have h6:(∅:Finset (Finset V))≠M.val:=by rw[h2];exact (singleton_ne_empty _).symm
   have ha:(∅:Finset (Finset V))∈ zz (M.val.biUnion id):=h3.symm ▸ by simp
   have hb:M.val∈ zz (M.val.biUnion id):=h3.symm ▸ by simp
   have h7:kp μ p0 (M.val.biUnion id) M.val=(zW n μ:ℝ)*((μ.count 1:ℝ)/(n:ℝ)):=by
     have hs:=kk μ p0 (M.val.biUnion id) hb
     rw[h3,show ({∅,M.val}:Finset (Finset (Finset V))).filter (M.val⊆ ·)={M.val} by
       ext N;simp only[mem_filter,mem_insert,mem_singleton]
       exact ⟨fun ⟨h,hsub⟩=>h.resolve_left fun h0=>h6.symm (subset_empty.mp (h0 ▸ hsub)),fun h=>h ▸ ⟨Or.inr rfl,subset_rfl⟩⟩,sum_singleton] at hs
     rw[← hs,h2,← hv];exact vJ hcard (by omega) hsum hpos p0 u
   have hd:kp μ p0 (M.val.biUnion id) ∅+kp μ p0 (M.val.biUnion id) M.val=(zW n μ:ℝ):=by
     have hs:=kk μ p0 (M.val.biUnion id) ha
     rw[filter_true_of_mem (fun _ _=>empty_subset _),h3,sum_pair h6] at hs
     rw[← hs];simp only[zD,empty_subset,and_true];exact_mod_cast zJ hcard μ p0
   rw [hc, filter_true_of_mem fun N hN => by rw [h3] at hN; rcases mem_insert.mp hN with rfl | h; exact empty_subset _; exact le_of_eq (mem_singleton.mp h),
     h3,sum_pair h6,card_empty,M.property.1,vh hcard (by omega) μ M p0 h8 ha,
     vh hcard (by omega) μ M p0 h8 hb,card_empty,M.property.1]
   have hg:(2:ℝ)≤ n:=by exact_mod_cast hn
   have he:kp μ p0 (M.val.biUnion id) ∅=(zW n μ:ℝ)-(zW n μ:ℝ)*((μ.count 1:ℝ)/(n:ℝ)):=by linarith
   simp only[L,↓reduceIte,lam,zU,Nat.sub_zero,Nat.sub_self,pow_zero,pow_one,Nat.descFactorial_zero,
     Nat.descFactorial_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_sub (by omega:1≤ n),one_mul,h7,he]
   have:(n:ℝ)≠0:=by linarith
   have:(n:ℝ)-1≠0:=by linarith
   field_simp;ring
 · have hq:(∑ M∈ zn W 1,y M*∑ F∈ zn W 1,L M F*y F)=lam*∑ M∈ zn W 1,y M^2:=by
     rw[mul_sum];refine sum_congr rfl fun M hM => ?_
     rw[sum_eq_single M (fun _ _ h=>by simp[L,Ne.symm h]) (fun h=>absurd hM h)];simp only[L,↓reduceIte];ring
   rw[hq];exact ⟨le_refl _,le_refl _⟩
omit [Fintype V] in
lemma yu {m:ℕ} {W:Finset V} (hW:W.card=m):∃ φ:Fin m ↪ V,univ.image φ=W:=by
 let eW:Fin m≃{w:V // w∈ W}:=(Fintype.equivFinOfCardEq (by rw[Fintype.card_coe,hW])).symm
 refine ⟨⟨fun i=>(eW i).val,fun _ _ h=>eW.injective (Subtype.ext h)⟩,?_⟩
 ext x;simp only[mem_image,mem_univ,true_and]
 exact ⟨fun ⟨i,hi⟩=>hi ▸ (eW i).property,fun hx=>⟨eW.symm ⟨x,hx⟩,congr_arg Subtype.val (eW.apply_symm_apply ⟨x,hx⟩)⟩⟩
noncomputable def xu (n r1 r2:ℕ):ℝ:=
 let pM:ℝ:=(r1.choose 2:ℝ)/(n.choose 2:ℝ)
 let p4c:ℝ:=(r2:ℝ)/(2*(n.choose 2:ℝ))
 let p1M:ℝ:=(r1:ℝ)/(n:ℝ)
 let p1x:ℝ:=((n-r1:ℕ):ℝ)/(4*(n.choose 2:ℝ))
 let dM:=pM
 let d4c:=p4c
 let d1M:=p1M-pM
 let d1x:=p1x-p4c
 let d0:=1-dM-2*d4c-2*d1M-4*d1x
 let aM:=dM
 let a1M:=d1M/(2*((n:ℝ)-2))
 let a0:=d0/(4*((n:ℝ)-2)*((n:ℝ)-3))
 aM-2*a1M+a0
noncomputable def xk (n r1 r2:ℕ):ℝ:=
 let pM:ℝ:=(r1.choose 2:ℝ)/(n.choose 2:ℝ)
 let p4c:ℝ:=(r2:ℝ)/(2*(n.choose 2:ℝ))
 let p1M:ℝ:=(r1:ℝ)/(n:ℝ)
 let p1x:ℝ:=((n-r1:ℕ):ℝ)/(4*(n.choose 2:ℝ))
 let dM:=pM
 let d4c:=p4c
 let d1M:=p1M-pM
 let d1x:=p1x-p4c
 let d0:=1-dM-2*d4c-2*d1M-4*d1x
 let a4c:=d4c
 let a1x:=d1x/(2*((n:ℝ)-2))
 let a0:=d0/(4*((n:ℝ)-2)*((n:ℝ)-3))
 a4c-2*a1x+a0
noncomputable def z3 (n r1 r2:ℕ):ℝ:=
 xu n r1 r2+2*xk n r1 r2
noncomputable def z4 (n r1 r2:ℕ):ℝ:=
 xu n r1 r2-xk n r1 r2
lemma bm {α:Type*} [Fintype α] [DecidableEq α] (hcard:Fintype.card α=3) (cI c2:ℝ) (y:α→ℝ):min (cI+2*c2) (cI-c2)*(∑ i:α,y i^2)≤(∑ i:α,y i*∑ j:α,(if j=i then cI else c2)*y j)∧(∑ i:α,y i*∑ j:α,(if j=i then cI else c2)*y j)≤ max (cI+2*c2) (cI-c2)*(∑ i:α,y i^2):=by
 let yc:α→ℝ:=fun _=>(∑ i:α,y i)/3;let z:α→ℝ:=fun i=>y i-(∑ i:α,y i)/3
 have h2:∑ i:α,z i=0:=by simp only[z,sum_sub_distrib,sum_const,card_univ,hcard,nsmul_eq_mul];ring
 have h0:(∑ i:α,y i^2)=zc yc+zc z:=by
   change zc y=_;rw[show y=yc+z by ext i;simp[yc,z]]
   exact zZ (by simp only[dotProduct,yc,← mul_sum,h2,mul_zero])
 have hq:(∑ i:α,y i*∑ j:α,(if j=i then cI else c2)*y j)=(cI+2*c2)*zc yc+(cI-c2)*zc z:=by
   have h1:∀ i:α,(∑ j:α,(if j=i then cI else c2)*y j)=(cI-c2)*y i+c2*∑ j:α,y j:=fun i=>by
     simp_rw [show ∀ j : α, (if j = i then cI else c2) * y j = (if j = i then (cI - c2) * y i else 0) + c2 * y j from fun j => by split_ifs with h <;> [subst h; skip] <;> ring,
       sum_add_distrib,sum_ite_eq',mem_univ,if_true,← mul_sum]
   have h3:zc yc=(∑ i:α,y i)^2/3:=by simp only[zc,yc,sum_const,card_univ,hcard,nsmul_eq_mul];ring
   have h4:(∑ i:α,y i*∑ j:α,(if j=i then cI else c2)*y j)=(cI-c2)*(∑ i:α,y i^2)+c2*(∑ i:α,y i)^2:=by
     simp_rw[h1,mul_add,sum_add_distrib,← sum_mul]
     rw[show (∑ i:α,y i*((cI-c2)*y i))=(cI-c2)*∑ i:α,y i^2 by rw[mul_sum];exact sum_congr rfl fun _ _=>by ring];ring
   rw[h4,h0,h3];ring
 have hA:=zu yc;have hB:=zu z;rw[h0,hq]
 exact ⟨by have := min_le_left (cI + 2 * c2) (cI - c2); have := min_le_right (cI + 2 * c2) (cI - c2); nlinarith,
        by have:=le_max_left (cI+2*c2) (cI-c2);have:=le_max_right (cI+2*c2) (cI-c2);nlinarith⟩
lemma vx {α β:Type*} [DecidableEq β] (S:Finset α) (f:α→ β) (Q:β→ Prop) (p:α→ Bool) (hp:∀ a∈ S,Q (f a)↔p a=true) {d1:DecidablePred Q} {d2:DecidablePred fun a=>p a=true} : @filter _ Q d1 (S.image f)=(@filter _ (fun a=>p a=true) d2 S).image f:=by
 ext b;simp only[mem_filter,mem_image]
 exact ⟨fun ⟨⟨a,ha,hb⟩,hq⟩=>⟨a,⟨ha,(hp a ha).mp (hb ▸ hq)⟩,hb⟩,
        fun ⟨a,⟨ha,hp'⟩,hb⟩=>⟨⟨a,ha,hb⟩,hb ▸ (hp a ha).mpr hp'⟩⟩
lemma w9 (g:Fin 10→ℝ):∑ j:Fin 10,g j=g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9:=by
 simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero];change g 0+(g 1+(g 2+(g 3+(g 4+(g 5+(g 6+(g 7+(g 8+g 9))))))))=_;ring
lemma xo {α:Type*} [DecidableEq α] {L:List α} (hnd:L.Nodup) (p:α→ Bool):(L.toFinset.filter (fun x=>p x=true)).card=L.countP p:=by rw[← List.toFinset_filter,List.toFinset_card_of_nodup (hnd.filter _),List.countP_eq_length_filter]
def zt {m:ℕ} (φ:Fin m ↪ V) (f:Fin m→ Fin m):Finset (Finset V):=
 (univ.filter fun i:Fin m=>f i≠i).image fun i=>{φ i,φ (f i)}
omit [Fintype V] in
lemma xl {m:ℕ} (φ:Fin m ↪ V) {f:Fin m→ Fin m} (hf:∀ i,f (f i)=i):zt φ f∈ zz (univ.image φ):=by
 rw[zr]
 refine ⟨fun e he => ?_,fun e1 he1 e2 he2 hne => ?_⟩
 · rcases mem_image.mp he with ⟨i,hi,rfl⟩
   exact ⟨card_pair fun h=>(mem_filter.mp hi).2 (φ.injective h).symm,
     fun x hx=>by simp at hx;rcases hx with rfl | rfl<;>exact mem_image_of_mem _ (mem_univ _)⟩
 · rcases mem_image.mp he1 with ⟨i,_,rfl⟩;rcases mem_image.mp he2 with ⟨j,_,rfl⟩
   simp only[Function.onFun,id_eq,disjoint_left];intro x h0 h3;simp only[mem_insert,mem_singleton] at h0 h3
   rcases h0 with h1 | h1<;>rcases h3 with h2 | h2
   · exact hne (by rw[φ.injective (h1.symm.trans h2)])
   · exact hne (by rw[φ.injective (h1.symm.trans h2),hf j,pair_comm])
   · exact hne (by rw[← φ.injective (h1.symm.trans h2),hf i,pair_comm])
   · exact hne (by have h':=congr_arg f (φ.injective (h1.symm.trans h2));rw[hf i,hf j] at h';rw[h'])
omit [Fintype V] in
lemma kZ {m:ℕ} (φ:Fin m ↪ V) {f g:Fin m→ Fin m} (hg:∀ i,g (g i)=i):zt φ f⊆ zt φ g↔∀ i,f i≠i→ f i=g i:=by
 refine ⟨fun hsub i hi => ?_,fun h e he => ?_⟩
 · rcases mem_image.mp (hsub (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩))) with ⟨j,_,hj⟩
   have h1:φ i∈({φ j,φ (g j)}:Finset V):=hj.symm ▸ by simp
   have h2:φ (f i)∈({φ j,φ (g j)}:Finset V):=hj.symm ▸ by simp
   simp only[mem_insert,mem_singleton] at h1 h2
   rcases h1 with h1 | h1<;>rcases h2 with h2 | h2
   · exact absurd ((φ.injective h2).trans (φ.injective h1).symm) hi
   · exact (φ.injective h2).trans (by rw[φ.injective h1])
   · exact (φ.injective h2).trans (by rw[← hg j,← φ.injective h1])
   · exact absurd ((φ.injective h2).trans (φ.injective h1).symm) hi
 · rcases mem_image.mp he with ⟨i,hi,rfl⟩
   have h0:=(mem_filter.mp hi).2;have h3:=h i h0
   exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h3 ▸ h0⟩,by rw[h3]⟩
omit [Fintype V] in
lemma bA {m:ℕ} (φ:Fin m ↪ V) {f g:Fin m→ Fin m} (hf:∀ i,f (f i)=i) (hg:∀ i,g (g i)=i) (h:zt φ f=zt φ g):f=g:=by
 have h1:=(kZ φ hg).mp h.subset;have h2:=(kZ φ hf).mp h.symm.subset
 funext i;by_cases hi:f i=i
 · by_cases hgi:g i=i
   · rw[hi,hgi]
   · exact (h2 i hgi).symm
 · exact h1 i hi
omit [Fintype V] in
lemma xN {m:ℕ} (φ:Fin m ↪ V) {f:Fin m→ Fin m} (hf:∀ i,f (f i)=i) (S:Finset (Fin m)) (hS:∀ a∈ S,f a≠a∧f a∈ S):2*(S.image fun i=>({φ i,φ (f i)}:Finset V)).card=S.card:=by
 have h0:S.card=∑ e∈ S.image (fun i=>({φ i,φ (f i)}:Finset V)),
     (S.filter fun i=>({φ i,φ (f i)}:Finset V)=e).card:=
   card_eq_sum_card_fiberwise fun _ hi=>mem_image_of_mem _ hi
 have h1:∀ e∈ S.image (fun i=>({φ i,φ (f i)}:Finset V)),
     (S.filter fun i=>({φ i,φ (f i)}:Finset V)=e).card=2:=by
   intro e he;rcases mem_image.mp he with ⟨a,ha,rfl⟩
   have ⟨ha1,ha2⟩:=hS a ha
   have h2:S.filter (fun i=>({φ i,φ (f i)}:Finset V)={φ a,φ (f a)})={a,f a}:=by
     ext i;simp only[mem_filter,mem_insert,mem_singleton]
     refine ⟨fun ⟨_,hp⟩ => ?_,fun h=>by rcases h with rfl | rfl;exact ⟨ha,rfl⟩;exact ⟨ha2,by rw[hf a,pair_comm]⟩⟩
     have:φ i∈({φ a,φ (f a)}:Finset V):=hp ▸ by simp
     simp only[mem_insert,mem_singleton] at this;exact this.imp (fun h=>φ.injective h) (fun h=>φ.injective h)
   rw[h2,card_pair ha1.symm]
 rw[h0,sum_congr rfl h1,sum_const,smul_eq_mul,mul_comm]
omit [Fintype V] in
lemma xO {m:ℕ} (φ:Fin m ↪ V) {f:Fin m→ Fin m} (hf:∀ i,f (f i)=i):2*(zt φ f).card=(List.finRange m).countP fun i=>f i != i:=by
 rw[zt,xN φ hf _ fun a ha =>
   ⟨(mem_filter.mp ha).2,mem_filter.mpr ⟨mem_univ _,by rw[hf];exact (mem_filter.mp ha).2.symm⟩⟩,
   ← xo (List.nodup_finRange m)]
 congr 1;ext i;simp
omit [Fintype V] in
lemma vs {m:ℕ} (φ:Fin m ↪ V) {f g:Fin m→ Fin m} (hf:∀ i,f (f i)=i) (hg:∀ i,g (g i)=i):2*(zt φ f ∩ zt φ g).card=(List.finRange m).countP fun i=>f i != i && f i == g i:=by
 let S:=univ.filter fun i:Fin m=>f i≠i∧f i=g i
 have h0:zt φ f ∩ zt φ g=S.image fun i=>{φ i,φ (f i)}:=by
   ext e;simp only[mem_inter,zt,mem_image,mem_filter,mem_univ,true_and,S];constructor
   · rintro ⟨⟨i,hi,rfl⟩,⟨j,_,hj⟩⟩;refine ⟨i,⟨hi,?_⟩,rfl⟩
     have h1:φ i∈({φ j,φ (g j)}:Finset V):=hj ▸ mem_insert_self _ _;have h2:φ (f i)∈({φ j,φ (g j)}:Finset V):=hj ▸ mem_insert_of_mem (mem_singleton_self _);simp only[mem_insert,mem_singleton] at h1 h2
     rcases h1 with h1 | h1<;>rcases h2 with h2 | h2
     · exact absurd ((φ.injective h2).trans (φ.injective h1).symm) hi
     · exact (φ.injective h2).trans (by rw[φ.injective h1])
     · exact (φ.injective h2).trans (by rw[← hg j,← φ.injective h1])
     · exact absurd ((φ.injective h2).trans (φ.injective h1).symm) hi
   · rintro ⟨i,⟨hi,h3⟩,rfl⟩;exact ⟨⟨i,hi,rfl⟩,⟨i,h3 ▸ hi,by rw[h3]⟩⟩
 rw[h0,xN φ hf S fun a ha=>by
     have ⟨h1,h2⟩:=(mem_filter.mp ha).2
     exact ⟨h1,mem_filter.mpr ⟨mem_univ _,by rw[hf];exact h1.symm,by rw[hf,h2,hg]⟩⟩,
   ← xo (List.nodup_finRange m)]
 congr 1;ext i;simp[S]
omit [Fintype V] in
lemma xX {m:ℕ} (φ:Fin m ↪ V) {N:Finset (Finset V)} (hN:N∈ zz (univ.image φ)):∃ f:Fin m→ Fin m,(∀ i,f (f i)=i)∧zt φ f=N:=by
 classical
 have h3:=(zr _ N).mp hN
 have h4:∀ {i k1 k2:Fin m},({φ i,φ k1}:Finset V)∈ N→({φ i,φ k2}:Finset V)∈ N→ k1=k2:=by
   intro i k1 k2 h1 h2;by_contra h0;apply disjoint_left.mp (h3.2 h1 h2 ?_) (by simp:φ i∈ _) (by simp:φ i∈ _)
   intro h8;have:φ k1∈({φ i,φ k2}:Finset V):=h8 ▸ by simp
   simp only[mem_insert,mem_singleton] at this
   rcases this with h | h;· have:=(h3.1 _ h1).1;rw[h] at this;simp at this
   · exact h0 (φ.injective h)
 let fn:Fin m→ Fin m:=fun i=>if h:∃ k:Fin m,k≠i∧({φ i,φ k}:Finset V)∈ N then Classical.choose h else i
 have h5:∀ i k:Fin m,fn i=k∧k≠i↔k≠i∧({φ i,φ k}:Finset V)∈ N:=fun i k=>by
   constructor
   · rintro ⟨rfl,h0⟩;dsimp only[fn] at h0 ⊢
     split_ifs at h0 ⊢ with h6;exact Classical.choose_spec h6;exact absurd rfl h0
   · rintro ⟨h0,hm⟩;have h6:∃ k:Fin m,k≠i∧({φ i,φ k}:Finset V)∈ N:=⟨k,h0,hm⟩
     refine ⟨?_,h0⟩;dsimp only[fn];rw[dif_pos h6];exact h4 (Classical.choose_spec h6).2 hm
 refine ⟨fn,fun i => ?_,?_⟩
 · by_cases hi:fn i=i;· rw[hi,hi]
   · exact ((h5 (fn i) i).mpr ⟨Ne.symm hi,by rw[pair_comm];exact ((h5 i (fn i)).mp ⟨rfl,hi⟩).2⟩).1
 · ext e;simp only[zt,mem_image,mem_filter,mem_univ,true_and]
   refine ⟨fun ⟨i,hi,he⟩=>he ▸ ((h5 i (fn i)).mp ⟨rfl,hi⟩).2,fun he => ?_⟩
   rcases card_eq_two.mp (h3.1 e he).1 with ⟨x,y,h9,rfl⟩
   rcases mem_image.mp ((h3.1 _ he).2 (by simp:x∈ _)) with ⟨i,_,rfl⟩
   rcases mem_image.mp ((h3.1 _ he).2 (by simp:y∈ _)) with ⟨k,_,rfl⟩
   have h7:k≠i:=fun h=>h9 (h ▸ rfl)
   have h1:=((h5 i k).mpr ⟨h7,he⟩).1
   exact ⟨i,h1 ▸ h7,by rw[h1]⟩
omit [Fintype V] in
lemma zG {m:ℕ} (φ:Fin m ↪ V) (f:Fin m→ Fin m) (ps:List (Fin m×Fin m)) (h:∀ i:Fin m,f i≠i→(i,f i)∈ ps∨(f i,i)∈ ps) (h':∀ p∈ ps,f p.1=p.2∧p.2≠p.1):zt φ f=(ps.map fun p=>({φ p.1,φ p.2}:Finset V)).toFinset:=by
 ext e;simp only[zt,mem_image,mem_filter,mem_univ,true_and,List.mem_toFinset,List.mem_map]
 refine ⟨fun ⟨i,hi,he⟩=>(h i hi).elim (fun hm=>⟨(i,f i),hm,he⟩) (fun hm=>⟨(f i,i),hm,(pair_comm _ _).trans he⟩),
         fun ⟨⟨a,b⟩,hab,he⟩=>⟨a,(h' _ hab).1.symm ▸ (h' _ hab).2,by rw[(h' _ hab).1,he]⟩⟩
abbrev ga:=Fin 4×Fin 4×Fin 4×Fin 4
def ga.get (f:ga):Fin 4→ Fin 4 | 0=>f.1 | 1=>f.2.1 | 2=>f.2.2.1 | 3=>f.2.2.2
def P4F:Fin 10→ ga
 | 0=>(0,1,2,3) | 1=>(1,0,2,3) | 2=>(0,1,3,2) | 3=>(2,1,0,3) | 4=>(0,3,2,1)
 | 5=>(3,1,2,0) | 6=>(0,2,1,3) | 7=>(1,0,3,2) | 8=>(2,3,0,1) | 9=>(3,2,1,0)
def P4C:Fin 10→ℕ | 0=>0 | 7=>2 | 8=>2 | 9=>2 | _=>1
def cu:Fin 10→ Fin 10→ Bool
 | 0,_=>true | 1,1=>true | 1,7=>true | 2,2=>true | 2,7=>true
 | 3,3=>true | 3,8=>true | 4,4=>true | 4,8=>true
 | 5,5=>true | 5,9=>true | 6,6=>true | 6,9=>true
 | 7,7=>true | 8,8=>true | 9,9=>true | _,_=>false
lemma vP:∀ j:Fin 10,∀ i:Fin 4,(P4F j).get ((P4F j).get i)=i:=by decide
lemma gm:∀ j:Fin 10,(List.finRange 4).countP (fun i=>(P4F j).get i != i)=2*P4C j:=by decide
lemma gn:∀ a b:Fin 10,(∀ i,(P4F a).get i=(P4F b).get i)→ a=b:=by decide
lemma cU:∀ a b:Fin 10,(∀ i:Fin 4,(P4F a).get i≠i→(P4F a).get i=(P4F b).get i)↔cu a b=true:=by decide
lemma cE (j:Fin 10) (h:P4C j=2):j=7∨j=8∨j=9:=by fin_cases j<;>simp[P4C] at h ⊢
lemma cV:((List.finRange 4).all fun a=>(List.finRange 4).all fun b=>(List.finRange 4).all fun c=>(List.finRange 4).all fun d=>let f:ga:=(a,b,c,d)
 !((List.finRange 4).all fun i=>f.get (f.get i) == i) ||
 (List.finRange 10).any fun j=>P4F j == f)=true:=by decide
lemma fP (f:ga) (hf:∀ i:Fin 4,f.get (f.get i)=i):∃ j:Fin 10,P4F j=f:=by
 rcases f with ⟨a,b,c,d⟩
 have h1:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cV
   a (List.mem_finRange a)) b (List.mem_finRange b)) c (List.mem_finRange c)) d (List.mem_finRange d)
 have h2:((List.finRange 4).all fun i=>ga.get (a,b,c,d) (ga.get (a,b,c,d) i) == i)=true:=
   List.all_eq_true.mpr fun i _=>beq_iff_eq.mpr (hf i)
 dsimp only at h1;rw[h2] at h1;simp only[Bool.not_true,Bool.false_or,List.any_eq_true,beq_iff_eq] at h1
 rcases h1 with ⟨j,_,hj⟩;exact ⟨j,hj⟩
omit [Fintype V] in
lemma vy (φ:Fin 4 ↪ V):Function.Injective fun j:Fin 10=>zt φ (P4F j).get:=
 fun a b h=>gn a b (congr_fun (bA φ (vP a) (vP b) h))
omit [Fintype V] in
lemma bP (φ:Fin 4 ↪ V) (j:Fin 10):(zt φ (P4F j).get).card=P4C j:=by
 have:=xO φ (vP j);rw[gm j] at this;omega
omit [Fintype V] in
lemma kQ (φ:Fin 4 ↪ V):zz (univ.image φ)=univ.image fun j:Fin 10=>zt φ (P4F j).get:=by
 ext N;simp only[mem_image,mem_univ,true_and]
 refine ⟨fun hN => ?_,fun ⟨j,h⟩=>h ▸ xl φ (vP j)⟩
 obtain ⟨fn,h1,rfl⟩:=xX φ hN
 have h0:∀ i:Fin 4,ga.get (fn 0,fn 1,fn 2,fn 3) i=fn i:=fun i=>by fin_cases i<;>rfl
 obtain ⟨j,hj⟩:=fP (fn 0,fn 1,fn 2,fn 3) fun i=>by rw[h0,h0,h1]
 exact ⟨j,by rw[hj];congr 1;funext i;exact h0 i⟩
omit [Fintype V] in
lemma fQ (φ:Fin 4 ↪ V):zt φ (P4F 0).get = ∅∧zt φ (P4F 1).get={{φ 0,φ 1}}∧zt φ (P4F 2).get={{φ 2,φ 3}}∧zt φ (P4F 3).get={{φ 0,φ 2}}∧zt φ (P4F 4).get={{φ 1,φ 3}}∧zt φ (P4F 5).get={{φ 0,φ 3}}∧zt φ (P4F 6).get={{φ 1,φ 2}}∧zt φ (P4F 7).get={{φ 0,φ 1},{φ 2,φ 3}}∧zt φ (P4F 8).get={{φ 0,φ 2},{φ 1,φ 3}}∧zt φ (P4F 9).get={{φ 0,φ 3},{φ 1,φ 2}}:=
 ⟨by simpa using zG φ (P4F 0).get [] (by decide) (by decide),
  by simpa using zG φ (P4F 1).get [(0,1)] (by decide) (by decide),
  by simpa using zG φ (P4F 2).get [(2,3)] (by decide) (by decide),
  by simpa using zG φ (P4F 3).get [(0,2)] (by decide) (by decide),
  by simpa using zG φ (P4F 4).get [(1,3)] (by decide) (by decide),
  by simpa using zG φ (P4F 5).get [(0,3)] (by decide) (by decide),
  by simpa using zG φ (P4F 6).get [(1,2)] (by decide) (by decide),
  by simpa using zG φ (P4F 7).get [(0,1),(2,3)] (by decide) (by decide),
  by simpa using zG φ (P4F 8).get [(0,2),(1,3)] (by decide) (by decide),
  by simpa using zG φ (P4F 9).get [(0,3),(1,2)] (by decide) (by decide)⟩
lemma wk {n:ℕ} (hcard:Fintype.card V=2*n) (hn:4≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (M:zB V 2) {F:zB V 2} (hF:F∈ zn (M.val.biUnion id) 2):(∑ N∈(zz (M.val.biUnion id)).filter (fun N=>N⊆ F.val),(-1:ℝ)^(2-N.card)*vf (zO μ) M N)=if F=M then (zW n μ:ℝ)*xu n (μ.count 1) (μ.count 2) else (zW n μ:ℝ)*xk n (μ.count 1) (μ.count 2):=by
 classical
 obtain ⟨p0,hs⟩:=vn hcard (by omega:2*2≤ n) M
 rcases card_eq_two.mp M.property.1 with ⟨e1,e2,ht,h4⟩
 have hf:e1∈ M.val:=h4.symm ▸ by simp
 have hg:e2∈ M.val:=h4.symm ▸ by simp
 obtain ⟨a1,k7⟩:=card_pos.mp (by rw[M.property.2.1 e1 hf];omega)
 obtain ⟨a2,k8⟩:=card_pos.mp (by rw[M.property.2.1 e2 hg];omega)
 have h6:e1={a1,p0.val a1}:=kj (M.property.2.1 e1 hf) p0 (hs e1 hf) k7;have h7:e2={a2,p0.val a2}:=kj (M.property.2.1 e2 hg) p0 (hs e2 hg) k8;have hd:Disjoint ({a1,p0.val a1}:Finset V) {a2,p0.val a2}:=h6 ▸ h7 ▸ M.property.2.2 hf hg ht
 have hk:a1≠a2:=fun h=>disjoint_left.mp hd (by simp:a1∈ _) (by rw[h];simp)
 have h2:a1≠p0.val a2:=fun h=>disjoint_left.mp hd (by simp:a1∈ _) (by rw[h];simp)
 have hh:p0.val a1≠a2:=(xg p0 h2).symm;have hi:p0.val a1≠p0.val a2:=fun h=>hk (p0.val.injective h)
 let φ:Fin 4 ↪ V:=gl p0 ((kD p0 a1 a2).mpr ⟨hk,h2⟩);let W:=univ.image φ
 have h3:M.val.biUnion id=W:=by
   rw[show M.val=univ.image fun i:Fin 2=>({![a1,a2] i,p0.val (![a1,a2] i)}:Finset V) by rw[h4,h6,h7];ext;simp[Fin.exists_fin_two,eq_comm]]
   exact w8 p0 _
 have h5:=fQ φ;have hφ0:φ 0=a1:=rfl;have hφ1:φ 1=p0.val a1:=rfl;have hφ2:φ 2=a2:=rfl;have hφ3:φ 3=p0.val a2:=rfl;rw[hφ0,hφ1,hφ2,hφ3] at h5
 let k:Fin 10→ℝ:=fun j=>kp μ p0 W (zt φ (P4F j).get)
 have h1:∀ a b:Fin 10,zt φ (P4F a).get⊆ zt φ (P4F b).get↔cu a b=true:=
   fun a b=>(kZ φ (vP b)).trans (cU a b)
 have h0:∀ i:Fin 10,∑ j:Fin 10,(if cu i j then k j else 0)=zD μ p0 (zt φ (P4F i).get):=fun i=>by
   symm;rw[kk μ p0 W (xl φ (vP i)),kQ φ,
     vx _ _ _ (cu i) fun j _=>h1 i j,sum_image (fun _ _ _ _ h=>vy φ h),sum_filter]
 let v:ℝ:=(zW n μ:ℝ);let pM:ℝ:=((μ.count 1).choose 2:ℝ)/(n.choose 2:ℝ);let p4c:ℝ:=(μ.count 2:ℝ)/(2*(n.choose 2:ℝ));let p1M:ℝ:=(μ.count 1:ℝ)/(n:ℝ);let p1x:ℝ:=((n-μ.count 1:ℕ):ℝ)/(4*(n.choose 2:ℝ))
 have hu:∑ j:Fin 10,(if cu 0 j then k j else 0)=v:=by
   rw[h0 0,h5.1];simp only[zD,empty_subset,and_true,v];exact_mod_cast zJ hcard μ p0
 have hv:=(h0 1).trans ((congr_arg (zD μ p0) h5.2.1).trans (vJ hcard (by omega) hsum hpos p0 a1))
 have hw:=(h0 2).trans ((congr_arg (zD μ p0) h5.2.2.1).trans (vJ hcard (by omega) hsum hpos p0 a2))
 have hx:=(h0 3).trans ((congr_arg (zD μ p0) h5.2.2.2.1).trans (vd hcard (by omega) hsum hpos p0 hk h2))
 have hy:=(h0 4).trans ((congr_arg (zD μ p0) h5.2.2.2.2.1).trans (vd hcard (by omega) hsum hpos p0 hi (by rw[zf];exact hh)))
 have hz:=(h0 5).trans ((congr_arg (zD μ p0) h5.2.2.2.2.2.1).trans (vd hcard (by omega) hsum hpos p0 h2 (by rw[zf];exact hk)))
 have k0:=(h0 6).trans ((congr_arg (zD μ p0) h5.2.2.2.2.2.2.1).trans (vd hcard (by omega) hsum hpos p0 hh hi))
 have hl:=(h0 7).trans ((congr_arg (zD μ p0) h5.2.2.2.2.2.2.2.1).trans (wj hcard (by omega) hsum hpos p0 hk h2))
 have hm:=(h0 8).trans ((congr_arg (zD μ p0) h5.2.2.2.2.2.2.2.2.1).trans (yf hcard (by omega) p0 hk h2))
 have ho:=(h0 9).trans ((congr_arg (zD μ p0) h5.2.2.2.2.2.2.2.2.2).trans
   (by simpa [zf] using yf hcard (by omega) (μ:=μ) p0 h2 (by rw[zf];exact hk)))
 simp only[w9,cu,↓reduceIte,Bool.false_eq_true,add_zero,zero_add] at hu hv hw hx hy hz k0 hl hm ho
 have hj:F.val∈ zz W:=by rw[← h3,zr];exact ⟨fun e he=>⟨F.property.2.1 e he,(mem_filter.mp hF).2 e he⟩,F.property.2.2⟩
 rw[kQ φ] at hj;rcases mem_image.mp hj with ⟨jF,_,hc⟩
 have hp:P4C jF=2:=by rw[← bP φ jF,hc,F.property.1]
 have h8:M.val=zt φ (P4F 7).get:=by rw[h4,h6,h7];exact h5.2.2.2.2.2.2.2.1.symm
 rw[h3,kQ φ,← hc,vx _ _ _ (fun j=>cu j jF) fun j _=>h1 j jF,
   sum_image (fun _ _ _ _ h=>vy φ h),sum_filter]
 have hq:∀ j:Fin 10,(-1:ℝ)^(2-(zt φ (P4F j).get).card)*vf (zO μ) M (zt φ (P4F j).get) =
     (-1:ℝ)^(2-P4C j)*(k j/((2^(2-P4C j)*(n-2).descFactorial (2-P4C j):ℕ):ℝ)):=fun j=>by
   rw[vh hcard (by omega) μ M p0 hs (h3.symm ▸ xl φ (vP j)),h3,bP φ j]
 simp_rw[hq,w9]
 have h9:((2^(2-2)*(n-2).descFactorial (2-2):ℕ):ℝ)=1:=by simp
 have ha:((2^(2-1)*(n-2).descFactorial (2-1):ℕ):ℝ)=2*((n:ℝ)-2):=by
   simp only[Nat.reduceSub,pow_one,Nat.descFactorial_one,Nat.cast_mul,Nat.cast_ofNat];rw[Nat.cast_sub (by omega:2≤ n)];push_cast;ring
 have hb:((2^(2-0)*(n-2).descFactorial (2-0):ℕ):ℝ)=4*((n:ℝ)-2)*((n:ℝ)-3):=by
   simp only[Nat.sub_zero,Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
   rw[Nat.cast_sub (by omega:1≤ n-2),Nat.cast_sub (by omega:2≤ n)];push_cast;ring
 have k1:k 1=v*(p1M-pM):=by linarith only [hv,hl]
 have k2:k 2=v*(p1M-pM):=by linarith only [hw,hl]
 have k3:k 3=v*(p1x-p4c):=by linarith only [hx,hm]
 have k4:k 4=v*(p1x-p4c):=by linarith only [hy,hm]
 have k5:k 5=v*(p1x-p4c):=by linarith only [hz,ho]
 have k6:k 6=v*(p1x-p4c):=by linarith only [k0,ho]
 have hr:k 0=v*(1-pM-2*p4c-2*(p1M-pM)-4*(p1x-p4c)):=by linarith only [hu,k1,k2,k3,k4,k5,k6,hl,hm,ho]
 rcases cE jF hp with rfl | rfl | rfl
 · rw[if_pos (Subtype.ext (hc.symm.trans h8.symm))]
   simp only[P4C,cu,↓reduceIte,Bool.false_eq_true,add_zero,hb,ha,h9,hr,k1,k2,hl,xu,v,pM,p4c,p1M,p1x];norm_num;ring
 · rw [if_neg (show F ≠ M from fun h => absurd (vy φ (hc.trans ((congr_arg Subtype.val h).trans h8))) (by decide))]
   simp only[P4C,cu,↓reduceIte,Bool.false_eq_true,add_zero,hb,ha,h9,hr,k3,k4,hm,xk,v,pM,p4c,p1M,p1x];norm_num;ring
 · rw [if_neg (show F ≠ M from fun h => absurd (vy φ (hc.trans ((congr_arg Subtype.val h).trans h8))) (by decide))]
   simp only[P4C,cu,↓reduceIte,Bool.false_eq_true,add_zero,hb,ha,h9,hr,k5,k6,ho,xk,v,pM,p4c,p1M,p1x];norm_num;ring
lemma va {n:ℕ} (hcard:Fintype.card V=2*n) (hn:4≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) {x:PM V→ℝ} (hx2:x∈ qw 2) (hx1:x∈ zm 1):(zW n μ:ℝ)*min (z3 n (μ.count 1) (μ.count 2)) (z4 n (μ.count 1) (μ.count 2))*zc x≤ zg (zO μ) x∧zg (zO μ) x≤(zW n μ:ℝ)*max (z3 n (μ.count 1) (μ.count 2)) (z4 n (μ.count 1) (μ.count 2))*zc x:=by
 classical
 let r1:=μ.count 1;let r2:=μ.count 2;let cI:=(zW n μ:ℝ)*xu n r1 r2;let c2:=(zW n μ:ℝ)*xk n r1 r2
 let L:Matrix (zB V 2) (zB V 2) ℝ:=
   fun M F=>if M.val.biUnion id=F.val.biUnion id then (if F=M then cI else c2) else 0
 have ⟨hlo, hhi⟩ := yv hcard (by omega) (by omega) μ L (fun _ _ hne => if_neg hne)
   (fun M F hF=>by rw[wk hcard hn hsum hpos M hF];simp only[L,if_pos (z7 (zM M) hF).symm,cI,c2,r1,r2])
   (min (cI+2*c2) (cI-c2)) (max (cI+2*c2) (cI-c2)) (fun W hWm y => ?_) hx2 hx1
 · have hv:(0:ℝ)≤(zW n μ:ℝ):=Nat.cast_nonneg _
   have h1:cI+2*c2=(zW n μ:ℝ)*z3 n r1 r2:=by simp only[cI,c2,z3];ring
   have h2:cI-c2=(zW n μ:ℝ)*z4 n r1 r2:=by simp only[cI,c2,z4];ring
   rw[h1,h2,← mul_min_of_nonneg _ _ hv] at hlo;rw[h1,h2,← mul_max_of_nonneg _ _ hv] at hhi;exact ⟨hlo,hhi⟩
 · have h4:W.card=4:=(mem_powersetCard.mp hWm).2
   obtain ⟨φ,h0⟩:=yu h4
   have h3:(zn W 2).card=3:=by
     have h5:(zn W 2).image Subtype.val=({7,8,9}:Finset (Fin 10)).image fun j=>zt φ (P4F j).get:=by
       ext N;simp only[mem_image,zn,mem_filter,mem_univ,true_and,mem_insert,mem_singleton];constructor
       · rintro ⟨F,hF,rfl⟩
         have hN:F.val∈ zz (univ.image φ):=by rw[h0,zr];exact ⟨fun e he=>⟨F.property.2.1 e he,hF e he⟩,F.property.2.2⟩
         rw[kQ φ] at hN;rcases mem_image.mp hN with ⟨j,_,hj⟩
         exact ⟨j,cE j (by rw[← bP φ j,hj,F.property.1]),hj⟩
       · rintro ⟨j,hj,rfl⟩
         have hm:=(zr _ _).mp (xl φ (vP j))
         have hc:(zt φ (P4F j).get).card=2:=by rw[bP φ j];rcases hj with rfl | rfl | rfl<;>rfl
         exact ⟨⟨zt φ (P4F j).get,hc,fun e he=>(hm.1 e he).1,hm.2⟩,fun e he=>h0 ▸ (hm.1 e he).2,rfl⟩
     have h1:=congr_arg card h5;rw[card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ (vy φ)] at h1
     exact h1.trans (by decide)
   have h6 := bm (by rw [Fintype.card_coe, h3]) cI c2
     (fun M:{F:zB V 2 // F∈ zn W 2}=>y M.val)
   have h7:=sum_coe_sort (zn W 2) (fun M=>y M^2)
   have h8:(∑ M:{F:zB V 2 // F∈ zn W 2},
       y M.val*∑ F:{F:zB V 2 // F∈ zn W 2},(if F=M then cI else c2)*y F.val) =
       ∑ M∈ zn W 2,y M*∑ F∈ zn W 2,L M F*y F:=by
     rw[← sum_coe_sort (zn W 2) (fun M=>y M*∑ F∈ zn W 2,L M F*y F)]
     refine sum_congr rfl fun M _=>congr_arg (y M.val * ·) ?_
     rw[← sum_coe_sort (zn W 2) (fun F=>L M.val F*y F)]
     exact sum_congr rfl fun F _=>by
       simp only[L,z7 h4 M.property,z7 h4 F.property,↓reduceIte,Subtype.ext_iff]
   rwa [h7,h8] at h6
noncomputable def yx (n r1 _r2 _r3:ℕ):ℝ:=(r1.choose 3:ℝ)/(n.choose 3:ℝ)
noncomputable def vi (n r1 r2 _r3:ℕ):ℝ:=((r1:ℝ)*(r2:ℝ))/(6*(n.choose 3:ℝ))
noncomputable def yy (n _r1 _r2 r3:ℕ):ℝ:=(r3:ℝ)/(8*(n.choose 3:ℝ))
noncomputable def v8 (n r1 r2 r3:ℕ):ℝ:=(r1.choose 2:ℝ)/(n.choose 2:ℝ)-yx n r1 r2 r3
noncomputable def vK (n r1 r2 r3:ℕ):ℝ:=((r1*(n-r1):ℕ):ℝ)/(12*(n.choose 3:ℝ))-vi n r1 r2 r3
noncomputable def v9 (n r1 r2 r3:ℕ):ℝ:=(r2:ℝ)/(2*(n.choose 2:ℝ))-vi n r1 r2 r3
noncomputable def yT (n r1 r2 r3:ℕ):ℝ:=((n-r1-2*r2:ℕ):ℝ)/(24*(n.choose 3:ℝ))-yy n r1 r2 r3
noncomputable def yU (n r1 r2 r3:ℕ):ℝ:=
 (r1:ℝ)/(n:ℝ)-2*v8 n r1 r2 r3-4*vK n r1 r2 r3-yx n r1 r2 r3-2*vi n r1 r2 r3
noncomputable def yV (n r1 r2 r3:ℕ):ℝ:=
 ((n-r1:ℕ):ℝ)/(4*(n.choose 2:ℝ))-vK n r1 r2 r3-v9 n r1 r2 r3
   - 4*yT n r1 r2 r3-vi n r1 r2 r3-2*yy n r1 r2 r3
noncomputable def ba (n r1 r2 r3:ℕ):ℝ:=
 1-(3*yU n r1 r2 r3+12*yV n r1 r2 r3+3*v8 n r1 r2 r3+12*vK n r1 r2 r3
   + 6*v9 n r1 r2 r3+24*yT n r1 r2 r3+yx n r1 r2 r3+6*vi n r1 r2 r3+8*yy n r1 r2 r3)
noncomputable def kq (n k:ℕ):ℝ:=1/(2^(3-k)*((n-3).descFactorial (3-k):ℝ))
noncomputable def vz (n r1 r2 r3:ℕ):ℝ:=
 yx n r1 r2 r3-3*(v8 n r1 r2 r3*kq n 2)+3*(yU n r1 r2 r3*kq n 1)-ba n r1 r2 r3*kq n 0
noncomputable def x7 (n r1 r2 r3:ℕ):ℝ:=
 vi n r1 r2 r3-(v9 n r1 r2 r3*kq n 2+2*(vK n r1 r2 r3*kq n 2))
   + (yU n r1 r2 r3*kq n 1+2*(yV n r1 r2 r3*kq n 1))-ba n r1 r2 r3*kq n 0
noncomputable def vA (n r1 r2 r3:ℕ):ℝ:=
 yy n r1 r2 r3-3*(yT n r1 r2 r3*kq n 2)+3*(yV n r1 r2 r3*kq n 1)-ba n r1 r2 r3*kq n 0
noncomputable def jq (n r1 r2 r3:ℕ):ℝ:=vz n r1 r2 r3+6*x7 n r1 r2 r3+8*vA n r1 r2 r3
noncomputable def jz (n r1 r2 r3:ℕ):ℝ:=vz n r1 r2 r3+x7 n r1 r2 r3-2*vA n r1 r2 r3
noncomputable def jM (n r1 r2 r3:ℕ):ℝ:=vz n r1 r2 r3-3*x7 n r1 r2 r3+2*vA n r1 r2 r3
abbrev vZ:=Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6
def vZ.get (f:vZ):Fin 6→ Fin 6
 | 0=>f.1 | 1=>f.2.1 | 2=>f.2.2.1 | 3=>f.2.2.2.1 | 4=>f.2.2.2.2.1 | 5=>f.2.2.2.2.2
def vZ.ofFn (g:Fin 6→ Fin 6):vZ:=(g 0,g 1,g 2,g 3,g 4,g 5)
lemma vZ.ext_get {f g:vZ} (h:∀ i,f.get i=g.get i):f=g:=by
 rcases f with ⟨_,_,_,_,_,_⟩;rcases g with ⟨_,_,_,_,_,_⟩
 have:=h 0;have:=h 1;have:=h 2;have:=h 3;have:=h 4;have:=h 5;simp only[vZ.get] at *;subst_vars;rfl
lemma vZ.get_ofFn (g:Fin 6→ Fin 6) (i:Fin 6):(vZ.ofFn g).get i=g i:=by fin_cases i<;>rfl
def M6L:List vZ:=
 [(1,0,3,2,5,4),(1,0,4,5,2,3),(1,0,5,4,3,2),(2,3,0,1,5,4),(2,4,0,5,1,3),
  (2,5,0,4,3,1),(3,2,1,0,5,4),(3,4,5,0,1,2),(3,5,4,0,2,1),(4,2,1,5,0,3),
  (4,3,5,1,0,2),(4,5,3,2,0,1),(5,2,1,4,3,0),(5,3,4,1,2,0),(5,4,3,2,1,0)]
def dp:vZ:=(1,0,3,2,5,4)
def vZ.isSub (f g:vZ):Bool:=
 (f.1 == 0 || f.1 == g.1) && (f.2.1 == 1 || f.2.1 == g.2.1) &&
 (f.2.2.1 == 2 || f.2.2.1 == g.2.2.1) && (f.2.2.2.1 == 3 || f.2.2.2.1 == g.2.2.2.1) &&
 (f.2.2.2.2.1 == 4 || f.2.2.2.2.1 == g.2.2.2.2.1) && (f.2.2.2.2.2 == 5 || f.2.2.2.2.2 == g.2.2.2.2.2)
def vZ.deg2 (f:vZ):ℕ:=
 (if f.1 != 0 then 1 else 0)+(if f.2.1 != 1 then 1 else 0)+(if f.2.2.1 != 2 then 1 else 0) +
 (if f.2.2.2.1 != 3 then 1 else 0)+(if f.2.2.2.2.1 != 4 then 1 else 0)+(if f.2.2.2.2.2 != 5 then 1 else 0)
def vZ.inter2 (f g:vZ):ℕ:=
 (if f.1 != 0 && f.1 == g.1 then 1 else 0)+(if f.2.1 != 1 && f.2.1 == g.2.1 then 1 else 0) +
 (if f.2.2.1 != 2 && f.2.2.1 == g.2.2.1 then 1 else 0)+(if f.2.2.2.1 != 3 && f.2.2.2.1 == g.2.2.2.1 then 1 else 0) +
 (if f.2.2.2.2.1 != 4 && f.2.2.2.2.1 == g.2.2.2.2.1 then 1 else 0)+(if f.2.2.2.2.2 != 5 && f.2.2.2.2.2 == g.2.2.2.2.2 then 1 else 0)
def P6L:List vZ:=
 (List.finRange 6).flatMap fun a0=>(List.finRange 6).flatMap fun a1 =>
 if (a0 == 1) != (a1 == 0) then [] else (List.finRange 6).flatMap fun a2 =>
 if (a0 == 2) != (a2 == 0) || (a1 == 2) != (a2 == 1) then [] else (List.finRange 6).flatMap fun a3 =>
 if (a0 == 3) != (a3 == 0) || (a1 == 3) != (a3 == 1) || (a2 == 3) != (a3 == 2) then [] else (List.finRange 6).flatMap fun a4 =>
 if (a0 == 4) != (a4 == 0) || (a1 == 4) != (a4 == 1) || (a2 == 4) != (a4 == 2) || (a3 == 4) != (a4 == 3) then [] else
 (List.finRange 6).filterMap fun a5 =>
   let f:vZ:=(a0,a1,a2,a3,a4,a5)
   if (List.finRange 6).all (fun i=>f.get (f.get i) == i) then some f else none
lemma fR (f:vZ) (hf:∀ i:Fin 6,f.get (f.get i)=i):f∈ P6L:=by
 have h0:∀ i j:Fin 6,((f.get i == j) != (f.get j == i))=false:=fun i j=>by
   have hd:f.get i=j↔f.get j=i:=⟨fun h=>h ▸ hf i,fun h=>h ▸ hf j⟩
   cases h1:(f.get i == j)<;>cases h2:(f.get j == i)<;>simp_all
 rcases f with ⟨a0,a1,a2,a3,a4,a5⟩
 have h3:=h0 0 1;have h4:=h0 0 2;have h5:=h0 1 2;have h6:=h0 0 3;have h7:=h0 1 3;have h8:=h0 2 3;have h9:=h0 0 4;have ha:=h0 1 4;have hb:=h0 2 4;have hc:=h0 3 4;simp only[vZ.get] at h3 h4 h5 h6 h7 h8 h9 ha hb hc;simp only[P6L,List.mem_flatMap,List.mem_finRange,true_and]
 refine ⟨a0,a1,?_⟩;simp only[h3,Bool.false_eq_true,↓reduceIte,List.mem_flatMap,List.mem_finRange,true_and]
 refine ⟨a2,?_⟩;simp only[h4,h5,Bool.or_self,Bool.false_eq_true,↓reduceIte,List.mem_flatMap,List.mem_finRange,true_and]
 refine ⟨a3,?_⟩;simp only[h6,h7,h8,Bool.or_self,Bool.false_eq_true,↓reduceIte,List.mem_flatMap,List.mem_finRange,true_and]
 refine ⟨a4,?_⟩;simp only[h9,ha,hb,hc,Bool.or_self,Bool.false_eq_true,↓reduceIte,List.mem_filterMap,List.mem_finRange,true_and]
 exact ⟨a5,by rw[if_pos (List.all_eq_true.mpr fun i _=>beq_iff_eq.mpr (hf i))]⟩
def bI (f:vZ):Fin 10:=
 match f.deg2/2,f.inter2 dp/2 with
 | 0,_=>0 | 1,1=>1 | 1,_=>2 | 2,2=>3 | 2,1=>4
 | 2,_=>if (if f.1 != 0 && f.2.1 != 1 then 1 else 0)+(if f.2.2.1 != 2 && f.2.2.2.1 != 3 then 1 else 0) +
     (if f.2.2.2.2.1 != 4 && f.2.2.2.2.2 != 5 then 1 else 0) == 2 then 5 else 6
 | 3,3=>7 | 3,1=>8 | _,_=>9
def yW:Fin 10→ vZ
 | 0=>(0,1,2,3,4,5) | 1=>(1,0,2,3,4,5) | 2=>(2,1,0,3,4,5) | 3=>(1,0,3,2,4,5) | 4=>(1,0,4,3,2,5)
 | 5=>(2,3,0,1,4,5) | 6=>(2,1,0,4,3,5) | 7=>(1,0,3,2,5,4) | 8=>(1,0,4,5,2,3) | 9=>(2,5,0,4,3,1)
def p3:Fin 6→ Fin 3→ Fin 3
 | 0 => ![0,1,2] | 1 => ![0,2,1] | 2 => ![1,0,2] | 3 => ![1,2,0] | 4 => ![2,0,1] | 5 => ![2,1,0]
def lI:Fin 6→ Fin 3→ Fin 3
 | 0 => ![0,1,2] | 1 => ![0,2,1] | 2 => ![1,0,2] | 3 => ![2,0,1] | 4 => ![1,2,0] | 5 => ![2,1,0]
def fS (s:Fin 6) (b:Fin 8) (i:Fin 6):Fin 6:=
 ⟨2*(p3 s ⟨i.val/2,by omega⟩).val+(i.val % 2+(b.val/2^(i.val/2)) % 2) % 2,by omega⟩
def dh (s:Fin 6) (b:Fin 8) (i:Fin 6):Fin 6:=
 let o:=lI s ⟨i.val/2,by omega⟩
 ⟨2*o.val+(i.val % 2+(b.val/2^o.val) % 2) % 2,by omega⟩
def go (s:Fin 6) (b:Fin 8) (f:vZ):vZ:=vZ.ofFn fun i=>fS s b (f.get (dh s b i))
lemma ve:M6L.length=15∧M6L.Nodup:=by decide
lemma cv:P6L.length=76∧P6L.Nodup:=by decide
lemma fm:(P6L.all fun f=>(List.finRange 6).all fun i=>f.get (f.get i) == i)=true:=by decide
lemma du:(M6L.all fun f=>P6L.contains f)=true:=by decide
lemma fT:(M6L.all fun f=>f.deg2 == 6)=true:=by decide
lemma bJ:(P6L.all fun f => !(f.deg2 == 6) || M6L.contains f)=true:=by decide
lemma cW:(P6L.all fun f=>(List.finRange 6).countP (fun i=>f.get i != i) == f.deg2)=true:=by decide
lemma b8:(M6L.all fun f=>M6L.all fun g=>(List.finRange 6).countP (fun i=>f.get i != i && f.get i == g.get i) == f.inter2 g)=true:=by decide
lemma wl:(M6L.all fun f=>M6L.all fun g=>f.inter2 g == 6 || f.inter2 g == 2 || f.inter2 g == 0)=true:=by decide
lemma cw:(M6L.all fun f=>M6L.all fun g=>f.inter2 g == g.inter2 f)=true:=by decide
lemma bK:(M6L.all fun f=>M6L.all fun g=>(f.inter2 g == 6) == (f == g))=true:=by decide
lemma fo:(M6L.all fun f=>(M6L.countP fun g=>f.inter2 g == 2) == 6)=true:=by decide
lemma fU:(M6L.all fun f=>(M6L.countP fun g=>f.inter2 g == 0) == 8)=true:=by decide
lemma gR:(M6L.all fun f=>M6L.all fun g=>(M6L.countP fun h=>f.inter2 h == 2 && g.inter2 h == 2) == if f == g then 6 else if f.inter2 g == 2 then 1 else 3)=true:=by decide
lemma wH:∀ s:Fin 6,∀ b:Fin 8,∀ i:Fin 6,dh s b (fS s b i)=i∧fS s b (dh s b i)=i:=by decide
lemma dW:∀ s:Fin 6,∀ b:Fin 8,∀ i:Fin 6,fS s b (dp.get i)=dp.get (fS s b i):=by decide
lemma fp:∀ f∈ P6L,∃ s:Fin 6,∃ b:Fin 8,go s b f=yW (bI f):=by decide
lemma dv:(P6L.all fun f=>f.deg2 == (yW (bI f)).deg2)=true:=by decide
def xm:Fin 10→ Fin 10→ℕ
 | 7,7=>1 | 8,8=>1 | 9,9=>1 | 3,3=>1 | 3,7=>1 | 4,4=>1 | 4,8=>1
 | 5,5=>1 | 5,8=>1 | 6,6=>1 | 6,9=>1
 | 1,1=>1 | 1,3=>2 | 1,4=>4 | 1,7=>1 | 1,8=>2
 | 2,2=>1 | 2,4=>1 | 2,5=>1 | 2,6=>4 | 2,8=>1 | 2,9=>2
 | 0,k => ![1,3,12,3,12,6,24,1,6,8] k | _,_=>0
lemma bn:∀ i j:Fin 10,(P6L.countP fun f=>(yW i).isSub f && bI f == j)=xm i j:=by decide
lemma di:∀ i:Fin 10,yW i∈ P6L:=by decide
lemma bo:(M6L.all fun f=>(List.finRange 10).all fun j=>(P6L.countP fun g=>g.isSub f && bI g == j) == (if f.inter2 dp == 6 then ![1,3,0,3,0,0,0,1,0,0] j else if f.inter2 dp == 2 then ![1,1,2,0,2,1,0,0,1,0] j else ![1,0,3,0,0,0,3,0,0,1] j))=true:=by decide
lemma vZ.isSub_iff (f g:vZ):f.isSub g=true↔∀ i:Fin 6,f.get i≠i→ f.get i=g.get i:=by
 rcases f with ⟨a0,a1,a2,a3,a4,a5⟩;rcases g with ⟨b0,b1,b2,b3,b4,b5⟩
 simp only[vZ.isSub,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq];constructor
 · rintro ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ i hi;fin_cases i<;>simp only[vZ.get] at hi ⊢<;>tauto
 · intro h;exact ⟨⟨⟨⟨⟨(em _).imp_right (h 0),(em _).imp_right (h 1)⟩,(em _).imp_right (h 2)⟩,
     (em _).imp_right (h 3)⟩,(em _).imp_right (h 4)⟩,(em _).imp_right (h 5)⟩
lemma qz {f:vZ} (hf:f∈ P6L) (i:Fin 6):f.get (f.get i)=i:=
 beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp fm f hf) i (List.mem_finRange i))
lemma vo {f:vZ} (hf:f∈ M6L):f∈ P6L:=
 List.contains_iff_mem.mp (List.all_eq_true.mp du f hf)
def P6S:Finset vZ:=P6L.toFinset
lemma yX {f:vZ}:f∈ P6S↔f∈ P6L:=List.mem_toFinset
lemma yg (p:vZ→ Bool) (j:Fin 10) {d1:DecidablePred fun f=>p f=true} {d2:DecidablePred fun f=>bI f=j}:(@filter _ (fun f=>bI f=j) d2 (@filter _ (fun f=>p f=true) d1 P6S)).card=P6L.countP fun f=>p f && bI f == j:=by
 rw[← xo cv.2];congr 1;ext f;simp[P6S,Bool.and_eq_true,beq_iff_eq,and_assoc]
omit [Fintype V] in
lemma vU (φ:Fin 6 ↪ V) {f:vZ} (hf:f∈ P6L):2*(zt φ f.get).card=f.deg2:=by
 rw[xO φ (qz hf)];exact beq_iff_eq.mp (List.all_eq_true.mp cW f hf)
omit [Fintype V] in
lemma vD (φ:Fin 6 ↪ V) {f g:vZ} (hf:f∈ M6L) (hg:g∈ M6L):2*(zt φ f.get ∩ zt φ g.get).card=f.inter2 g:=by
 rw[vs φ (qz (vo hf)) (qz (vo hg))];exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp b8 f hf) g hg)
omit [Fintype V] in
lemma yY (φ:Fin 6 ↪ V) {f g:vZ} (hf:f∈ P6L) (hg:g∈ P6L) (h:zt φ f.get=zt φ g.get):f=g:=
 vZ.ext_get (congr_fun (bA φ (qz hf) (qz hg) h))
omit [Fintype V] in
lemma xv (φ:Fin 6 ↪ V):zz (univ.image φ)=P6S.image fun f=>zt φ f.get:=by
 ext N;simp only[mem_image,yX]
 refine ⟨fun hN => ?_,fun ⟨f,hf,h⟩=>h ▸ xl φ (qz hf)⟩
 obtain ⟨fn,h0,rfl⟩:=xX φ hN
 exact ⟨vZ.ofFn fn,fR _ fun i=>by simp[vZ.get_ofFn,h0],by congr 1;funext i;exact vZ.get_ofFn fn i⟩
def M6F (i:Fin 15):vZ:=M6L[i.val]'(ve.1.symm ▸ i.isLt)
lemma xK (i:Fin 15):M6F i∈ M6L:=List.getElem_mem _
lemma b9:Function.Injective M6F:=fun _ _ h=>Fin.ext (ve.2.getElem_inj_iff.mp h)
lemma bp (p:vZ→ Bool):(univ.filter fun i:Fin 15=>p (M6F i)=true).card=M6L.countP p:=by
 rw[← xo ve.2,← card_image_of_injective _ b9];congr 1;ext x;simp only[mem_image,mem_filter,mem_univ,true_and,List.mem_toFinset]
 exact ⟨fun ⟨i,hi,h⟩=>h ▸ ⟨xK i,hi⟩,fun ⟨hx,hp⟩=>by
   obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp hx;exact ⟨⟨k,ve.1 ▸ hk⟩,hp,rfl⟩⟩
def wP (φ:Fin 6 ↪ V) (i:Fin 15):zB V 3:=
 let hf:=xK i;let hfP:=vo hf
 let hm:=(zr _ _).mp (xl φ (qz hfP))
 ⟨zt φ (M6F i).get, by have := vU φ hfP; have := beq_iff_eq.mp (List.all_eq_true.mp fT _ hf); omega,
   fun e he=>(hm.1 e he).1,hm.2⟩
lemma wm (φ:Fin 6 ↪ V) (i:Fin 15):wP φ i∈ zn (univ.image φ) 3:=
 mem_filter.mpr ⟨mem_univ _,fun e he=>(((zr _ _).mp (xl φ (qz (vo (xK i))))).1 e he).2⟩
lemma vQ (φ:Fin 6 ↪ V):Function.Bijective fun i:Fin 15=>(⟨wP φ i,wm φ i⟩:{F:zB V 3 // F∈ zn (univ.image φ) 3}):=by
 refine ⟨fun i j h=>b9 (yY φ (vo (xK i)) (vo (xK j)) (congr_arg (fun z=>z.val.val) h)),fun ⟨F,hF⟩ => ?_⟩
 have hN:F.val∈ zz (univ.image φ):=(zr _ _).mpr ⟨fun e he=>⟨F.property.2.1 e he,(mem_filter.mp hF).2 e he⟩,F.property.2.2⟩
 rw[xv φ] at hN;rcases mem_image.mp hN with ⟨f,h3,h0⟩;have hf:=yX.mp h3
 have h1:f.deg2=6:=by have:=vU φ hf;rw[h0,F.property.1] at this;omega
 have h2:f∈ M6L:=by have h:=List.all_eq_true.mp bJ f hf;simp[h1] at h;exact h
 obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp h2
 exact ⟨⟨k,ve.1 ▸ hk⟩,Subtype.ext (Subtype.ext h0)⟩
lemma yF (μ:Multiset ℕ) (p0:PM V) (W:Finset V) (π:Equiv.Perm V) (hp0:zq π p0=p0) (hπ:∀ x,π x∈ W↔x∈ W) (N:Finset (Finset V)):kp μ p0 W (N.image (image π))=kp μ p0 W N:=by
 classical
 simp only[kp];congr 1
 have h0:∀ q:PM V,zq π⁻¹ (zq π q)=q:=fun q=>kv fun u=>by simp[wI]
 have h0':∀ q:PM V,zq π (zq π⁻¹ q)=q:=fun q=>kv fun u=>by simp[wI]
 refine card_bij (fun q _=>zq π⁻¹ q) (fun q hq => ?_) (fun _ _ _ _ h=>(zq π⁻¹).injective h) (fun q hq => ?_)
 · rcases mem_filter.mp hq with ⟨_,h1,h2⟩
   refine mem_filter.mpr ⟨mem_univ _,?_,image_injective (image_injective π.injective)
     (by rw[← kY hπ,h0',h2])⟩
   rw[← (congr_arg (zq π⁻¹) hp0).symm.trans (h0 p0)];exact (ki π⁻¹ μ p0 q).mpr h1
 · rcases mem_filter.mp hq with ⟨_,h1,h2⟩
   exact ⟨zq π q, mem_filter.mpr ⟨mem_univ _, by rw [← hp0]; exact (ki π μ p0 q).mpr h1,
     by rw[kY hπ,h2]⟩,h0 q⟩
noncomputable def xY (φ:Fin 6 ↪ V) (s:Fin 6) (b:Fin 8):Equiv.Perm V:=by
 classical
 refine ⟨fun x=>if h:∃ i:Fin 6,φ i=x then φ (fS s b (Classical.choose h)) else x,
         fun x=>if h:∃ i:Fin 6,φ i=x then φ (dh s b (Classical.choose h)) else x,?_,?_⟩
 · intro x;by_cases h:∃ i:Fin 6,φ i=x
   · have h2:∃ j:Fin 6,φ j=φ (fS s b (Classical.choose h)):=⟨_,rfl⟩
     simp only[h,h2,↓reduceDIte];rw[φ.injective (Classical.choose_spec h2),(wH s b _).1,Classical.choose_spec h]
   · simp only[h,↓reduceDIte]
 · intro x;by_cases h:∃ i:Fin 6,φ i=x
   · have h2:∃ j:Fin 6,φ j=φ (dh s b (Classical.choose h)):=⟨_,rfl⟩
     simp only[h,h2,↓reduceDIte];rw[φ.injective (Classical.choose_spec h2),(wH s b _).2,Classical.choose_spec h]
   · simp only[h,↓reduceDIte]
omit [Fintype V] in
lemma ke (φ:Fin 6 ↪ V) (s:Fin 6) (b:Fin 8) (i:Fin 6):xY φ s b (φ i)=φ (fS s b i):=by
 classical
 have h:∃ j:Fin 6,φ j=φ i:=⟨i,rfl⟩;simp only[xY,Equiv.coe_fn_mk,h,↓reduceDIte];rw[φ.injective (Classical.choose_spec h)]
omit [Fintype V] in
lemma xf (φ:Fin 6 ↪ V) (s:Fin 6) (b:Fin 8) {x:V} (hx:x∉ univ.image φ):xY φ s b x=x:=by
 classical
 have h:¬ ∃ i:Fin 6,φ i=x:=fun ⟨i,hi⟩=>hx (mem_image.mpr ⟨i,mem_univ _,hi⟩)
 simp only[xY,Equiv.coe_fn_mk,h,↓reduceDIte]
omit [Fintype V] in
lemma wQ (φ:Fin 6 ↪ V) (s:Fin 6) (b:Fin 8) (x:V):xY φ s b x∈ univ.image φ↔x∈ univ.image φ:=
 ⟨fun h => by by_contra hx; exact hx (xf φ s b hx ▸ h),
  fun h=>by rcases mem_image.mp h with ⟨i,_,rfl⟩;rw[ke];exact mem_image_of_mem _ (mem_univ _)⟩
omit [Fintype V] in
lemma wR (φ:Fin 6 ↪ V) (s:Fin 6) (b:Fin 8) (f:vZ):(zt φ f.get).image (image (xY φ s b))=zt φ (go s b f).get:=by
 ext e;simp only[zt,mem_image,mem_filter,mem_univ,true_and,go,vZ.get_ofFn];constructor
 · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
   exact ⟨fS s b i, by rw [(wH s b i).1]; intro h; apply hi; have := congr_arg (dh s b) h; rwa [(wH s b _).1, (wH s b _).1] at this,
     by rw[(wH s b i).1,image_insert,image_singleton,ke,ke]⟩
 · rintro ⟨j,hj,rfl⟩
   exact ⟨_, ⟨dh s b j, fun h => hj (by rw [h, (wH s b j).2]), rfl⟩,
     by rw[image_insert,image_singleton,ke,ke,(wH s b j).2]⟩
noncomputable def dw (n r1 r2 r3:ℕ):Fin 10→ℝ
 | 0=>ba n r1 r2 r3 | 1=>yU n r1 r2 r3 | 2=>yV n r1 r2 r3 | 3=>v8 n r1 r2 r3
 | 4=>vK n r1 r2 r3 | 5=>v9 n r1 r2 r3 | 6=>yT n r1 r2 r3 | 7=>yx n r1 r2 r3
 | 8=>vi n r1 r2 r3 | 9=>yy n r1 r2 r3
def yh:Fin 10→ℕ | 0=>0 | 1=>1 | 2=>1 | 3=>2 | 4=>2 | 5=>2 | 6=>2 | _=>3
omit [Fintype V] in
lemma ym (φ:Fin 6 ↪ V) {f:vZ} (hf:f∈ P6L):(zt φ f.get).card=yh (bI f):=by
 have h1:=vU φ hf;have h2:=beq_iff_eq.mp (List.all_eq_true.mp dv f hf)
 have h3:(yW (bI f)).deg2=2*yh (bI f):=by generalize bI f=j;fin_cases j<;>decide
 omega
lemma bb (p0:PM V) (M:zB V 3) (hp0:zP M p0):∃ u0 u1 u2:V,(![u0,u1,u2]:Fin 3→ V)∈ zE p0 3∧M.val={{u0,p0.val u0},{u1,p0.val u1},{u2,p0.val u2}}:=by
 rcases card_eq_three.mp M.property.1 with ⟨e0,e1,e2,h3,h4,h5,h0⟩
 have h1:∀ e∈ M.val,∃ u:V,e={u,p0.val u}:=fun e he=>by
   rcases card_eq_two.mp (M.property.2.1 e he) with ⟨u,v,h6,rfl⟩
   exact ⟨u,by rw[(jg h6 p0).mp (hp0 _ he)]⟩
 rcases h1 e0 (h0.symm ▸ by simp) with ⟨u0,rfl⟩
 rcases h1 e1 (h0.symm ▸ by simp) with ⟨u1,rfl⟩
 rcases h1 e2 (h0.symm ▸ by simp) with ⟨u2,rfl⟩
 have h2:∀ a b:V,({a,p0.val a}:Finset V)∈ M.val→({b,p0.val b}:Finset V)∈ M.val →
     ({a,p0.val a}:Finset V)≠{b,p0.val b}→ a≠b∧a≠p0.val b:=fun a b ha hb hne=>by
   have hd:=M.property.2.2 ha hb hne;rw[Function.onFun,id_eq,disjoint_left] at hd
   exact ⟨fun h=>hd (mem_insert_self a _) (by rw[h];exact mem_insert_self _ _),fun h=>hd (mem_insert_self a _) (by rw[h];exact mem_insert_of_mem (mem_singleton_self _))⟩
 have d01:=h2 u0 u1 (h0.symm ▸ by simp) (h0.symm ▸ by simp) h3
 have d02:=h2 u0 u2 (h0.symm ▸ by simp) (h0.symm ▸ by simp) h4
 have d12:=h2 u1 u2 (h0.symm ▸ by simp) (h0.symm ▸ by simp) h5
 exact ⟨u0,u1,u2,(qy p0 u0 u1 u2).mpr ⟨d01.1,d01.2,d02.1,d02.2,d12.1,d12.2⟩,h0⟩
omit [Fintype V] in
lemma bc (φ:Fin 6 ↪ V):zt φ (yW 0).get = ∅∧zt φ (yW 1).get={{φ 0,φ 1}}∧zt φ (yW 2).get={{φ 0,φ 2}}∧zt φ (yW 3).get={{φ 0,φ 1},{φ 2,φ 3}}∧zt φ (yW 4).get={{φ 0,φ 1},{φ 2,φ 4}}∧zt φ (yW 5).get={{φ 0,φ 2},{φ 1,φ 3}}∧zt φ (yW 6).get={{φ 0,φ 2},{φ 3,φ 4}}∧zt φ (yW 7).get={{φ 0,φ 1},{φ 2,φ 3},{φ 4,φ 5}}∧zt φ (yW 8).get={{φ 0,φ 1},{φ 2,φ 4},{φ 3,φ 5}}∧zt φ (yW 9).get={{φ 0,φ 2},{φ 3,φ 4},{φ 5,φ 1}}:=
 ⟨by simpa using zG φ (yW 0).get [] (by decide) (by decide),
  by simpa using zG φ (yW 1).get [(0,1)] (by decide) (by decide),
  by simpa using zG φ (yW 2).get [(0,2)] (by decide) (by decide),
  by simpa using zG φ (yW 3).get [(0,1),(2,3)] (by decide) (by decide),
  by simpa using zG φ (yW 4).get [(0,1),(2,4)] (by decide) (by decide),
  by simpa using zG φ (yW 5).get [(0,2),(1,3)] (by decide) (by decide),
  by simpa using zG φ (yW 6).get [(0,2),(3,4)] (by decide) (by decide),
  by simpa using zG φ (yW 7).get [(0,1),(2,3),(4,5)] (by decide) (by decide),
  by simpa using zG φ (yW 8).get [(0,1),(2,4),(3,5)] (by decide) (by decide),
  by simpa using zG φ (yW 9).get [(0,2),(3,4),(5,1)] (by decide) (by decide)⟩
lemma dx (n r1 r2 r3:ℕ) (v:ℝ) (k:Fin 10→ℝ) (h0:∑ j:Fin 10,(xm 0 j:ℝ)*k j=v) (h1:∑ j:Fin 10,(xm 1 j:ℝ)*k j=v*((r1:ℝ)/(n:ℝ))) (h2:∑ j:Fin 10,(xm 2 j:ℝ)*k j=v*(((n-r1:ℕ):ℝ)/(4*(n.choose 2:ℝ)))) (h3:∑ j:Fin 10,(xm 3 j:ℝ)*k j=v*((r1.choose 2:ℝ)/(n.choose 2:ℝ))) (h4:∑ j:Fin 10,(xm 4 j:ℝ)*k j=v*(((r1*(n-r1):ℕ):ℝ)/(12*(n.choose 3:ℝ)))) (h5:∑ j:Fin 10,(xm 5 j:ℝ)*k j=v*((r2:ℝ)/(2*(n.choose 2:ℝ)))) (h6:∑ j:Fin 10,(xm 6 j:ℝ)*k j=v*(((n-r1-2*r2:ℕ):ℝ)/(24*(n.choose 3:ℝ)))) (h7:∑ j:Fin 10,(xm 7 j:ℝ)*k j=v*((r1.choose 3:ℝ)/(n.choose 3:ℝ))) (h8:∑ j:Fin 10,(xm 8 j:ℝ)*k j=v*(((r1*r2:ℕ):ℝ)/(6*(n.choose 3:ℝ)))) (h9:∑ j:Fin 10,(xm 9 j:ℝ)*k j=v*((r3:ℝ)/(8*(n.choose 3:ℝ)))):∀ j:Fin 10,k j=v*dw n r1 r2 r3 j:=by
 simp only[w9,xm,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,one_mul,add_zero,zero_add] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
 have hb:k 7=v*yx n r1 r2 r3:=by simp only[yx];linarith only [h7]
 have ha:k 8=v*vi n r1 r2 r3:=by simp only[vi];push_cast at h8;linarith only [h8]
 have hc:k 9=v*yy n r1 r2 r3:=by simp only[yy];linarith only [h9]
 have he:k 3=v*v8 n r1 r2 r3:=by simp only[v8];linarith only [h3,hb]
 have hd:k 4=v*vK n r1 r2 r3:=by simp only[vK];linarith only [h4,ha]
 have hf:k 5=v*v9 n r1 r2 r3:=by simp only[v9];linarith only [h5,ha]
 have hg:k 6=v*yT n r1 r2 r3:=by simp only[yT];linarith only [h6,hc]
 have hh:k 1=v*yU n r1 r2 r3:=by simp only[yU];linarith only [h1,he,hd,hb,ha]
 have hi:k 2=v*yV n r1 r2 r3:=by simp only[yV];linarith only [h2,hd,hf,hg,ha,hc]
 have hj:k 0=v*ba n r1 r2 r3:=by simp only[ba];linarith only [h0,hh,hi,he,hd,hf,hg,hb,ha,hc]
 intro j;fin_cases j<;>simpa [dw]
lemma wy {n:ℕ} (hcard:Fintype.card V=2*n) (hn:6≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (p0:PM V) {u0 u1 u2:V} (hu:(![u0,u1,u2]:Fin 3→ V)∈ zE p0 3) (φ:Fin 6 ↪ V) (hφ:∀ i,φ i=(![u0,p0.val u0,u1,p0.val u1,u2,p0.val u2]:Fin 6→ V) i):∀ f∈ P6L,kp μ p0 (univ.image φ) (zt φ f.get)=(zW n μ:ℝ)*dw n (μ.count 1) (μ.count 2) (μ.count 3) (bI f):=by
 classical
 have ⟨h01,h01p,_,_,_,_⟩:=(qy p0 u0 u1 u2).mp hu;let W:=univ.image φ
 have hp0_φ:∀ i:Fin 6,p0.val (φ i)=φ (dp.get i):=fun i=>by fin_cases i<;>simp[hφ,dp,vZ.get,zf]
 have h6:∀ x,p0.val x∈ W↔x∈ W:=by
   have h7:∀ x∈ W,p0.val x∈ W:=fun x hx=>by
     rcases mem_image.mp hx with ⟨i,_,rfl⟩;rw[hp0_φ];exact mem_image_of_mem _ (mem_univ _)
   exact fun x=>⟨fun h=>by rw[← zf p0 x];exact h7 _ h,h7 x⟩
 have h3:∀ f∈ P6L,kp μ p0 W (zt φ f.get)=kp μ p0 W (zt φ (yW (bI f)).get):=by
   intro f hf;rcases fp f hf with ⟨s,b,h8⟩;let π:=xY φ s b
   have hπp0:zq π p0=p0:=kv fun x=>by
     rw[pmCongr_apply_val];by_cases hx:x∈ W
     · rcases mem_image.mp hx with ⟨i,_,rfl⟩
       have h4:π.symm (φ i)=φ (dh s b i):=π.injective (by simp only[Equiv.apply_symm_apply,π,ke,(wH s b i).2])
       rw[h4,hp0_φ,ke,dW,(wH s b i).2,hp0_φ]
     · have h4 : π.symm x = x := π.injective (by simp only [Equiv.apply_symm_apply, π, xf φ s b hx])
       rw[h4,xf φ s b fun h=>hx ((h6 x).mp h)]
   have h1:=yF μ p0 W π hπp0 (wQ φ s b) (zt φ f.get);rw[wR φ s b f,h8] at h1;exact h1.symm
 let k:Fin 10→ℝ:=fun j=>kp μ p0 W (zt φ (yW j).get)
 have h0:zt φ (yW 0).get = ∅∧zt φ (yW 1).get={{u0,p0.val u0}} ∧
     zt φ (yW 2).get={{u0,u1}}∧zt φ (yW 3).get={{u0,p0.val u0},{u1,p0.val u1}} ∧
     zt φ (yW 4).get={{u0,p0.val u0},{u1,u2}}∧zt φ (yW 5).get={{u0,u1},{p0.val u0,p0.val u1}} ∧
     zt φ (yW 6).get={{u0,u1},{p0.val u1,u2}}∧zt φ (yW 7).get={{u0,p0.val u0},{u1,p0.val u1},{u2,p0.val u2}} ∧
     zt φ (yW 8).get={{u0,p0.val u0},{u1,u2},{p0.val u1,p0.val u2}}∧zt φ (yW 9).get={{u0,u1},{p0.val u1,u2},{p0.val u2,p0.val u0}}:=by
   simpa only [hφ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val] using bc φ
 have h2:∀ i:Fin 10,∑ j:Fin 10,(xm i j:ℝ)*k j=zD μ p0 (zt φ (yW i).get):=fun i=>by
   symm;rw[kk μ p0 W (xl φ (qz (di i))),xv φ]
   rw[vx _ _ _ (fun f=>(yW i).isSub f) (fun f hf=>(kZ φ (qz (yX.mp hf))).trans (vZ.isSub_iff _ _).symm),
     sum_image (fun f hf g hg heq=>yY φ (yX.mp (mem_filter.mp hf).1) (yX.mp (mem_filter.mp hg).1) heq),
     sum_congr rfl (fun f hf=>h3 f (yX.mp (mem_filter.mp hf).1)),
     ← sum_fiberwise_of_maps_to (t:=univ) (g:=bI) (fun _ _=>mem_univ _)]
   refine sum_congr rfl fun j _ => ?_
   rw[sum_congr rfl (fun f hf=>by rw[(mem_filter.mp hf).2]),sum_const,nsmul_eq_mul]
   exact congr_arg (fun c:ℕ=>(c:ℝ)*k j) ((yg _ _).trans (bn i j))
 have h9:∑ j:Fin 10,(xm 0 j:ℝ)*k j=(zW n μ:ℝ):=by
   rw[h2 0,h0.1];simp only[zD,empty_subset,and_true];exact_mod_cast zJ hcard μ p0
 have h5:=dx n (μ.count 1) (μ.count 2) (μ.count 3) (zW n μ:ℝ) k h9
   ((h2 1).trans ((congr_arg (zD μ p0) h0.2.1).trans (vJ hcard (by omega) hsum hpos p0 u0)))
   ((h2 2).trans ((congr_arg (zD μ p0) h0.2.2.1).trans (vd hcard (by omega) hsum hpos p0 h01 h01p)))
   ((h2 3).trans ((congr_arg (zD μ p0) h0.2.2.2.1).trans (wj hcard (by omega) hsum hpos p0 h01 h01p)))
   ((h2 4).trans ((congr_arg (zD μ p0) h0.2.2.2.2.1).trans (b6 hcard (by omega) hsum hpos p0 hu)))
   ((h2 5).trans ((congr_arg (zD μ p0) h0.2.2.2.2.2.1).trans (yf hcard (by omega) p0 h01 h01p)))
   ((h2 6).trans ((congr_arg (zD μ p0) h0.2.2.2.2.2.2.1).trans (cr hcard (by omega) hsum hpos p0 hu)))
   ((h2 7).trans ((congr_arg (zD μ p0) h0.2.2.2.2.2.2.2.1).trans (cs hcard (by omega) hsum hpos p0 hu)))
   ((h2 8).trans ((congr_arg (zD μ p0) h0.2.2.2.2.2.2.2.2.1).trans (b7 hcard (by omega) hsum hpos p0 hu)))
   ((h2 9).trans ((congr_arg (zD μ p0) h0.2.2.2.2.2.2.2.2.2).trans (ct hcard (by omega) p0 hu)))
 intro f hf;rw[h3 f hf];exact h5 (bI f)
lemma ca {n:ℕ} (hcard:Fintype.card V=2*n) (hn:6≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (M:zB V 3) {F:zB V 3} (hF:F∈ zn (M.val.biUnion id) 3):(∑ N∈(zz (M.val.biUnion id)).filter (fun N=>N⊆ F.val),(-1:ℝ)^(3-N.card)*vf (zO μ) M N)=if (M.val ∩ F.val).card=3 then (zW n μ:ℝ)*vz n (μ.count 1) (μ.count 2) (μ.count 3) else if (M.val ∩ F.val).card=1 then (zW n μ:ℝ)*x7 n (μ.count 1) (μ.count 2) (μ.count 3) else (zW n μ:ℝ)*vA n (μ.count 1) (μ.count 2) (μ.count 3):=by
 classical
 obtain ⟨p0,hd⟩:=vn hcard (by omega:2*3≤ n) M
 obtain ⟨u0,u1,u2,hu,h9⟩:=bb p0 M hd
 let φ:Fin 6 ↪ V:=gl p0 hu;let W:=univ.image φ
 have h2:M.val.biUnion id=W:=by
   rw[show M.val=univ.image fun i:Fin 3=>({![u0,u1,u2] i,p0.val (![u0,u1,u2] i)}:Finset V) by rw[h9];ext;simp[Fin.exists_fin_succ,eq_comm]]
   exact w8 p0 hu
 have he:=wy hcard hn hsum hpos p0 hu φ fun i=>by fin_cases i<;>rfl
 rw[h2] at hF ⊢
 rcases (vQ φ).2 ⟨F,hF⟩ with ⟨fi,hFeq⟩
 let f:=M6F fi;have hf:=xK fi;have hh:=vo hf
 have h3:F.val=zt φ f.get:=(congr_arg (fun z=>z.val.val) hFeq).symm
 have h7:M.val=zt φ dp.get:=by rw[h9];exact (bc φ).2.2.2.2.2.2.2.1.symm
 have h1:dp∈ M6L:=by decide
 have ha:2*(M.val ∩ F.val).card=f.inter2 dp:=by rw[h7,h3,inter_comm,vD φ hf h1]
 rw[xv φ,h3,vx P6S (fun g=>zt φ g.get) (·⊆ zt φ f.get) (fun g=>g.isSub f) (fun g _=>(kZ φ (qz hh)).trans (vZ.isSub_iff _ _).symm),
   sum_image (fun g1 hg1 g2 hg2 heq=>yY φ (yX.mp (mem_filter.mp hg1).1) (yX.mp (mem_filter.mp hg2).1) heq)]
 let d:=dw n (μ.count 1) (μ.count 2) (μ.count 3)
 have h8:∀ g∈ P6S.filter (fun g=>g.isSub f=true),
     (-1:ℝ)^(3-(zt φ g.get).card)*vf (zO μ) M (zt φ g.get) =
     (-1:ℝ)^(3-yh (bI g))*((zW n μ:ℝ)*d (bI g)*kq n (yh (bI g))):=fun g hg=>by
   have hb:=yX.mp (mem_filter.mp hg).1
   rw[vh hcard (by omega) μ M p0 hd (h2.symm ▸ xl φ (qz hb)),h2,he g hb,ym φ hb]
   simp only[kq,d,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,one_mul]
 have h4:∀ j:Fin 10,(∑ g∈(P6S.filter fun g=>g.isSub f=true).filter fun g=>bI g=j,
     (-1:ℝ)^(3-yh (bI g))*((zW n μ:ℝ)*d (bI g)*kq n (yh (bI g)))) =
     ((P6L.countP fun g=>g.isSub f && bI g == j):ℝ)*((-1:ℝ)^(3-yh j)*((zW n μ:ℝ)*d j*kq n (yh j))):=fun j=>by
   rw[sum_congr rfl (fun g hg=>by rw[(mem_filter.mp hg).2]),sum_const,nsmul_eq_mul];congr 1;exact congr_arg Nat.cast (yg (fun g=>g.isSub f) j)
 rw[sum_congr rfl h8,← sum_fiberwise_of_maps_to (t:=univ) (g:=bI) (fun _ _=>mem_univ _),sum_congr rfl fun j _=>h4 j]
 have h5:kq n 3=1:=by simp[kq]
 have h0:∀ j:Fin 10,(P6L.countP fun g=>g.isSub f && bI g == j) =
     (if f.inter2 dp=6 then ![1,3,0,3,0,0,0,1,0,0] j
      else if f.inter2 dp=2 then ![1,1,2,0,2,1,0,0,1,0] j
      else ![1,0,3,0,0,0,3,0,0,1] j):=fun j=>by
   simpa [beq_iff_eq] using beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp bo f hf) j (List.mem_finRange j))
 have h6:f.inter2 dp=6∨f.inter2 dp=2∨f.inter2 dp=0:=by
   simpa [Bool.or_eq_true,beq_iff_eq,or_assoc] using List.all_eq_true.mp (List.all_eq_true.mp wl f hf) dp h1
 rw[w9,← h3]
 rcases h6 with hc | hc | hc
 · rw [if_pos (by omega : (M.val ∩ F.val).card = 3)]
   simp only[h0,hc,↓reduceIte,yh,d,dw,h5,vz];dsimp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val];norm_num;ring
 · rw [if_neg (by omega : (M.val ∩ F.val).card ≠ 3), if_pos (by omega : (M.val ∩ F.val).card = 1)]
   simp only[h0,hc,(by decide:¬ (2=6)),↓reduceIte,yh,d,dw,h5,x7]
   dsimp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val];norm_num;ring
 · rw [if_neg (by omega : (M.val ∩ F.val).card ≠ 3), if_neg (by omega : (M.val ∩ F.val).card ≠ 1)]
   simp only[h0,hc,(by decide:¬ (0=6)),(by decide:¬ (0=2)),↓reduceIte,yh,d,dw,h5,vA]
   dsimp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val];norm_num;ring
lemma yG {α:Type*} [Fintype α] [DecidableEq α] (hcard:Fintype.card α=15) {A21 A3:Matrix α α ℝ} (hA21s:A21.transpose=A21) (hA3s:A3.transpose=A3) (hJ:(1:Matrix α α ℝ)+A21+A3=Matrix.of (fun _ _=>(1:ℝ))) (hsq:A21*A21=(6:ℝ)•(1:Matrix α α ℝ)+A21+(3:ℝ)•A3) (hr21:∀ i:α,∑ j:α,A21 i j=6) (hr3:∀ i:α,∑ j:α,A3 i j=8) (cI c21 c3:ℝ) (y:α→ℝ):let w300:=cI+6*c21+8*c3;let w210:=cI+c21-2*c3;let w111:=cI-3*c21+2*c3
   min w300 (min w210 w111)*zc y≤ zg (cI•1+c21•A21+c3•A3) y ∧
     zg (cI•1+c21•A21+c3•A3) y≤ max w300 (max w210 w111)*zc y:=by
 intro w300 w210 w111;let M:Matrix α α ℝ:=cI•1+c21•A21+c3•A3
 let yc:α→ℝ:=fun _=>(∑ i:α,y i)/15;let z:α→ℝ:=fun i=>y i-(∑ i:α,y i)/15
 have hy:y=yc+z:=by ext i;simp[yc,z]
 have h8:∑ i:α,z i=0:=by simp only[z,sum_sub_distrib,sum_const,card_univ,hcard,nsmul_eq_mul];ring
 have h9:dotProduct yc z=0:=by simp only[dotProduct,yc,← mul_sum,h8,mul_zero]
 have ha:M.transpose=M:=by simp only[M,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,hA21s,hA3s]
 have h2:∀ (c:ℝ) (B:Matrix α α ℝ) (v:α→ℝ),(c•B).mulVec v=c•B.mulVec v:=fun c B v=>by
   ext i;simp only[Matrix.mulVec,dotProduct,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_sum];exact sum_congr rfl fun _ _=>by ring
 have hb:M.mulVec yc=w300•yc:=by
   have h3:A21.mulVec yc=(6:ℝ)•yc:=by ext i;simp only[Matrix.mulVec,dotProduct,yc,Pi.smul_apply,smul_eq_mul,← sum_mul,hr21]
   have he:A3.mulVec yc=(8:ℝ)•yc:=by ext i;simp only[Matrix.mulVec,dotProduct,yc,Pi.smul_apply,smul_eq_mul,← sum_mul,hr3]
   ext i;simp only[M,Matrix.add_mulVec,h2,Matrix.one_mulVec,h3,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,w300];ring
 have hf:zg M yc=w300*zc yc:=by
   simp only[zg,hb,dotProduct,Pi.smul_apply,smul_eq_mul,zc,sq,mul_sum];exact sum_congr rfl fun _ _=>by ring
 have h4:zg M y=w300*zc yc+zg M z:=by
   rw[hy,kH ha yc z,hf,zC ha yc z,hb,dotProduct_smul,dotProduct_comm,h9,smul_eq_mul,mul_zero];ring
 have h1:A3.mulVec z = -z-A21.mulVec z:=by
   have h0:((1:Matrix α α ℝ)+A21+A3).mulVec z=0:=by rw[hJ];ext i;simp[Matrix.mulVec,dotProduct,h8]
   ext i;have hi:=congr_fun h0 i;simp only[Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply,Pi.zero_apply] at hi;simp only[Pi.sub_apply,Pi.neg_apply];linarith
 have h5:zg M z=(cI-c3)*zc z+(c21-c3)*zg A21 z:=by
   have h6:zg A3 z = -zc z-zg A21 z:=by
     simp only[zg,h1,dotProduct,Pi.sub_apply,Pi.neg_apply,mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib,zc,sq]
   have:zg M z=cI*zc z+c21*zg A21 z+c3*zg A3 z:=by
     simp only[zg,M,Matrix.add_mulVec,h2,Matrix.one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,zv]
   rw[this,h6];ring
 have hc:zc (A21.mulVec z)=3*zc z-2*zg A21 z:=by
   have h7:A21.mulVec (A21.mulVec z)=(3:ℝ)•z-(2:ℝ)•A21.mulVec z:=by
     rw[Matrix.mulVec_mulVec,hsq];simp only[Matrix.add_mulVec,h2,Matrix.one_mulVec,h1];ext i;simp only[Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul];ring
   rw[zv,zC hA21s (A21.mulVec z) z,dotProduct_comm,
       h7,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,← zv,dotProduct_comm (A21.mulVec z) z];rfl
 have hd:∀ a:ℝ,zc (A21.mulVec z+a•z)=zc (A21.mulVec z)+2*a*zg A21 z+a^2*zc z:=fun a=>by
   simp only[zc,zg,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
   simp_rw [show ∀ i : α, (A21.mulVec z i + a * z i) ^ 2 = A21.mulVec z i ^ 2 + 2 * a * (z i * A21.mulVec z i) + a ^ 2 * z i ^ 2 from fun _ => by ring,
     sum_add_distrib,← mul_sum]
 set t1:ℝ:=(zc z-zg A21 z)/4;set t2:ℝ:=(zg A21 z+3*zc z)/4
 have hj:0≤ t1:=by have:=zu (A21.mulVec z+(-1:ℝ)•z);rw[hd (-1)] at this;simp only[t1];linarith
 have hk:0≤ t2:=by have:=zu (A21.mulVec z+(3:ℝ)•z);rw[hd 3] at this;simp only[t2];linarith
 have hl:=zu yc
 have hg:zc y=zc yc+t2+t1:=by rw[hy,zZ h9];simp only[t1,t2];ring
 have hh:zg M y=w300*zc yc+w210*t2+w111*t1:=by rw[h4,h5];simp only[w210,w111,t1,t2];ring
 rw[hg,hh]
 exact ⟨by have := min_le_left w300 (min w210 w111); have := le_trans (min_le_right w300 _) (min_le_left w210 w111)
           have:=le_trans (min_le_right w300 _) (min_le_right w210 w111);nlinarith,
        by have := le_max_left w300 (max w210 w111); have := le_trans (le_max_left w210 w111) (le_max_right w300 _)
           have:=le_trans (le_max_right w210 w111) (le_max_right w300 _);nlinarith⟩
lemma wn (f g:Fin 15):(M6F f).inter2 (M6F g)=6∨(M6F f).inter2 (M6F g)=2∨(M6F f).inter2 (M6F g)=0:=by simpa [Bool.or_eq_true,beq_iff_eq,or_assoc] using List.all_eq_true.mp (List.all_eq_true.mp wl (M6F f) (xK f)) (M6F g) (xK g)
lemma y0 (f g:Fin 15):(M6F f).inter2 (M6F g)=6↔f=g:=by
 have h1:=beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp bK (M6F f) (xK f)) (M6F g) (xK g))
 exact ⟨fun h=>b9 (beq_iff_eq.mp (h1.symm.trans (beq_iff_eq.mpr h))),fun h=>by subst h;exact beq_iff_eq.mp (h1.trans (beq_iff_eq.mpr rfl))⟩
lemma cb (cI c21 c3:ℝ) (y:Fin 15→ℝ):let A21:Matrix (Fin 15) (Fin 15) ℝ:=Matrix.of fun f g=>if (M6F f).inter2 (M6F g)=2 then 1 else 0
   let A3:Matrix (Fin 15) (Fin 15) ℝ:=Matrix.of fun f g=>if (M6F f).inter2 (M6F g)=0 then 1 else 0
   let w300:=cI+6*c21+8*c3;let w210:=cI+c21-2*c3;let w111:=cI-3*c21+2*c3
   min w300 (min w210 w111)*zc y≤ zg (cI•(1:Matrix (Fin 15) (Fin 15) ℝ)+c21•A21+c3•A3) y ∧
     zg (cI•(1:Matrix (Fin 15) (Fin 15) ℝ)+c21•A21+c3•A3) y≤ max w300 (max w210 w111)*zc y:=by
 intro A21 A3
 have h2:∀ f g:Fin 15,(M6F f).inter2 (M6F g)=(M6F g).inter2 (M6F f):=fun f g =>
   beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp cw (M6F f) (xK f)) (M6F g) (xK g))
 have h1:=wn;have h0:=y0
 refine yG (Fintype.card_fin 15)
   (by ext f g;simp only[Matrix.transpose_apply,A21,Matrix.of_apply,h2 f g])
   (by ext f g;simp only[Matrix.transpose_apply,A3,Matrix.of_apply,h2 f g]) ?_ ?_ ?_ ?_ cI c21 c3 y
 · ext f g;simp only[Matrix.add_apply,Matrix.one_apply,A21,A3,Matrix.of_apply]
   rcases h1 f g with hc | hc | hc
   · rw[if_pos ((h0 f g).mp hc),hc];norm_num
   · rw[if_neg (fun h=>by rw[(h0 f g).mpr h] at hc;omega),hc];norm_num
   · rw[if_neg (fun h=>by rw[(h0 f g).mpr h] at hc;omega),hc];norm_num
 · ext f g
   simp only[Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,A21,A3,Matrix.of_apply]
   have h3:(∑ h:Fin 15,(if (M6F f).inter2 (M6F h)=2 then (1:ℝ) else 0)*(if (M6F h).inter2 (M6F g)=2 then 1 else 0)) =
       ((M6L.countP fun h=>(M6F f).inter2 h == 2 && (M6F g).inter2 h == 2):ℝ):=by
     rw[← bp,← sum_boole];exact sum_congr rfl fun h _=>by rw[h2 h g];simp only[Bool.and_eq_true,beq_iff_eq];split_ifs<;>simp_all
   rw[h3,beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp gR (M6F f) (xK f)) (M6F g) (xK g))]
   rcases h1 f g with hc | hc | hc
   · have:=(h0 f g).mp hc;subst this;simp[hc]
   · have h4 : f ≠ g := fun h => by rw [(h0 f g).mpr h] at hc; omega
     simp[h4,show M6F f≠M6F g from fun h=>h4 (b9 h),hc]
   · have h4 : f ≠ g := fun h => by rw [(h0 f g).mpr h] at hc; omega
     simp[h4,show M6F f≠M6F g from fun h=>h4 (b9 h),hc]
 · intro f;simp only[A21,Matrix.of_apply,sum_boole]
   simpa [beq_iff_eq,beq_iff_eq.mp (List.all_eq_true.mp fo (M6F f) (xK f))] using congr_arg (Nat.cast (R:=ℝ)) (bp fun g=>(M6F f).inter2 g == 2)
 · intro f;simp only[A3,Matrix.of_apply,sum_boole]
   simpa [beq_iff_eq,beq_iff_eq.mp (List.all_eq_true.mp fU (M6F f) (xK f))] using congr_arg (Nat.cast (R:=ℝ)) (bp fun g=>(M6F f).inter2 g == 0)
lemma wz {n:ℕ} (hcard:Fintype.card V=2*n) (hn:6≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) {x:PM V→ℝ} (hx3:x∈ qw 3) (hx2:x∈ zm 2):(zW n μ:ℝ)*min (jq n (μ.count 1) (μ.count 2) (μ.count 3)) (min (jz n (μ.count 1) (μ.count 2) (μ.count 3)) (jM n (μ.count 1) (μ.count 2) (μ.count 3)))*zc x≤ zg (zO μ) x∧zg (zO μ) x≤(zW n μ:ℝ)*max (jq n (μ.count 1) (μ.count 2) (μ.count 3)) (max (jz n (μ.count 1) (μ.count 2) (μ.count 3)) (jM n (μ.count 1) (μ.count 2) (μ.count 3)))*zc x:=by
 classical
 let r1:=μ.count 1;let r2:=μ.count 2;let r3:=μ.count 3;let cI:=(zW n μ:ℝ)*vz n r1 r2 r3;let c21:=(zW n μ:ℝ)*x7 n r1 r2 r3;let c3:=(zW n μ:ℝ)*vA n r1 r2 r3
 let L:Matrix (zB V 3) (zB V 3) ℝ:=
   fun M F=>if M.val.biUnion id=F.val.biUnion id then
     (if (M.val ∩ F.val).card=3 then cI else if (M.val ∩ F.val).card=1 then c21 else c3) else 0
 let w300:=cI+6*c21+8*c3;let w210:=cI+c21-2*c3;let w111:=cI-3*c21+2*c3
 have ⟨hlo, hhi⟩ := yv hcard (by omega) (by omega) μ L (fun _ _ hne => if_neg hne)
   (fun M F hF=>by rw[ca hcard hn hsum hpos M hF];simp only[L,if_pos (z7 (zM M) hF).symm,cI,c21,c3,r1,r2,r3])
   (min w300 (min w210 w111)) (max w300 (max w210 w111)) (fun W hWmem y => ?_) hx3 hx2
 · have hv:(0:ℝ)≤(zW n μ:ℝ):=Nat.cast_nonneg _
   have h1:w300=(zW n μ:ℝ)*jq n r1 r2 r3:=by simp only[w300,cI,c21,c3,jq];ring
   have h2:w210=(zW n μ:ℝ)*jz n r1 r2 r3:=by simp only[w210,cI,c21,c3,jz];ring
   have h3:w111=(zW n μ:ℝ)*jM n r1 r2 r3:=by simp only[w111,cI,c21,c3,jM];ring
   rw[h1,h2,h3,← mul_min_of_nonneg _ _ hv,← mul_min_of_nonneg _ _ hv] at hlo;rw[h1,h2,h3,← mul_max_of_nonneg _ _ hv,← mul_max_of_nonneg _ _ hv] at hhi;exact ⟨hlo,hhi⟩
 · have h0:W.card=6:=(mem_powersetCard.mp hWmem).2
   obtain ⟨φ,h5⟩:=yu h0
   rw[← h5]
   let eM:Fin 15≃{F:zB V 3 // F∈ zn (univ.image φ) 3}:=
     Equiv.ofBijective (fun f=>⟨wP φ f,wm φ f⟩) (vQ φ)
   have ha:=cb cI c21 c3 (fun f:Fin 15=>y (eM f).val);dsimp only at ha
   have h7:zc (fun f:Fin 15=>y (eM f).val)=∑ F∈ zn (univ.image φ) 3,y F^2:=by
     rw[← sum_coe_sort (zn (univ.image φ) 3) (fun F=>y F^2)];exact Fintype.sum_equiv eM _ _ fun _=>rfl
   have h8:zg (cI•(1:Matrix (Fin 15) (Fin 15) ℝ)+c21•Matrix.of (fun f g:Fin 15=>if (M6F f).inter2 (M6F g)=2 then (1:ℝ) else 0) +
       c3•Matrix.of (fun f g:Fin 15=>if (M6F f).inter2 (M6F g)=0 then (1:ℝ) else 0)) (fun f:Fin 15=>y (eM f).val) =
       ∑ M∈ zn (univ.image φ) 3,y M*∑ F∈ zn (univ.image φ) 3,L M F*y F:=by
     simp only[zg,dotProduct,Matrix.mulVec]
     rw[← sum_coe_sort (zn (univ.image φ) 3) (fun M=>y M*∑ F∈ zn (univ.image φ) 3,L M F*y F)]
     refine Fintype.sum_equiv eM _ _ fun f=>congr_arg _ ?_
     rw[← sum_coe_sort (zn (univ.image φ) 3) (fun F=>L (eM f).val F*y F)]
     refine Fintype.sum_equiv eM _ _ fun g=>congr_arg (·*_) ?_
     have hb:(univ.image φ).card=6:=by rw[h5,h0]
     have hf:=xK f;have hg:=xK g;have h9:2*((eM f).val.val ∩ (eM g).val.val).card=(M6F f).inter2 (M6F g):=vD φ hf hg;have h6:=wn f g;have h4:=y0 f g
     simp only[Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,L,
       z7 hb (eM f).property,z7 hb (eM g).property,↓reduceIte,Matrix.of_apply]
     rcases h6 with hc | hc | hc
     · rw[if_pos (h4.mp hc),hc,show ((eM f).val.val ∩ (eM g).val.val).card=3 by omega];norm_num
     · rw[if_neg (fun h=>by rw[h4.mpr h] at hc;omega),hc,show ((eM f).val.val ∩ (eM g).val.val).card=1 by omega];norm_num
     · rw[if_neg (fun h=>by rw[h4.mpr h] at hc;omega),hc,show ((eM f).val.val ∩ (eM g).val.val).card=0 by omega];norm_num
   rwa [h7,h8] at ha
lemma y3 {n k:ℕ} (hcard:Fintype.card V=2*n) (hk:k+1≤ n) {μ:Multiset ℕ} {x:PM V→ℝ} (hx:x∈ qw (k+1)) (hx0:x∈ zm 0):∃ y z:PM V→ℝ,y∈ qw k∧y∈ zm 0∧z∈ qw (k+1)∧z∈ zm k∧zg (zO μ) x=zg (zO μ) y+zg (zO μ) z∧zc x=zc y+zc z:=by
 obtain ⟨y,hy,z,hz,h0⟩:=kf (qw (V:=V) k) x
 have h1:z∈ zm k:=(qD k z).mpr hz
 have h2:z∈ qw (k+1):=(show z=x-y by rw[h0];ext p;simp) ▸ Submodule.sub_mem _ hx (wt hcard (by omega) hy)
 have h3:y∈ zm 0:=(show y=x-z by rw[h0];ext p;simp) ▸ Submodule.sub_mem _ hx0 (qM hcard (Nat.zero_le k) (by omega) h1)
 exact ⟨y,z,hy,h3,h2,h1,
   by rw[h0];exact kE (qg μ) (qw k) (zF hcard (by omega) (kg μ)) hy hz,
   by rw[h0];exact zZ (by rw[dotProduct_comm];exact hz y hy)⟩
lemma kV {n:ℕ} (hcard:Fintype.card V=2*n) (hn:4≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) {lo hi:ℝ} (h1:lo≤ zU n (μ.count 1)∧zU n (μ.count 1)≤ hi) (h20:lo≤ z3 n (μ.count 1) (μ.count 2)∧z3 n (μ.count 1) (μ.count 2)≤ hi) (h11:lo≤ z4 n (μ.count 1) (μ.count 2)∧z4 n (μ.count 1) (μ.count 2)≤ hi) {x:PM V→ℝ} (hx2:x∈ qw 2) (hx0:x∈ zm 0):(zW n μ:ℝ)*lo*zc x≤ zg (zO μ) x∧zg (zO μ) x≤(zW n μ:ℝ)*hi*zc x:=by
 obtain ⟨y,z,hy,h2,hz,h3,hq,hn'⟩:=y3 hcard (by omega) hx2 hx0
 have h0:=vY hcard (by omega) hsum hpos hy h2
 have ⟨hs2l,hs2h⟩:=va hcard hn hsum hpos hz h3;have hv:(0:ℝ)≤(zW n μ:ℝ):=Nat.cast_nonneg _;have hm:=le_min h20.1 h11.1;have hM:=max_le h20.2 h11.2;rw[hq,hn',h0]
 exact ⟨by nlinarith [mul_nonneg hv (zu y), mul_nonneg hv (zu z)],
        by nlinarith [mul_nonneg hv (zu y),mul_nonneg hv (zu z)]⟩
lemma qZ {n:ℕ} (hcard:Fintype.card V=2*n) (hn:6≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) {lo hi:ℝ} (h1:lo≤ zU n (μ.count 1)∧zU n (μ.count 1)≤ hi) (h20:lo≤ z3 n (μ.count 1) (μ.count 2)∧z3 n (μ.count 1) (μ.count 2)≤ hi) (h11:lo≤ z4 n (μ.count 1) (μ.count 2)∧z4 n (μ.count 1) (μ.count 2)≤ hi) (h300:lo≤ jq n (μ.count 1) (μ.count 2) (μ.count 3)∧jq n (μ.count 1) (μ.count 2) (μ.count 3)≤ hi) (h210:lo≤ jz n (μ.count 1) (μ.count 2) (μ.count 3)∧jz n (μ.count 1) (μ.count 2) (μ.count 3)≤ hi) (h111:lo≤ jM n (μ.count 1) (μ.count 2) (μ.count 3)∧jM n (μ.count 1) (μ.count 2) (μ.count 3)≤ hi) {x:PM V→ℝ} (hx3:x∈ qw 3) (hx0:x∈ zm 0):(zW n μ:ℝ)*lo*zc x≤ zg (zO μ) x∧zg (zO μ) x≤(zW n μ:ℝ)*hi*zc x:=by
 obtain ⟨y,z,hy,h0,hz,h2,hq,hn'⟩:=y3 hcard (by omega) hx3 hx0
 have ⟨hyl,hyh⟩:=kV hcard (by omega) hsum hpos h1 h20 h11 hy h0
 have ⟨hzl,hzh⟩:=wz hcard hn hsum hpos hz h2;have hm:=le_min h300.1 (le_min h210.1 h111.1);have hM:=max_le h300.2 (max_le h210.2 h111.2);rw[hq,hn']
 exact ⟨by nlinarith [mul_nonneg (Nat.cast_nonneg (zW n μ) : (0 : ℝ) ≤ _) (zu z)],
        by nlinarith [mul_nonneg (Nat.cast_nonneg (zW n μ):(0:ℝ)≤ _) (zu z)]⟩
lemma yi (k:ℕ):(k.choose 2:ℝ)=(k:ℝ)*((k:ℝ)-1)/2:=by
 cases k with
 | zero=>simp
 | succ m =>
   have h:2*(m+1).choose 2=(m+1)*m:=by
     have:=Nat.descFactorial_eq_factorial_mul_choose (m+1) 2;simp only[Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial,mul_one,Nat.sub_zero,Nat.add_sub_cancel] at this;linarith
   have hR:(2:ℝ)*((m+1).choose 2:ℝ)=((m+1:ℕ):ℝ)*(m:ℝ):=by exact_mod_cast h
   push_cast at hR ⊢;linarith
lemma yH (k:ℕ):(k.choose 3:ℝ)=(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)/6:=by
 rcases k with _ | _ | r
 · simp
 · simp[Nat.choose]
 · have h:6*(r+2).choose 3=(r+2)*(r+1)*r:=by
     have:=Nat.descFactorial_eq_factorial_mul_choose (r+2) 3
     simp only[Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial,mul_one,Nat.sub_zero,show r+2-1=r+1 by omega,show r+2-2=r by omega] at this;linarith
   have hR:(6:ℝ)*((r+2).choose 3:ℝ)=((r+2:ℕ):ℝ)*((r+1:ℕ):ℝ)*(r:ℝ):=by exact_mod_cast h
   push_cast at hR ⊢;linarith
lemma dN (k:ℕ):(k.descFactorial 1:ℝ)=(k:ℝ):=by simp
lemma dO (k:ℕ) (hk:1≤ k):(k.descFactorial 2:ℝ)=(k:ℝ)*((k:ℝ)-1):=by rw[Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,Nat.cast_sub hk];push_cast;ring
lemma dP (k:ℕ) (hk:2≤ k):(k.descFactorial 3:ℝ)=(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2):=by rw[Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk,Nat.cast_sub (by omega:1≤ k)];push_cast;ring
lemma kB {n r1 r2:ℕ} (hn:4≤ n) (hr1:r1≤ n):let m:ℝ:=(n:ℝ);let a:ℝ:=(r1:ℝ);let b:ℝ:=(r2:ℝ)
   z3 n r1 r2=(4*m^2*a^2-8*m^2*a+8*m^2*b-m^2-16*m*a^2+30*m*a-32*m*b+3*m+15*a^2-27*a+30*b)/(4*m*(m-3)*(m-2)*(m-1)) ∧
   z4 n r1 r2=(2*m*a^2-4*m*a-2*m*b+m-2*a^2+3*a+2*b)/(2*m*(m-2)*(m-1)):=by
 have hm:(4:ℝ)≤(n:ℝ):=by exact_mod_cast hn
 have:(n:ℝ)≠0:=by linarith
 have:(n:ℝ)-1≠0:=by linarith
 have:(n:ℝ)-2≠0:=by linarith
 have:(n:ℝ)-3≠0:=by linarith
 constructor<;>(simp only[z3,z4,xu,xk,yi,Nat.cast_sub hr1];field_simp;ring)
lemma lJ {n:ℝ} (h:6≤ n):0 < n∧0 < n-1∧0 < n-2∧0 < n-3∧0 < n-4∧0 < n-5:=by refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
lemma ne6 {n:ℝ} (h:6≤ n):n≠0∧n-1≠0∧n-2≠0∧n-3≠0∧n-4≠0∧n-5≠0∧n-3-1≠0∧n-3-2≠0:=by refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
lemma yj {m r2 r3:ℕ} (hm:6≤ m) (hr2:2*r2≤ m):let n:ℝ:=(m:ℝ);let b:ℝ:=(r2:ℝ);let c:ℝ:=(r3:ℝ)
   jq m 0 r2 r3=(-3*n*(n-5)*(n-4)-3*(n-4)*(2*n-7)*(2*n-5)*(2*b)+2*(2*n-9)*(2*n-7)*(2*n-5)*(3*c))/(8*n*(n-5)*(n-4)*(n-3)*(n-2)*(n-1)) ∧
   jz m 0 r2 r3=(n*(n-4)-(n-4)*(n-1)*(2*b)-(n-2)*(2*n-7)*(3*c))/(4*n*(n-4)*(n-3)*(n-2)*(n-1)) ∧
   jM m 0 r2 r3=(-3*n+3*(n-1)*(2*b)+(2*n-3)*(3*c))/(4*n*(n-3)*(n-2)*(n-1)):=by
 have ⟨_,_,_,_,_,_,_,_⟩:=ne6 (by exact_mod_cast hm:(6:ℝ)≤(m:ℝ))
 refine ⟨?_,?_,?_⟩ <;>
   (simp only[jq,jz,jM,vz,x7,vA,kq,
     ba,yU,yV,v8,vK,v9,yT,yx,vi,yy,
     Nat.sub_zero,Nat.zero_mul,Nat.cast_zero,yi,yH,
     dN (m-3),dO (m-3) (by omega),dP (m-3) (by omega),
     Nat.cast_sub hr2,Nat.cast_sub (by omega:3≤ m),Nat.cast_mul,Nat.cast_ofNat];push_cast;field_simp;ring)
lemma bd {s:ℕ} (hs:2≤ s):let n:ℝ:=((2*s+2:ℕ):ℝ)
   z3 (2*s+2) 2 s=(4*n^2-17*n+12)/(4*n*(n-3)*(n-1)) ∧
   z4 (2*s+2) 2 s = -(n-2)/(2*n*(n-1)) ∧
   jq (2*s+2) 2 s 0=3*(12*n^2-93*n+170)/(8*n*(n-5)*(n-3)*(n-1)) ∧
   jz (2*s+2) 2 s 0=3*(n-4)/(4*n*(n-3)*(n-1)) ∧
   jM (2*s+2) 2 s 0 = -3*(3*n-4)/(4*n*(n-3)*(n-1)):=by
 intro n
 have ⟨_,_,_,_,_,_,_,_⟩:=ne6 (by simp only[n];exact_mod_cast (by omega:6≤2*s+2):(6:ℝ)≤ n)
 have h2:(2*s+2)-2=2*s:=by omega
 have h0:(s:ℝ)=(n-2)/2:=by simp only[n];push_cast;ring
 have h1:((2*s+2:ℕ):ℝ)=n:=rfl
 have ⟨hw20,hw11⟩:=kB (n:=2*s+2) (r1:=2) (r2:=s) (by omega) (by omega)
 refine ⟨by rw [hw20, h1]; push_cast; rw [h0]; field_simp; ring,
         by rw[hw11,h1];push_cast;rw[h0];field_simp;ring,?_,?_,?_⟩ <;>
   (simp only[jq,jz,jM,vz,x7,vA,kq,
     ba,yU,yV,v8,vK,v9,yT,yx,vi,yy,
     h2,Nat.sub_self,yi,yH,
     dN (2*s+2-3),dO (2*s+2-3) (by omega),dP (2*s+2-3) (by omega),
     Nat.cast_sub (by omega:3≤2*s+2)];rw[h1];push_cast;rw[h0];field_simp;ring)
lemma vq {ν:Multiset ℕ} (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0) {t:ℕ} (ht:t∈ ν):2≤ t:=by
 have:=hpos t ht;have:t≠1:=fun h=>by have:=Multiset.count_pos.mpr (h ▸ ht);omega
 omega
lemma y4 (ν:Multiset ℕ) (k:ℕ):ν.filter (·=k)=Multiset.replicate (ν.count k) k:=
 Multiset.eq_replicate.mpr ⟨by rw[Multiset.count_eq_card_filter_eq];congr 1;exact Multiset.filter_congr fun _ _=>eq_comm,fun _ hb=>(Multiset.mem_filter.mp hb).2⟩
lemma kG {ν:Multiset ℕ} (k:ℕ):ν.sum=k*ν.count k+(ν.filter (·≠k)).sum:=by
 have h:=congr_arg Multiset.sum (Multiset.filter_add_not (·=k) ν).symm
 rw[Multiset.sum_add,y4,Multiset.sum_replicate,smul_eq_mul,mul_comm] at h;exact h
lemma xG {ν:Multiset ℕ} (hpos:∀ t∈ ν,0 < t) (k:ℕ) (h0:(ν.filter (·≠k)).sum=0):ν=Multiset.replicate (ν.count k) k:=by
 have h1:ν.filter (·≠k)=0:=by
   by_contra hne;rcases Multiset.exists_mem_of_ne_zero hne with ⟨t,ht⟩
   have:=hpos t (Multiset.mem_filter.mp ht).1;have:=Multiset.le_sum_of_mem ht;omega
 have h:=(Multiset.filter_add_not (·=k) ν).symm;rw[y4,h1,add_zero] at h;exact h
lemma xA {s:Multiset ℕ} (h:0 < s.sum):∃ t∈ s,t≤ s.sum:=by
 rcases Multiset.exists_mem_of_ne_zero (fun h0:s=0=>by rw[h0] at h;simp at h) with ⟨t,ht⟩
 exact ⟨t,ht,Multiset.le_sum_of_mem ht⟩
lemma cd {ν:Multiset ℕ} (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0) {k:ℕ} (hs:(ν.filter (·≠k)).sum=1∨(k=2∧(ν.filter (·≠k)).sum=2)∨(k=3∧(ν.filter (·≠k)).sum=3)):False:=by
 rcases xA (by rcases hs with h | ⟨_,h⟩ | ⟨_,h⟩<;>omega:0 < (ν.filter (·≠k)).sum) with ⟨t,ht,htle⟩
 have h0:=vq hpos hr1 (Multiset.mem_filter.mp ht).1;have h5:=(Multiset.mem_filter.mp ht).2
 rcases hs with h1 | ⟨rfl,h2⟩ | ⟨rfl,h3⟩
 · omega
 · omega
 · have h0' : t = 2 := by omega
   have h4:((ν.filter (·≠3)).erase 2).sum=1:=by
     have:=congr_arg Multiset.sum (Multiset.cons_erase (h0' ▸ ht));rw[Multiset.sum_cons,h3] at this;omega
   rcases xA (by omega:0 < ((ν.filter (·≠3)).erase 2).sum) with ⟨s,hs',hsle⟩
   have:=vq hpos hr1 (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hs')).1;omega
lemma wA {n:ℕ} (hcard:Fintype.card V=2*n) (hn:4≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (hr1:μ.count 1=2) {x:PM V→ℝ} (hx2:x∈ qw 2) (hx1:x∈ zm 1):zg (zO μ) x≤(zW n μ:ℝ)*zU n 2*zc x:=by
 have h5:2+2*(μ.count 2:ℝ)≤(n:ℝ):=by exact_mod_cast (by have:=x5 μ;omega:2+2*μ.count 2≤ n)
 have h6:(0:ℝ)≤(μ.count 2:ℝ):=Nat.cast_nonneg _;have h7:(4:ℝ)≤(n:ℝ):=by exact_mod_cast hn
 set m:ℝ:=(n:ℝ);set r2:ℝ:=(μ.count 2:ℝ);set t:ℝ:=m-4
 have ht:0≤ t:=by linarith
 have hm:m=t+4:=by linarith
 have h1:0 < m-1:=by linarith
 have h2:0 < m-2:=by linarith
 have h3:0 < m-3:=by linarith
 have ⟨hw20_eq,hw11_eq⟩:=kB (n:=n) (r1:=2) (r2:=μ.count 2) hn (by omega)
 have h0:z3 n (μ.count 1) (μ.count 2)≤ zU n 2:=by
   rw[hr1,hw20_eq];simp only[zU,Nat.cast_ofNat];rw[div_le_div_iff₀ (by positivity) (by positivity)]
   have hc:0≤8*m^2-32*m+30:=by rw[hm];ring_nf;positivity
   have hd:0≤4*m^3-18*m^2+20*m:=by rw[hm];ring_nf;positivity
   nlinarith [mul_le_mul_of_nonneg_left (show 2*r2≤ m-2 by linarith) hc,show 0≤2*m*(m-1) by positivity]
 have h4:z4 n (μ.count 1) (μ.count 2)≤ zU n 2:=by
   rw[hr1,hw11_eq];simp only[zU,Nat.cast_ofNat];rw[div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith [mul_nonneg h1.le h6,mul_nonneg h2.le h1.le]
 exact le_trans (va hcard hn hsum hpos hx2 hx1).2
   (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le h0 h4) (Nat.cast_nonneg _)) (zu x))
lemma x8 {n a d l u:ℝ} (hn:0 < n) (hd:0 < d) (hl:l≤ a) (hu:a≤ u) (hlo:0≤ l*(100*n)+105*d) (hhi:0≤105*d-u*(100*n)) : -(105/(100*n))≤ a/d∧a/d≤105/(100*n):=by
 have h0:(0:ℝ) < 100*n:=by positivity
 exact ⟨by rw [show -(105 / (100 * n)) = -(105 : ℝ) / (100 * n) by ring, div_le_div_iff₀ h0 hd]; nlinarith,
        by rw[div_le_div_iff₀ hd h0];nlinarith⟩
lemma cx {m r2:ℕ} (hm:7≤ m) (h2:2*r2+3≤ m):let B:ℝ:=105/(100*(m:ℝ))
   (-B≤ zU m 0∧zU m 0≤ B)∧(-B≤ z3 m 0 r2∧z3 m 0 r2≤ B) ∧
   (-B≤ z4 m 0 r2∧z4 m 0 r2≤ B):=by
 intro B
 have h5:(7:ℝ)≤(m:ℝ):=by exact_mod_cast hm
 have h6:2*(r2:ℝ)+3≤(m:ℝ):=by exact_mod_cast h2
 have h7:(0:ℝ)≤(r2:ℝ):=Nat.cast_nonneg _
 have ⟨hw20,hw11⟩:=kB (n:=m) (r1:=0) (r2:=r2) (by omega) (by omega)
 set n:ℝ:=(m:ℝ);set b:ℝ:=(r2:ℝ);set t:ℝ:=n-7
 have ht:0≤ t:=by linarith
 have h3:n=t+7:=by linarith
 have h4:(m:ℝ)=t+7:=h3
 have ⟨h0,h1,h2p,h3p,_,_⟩:=lJ (by linarith:(6:ℝ)≤ n)
 refine ⟨?_,?_,?_⟩
 · rw [show zU m 0 = -1 / (2 * (n - 1)) by simp only [zU, n, Nat.cast_zero, mul_zero, zero_sub]; field_simp]
   exact x8 h0 (by positivity) le_rfl le_rfl (by rw[h3,h4];ring_nf;positivity) (by rw[h3,h4];ring_nf;positivity)
 · rw[hw20];push_cast
   rw[show 4*n^2*0^2-8*n^2*0+8*n^2*b-n^2-16*n*0^2+30*n*0-32*n*b+3*n+15*0^2-27*0+30*b = -n*(n-3)+(2*n-5)*(2*n-3)*(2*b) by ring]
   have h8:0≤(2*n-5)*(2*n-3):=by nlinarith
   exact x8 h0 (by positivity) (show -n*(n-3) ≤ _ by nlinarith) (show _ ≤ -n*(n-3) + (2*n-5)*(2*n-3)*(n-3) by nlinarith)
     (by rw[h3,h4];ring_nf;positivity) (by rw[h3,h4];ring_nf;positivity)
 · rw[hw11];push_cast
   rw[show 2*n*0^2-4*n*0-2*n*b+n-2*0^2+3*0+2*b=n-(n-1)*(2*b) by ring]
   exact x8 h0 (by positivity) (show n - (n-1)*(n-3) ≤ _ by nlinarith) (show _ ≤ n by nlinarith)
     (by rw[h3,h4];ring_nf;positivity) (by rw[h3,h4];ring_nf;positivity)
lemma ce {m r2 r3:ℕ} (hm:7≤ m) (h2:2*r2+3≤ m) (h23:2*r2+3*r3≤ m):let B:ℝ:=105/(100*(m:ℝ))
   (-B≤ jq m 0 r2 r3∧jq m 0 r2 r3≤ B) ∧
   (-B≤ jz m 0 r2 r3∧jz m 0 r2 r3≤ B)∧(-B≤ jM m 0 r2 r3∧jM m 0 r2 r3≤ B):=by
 intro B
 have h9:(7:ℝ)≤(m:ℝ):=by exact_mod_cast hm
 have ha:2*(r2:ℝ)+3≤(m:ℝ):=by exact_mod_cast h2
 have h7:2*(r2:ℝ)+3*(r3:ℝ)≤(m:ℝ):=by exact_mod_cast h23
 have hb:(0:ℝ)≤(r2:ℝ):=Nat.cast_nonneg _;have hc:(0:ℝ)≤(r3:ℝ):=Nat.cast_nonneg _
 have ⟨hw300,hw210,hw111⟩:=yj (m:=m) (r2:=r2) (r3:=r3) (by omega) (by omega)
 set n:ℝ:=(m:ℝ);set b:ℝ:=(r2:ℝ);set c:ℝ:=(r3:ℝ);set t:ℝ:=n-7
 have ht:0≤ t:=by linarith
 have h3:n=t+7:=by linarith
 have h5:(m:ℝ)=t+7:=h3
 have ⟨h0,h1,h2p,h3p,h4p,h5p⟩:=lJ (by linarith:(6:ℝ)≤ n)
 refine ⟨?_,?_,?_⟩
 · rw[hw300]
   have h6:0≤3*(n-4)*(2*n-7)*(2*n-5):=by rw[h3];ring_nf;positivity
   have h4:0≤2*(2*n-9)*(2*n-7)*(2*n-5):=by rw[h3];ring_nf;positivity
   exact x8 h0 (by positivity)
     (show -3*n*(n-5)*(n-4)-3*(n-4)*(2*n-7)*(2*n-5)*(n-3)≤ _ by linarith [mul_le_mul_of_nonneg_left (show 2*b≤ n-3 by linarith) h6,mul_nonneg h4 (show 0≤3*c by linarith)])
     (show _≤-3*n*(n-5)*(n-4)+2*(2*n-9)*(2*n-7)*(2*n-5)*n by linarith [mul_nonneg h6 (show 0≤2*b by linarith),mul_le_mul_of_nonneg_left (show 3*c≤ n by linarith) h4])
     (by rw[h3,h5];ring_nf;positivity) (by rw[h3,h5];ring_nf;positivity)
 · rw[hw210]
   have h6:0≤(n-4)*(n-1):=by positivity
   have h4:0≤(n-2)*(2*n-7):=by rw[h3];ring_nf;positivity
   have h8:(n-4)*(n-1)≤(n-2)*(2*n-7):=by nlinarith [show (n-2)*(2*n-7)-(n-4)*(n-1)=(n-3)^2+1 by ring]
   exact x8 h0 (by positivity)
     (show n*(n-4)-(n-2)*(2*n-7)*n≤ _ by linarith [mul_le_mul_of_nonneg_right h8 (show 0≤2*b by linarith),mul_le_mul_of_nonneg_left h7 h4])
     (show _≤ n*(n-4) by linarith [mul_nonneg h6 (show 0≤2*b by linarith),mul_nonneg h4 (show 0≤3*c by linarith)])
     (by rw[h3,h5];ring_nf;positivity) (by rw[h3,h5];ring_nf;positivity)
 · rw[hw111]
   have h6:0≤3*(n-1):=by linarith
   have h4:0≤2*n-3:=by linarith
   exact x8 h0 (by positivity)
     (show -3*n≤ _ by linarith [mul_nonneg h6 (show 0≤2*b by linarith),mul_nonneg h4 (show 0≤3*c by linarith)])
     (show _≤-3*n+3*(n-1)*(n-3)+(2*n-3)*3 by
       have hd:3*(n-1)*(2*b)+(2*n-3)*(3*c)=n*(2*b)+(2*n-3)*(2*b+3*c):=by ring
       linarith [mul_le_mul_of_nonneg_left (show 2*b≤ n-3 by linarith) h0.le,mul_le_mul_of_nonneg_left h7 h4])
     (by rw[h3,h5];ring_nf;positivity) (by rw[h3,h5];ring_nf;positivity)
lemma vV {m:ℕ} (hcard:Fintype.card V=2*m) (hm:7≤ m) {ν:Multiset ℕ} (hsum:ν.sum=m) (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0) (hne2:∃ t∈ ν,t≠2) {x:PM V→ℝ} (hx3:x∈ qw 3) (hx0:x∈ zm 0) : -(105/(100*(m:ℝ)))*(zW m ν:ℝ)*zc x≤ zg (zO ν) x∧zg (zO ν) x≤(105/(100*(m:ℝ)))*(zW m ν:ℝ)*zc x:=by
 have h2:2*ν.count 2+3≤ m:=by
   rcases hne2 with ⟨t,ht,h4⟩;have:=vq hpos hr1 ht;have h0:=Multiset.cons_erase ht
   have h1:ν.sum=t+(ν.erase t).sum:=by rw[← Multiset.sum_cons,h0]
   have h2:ν.count 2=(ν.erase t).count 2:=by have:=congr_arg (Multiset.count 2) h0.symm;rwa [Multiset.count_cons,if_neg (Ne.symm h4),add_zero] at this
   have:=x5 (ν.erase t);omega
 have h3:2*ν.count 2+3*ν.count 3≤ m:=by have:=x5 ν;omega
 have ⟨h1,h20,h11⟩:=cx hm h2;have ⟨h300,h210,h111⟩:=ce hm h2 h3
 have ⟨hlo, hhi⟩ := qZ hcard (by omega) hsum hpos (lo := -(105 / (100 * (m : ℝ)))) (hi := 105 / (100 * (m : ℝ)))
   (by rwa [hr1]) (by rwa [hr1]) (by rwa [hr1]) (by rwa [hr1]) (by rwa [hr1]) (by rwa [hr1]) hx3 hx0
 exact ⟨by linarith,by linarith⟩
lemma vR (hcard:Fintype.card V=2*6) {ν:Multiset ℕ} (hsum:ν.sum=6) (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0) {x:PM V→ℝ} (hx3:x∈ qw 3) (hx0:x∈ zm 0):(ν={3,3}→-(1/4:ℝ)*(zW 6 ν:ℝ)*zc x≤ zg (zO ν) x∧zg (zO ν) x≤(1/4:ℝ)*(zW 6 ν:ℝ)*zc x)∧(ν≠{3,3}→ ν≠{2,2,2}→-(1/6:ℝ)*(zW 6 ν:ℝ)*zc x≤ zg (zO ν) x∧zg (zO ν) x≤(1/6:ℝ)*(zW 6 ν:ℝ)*zc x):=by
 have hrun (c2 c3:ℕ) (hc2:ν.count 2=c2) (hc3:ν.count 3=c3) (B:ℝ)
     (hB:(-B≤ zU 6 0∧zU 6 0≤ B)∧(-B≤ z3 6 0 c2∧z3 6 0 c2≤ B) ∧
       (-B≤ z4 6 0 c2∧z4 6 0 c2≤ B)∧(-B≤ jq 6 0 c2 c3∧jq 6 0 c2 c3≤ B) ∧
       (-B≤ jz 6 0 c2 c3∧jz 6 0 c2 c3≤ B)∧(-B≤ jM 6 0 c2 c3∧jM 6 0 c2 c3≤ B)) :
     -B*(zW 6 ν:ℝ)*zc x≤ zg (zO ν) x∧zg (zO ν) x≤ B*(zW 6 ν:ℝ)*zc x:=by
   have ⟨hlo, hhi⟩ := qZ hcard (by omega) hsum hpos (lo := -B) (hi := B)
     (by rw[hr1];exact hB.1) (by rw[hr1,hc2];exact hB.2.1) (by rw[hr1,hc2];exact hB.2.2.1)
     (by rw[hr1,hc2,hc3];exact hB.2.2.2.1) (by rw[hr1,hc2,hc3];exact hB.2.2.2.2.1) (by rw[hr1,hc2,hc3];exact hB.2.2.2.2.2) hx3 hx0
   exact ⟨by linarith,by linarith⟩
 constructor
 · rintro rfl
   have ⟨hw20,hw11⟩:=kB (n:=6) (r1:=0) (r2:=0) (by omega) (by omega)
   have ⟨hw300,hw210,hw111⟩:=yj (m:=6) (r2:=0) (r3:=2) (by omega) (by omega)
   exact hrun 0 2 (by decide) (by decide) (1/4) (by norm_num [zU,hw20,hw11,hw300,hw210,hw111])
 · intro h1 h0
   have h2:2*ν.count 2+3*ν.count 3≤6:=by have:=x5 ν;omega
   have h3:ν.count 3=0:=by
     have:ν.count 3≤2:=by omega
     interval_cases hc3:ν.count 3
     · rfl
     · exfalso;exact cd hpos hr1 (Or.inr (Or.inr ⟨rfl,by have:=kG (ν:=ν) 3;omega⟩))
     · have h:=xG hpos 3 (by have:=kG (ν:=ν) 3;omega);rw[hc3] at h;exact absurd h h1
   have h4:ν.count 2≤1:=by
     have:ν.count 2≤3:=by omega
     interval_cases hc2:ν.count 2
     · omega
     · omega
     · exfalso;exact cd hpos hr1 (Or.inr (Or.inl ⟨rfl,by have:=kG (ν:=ν) 2;omega⟩))
     · have h:=xG hpos 2 (by have:=kG (ν:=ν) 2;omega);rw[hc2] at h;exact absurd h h0
   interval_cases hc2:ν.count 2 <;>
   · have ⟨hw20, hw11⟩ := kB (n := 6) (r1 := 0) (r2 := ν.count 2) (by omega) (by omega)
     have ⟨hw300,hw210,hw111⟩:=yj (m:=6) (r2:=ν.count 2) (r3:=0) (by omega) (by omega)
     rw[hc2] at hw20 hw11 hw300 hw210 hw111
     exact hrun _ 0 rfl h3 (1/6) (by norm_num [zU,hw20,hw11,hw300,hw210,hw111])
lemma wo (hcard:Fintype.card V=2*5) {ν:Multiset ℕ} (hsum:ν.sum=5) (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0) {x:PM V→ℝ} (hx2:x∈ qw 2) (hx0:x∈ zm 0) : -(1/6:ℝ)*(zW 5 ν:ℝ)*zc x≤ zg (zO ν) x∧zg (zO ν) x≤(1/6:ℝ)*(zW 5 ν:ℝ)*zc x:=by
 have h0:2*ν.count 2≤5:=by have:=x5 ν;omega
 have:ν.count 2≤1:=by
   by_contra h;exact cd (k:=2) hpos hr1 (Or.inl (by have:=kG (ν:=ν) 2;omega))
 interval_cases hc2:ν.count 2 <;>
 · have ⟨hw20, hw11⟩ := kB (n := 5) (r1 := 0) (r2 := ν.count 2) (by omega) (by omega)
   have ⟨hlo, hhi⟩ := kV hcard (by omega) hsum hpos (lo := -(1/6)) (hi := 1/6)
     (by rw[hr1];norm_num [zU]) (by rw[hr1,hw20,hc2];norm_num) (by rw[hr1,hw11,hc2];norm_num) hx2 hx0
   exact ⟨by linarith,by linarith⟩
lemma wS {nr a d:ℝ} (h0:0 < nr) (h1:0 < nr-1) (h3:0 < 3*nr-2) (hd:0 < d) (ha:0≤ a) (hhi:0≤(3*nr-2)*d-a*(2*nr*(nr-1))) : -(35/100:ℝ)*((3*nr-2)/(2*nr*(nr-1)))≤ a/d∧a/d≤(3*nr-2)/(2*nr*(nr-1)):=
 ⟨by linarith [show 0 ≤ (3 * nr - 2) / (2 * nr * (nr - 1)) by positivity, div_nonneg ha hd.le],
  by rw[div_le_div_iff₀ hd (by positivity)];linarith⟩
lemma cf {nr a d:ℝ} (h0:0 < nr) (h1:0 < nr-1) (h3:0 < 3*nr-2) (hd:0 < d) (ha:a≤0) (hlo:0≤ a*(2*nr*(nr-1))+(35/100:ℝ)*(3*nr-2)*d) : -(35/100:ℝ)*((3*nr-2)/(2*nr*(nr-1)))≤ a/d∧a/d≤(3*nr-2)/(2*nr*(nr-1)):=
 ⟨by rw [show -(35 / 100 : ℝ) * ((3 * nr - 2) / (2 * nr * (nr - 1))) = (-(35 / 100 : ℝ) * (3 * nr - 2)) / (2 * nr * (nr - 1)) by ring,
       div_le_div_iff₀ (by positivity) hd];linarith,
  by linarith [show 0≤(3*nr-2)/(2*nr*(nr-1)) by positivity,div_nonpos_of_nonpos_of_nonneg ha hd.le]⟩
lemma vE {s n:ℕ} (hs:2≤ s) (hn:n=2*s+2) (hcard:Fintype.card V=2*n) {μ:Multiset ℕ} (hμ:μ=Multiset.replicate s 2+{1,1}) {x:PM V→ℝ} (hx3:x∈ qw 3) (hx0:x∈ zm 0):(n=6→-(1/6:ℝ)*(zW 6 μ:ℝ)*zc x≤ zg (zO μ) x∧zg (zO μ) x≤ zU 6 2*(zW 6 μ:ℝ)*zc x)∧(8≤ n→-(35/100:ℝ)*zU n 2*(zW n μ:ℝ)*zc x≤ zg (zO μ) x∧zg (zO μ) x≤ zU n 2*(zW n μ:ℝ)*zc x):=by
 subst hn;subst hμ;set μ0:Multiset ℕ:=Multiset.replicate s 2+{1,1}
 have hb:μ0.sum=2*s+2:=by simp[μ0];ring
 have hc:∀ t∈ μ0,0 < t:=fun t ht=>by
   rcases Multiset.mem_add.mp ht with h | h
   · rw[Multiset.mem_replicate] at h;omega
   · have : t = 1 := by simpa using h
     omega
 have h6:μ0.count 1=2:=by simp[μ0,Multiset.count_replicate]
 have h8:μ0.count 2=s:=by simp[μ0]
 have ha:μ0.count 3=0:=by simp[μ0,Multiset.count_replicate]
 have ⟨hw20,hw11,hw300,hw210,hw111⟩:=bd hs;constructor
 · intro hf; obtain rfl : s = 2 := by omega
   have ⟨hlo, hhi⟩ := qZ hcard (by omega) hb hc (lo := -(1/6)) (hi := zU 6 2)
     (by rw[h6];norm_num [zU]) (by rw[h6,h8,hw20];norm_num [zU])
     (by rw[h6,h8,hw11];norm_num [zU]) (by rw[h6,h8,ha,hw300];norm_num [zU])
     (by rw[h6,h8,ha,hw210];norm_num [zU]) (by rw[h6,h8,ha,hw111];norm_num [zU]) hx3 hx0
   exact ⟨by linarith,by linarith⟩
 · intro hd;set nr:ℝ:=((2*s+2:ℕ):ℝ);set t:ℝ:=nr-8
   have he:(8:ℝ)≤ nr:=by simp only[nr];exact_mod_cast hd
   have ht:0≤ t:=by linarith
   have h9:nr=t+8:=by linarith
   have ⟨h0,h1,_,h3,h4,h5⟩:=lJ (by linarith:(6:ℝ)≤ nr)
   have h7:0 < 3*nr-2:=by linarith
   have h2:zU (2*s+2) 2=(3*nr-2)/(2*nr*(nr-1)):=by simp only[zU,nr,Nat.cast_ofNat];ring
   have ⟨hlo, hhi⟩ := qZ hcard (by omega) hb hc
     (lo := -(35/100)*zU (2*s+2) 2) (hi:=zU (2*s+2) 2)
     (by rw[h6,h2];exact ⟨by linarith [show 0≤(3*nr-2)/(2*nr*(nr-1)) by positivity],le_refl _⟩)
     (by rw[h6,h8,hw20,h2];exact wS h0 h1 h7 (by positivity) (by rw[h9];ring_nf;positivity) (by rw[h9];ring_nf;positivity))
     (by rw[h6,h8,hw11,h2];exact cf h0 h1 h7 (by positivity) (by linarith) (by rw[h9];ring_nf;positivity))
     (by rw[h6,h8,ha,hw300,h2];exact wS h0 h1 h7 (by positivity) (by rw[h9];ring_nf;positivity) (by rw[h9];ring_nf;positivity))
     (by rw[h6,h8,ha,hw210,h2];exact wS h0 h1 h7 (by positivity) (by positivity) (by rw[h9];ring_nf;positivity))
     (by rw[h6,h8,ha,hw111,h2];exact cf h0 h1 h7 (by positivity) (by linarith) (by rw[h9];ring_nf;positivity))
     hx3 hx0
   exact ⟨by linarith,by linarith⟩
lemma yn (hcard:Fintype.card V=2*8) {μ:Multiset ℕ} (hμ:μ={3,3,1,1}) {x:PM V→ℝ} (hx3:x∈ qw 3) (hx0:x∈ zm 0):zg (zO μ) x≤ zU 8 2*(zW 8 μ:ℝ)*zc x:=by
 subst hμ;set μ0:Multiset ℕ:={3,3,1,1}
 have h0:μ0.count 1=2:=by decide
 have h1:μ0.count 2=0:=by decide
 have h2:μ0.count 3=2:=by decide
 have ⟨hw20,hw11⟩:=kB (n:=8) (r1:=2) (r2:=0) (by omega) (by omega)
 have ⟨_,hhi⟩:(zW 8 μ0:ℝ) * -(1:ℝ)*zc x≤ zg (zO μ0) x ∧
     zg (zO μ0) x≤(zW 8 μ0:ℝ)*zU 8 2*zc x:=by
   refine qZ hcard (by omega) (by decide : μ0.sum = 8) (by decide : ∀ t ∈ μ0, 0 < t)
     (by rw[h0];norm_num [zU]) (by rw[h0,h1,hw20];norm_num [zU])
     (by rw[h0,h1,hw11];norm_num [zU]) ?_ ?_ ?_ hx3 hx0 <;>
     (rw[h0,h1,h2];simp only[jq,jz,jM,vz,x7,vA,kq,
       ba,yU,yV,v8,vK,v9,yT,yx,vi,yy,zU];norm_num [Nat.choose,Nat.descFactorial])
 linarith
end
section
open Finset
open Multiset (replicate count_replicate count_replicate_self count_add mem_replicate cons_add add_cons replicate_add)
open Equiv (swap_apply_left swap_apply_right swap_apply_of_ne_of_ne)
section BaseCases
variable {V:Type*} [Fintype V] [DecidableEq V]
def zQ (m:ℕ):Multiset ℕ:=2 ::ₘ replicate (m-2) 1
def dy (m:ℕ):Multiset ℕ:=3 ::ₘ replicate (m-3) 1
def xb (m:ℕ):Multiset ℕ:=2 ::ₘ 2 ::ₘ replicate (m-4) 1
lemma mg {m:ℕ} (hm:2≤ m):(zQ m).sum=m:=by simp[zQ];omega
lemma mh {m:ℕ}:∀ t∈ zQ m,0 < t:=fun t h=>by simp only[zQ,Multiset.mem_cons,mem_replicate] at h;rcases h with rfl | ⟨_,rfl⟩<;>omega
lemma vB (k:ℕ):zW k (replicate k 1)=1:=by
 classical
 have hc:=Fintype.card_fin (2*k);obtain ⟨p⟩:=xQ hc;rw[← zJ hc _ p]
 have hf:(univ.filter fun q=>zj (replicate k 1) p q)={p}:=by
   ext q;simp only[mem_filter,mem_univ,true_and,mem_singleton]
   refine ⟨fun hr => ?_,fun h=>by subst h;rw[zj,kd,hc,← replicate_add];simp[show k+k=2*k by omega]⟩
   have hf:=x0 hc (by simp) (fun _ h=>by rw[mem_replicate] at h;omega) hr
   have:(p.val*q.val).support.card≤2*k:=(card_le_univ _).trans hc.le;rw[count_replicate_self,hc] at hf
   have hm:p.val*q.val=1:=Equiv.Perm.support_eq_empty_iff.mp (card_eq_zero.mp (by omega))
   exact kv fun u=>(z8 p q u).mp (by rw[hm];rfl)
 rw[hf,card_singleton]
lemma be {m:ℕ} (hm:2≤ m):zW m (zQ m)=m*(m-1):=by
 have h:=yq (m:=m) (k:=2) (mg hm) mh (by omega) hm
 rw[show (zQ m).count 2=1 by simp[zQ,count_replicate],one_mul,show (zQ m).erase 2=replicate (m-2) 1 by simp[zQ],kM,vB,mul_one] at h
 rw[h,Nat.choose_two_right,mul_comm,Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
lemma vW:zW 4 ({2,2}:Multiset ℕ)=12:=by
 have h:=yq (m:=4) (k:=2) (μ:=({2,2}:Multiset ℕ)) (by decide) (fun _ h=>by simp at h;omega) (by omega) (by omega)
 rw[show ({2,2}:Multiset ℕ).count 2=2 by decide,show ({2,2}:Multiset ℕ).erase 2={2} by decide,kM,show Nat.choose 4 2=6 by decide] at h;omega
lemma cg:zW 6 (xb 6)=180:=by
 let a:Multiset ℕ:={2,2,1,1};let b:Multiset ℕ:={2,2,1}
 have h1:=xH (n:=6) (μ:=a) (by omega) (by decide) (fun _ h=>by simp[a] at h;omega)
 have h2:=xH (n:=5) (μ:=b) (by omega) (by decide) (fun _ h=>by simp[b] at h;omega)
 rw[show a.count 1=2 by decide,show a.erase 1=b by decide,show 6-1=5 by rfl] at h1
 rw[show b.count 1=1 by decide,show b.erase 1={2,2} by decide,show 5-1=4 by rfl,vW] at h2
 rw[show xb 6=a by decide];omega
def m5S (p q:PM V):Finset V:=(p.val*q.val).support
lemma gS {α:Type*} [DecidableEq α] (s:Finset α) (P:α→ Prop) [DecidablePred P]:(∑ a∈ s,if P a then (1:ℝ) else 0)=((s.filter P).card:ℝ):=by rw[card_filter,Nat.cast_sum];exact sum_congr rfl fun _ _=>by split_ifs<;>simp
lemma mi {α:Type*} [Fintype α] [DecidableEq α] (P:α→ Prop) [DecidablePred P] (f:α→ℝ):(∑ x:{a:α // P a},f x.val)=∑ a:α,if P a then f a else 0:=by rw[← sum_subtype (univ.filter P) (fun _=>by simp),sum_filter]
lemma mj {α:Type*} [Fintype α] [DecidableEq α] (P Q:α→ Prop) [DecidablePred P] [DecidablePred Q] (f:α→ℝ):(∑ x:{a:α // P a},if Q x.val then f x.val else 0)=∑ a:α,if P a∧Q a then f a else 0:=by
 rw[mi P (fun a=>if Q a then f a else 0)];exact sum_congr rfl fun a _=>by by_cases h:P a<;>simp[h]
omit [Fintype V] [DecidableEq V] in
lemma gA {S:Finset V} {a b:PM {w:V // w∈ S}} (h:a=b) {u:V} (hu:u∈ S):(a.val ⟨u,hu⟩).val=(b.val ⟨u,hu⟩).val:=by rw[h]
lemma lK {α:Type*} [DecidableEq α] {P:Finset (Finset α)} (hd:(P:Set (Finset α)).PairwiseDisjoint id) (h2:∀ A∈ P,A.card=2):(P.biUnion id).card=2*P.card:=by rw[card_biUnion fun _ h1 _ h2' h=>hd h1 h2' h];simp only[id_eq];rw[sum_congr rfl h2,sum_const,smul_eq_mul];ring
lemma hZ {α:Type*} [DecidableEq α] (S:Finset α) (f:α→ α) (hm:∀ a∈ S,f a∈ S) (hi:∀ a∈ S,f (f a)=a) (hn:∀ a∈ S,f a≠a):Even S.card:=by
 let P:Finset (Finset α):=S.image fun a=>{a,f a}
 have hU:P.biUnion id=S:=by
   ext a;simp only[P,mem_biUnion,mem_image,id_eq]
   exact ⟨fun ⟨_,⟨b,hb,rfl⟩,ha⟩=>(mem_insert.mp ha).elim (· ▸ hb) fun h=>mem_singleton.mp h ▸ hm b hb,fun ha=>⟨{a,f a},⟨a,ha,rfl⟩,by simp⟩⟩
 have hd:(P:Set (Finset α)).PairwiseDisjoint id:=fun A hA B hB hAB=>by
   change Disjoint A B;rcases mem_image.mp (mem_coe.mp hA) with ⟨a,ha,rfl⟩;rcases mem_image.mp (mem_coe.mp hB) with ⟨b,hb,rfl⟩
   rw[disjoint_left];intro x h1 h2;apply hAB;simp only[mem_insert,mem_singleton] at h1 h2
   rcases h1 with rfl | rfl<;>rcases h2 with h | h
   · rw[h]
   · rw[h,hi b hb,pair_comm]
   · rw[← h,hi a ha,pair_comm]
   · rw[show a=b by rw[← hi a ha,← hi b hb,h]]
 have hc:=lK hd fun A hA=>by rcases mem_image.mp hA with ⟨a,ha,rfl⟩;exact card_pair (hn a ha).symm
 rw[hU] at hc;exact ⟨P.card,by omega⟩
lemma gB {p q:PM V} (h:(m5S p q).card=0):p=q:=
 kv fun u=>((z8 p q u).mp (by rw[Equiv.Perm.support_eq_empty_iff.mp (card_eq_zero.mp h)];rfl)).symm
lemma fV {p q:PM V} (h:(m5S p q).card≠0):p≠q:=fun e=>h (by subst e;simp[m5S,kd])
lemma yK (p q:PM V) (u:V):u∈ m5S p q↔q.val u≠p.val u:=by rw[m5S,Equiv.Perm.mem_support,not_iff_not,z8]
lemma bL {p q:PM V} {u:V} (h:u∉ m5S p q):q.val u=p.val u:=not_ne_iff.mp ((yK p q u).not.mp h)
lemma ml (p q:PM V):m5S q p=m5S p q:=by ext u;simp only[yK,ne_comm]
lemma bB (p q:PM V):zh (m5S p q) p:=fun u h=>by rw[yK] at h ⊢;exact fun e=>h (zX q (e.trans (zf p u)))
lemma ci (p q:PM V):zh (m5S p q) q:=by rw[← ml];exact bB q p
lemma gT (p q:PM V):Even (m5S p q).card:=hZ _ p.val (bB p q) (fun u _=>zf p u) (fun u _=>qC p u)
lemma mm {S:Finset V} {p:PM V} (h:zh S p):zh Sᶜ p:=fun u hu=>mem_compl.mpr fun hp=>mem_compl.mp hu (zf p u ▸ h _ hp)
omit [Fintype V] in
lemma gC {S T:Finset V} {p:PM V} (h1:zh S p) (h2:zh T p):zh (S ∩ T) p:=fun u h=>mem_inter.mpr ⟨h1 u (mem_inter.mp h).1,h2 u (mem_inter.mp h).2⟩
omit [Fintype V] in
lemma gU {S T:Finset V} {p:PM V} (h1:zh S p) (h2:zh T p):zh (S \ T) p:=fun u h=>mem_sdiff.mpr ⟨h1 u (mem_sdiff.mp h).1,fun hp=>(mem_sdiff.mp h).2 (zf p u ▸ h2 _ hp)⟩
omit [Fintype V] in
lemma la {S:Finset V} (h2:S.card=2) {p q:PM V} (hp:zh S p) (hq:zh S q) {u:V} (hu:u∈ S):q.val u=p.val u:=
 mem_singleton.mp ((mem_insert.mp (kj h2 p hp hu ▸ hq u hu)).resolve_left (qC q u))
lemma gV (p q:PM V):(m5S p q).card≠2:=fun h2=>by
 obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < (m5S p q).card);exact (yK p q u).mp hu (la h2 (bB p q) (ci p q) hu)
lemma gp {p q:PM V} (hl:(m5S p q).card≤8):(m5S p q).card=0∨(m5S p q).card=4∨(m5S p q).card=6∨(m5S p q).card=8:=by obtain ⟨_,_⟩:=gT p q;have:=gV p q;omega
lemma mn (p q:PM V) (d:ℕ):Even ((p.val*q.val).cycleType.count d):=by
 classical
 by_cases hd:d < 2
 · rw[Multiset.count_eq_zero.mpr fun h=>by have:=Equiv.Perm.two_le_of_mem_cycleType h;omega];exact ⟨0,rfl⟩
 · have ho (A) : A ∈ zV (p.val * q.val) d ↔ (∃ u, zs (p.val * q.val) u = A) ∧ A.card = d := by simp [zV]
   rw[← show (zV (p.val*q.val) d).card=(p.val*q.val).cycleType.count d by
     rw[kc p q (by omega),zL,count_add,count_replicate,if_neg (by omega),add_zero]]
   refine hZ _ (fun A => A.image p.val) (fun A hA => by rcases (ho A).mp hA with ⟨⟨u, rfl⟩, h⟩; exact (ho _).mpr ⟨⟨p.val u, (kS p q u).symm⟩, by rwa [card_image_of_injective _ p.val.injective]⟩)
     (fun A _=>by ext x;simp only[mem_image];exact ⟨fun ⟨_,⟨z,hz,hy⟩,hx⟩=>by rwa [← hx,← hy,zf],fun hx=>⟨p.val x,⟨x,hx,rfl⟩,zf p x⟩⟩)
     (fun A hA e=>by rcases (ho A).mp hA with ⟨⟨u,rfl⟩,h⟩;have d0:=zY p q u;rw[e] at d0;have h0:zs (p.val*q.val) u = ∅:=disjoint_self.mp d0;rw[h0,card_empty] at h;omega)
lemma lL {p q:PM V} {k:ℕ} (hk:k=2∨k=3) (h:(m5S p q).card=2*k):(p.val*q.val).cycleType={k,k}:=by
 set c:=(p.val*q.val).cycleType
 have h1:c.sum=2*k:=by rw[Equiv.Perm.sum_cycleType];exact h
 have h2:∀ x∈ c,2≤ x:=fun _ hx=>Equiv.Perm.two_le_of_mem_cycleType hx
 obtain ⟨d,hd⟩:=Multiset.exists_mem_of_ne_zero (s:=c) fun h0=>by rw[h0] at h1;simp at h1;omega
 have h9:=h2 d hd;have h3:Even (c.count d):=mn p q d;obtain ⟨_,_⟩:=h3;have hp:=Multiset.count_pos.mpr hd
 have hd':d∈ c.erase d:=Multiset.count_pos.mp (by rw[Multiset.count_erase_self];omega)
 let t:=(c.erase d).erase d;have hc:c=d ::ₘ d ::ₘ t:=by rw[Multiset.cons_erase hd',Multiset.cons_erase hd]
 have h4:2*d+t.sum=2*k:=by have:=congr_arg Multiset.sum hc;simp at this;omega
 by_cases ht0:t=0
 · rw[ht0] at h4 hc;simp at h4;rw[hc,show d=k by omega];rfl
 · obtain ⟨e,he⟩:=Multiset.exists_mem_of_ne_zero ht0
   have:=h2 e (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase he));have:=Multiset.le_sum_of_mem he
   have h5:e=2:=by omega
   have h6:t.erase e=0:=by_contra fun h0=>by
     obtain ⟨z,hz⟩:=Multiset.exists_mem_of_ne_zero h0
     have:=h2 z (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hz)));have h7:=congr_arg Multiset.sum (Multiset.cons_erase he);have:=Multiset.le_sum_of_mem hz;simp at h7;omega
   have h8:c={2,2,2}:=by rw[hc,← Multiset.cons_erase he,h6,show d=2 by omega,h5];rfl
   have h3:Even (c.count 2):=mn p q 2;rw[h8] at h3;exact absurd h3 (by decide)
lemma mo {m k:ℕ} (hc:Fintype.card V=2*m) (hk:k=2∨k=3) (hkm:k≤ m) (p q:PM V):zj (k ::ₘ replicate (m-k) 1) p q↔(m5S p q).card=2*k:=by
 refine ⟨fun hr => ?_,fun h=>by
   rw[zj,lL hk h,hc,show (p.val*q.val).support.card=2*k from h];symm
   simp only[cons_add,add_cons,← replicate_add];rw[show m-k+(m-k)=2*m-2*k by omega];simp[Multiset.insert_eq_cons]⟩
 have hf:=x0 hc (by simp;omega) (fun t ht=>by simp only[Multiset.mem_cons,mem_replicate] at ht;rcases ht with rfl | ⟨_,rfl⟩<;>omega) hr
 have:(m5S p q).card≤2*m:=(card_le_univ _).trans hc.le
 simp only[Multiset.count_cons_of_ne (by omega:1≠k),count_replicate_self,hc] at hf;change _-(m5S p q).card=_ at hf;omega
lemma gb {m:ℕ} (hc:Fintype.card V=2*m) (hm:2≤ m) (p q:PM V):zj (zQ m) p q↔(m5S p q).card=4:=mo hc (Or.inl rfl) hm p q
lemma mq {m:ℕ} (hc:Fintype.card V=2*m) (hm:3≤ m) (p q:PM V):zj (dy m) p q↔(m5S p q).card=6:=mo hc (Or.inr rfl) hm p q
lemma mr {m:ℕ} (hc:Fintype.card V=2*m) (hm:4≤ m) (p q:PM V):zj (xb m) p q↔(p.val*q.val).cycleType={2,2,2,2}:=by
 have hμ:xb m+xb m=({2,2,2,2}:Multiset ℕ)+replicate (2*m-8) 1:=by
   simp only[xb,cons_add,add_cons,← replicate_add];rw[show m-4+(m-4)=2*m-8 by omega];simp[Multiset.insert_eq_cons]
 refine ⟨fun hr => ?_,fun hct=>by rw[zj,hct,hc,show (p.val*q.val).support.card=8 by rw[← Equiv.Perm.sum_cycleType,hct];decide,hμ]⟩
 have hf:=x0 hc (by simp[xb];omega) (fun t h=>by simp only[xb,Multiset.mem_cons,mem_replicate] at h;rcases h with rfl | rfl | ⟨_,rfl⟩<;>omega) hr
 simp only[xb,Multiset.count_cons_of_ne (by decide:(1:ℕ)≠2),count_replicate_self] at hf
 rw[zj,hf,show 2*(m-4)=2*m-8 by omega,hμ] at hr;exact add_right_cancel hr
lemma ms {m:ℕ} (hc:Fintype.card V=2*m) (hm:4≤ m) {p q:PM V} (h:zj (xb m) p q):(m5S p q).card=8:=by have:=Equiv.Perm.sum_cycleType (p.val*q.val);rw[(mr hc hm p q).mp h] at this;change _=(m5S p q).card at this;rw[← this];decide
lemma fW {W:Type*} [Fintype W] [DecidableEq W] (hW:Fintype.card W=4) {a b:PM W} (h:a≠b):zj ({2}:Multiset ℕ) a b:=by
 have hl:(m5S a b).card≤4:=(card_le_univ _).trans (by rw[hW])
 obtain ⟨_,_⟩:=gT a b;have:=gV a b;have:(m5S a b).card≠0:=fun h0=>h (gB h0)
 simpa [zQ] using (gb (m:=2) hW (by omega) a b).mpr (by omega)
lemma mu {W:Type*} [Fintype W] [DecidableEq W] (hW:Fintype.card W=4) {a b:PM W} (hab:a≠b) (w:W):b.val w≠a.val w:=
 (yK a b w).mp (eq_univ_of_card _ (by rw[(gb (m:=2) hW (by omega) a b).mp (by simpa [zQ] using fW hW hab),hW]) ▸ mem_univ w)
lemma mS {S:Finset V} {p:PM V} (h:zh S p):(zi S p).biUnion id=S:=by
 ext u;simp only[mem_biUnion,id_eq,zi,mem_filter]
 exact ⟨fun ⟨_,⟨_,hf⟩,hu⟩=>hf hu,fun hu=>⟨{u,p.val u},⟨mem_image.mpr ⟨u,mem_univ u,rfl⟩,fun z hz=>(mem_insert.mp hz).elim (· ▸ hu) fun h'=>mem_singleton.mp h' ▸ h u hu⟩,by simp⟩⟩
lemma mv {k:ℕ} {S:Finset V} (hS:S.card=2*k) {p:PM V} (h:zh S p):(zi S p).card=k:=by
 have hs:zi S p⊆ z9 p:=filter_subset _ _
 have hc:=lK ((zI p).subset (coe_subset.mpr hs)) fun f hf=>((zl p f).mp (hs hf)).1
 rw[mS h,hS] at hc;omega
open Classical in
lemma mw {m k:ℕ} (hc:Fintype.card V=2*m) (hk:k≤ m) (p:PM V) :
   (((univ:Finset V).powersetCard (2*k)).filter (fun S=>zh S p)).card=m.choose k:=by
 let d:PM V→ℝ:=fun r=>if r=p then 1 else 0
 have h:=q5 hc hk d;rw[show zc d=1 by simp[zc,d],mul_one] at h
 have h2:∑ S∈(univ:Finset V).powersetCard (2*k),zc (zo S d) =
     ((((univ:Finset V).powersetCard (2*k)).filter (fun S=>zh S p)).card:ℝ):=by
   rw[← gS];refine sum_congr rfl fun S _ => ?_
   simp only[zc,zo];rw[← (zd S).sum_comp];simp only[Equiv.symm_apply_apply]
   rw[mi (fun r=>zh S r) (fun r=>d r^2),sum_eq_single p (fun _ _ hr=>by simp[d,hr]) (by simp)]
   by_cases hp:zh S p<;>simp[d,hp]
 exact_mod_cast (h2.symm.trans h)
noncomputable def m5K (p q:PM V):Finset (PM V):=by classical exact univ.filter fun r=>(m5S p r).card=4∧(m5S r q).card=4
lemma gD {p q r:PM V} (hpq:p≠q) (h1:(m5S p r).card=4) (h2:(m5S r q).card=4):m5S p r ∪ m5S r q=m5S p q:=by
 ext u;simp only[mem_union];refine ⟨fun hu => ?_,fun hu=>by by_contra h;rw[not_or] at h;exact (yK p q u).mp hu ((bL h.2).trans (bL h.1))⟩
 by_contra huU;have h4:=bL huU
 have hA:u∈ m5S p r:=hu.elim id fun hB=>(yK p r u).mpr (by rw[← h4];exact ((yK r q u).mp hB).symm)
 have hB:u∈ m5S r q:=hu.elim (fun hA'=>(yK r q u).mpr (by rw[h4];exact ((yK p r u).mp hA').symm)) id
 have h3:3≤(m5S p r ∩ m5S r q).card:=
   (by rw[card_insert_of_notMem,card_pair ((yK p r u).mp hA)];simp[(qC r u).symm,(qC p u).symm]:({u,r.val u,p.val u}:Finset V).card=3) ▸
   card_le_card (insert_subset (mem_inter.mpr ⟨hA,hB⟩) (insert_subset (mem_inter.mpr ⟨ci p r u hA,bB r q u hB⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨bB p r u hA,h4 ▸ ci r q u hB⟩))))
 obtain ⟨_,_⟩:=hZ (m5S p r ∩ m5S r q) r.val (gC (ci p r) (bB r q)) (fun z _=>zf r z) (fun z _=>qC r z)
 have:(m5S p r ∩ m5S r q).card≤4:=h1 ▸ card_le_card inter_subset_left
 have eA:m5S p r ∩ m5S r q=m5S p r:=eq_of_subset_of_card_le inter_subset_left (by omega)
 have eB:m5S p r ∩ m5S r q=m5S r q:=eq_of_subset_of_card_le inter_subset_right (by omega)
 have h0:m5S p q⊆ m5S p r:=fun z hz=>by by_contra hzA;exact (yK p q z).mp hz ((bL (show z∉ m5S r q from eB ▸ eA.symm ▸ hzA)).trans (bL hzA))
 have:(m5S p q).card < 4:=h1 ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h0,fun e=>huU (e.symm ▸ hA)⟩)
 obtain ⟨_,_⟩:=gT p q;have:=gV p q;exact hpq (gB (by omega))
lemma mT {p q:PM V} (h4:(m5S p q).card=4):(m5K p q).card=1:=by
 classical
 have h0:=fV (by omega:(m5S p q).card≠0);let e:=zd (m5S p q)
 let p1:=(e ⟨p,bB p q⟩).1;let p2:=(e ⟨p,bB p q⟩).2;let q1:=(e ⟨q,ci p q⟩).1
 have hW:Fintype.card {w:V // w∈ m5S p q}=4:=by rw[Fintype.card_coe,h4]
 have h3:p1≠q1:=fun h=>h0 (kv fun u=>if hu:u∈ m5S p q then gA h hu else (bL hu).symm)
 have hm (r) (hr:r∈ m5K p q):m5S p r=m5S p q∧m5S r q=m5S p q:=by
   rcases (mem_filter.mp hr).2 with ⟨h1,h2⟩
   exact ⟨eq_of_subset_of_card_le (gD h0 h1 h2 ▸ subset_union_left) (by omega),eq_of_subset_of_card_le (gD h0 h1 h2 ▸ subset_union_right) (by omega)⟩
 rw[show (1:ℕ)=((univ:Finset (PM {w:V // w∈ m5S p q})) \ {p1,q1}).card by rw[card_sdiff_of_subset (subset_univ _),card_univ,kI 2 hW,card_pair h3];rfl]
 refine card_bij (fun r hr=>(e ⟨r,(hm r hr).1 ▸ ci p r⟩).1)
   (fun r hr=>mem_sdiff.mpr ⟨mem_univ _,fun h=>by
     obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < (m5S p q).card)
     exact (mem_insert.mp h).elim (fun h=>(yK p r u).mp ((hm r hr).1.symm ▸ hu) (gA h hu))
       fun h=>(yK r q u).mp ((hm r hr).2.symm ▸ hu) (gA (mem_singleton.mp h) hu).symm⟩)
   (fun r1 h1 r2 h2 h=>kv fun u=>if hu:u∈ m5S p q then gA h hu else (bL ((hm r1 h1).1 ▸ hu)).trans (bL ((hm r2 h2).1 ▸ hu)).symm)
   (fun a ha=>by
     have ⟨hap,haq⟩:a≠p1∧a≠q1:=by simpa [mem_sdiff,mem_insert,mem_singleton] using ha
     let r:=(e.symm (a,p2)).val
     have h5:m5S p r=m5S p q:=by
       ext u;rw[yK];by_cases hu:u∈ m5S p q
       · exact iff_of_true (by dsimp only[r,e];rw[z0 _ _ _ hu];exact fun h=>mu hW hap.symm ⟨u,hu⟩ (Subtype.ext h)) hu
       · exact iff_of_false (by dsimp only[r,e];rw[zK _ _ _ hu];exact not_not.mpr rfl) hu
     have h6:m5S r q=m5S p q:=by
       ext u;rw[yK];by_cases hu:u∈ m5S p q
       · exact iff_of_true (by dsimp only[r,e];rw[z0 _ _ _ hu];exact fun h=>mu hW haq ⟨u,hu⟩ (Subtype.ext h)) hu
       · exact iff_of_false (by dsimp only[r,e];rw[zK _ _ _ hu];exact not_not.mpr (bL hu)) hu
     exact ⟨r,mem_filter.mpr ⟨mem_univ _,h5 ▸ h4,h6 ▸ h4⟩,congr_arg Prod.fst (e.apply_symm_apply (a,p2))⟩)
lemma lM (p:PM V) {a b:V} (hab:a≠b) (hpab:p.val a≠b):m5S p (zq (Equiv.swap a b) p)={a,b,p.val a,p.val b}∧({a,b,p.val a,p.val b}:Finset V).card=4:=by
 have h0:p.val b≠a:=fun h=>hpab (zX p h)
 have h5:=qC p a;have h6:=qC p b;have h7:p.val a≠p.val b:=fun h=>hab (p.val.injective h)
 refine ⟨by
   ext x;simp only[yK,pmCongr_apply_val,Equiv.symm_swap,mem_insert,mem_singleton]
   by_cases h1:x=a;· subst h1;simp[swap_apply_left,swap_apply_of_ne_of_ne h0 h6,h7.symm]
   by_cases h2:x=b;· subst h2;simp[swap_apply_right,swap_apply_of_ne_of_ne h5 hpab,h7]
   by_cases h3:x=p.val a;· subst h3;simp[swap_apply_of_ne_of_ne h5 hpab,zf,swap_apply_left,hab.symm]
   by_cases h4:x=p.val b;· subst h4;simp[swap_apply_of_ne_of_ne h0 h6,zf,swap_apply_right,hab]
   have h8:p.val x≠a:=fun h=>h3 (zX p h).symm
   have h9:p.val x≠b:=fun h=>h4 (zX p h).symm
   simp[h1,h2,h3,h4,swap_apply_of_ne_of_ne h1 h2,swap_apply_of_ne_of_ne h8 h9],?_⟩
 rw[card_insert_of_notMem (by simp[hab,h5.symm,h0.symm]),card_insert_of_notMem (by simp[hpab.symm,h6.symm]),card_pair h7]
lemma mx {p q:PM V} {u:V} (hu:u∈ m5S p q):({u,p.val u,q.val u,p.val (q.val u)}:Finset V).card=4∧({u,p.val u,q.val u,p.val (q.val u)}:Finset V)⊆ m5S p q:=by
 have h1:=(qC p u).symm;have h2:=(qC q u).symm;have h3:=((yK p q u).mp hu).symm
 have h5:p.val (q.val u)≠u:=fun h=>h3 (zX p h);have h6:p.val (q.val u)≠p.val u:=fun h=>h2 (p.val.injective h).symm
 refine ⟨by rw [card_insert_of_notMem (by simp [h1, h2, h5.symm]), card_insert_of_notMem (by simp [h3, h6.symm]), card_pair (qC p (q.val u)).symm],
   insert_subset hu (insert_subset (bB p q u hu) (insert_subset (ci p q u hu) (singleton_subset_iff.mpr (bB p q _ (ci p q u hu)))))⟩
lemma mU {p q:PM V} (h6:(m5S p q).card=6):(m5K p q).card=3:=by
 classical
 have hc:=fV (by omega:(m5S p q).card≠0)
 have hsrq (r) (hr:r∈ m5K p q):m5S r q⊆ m5S p q:=by rcases (mem_filter.mp hr).2 with ⟨h1,h2⟩;exact gD hc h1 h2 ▸ subset_union_right
 rw[← mv (k:=3) h6 (ci p q)]
 refine card_bij (fun r _ => m5S p q \ m5S r q) (fun r hr => mem_filter.mpr ⟨(zl q _).mpr ⟨by rw [card_sdiff_of_subset (hsrq r hr), h6, (mem_filter.mp hr).2.2], gU (ci p q) (ci r q)⟩, sdiff_subset⟩)
   (fun r1 h1 r2 h2 e=>by
     have hd:=hsrq r1 h1;have hg:=hsrq r2 h2;rcases (mem_filter.mp h1).2 with ⟨h9,ha⟩;rcases (mem_filter.mp h2).2 with ⟨hl,_⟩
     have eB:m5S r1 q=m5S r2 q:=by rw[← Finset.sdiff_sdiff_eq_self hd,e,Finset.sdiff_sdiff_eq_self hg]
     obtain ⟨u,hu⟩:=card_pos.mp (by rw[card_sdiff_of_subset hd,h6,ha];omega:0 < (m5S p q \ m5S r1 q).card)
     have ⟨h3,huB⟩:=mem_sdiff.mp hu
     have hsub (r:PM V) (hr1:(m5S p r).card=4) (hre:m5S r q=m5S r1 q):({u,p.val u,q.val u,p.val (q.val u)}:Finset V)=m5S p r:=by
       have h4:u∈ m5S p r:=(yK p r u).mpr (by rw[← bL (hre.symm ▸ huB)];exact (yK p q u).mp h3)
       have he:q.val u∈ m5S p r:=(yK p r _).mpr (by rw[← bL (hre.symm ▸ (mem_sdiff.mp (gU (ci p q) (ci r1 q) u hu)).2)];exact (yK p q _).mp (ci p q u h3))
       exact eq_of_subset_of_card_le (insert_subset h4 (insert_subset (bB p r u h4) (insert_subset he (singleton_subset_iff.mpr (bB p r _ he))))) (by rw[(mx h3).1,hr1])
     have eA:=(hsub r1 h9 rfl).symm.trans (hsub r2 hl eB.symm)
     have hh:(m5S p r1 ∩ m5S r1 q).card=2:=by have:=card_union_add_card_inter (m5S p r1) (m5S r1 q);rw[gD hc h9 ha,h6,h9,ha] at this;omega
     exact kv fun z=>if hA:z∈ m5S p r1 then if hB:z∈ m5S r1 q then
       (la hh (gC (ci p r1) (bB r1 q)) (gC (eA ▸ ci p r2) (eB ▸ bB r2 q)) (mem_inter.mpr ⟨hA,hB⟩)).symm
       else (bL hB).symm.trans (bL (eB ▸ hB)) else (bL hA).trans (bL (eA ▸ hA)).symm)
   (fun f hf=>by
     rw[zi,mem_filter,zl] at hf;rcases hf with ⟨⟨hb,hm⟩,hfU⟩
     obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < f.card);have h3:=hfU hu;have hi:=kj hb q hm hu
     let r:=zq (Equiv.swap (p.val u) (q.val u)) p
     have ⟨hsr,hcr⟩:=lM p ((yK p q u).mp h3).symm (by rw[zf];exact (qC q u).symm)
     have h5:(m5S p r).card=4:=by rw[hsr,hcr]
     have h7:m5S p r⊆ m5S p q:=fun x hx=>(mx h3).2 (by rw[hsr] at hx;simp only[mem_insert,mem_singleton,zf] at hx ⊢;tauto)
     have h4:r.val u=q.val u:=by simp[r,swap_apply_of_ne_of_ne (qC p u).symm (qC q u).symm,swap_apply_left]
     have h0:m5S r q⊆ m5S p q \ f:=fun x hx=>mem_sdiff.mpr
       ⟨by by_contra hn; exact (yK r q x).mp hx ((bL hn).trans (bL fun h => hn (h7 h)).symm),
        fun hxf=>by
          rw[hi] at hxf;rcases mem_insert.mp hxf with h | h
          · exact (yK r q x).mp hx (h ▸ h4.symm)
          · have hx':=mem_singleton.mp h;subst hx';exact (yK r q _).mp hx (by rw[zf];exact (zX r h4).symm)⟩
     have hj:(m5S r q).card≠0:=by
       obtain ⟨v,hv⟩:=card_pos.mp (by rw[card_sdiff_of_subset h7,h6,h5];omega:0 < (m5S p q \ m5S p r).card)
       have ⟨hvU,hvA⟩:=mem_sdiff.mp hv;exact ne_of_gt (card_pos.mpr ⟨v,(yK r q v).mpr (by rw[bL hvA];exact (yK p q v).mp hvU)⟩)
     have hk:(m5S r q).card≤4:=(card_le_card h0).trans (by rw[card_sdiff_of_subset hfU,h6,hb])
     obtain ⟨_,_⟩:=gT r q;have:=gV r q;have h8:(m5S r q).card=4:=by omega
     exact ⟨r,mem_filter.mpr ⟨mem_univ _,h5,h8⟩,by rw[eq_of_subset_of_card_le h0 (by rw[card_sdiff_of_subset hfU,h6,hb,h8]),Finset.sdiff_sdiff_eq_self hfU]⟩)
lemma gW {m:ℕ} (hc:Fintype.card V=2*m) (hm:4≤ m):zO (V:=V) (zQ m)*zO (zQ m) =
     ((m*(m-1):ℕ):ℝ)•(1:Matrix (PM V) (PM V) ℝ)+zO (zQ m)+(3:ℝ)•zO (dy m)+(2:ℝ)•zO (xb m):=by
 classical
 ext p q
 simp only[Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,zO,gb hc (by omega),mq hc (by omega)]
 rw[show (∑ r:PM V,(if (m5S p r).card=4 then (1:ℝ) else 0)*(if (m5S r q).card=4 then 1 else 0))=((m5K p q).card:ℝ) by
   rw[m5K,← gS];exact sum_congr rfl fun _ _=>by split_ifs<;>simp_all]
 have h3:(m5S p q).card≠8→¬ zj (xb m) p q:=fun hb h=>hb (ms hc hm h)
 have hK0 (h:∀ r,(m5S p r).card=4→(m5S r q).card=4→ False):(m5K p q).card=0:=by rw[m5K,card_eq_zero,filter_eq_empty_iff];exact fun r _ hr=>h r hr.1 hr.2
 by_cases hle:(m5S p q).card≤8
 · rcases gp hle with h0 | h4 | h6 | h8
   · obtain rfl:=gB h0
     rw[show m5K p p=univ.filter (zj (zQ m) p) by ext r;simp[m5K,gb hc (by omega),ml r p],zJ hc _ p,be (by omega)];simp[h0,h3 (by omega)]
   · rw[mT h4];simp[fV (by omega:(m5S p q).card≠0),h4,h3 (by omega)]
   · rw[mU h6];simp[fV (by omega:(m5S p q).card≠0),h6,h3 (by omega)]
   · have h7 := fV (by omega : (m5S p q).card ≠ 0)
     have hd (r) (hr:r∈ m5K p q):Disjoint (m5S p r) (m5S r q):=by
       rcases (mem_filter.mp hr).2 with ⟨h1,h2⟩;have hi:=card_union_add_card_inter (m5S p r) (m5S r q);rw[gD h7 h1 h2,h8,h1,h2] at hi;exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
     by_cases h22:zj (xb m) p q
     · have hh:(m5K p q).card=2:=by
         rw[show (2:ℕ)=(xb m).count 2 by simp[xb,count_replicate],← kP h22 (by omega)]
         refine card_bij (fun r _=>m5S p r) (fun r hr=>by
           have hj:=hd r hr;have h5:=(mem_filter.mp hr).2.1;have hqr (u) (hu:u∈ m5S p r):q.val u=r.val u:=bL (disjoint_left.mp hj hu)
           have h9:zh (m5S p r) q:=fun u hu=>by rw[hqr u hu];exact ci p r u hu
           have hb:(zd _ ⟨p,bB p r⟩).1≠(zd _ ⟨q,h9⟩).1:=fun h=>by
             obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < (m5S p r).card);exact (yK p r u).mp hu ((hqr u hu).symm.trans (gA h hu).symm)
           exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h5⟩,bB p r,h9,fW (by rw[Fintype.card_coe,h5]) hb⟩)
           (fun r1 h1 r2 h2 e=>kv fun u=>if hu:u∈ m5S p r1 then (bL (disjoint_left.mp (hd r1 h1) hu)).symm.trans (bL (disjoint_left.mp (hd r2 h2) (e ▸ hu))) else (bL hu).trans (bL (e ▸ hu)).symm)
           (fun A hA=>by
             simp only[kJ,mem_filter,mem_powersetCard,subset_univ,true_and] at hA;rcases hA with ⟨ha,hg,h9,hn⟩
             let pA:=(zd A ⟨p,hg⟩).1;let qA:=(zd A ⟨q,h9⟩).1;let r:=((zd A).symm (qA,(zd A ⟨p,hg⟩).2)).val
             have he:A⊆ m5S p q:=fun u hu=>by
               have hk:=(gb (m:=2) (by rw[Fintype.card_coe,ha]) (by omega) pA qA).mp (by simpa [zQ] using hn)
               exact (yK p q u).mpr fun h=>(yK pA qA ⟨u,hu⟩).mp (eq_univ_of_card _ (by rw[hk,Fintype.card_coe,ha]) ▸ mem_univ (⟨u,hu⟩:{w:V // w∈ A})) (Subtype.ext h)
             have hf:m5S p r=A:=by
               ext u;rw[yK];by_cases hu:u∈ A
               · simp[r,qA,hu,z0,(yK p q u).mp (he hu)]
               · simp[r,hu,zK]
             have hl:m5S r q=m5S p q \ A:=by ext u;rw[yK,mem_sdiff,yK];by_cases hu:u∈ A<;>simp[r,qA,hu,z0,zK]
             exact ⟨r,mem_filter.mpr ⟨mem_univ _,hf ▸ ha,by rw[hl,card_sdiff_of_subset he,h8,ha]⟩,hf⟩)
       rw[hh];simp[h7,h8,h22]
     · rw[hK0 fun r h5 hr2=>h22 ((mr hc hm p q).mpr (by
         rw [show p.val * q.val = (p.val * r.val) * (r.val * q.val) by rw [mul_assoc, ← mul_assoc r.val, kd, one_mul],
           (Equiv.Perm.disjoint_iff_disjoint_support.mpr (hd r (mem_filter.mpr ⟨mem_univ _,h5,hr2⟩))).cycleType_mul,lL (Or.inl rfl) h5,lL (Or.inl rfl) hr2];decide))]
       simp[h7,h8,h22]
 · have h7 := fV (by omega : (m5S p q).card ≠ 0)
   rw[hK0 fun r h5 hr2=>by have:=(gD h7 h5 hr2 ▸ card_union_le (m5S p r) (m5S r q):(m5S p q).card≤(m5S p r).card+(m5S r q).card);omega]
   simp[h7,h3 (by omega),show (m5S p q).card≠4 by omega,show (m5S p q).card≠6 by omega]
lemma fq (hcard:Fintype.card V=2*4):xS (V:=V) 2=(6:ℝ)•(1:Matrix (PM V) (PM V) ℝ)+zO (zQ 4):=by
 classical
 ext p q
 simp only[xS,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,zO,gb hcard (by omega)]
 set E:=z9 p ∩ z9 q;have hE:E⊆ z9 p:=inter_subset_left
 have h0:(∑ M:zB V 2,kU M p*kU M q)=((E.card.choose 2):ℝ):=by
   rw[show (∑ M:zB V 2,kU M p*kU M q)=((univ.filter fun M:zB V 2=>zP M p∧zP M q).card:ℝ) by rw[← gS];exact sum_congr rfl fun _ _=>by simp only[kU];split_ifs<;>simp_all,← card_powersetCard];congr 1
   refine card_bij (fun M _ => M.val) (fun M hM => by simp only [mem_filter, mem_univ, true_and, zw] at hM; exact mem_powersetCard.mpr ⟨subset_inter hM.1 hM.2, M.property.1⟩)
     (fun _ _ _ _ h=>Subtype.ext h) (fun S hS=>by
       rw[mem_powersetCard] at hS;have hp:=hS.1.trans hE;have hq:=hS.1.trans inter_subset_right
       exact ⟨⟨S,hS.2,fun e he=>((zl p e).mp (hp he)).1,(zI p).subset (coe_subset.mpr hp)⟩,mem_filter.mpr ⟨mem_univ _,(zw _ _).mpr hp,(zw _ _).mpr hq⟩,rfl⟩)
 have hc:E.card=(8-(m5S p q).card)/2:=by
   have hU:E.biUnion id=(m5S p q)ᶜ:=by
     ext u;simp only[E,mem_biUnion,mem_inter,id_eq,mem_compl,yK,not_ne_iff]
     exact ⟨fun ⟨e,⟨hp,hq⟩,hu⟩=>la ((zl p e).mp hp).1 ((zl p e).mp hp).2 ((zl q e).mp hq).2 hu,
       fun e=>⟨{u,p.val u},⟨mem_image.mpr ⟨u,mem_univ u,rfl⟩,by rw[← e];exact mem_image.mpr ⟨u,mem_univ u,rfl⟩⟩,by simp⟩⟩
   have h:=lK ((zI p).subset (coe_subset.mpr hE)) fun e he=>((zl p e).mp (hE he)).1
   rw[hU,card_compl,hcard] at h;omega
 rw[h0,hc]
 rcases gp (p:=p) (q:=q) ((card_le_univ _).trans (by rw[hcard])) with h | h | h | h
 · obtain rfl:=gB h;rw[h];norm_num [show Nat.choose 4 2=6 by decide]
 all_goals (have hne:=fV (by omega:(m5S p q).card≠0);rw[h];norm_num [hne])
lemma gX:(54:ℝ)*(1/((Nat.choose 4 2:ℝ)*zA 2*zA (4-2)))=1:=by rw[show 4-2=2 by rfl,show Nat.choose 4 2=6 by decide,show zA 2=3 by decide];norm_num
lemma fr (hcard:Fintype.card V=2*4):(54:ℝ)•xd (V:=V) 4 2 =
     (6:ℝ)•(1:Matrix (PM V) (PM V) ℝ)+(2:ℝ)•zO (zQ 4)+(2:ℝ)•zO ({2,2}:Multiset ℕ):=by
 classical
 ext p q
 simp only[Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,smul_eq_mul,xd,zO,gb hcard (by omega)]
 let F:=((univ:Finset V).powersetCard 4).filter fun S=>zh S p∧zh S q
 rw[← mul_assoc,gX,one_mul,show (2*2:ℕ)=4 from rfl,gS];change (F.card:ℝ)=_
 have hne2 (T:Finset V) (hT:T⊆ m5S p q) (hp:zh T p) (hq:zh T q):T.card≠2:=fun h2=>by
   obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < T.card);exact (yK p q u).mp (hT hu) (la h2 hp hq hu)
 have hIU (S) (hS:S∈ F):(S ∩ m5S p q).card=0∨(S ∩ m5S p q).card=4:=by
   simp only[F,mem_filter,mem_powersetCard,subset_univ,true_and] at hS
   obtain ⟨_,_⟩:=hZ (S ∩ m5S p q) p.val (gC hS.2.1 (bB p q)) (fun u _=>zf p u) (fun u _=>qC p u)
   have:=hne2 _ inter_subset_right (gC hS.2.1 (bB p q)) (gC hS.2.2 (ci p q));have:(S ∩ m5S p q).card≤4:=hS.1 ▸ card_le_card inter_subset_left;omega
 have h5:(m5S p q).card≠8→¬ zj ({2,2}:Multiset ℕ) p q:=fun h7 h=>h7 (ms hcard (by omega) (by simpa [xb] using h))
 rcases gp (p:=p) (q:=q) ((card_le_univ _).trans (by rw[hcard])) with h0 | h
 · obtain rfl:=gB h0
   rw[show F=((univ:Finset V).powersetCard (2*2)).filter fun S=>zh S p by ext S;simp[F],mw hcard (by omega) p,show Nat.choose 4 2=6 by decide]
   simp only[h0,ite_true,h5 (by omega),ite_false];norm_num
 · have h3 := fV (by rcases h with h | h | h <;> omega : (m5S p q).card ≠ 0)
   rcases h with h4 | h6 | h8
   · have hF:F={m5S p q,(m5S p q)ᶜ}:=by
       ext S;simp only[F,mem_filter,mem_powersetCard,subset_univ,true_and,mem_insert,mem_singleton]
       refine ⟨fun hS => (hIU S (by simpa [F] using hS)).elim
         (fun hi0=>Or.inr (eq_of_subset_of_card_le (subset_compl_iff_disjoint_right.mpr (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hi0))) (by rw[card_compl,hcard,h4,hS.1])))
         (fun hi4=>Or.inl (eq_of_subset_of_card_le (eq_of_subset_of_card_le (inter_subset_right (s₁:=S) (s₂:=m5S p q)) (by omega) ▸ inter_subset_left) (by rw[h4,hS.1])).symm),
         fun h=>h.elim (fun e=>e ▸ ⟨h4,bB p q,ci p q⟩) (fun e=>e ▸ ⟨by rw[card_compl,hcard,h4],mm (bB p q),mm (ci p q)⟩)⟩
     have h7:m5S p q≠(m5S p q)ᶜ:=fun h=>by obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < (m5S p q).card);exact mem_compl.mp (h ▸ hu) hu
     rw[hF,card_pair h7];simp only[h3,h4,h5 (by omega),ite_true,ite_false];norm_num
   · have h9:F.card=0:=by
       rw[card_eq_zero,filter_eq_empty_iff];intro S hS ⟨hp,hq⟩;have h1:=(mem_powersetCard.mp hS).2
       rcases hIU S (mem_filter.mpr ⟨hS,hp,hq⟩) with hi0 | hi4
       · have:=card_le_card (subset_compl_iff_disjoint_right.mpr (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hi0)));rw[card_compl,hcard,h6,h1] at this;omega
       · exact hne2 (m5S p q \ S) sdiff_subset (gU (bB p q) hp) (gU (ci p q) hq) (by have:=card_sdiff_add_card_inter (m5S p q) S;rw[inter_comm,hi4,h6] at this;omega)
     rw[h9];simp only[h3,h6,h5 (by omega),ite_false];norm_num
   · have hU : m5S p q = univ := eq_univ_of_card _ (by rw [h8, hcard])
     have hr1 (S:Finset V) (h1:S.card=4) (hp:zh S p) (hq:zh S q):zj ({2}:Multiset ℕ) (zd S ⟨p,hp⟩).1 (zd S ⟨q,hq⟩).1:=
       fW (by rw[Fintype.card_coe,h1]) fun h=>by obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < S.card);exact (yK p q u).mp (hU ▸ mem_univ u) (gA h hu).symm
     by_cases h22:zj ({2,2}:Multiset ℕ) p q
     · rw [show F = kJ p q 2 by ext S; simp only [F, kJ, mem_filter, mem_powersetCard, subset_univ, true_and]; exact ⟨fun ⟨h1, hp, hq⟩ => ⟨h1, hp, hq, hr1 S h1 hp hq⟩, fun ⟨h1, hp, hq, _⟩ => ⟨h1, hp, hq⟩⟩,
         kP h22 (by omega),show ({2,2}:Multiset ℕ).count 2=2 by decide];simp only[h3,h8,h22,ite_true,ite_false];norm_num
     · have h9:F.card=0:=by
         rw[card_eq_zero,filter_eq_empty_iff];intro S hS ⟨hp,hq⟩;have h1:=(mem_powersetCard.mp hS).2
         have ha:Fintype.card {w:V // w∉ S}=4:=by rw[Fintype.card_subtype_compl,Fintype.card_coe,h1,hcard]
         have hb:zj ({2}:Multiset ℕ) (zd S ⟨p,hp⟩).2 (zd S ⟨q,hq⟩).2:=
           fW ha fun h=>by obtain ⟨u⟩:=Fintype.card_pos_iff.mp (by omega:0 < Fintype.card {w:V // w∉ S});exact (yK p q u.1).mp (hU ▸ mem_univ u.1) (congr_arg (fun z:PM _=>(z.val u).1) h).symm
         exact h22 ((zy _ _ _).mpr (by rw[km S ⟨p,hp⟩ ⟨q,hq⟩,(zy _ _ _).mp (hr1 S h1 hp hq),(zy _ _ _).mp hb];decide))
       rw[h9];simp only[h3,h8,h22,ite_false];norm_num
omit [DecidableEq V] in
lemma lb (A B:Matrix (PM V) (PM V) ℝ) (y:PM V→ℝ):zg (A+B) y=zg A y+zg B y:=by simp[zg,Matrix.add_mulVec,dotProduct_add]
omit [DecidableEq V] in
lemma lc (c:ℝ) (A:Matrix (PM V) (PM V) ℝ) (y:PM V→ℝ):zg (c•A) y=c*zg A y:=by simp[zg,Matrix.smul_mulVec,dotProduct_smul]
lemma ld (y:PM V→ℝ):zg (1:Matrix (PM V) (PM V) ℝ) y=zc y:=by simp[zg,zv]
open Classical in
lemma mV {W:Type*} [Fintype W] [DecidableEq W] (y:PM W→ℝ) :
   (54:ℝ)*zg (xd 4 2) y=∑ S∈(univ:Finset W).powersetCard 4,(∑ p:PM W,if zh S p then y p else 0)^2:=by
 simp only[zg,dotProduct,Matrix.mulVec,xd,mul_sum,sum_mul];rw[sum_comm];conv_lhs=>arg 2;ext q;rw[sum_comm]
 rw[sum_comm];refine sum_congr rfl fun S _ => ?_;rw[sq,sum_mul];refine sum_congr rfl fun p _ => ?_;rw[mul_sum];refine sum_congr rfl fun q _ => ?_
 by_cases h1:zh S p<;>by_cases h2:zh S q
 · simp only[h1,h2,and_self,ite_true];linear_combination (y p*y q)*gX
 all_goals simp[h1,h2]
noncomputable def d4 (A B:Finset V):Finset {w:V // w∉ B}:=A.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
omit [Fintype V] in
lemma lf {A B:Finset V} (hd:Disjoint A B):(d4 A B).image Subtype.val=A:=by
 ext u;simp only[d4,mem_image,mem_preimage];exact ⟨fun ⟨_,hw,h⟩=>h ▸ hw,fun hu=>⟨⟨u,disjoint_left.mp hd hu⟩,hu,rfl⟩⟩
omit [Fintype V] in
lemma my {A B:Finset V} (hd:Disjoint A B):(d4 A B).card=A.card:=by rw[← card_image_of_injective _ Subtype.val_injective,lf hd]
omit [Fintype V] in
lemma mW (A:Finset V) (B:Finset {w:V // w∉ A}):d4 (B.image Subtype.val) A=B:=by ext z;simp[d4,z.property]
omit [Fintype V] in
lemma mz {A:Finset V} (B:Finset {w:V // w∉ A}):Disjoint (B.image Subtype.val) A:=
 disjoint_left.mpr fun _ hu=>by rcases mem_image.mp hu with ⟨w,_,rfl⟩;exact w.property
lemma mX (A:Finset V) (k:ℕ) (f:Finset V→ℝ):(∑ B'∈(univ:Finset {w:V // w∉ A}).powersetCard k,f (B'.image Subtype.val))=∑ B∈(univ:Finset V).powersetCard k,if Disjoint A B then f B else 0:=by
 rw[← sum_filter];refine sum_bij (fun B' _=>B'.image Subtype.val)
   (fun B' h=>mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw[card_image_of_injective _ Subtype.val_injective,(mem_powersetCard.mp h).2]⟩,(mz B').symm⟩)
   (fun _ _ _ _ h=>image_injective Subtype.val_injective h)
   (fun B h=>by rcases mem_filter.mp h with ⟨h1,h2⟩;exact ⟨d4 B A,mem_powersetCard.mpr ⟨subset_univ _,by rw[my h2.symm,(mem_powersetCard.mp h1).2]⟩,lf h2.symm⟩)
   (fun _ _=>rfl)
lemma gY {m:ℕ} (hc:Fintype.card V=2*m) (hm:2≤ m) (y:PM V→ℝ):zg (xy m 2) y=(1/3:ℝ)*zc y+(2/(3*(m:ℝ)*((m:ℝ)-1)))*zg (zO (zQ m)) y:=by have h:=congr_arg (fun M=>zg M y) (bx hc hm);simp only[lb,lc,ld] at h;exact h
lemma y9 {V:Type u} [Fintype V] [DecidableEq V] (hcard:Fintype.card V=2*5) (hM8:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*4→∀ y:PM W→ℝ,y∈ zm 1→ zg (zO (zQ 4)) y≤(27/4:ℝ)*zg (xd 4 2) y-zc y) (hM6:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*3→∀ y:PM W→ℝ,y∈ zm 0→ zg (xS 1) y≤4*zc y) {x:PM V→ℝ} (hx:x∈ zm 2):zg (zO (zQ 5)) x≤0:=by
 classical
 have h4:=kh hcard (mg (by omega)) mh x
 rw[show (zQ 5).count 1=3 by decide,show (zQ 5).erase 1=zQ 4 by decide,Nat.cast_ofNat] at h4
 have h7:(3:ℝ)*zg (zO (zQ 5)) x≤(1/8:ℝ)*(∑ e:xx V,(54:ℝ)*zg (xd 4 2) (ze e x))-(∑ e:xx V,zc (ze e x)):=by
   rw[← h4,mul_sum,← sum_sub_distrib];refine sum_le_sum fun e _ => ?_
   linarith [hM8 (by rw[Fintype.card_subtype_compl,Fintype.card_coe,e.property,hcard]) (ze e x) (kb e hx)]
 set P4:=(univ:Finset V).powersetCard 4;let yS (S:Finset V) (b:PM {w:V // w∉ S}):ℝ:=∑ a:PM {w:V // w∈ S},zo S x (a,b)
 have h5:(∑ e:xx V,(54:ℝ)*zg (xd 4 2) (ze e x))=∑ S∈ P4,zg (xS 1) (yS S):=by
   have hL (e:xx V):(54:ℝ)*zg (xd 4 2) (ze e x) =
       ∑ S∈ P4,if Disjoint e.val S then (∑ p,if z5 e.val p∧zh S p then x p else 0)^2 else 0:=by
     rw[mV,← mX e.val 4];refine sum_congr rfl fun S' _=>congr_arg (·^2) ?_
     simp only[ze];rw[← (zk e).sum_comp];simp only[Equiv.symm_apply_apply]
     have hi (p:{p:PM V // z5 e.val p}):zh S' (zk e p)↔zh (S'.image Subtype.val) p.val:=
       ⟨fun h u hu => by rcases mem_image.mp hu with ⟨w, hw, rfl⟩; exact mem_image.mpr ⟨(zk e p).val w, h w hw, rfl⟩,
        fun h w hw=>by rcases mem_image.mp (h w.val (mem_image.mpr ⟨w,hw,rfl⟩)) with ⟨z,hz,eq⟩;rwa [show (zk e p).val w=z from Subtype.ext eq.symm]⟩
     simp_rw[hi];exact mj (z5 e.val) (zh (S'.image Subtype.val)) x
   rw[sum_congr rfl fun e _=>hL e,sum_comm];refine sum_congr rfl fun S _ => ?_;rw[kX,zc,← sum_filter]
   refine sum_bij (fun e he => ⟨{d4 e.val S}, by simp [my (mem_filter.mp he).2, e.property]⟩) (fun _ _ => mem_univ _)
     (fun e1 h1 e2 h2 hM=>Subtype.ext<|by have h:=congr_arg (image Subtype.val) (singleton_injective (congr_arg Subtype.val hM));rwa [lf (mem_filter.mp h1).2,lf (mem_filter.mp h2).2] at h)
     (fun M _=>by obtain ⟨e',he'⟩:=card_eq_one.mp M.property.1;exact ⟨⟨e'.image Subtype.val,by rw[card_image_of_injective _ Subtype.val_injective,M.property.2.1 e' (he' ▸ mem_singleton_self e')]⟩,mem_filter.mpr ⟨mem_univ _,mz e'⟩,Subtype.ext (by simp[he',mW])⟩)
     (fun e he=>congr_arg (·^2)<|by
       symm;simp only[mem_filter,mem_univ,true_and] at he;simp only[xc,kU,zP,yS,mem_singleton,forall_eq,mul_sum,ite_mul,one_mul,zero_mul]
       rw[sum_comm,← Fintype.sum_prod_type (f:=fun pq:PM {w:V // w∈ S}×PM {w:V // w∉ S}=>if z5 (d4 e.val S) pq.2 then zo S x pq else 0)]
       simp only[zo];rw[← (zd S).sum_comp];simp only[Equiv.symm_apply_apply]
       have hi (p:{p:PM V // zh S p}):z5 (d4 e.val S) (zd S p).2↔z5 e.val p.val:=
         ⟨fun h u hu=>by simpa [d4] using h ⟨u,disjoint_left.mp he hu⟩ (by simpa [d4] using hu),fun h w hw=>by simp only[d4,mem_preimage] at hw ⊢;exact h w.val hw⟩
       simp_rw[hi];rw[mj (zh S) (z5 e.val) x];exact sum_congr rfl fun p _=>by simp[and_comm])
 have h6:∀ S∈ P4,p01 (zo S x)=0:=by
   have hs:=kT hcard (by omega:2≤5) x
   rw[show 5-2=3 by rfl,kz hcard (by norm_num:3≤5) (by norm_num:1≤3) (by norm_num) (by norm_num) hx,mul_zero] at hs
   exact fun S hS=>(qV _).mp ((sum_eq_zero_iff_of_nonneg fun _ _=>zu _).mp hs S hS)
 have ha:(∑ S∈ P4,zg (xS 1) (yS S))≤4*∑ S∈ P4,zc (yS S):=by
   rw[mul_sum];refine sum_le_sum fun S hS => ?_
   have hC:Fintype.card {w:V // w∉ S}=2*3:=by rw[Fintype.card_subtype_compl,Fintype.card_coe,hcard,(mem_powersetCard.mp hS).2]
   refine hM6 hC (yS S) (by rw[qL];simp only[yS];rw[sum_comm];obtain ⟨b0⟩:=xQ hC;refine sum_eq_zero fun a _ => ?_;have h0:=congr_fun (h6 S hS) (a,b0);simp only[p01,Pi.zero_apply,kI 3 hC,div_eq_zero_iff] at h0;exact h0.resolve_right (by norm_num))
 have hb:∑ S∈ P4,zc (yS S)=30*zg (xy 5 2) x:=by
   have h3 (S) (hS:S∈ P4):zc (yS S)=3*zc (p10 (zo S x)):=by
     have hm:=kI 2 (by rw[Fintype.card_coe,(mem_powersetCard.mp hS).2]:Fintype.card {w:V // w∈ S}=2*2)
     simp only[zc,p10,yS,Fintype.sum_prod_type,hm];rw[sum_comm,mul_sum];exact sum_congr rfl fun _ _=>by simp[sum_const,hm];ring
   have h8:(Nat.choose 5 2:ℝ)=10:=by norm_cast
   rw[sum_congr rfl h3,← mul_sum,show P4=(univ:Finset V).powersetCard (2*2) from rfl,qv hcard (by omega:2≤5) x,h8];ring
 have hQ:=gY hcard (by omega) x;have h9:=ky hcard x;rw[h5,h9] at h7;push_cast at h7 hQ;linarith
lemma dX (hcard:Fintype.card V=2*6):(300:ℝ)•xy (V:=V) 6 3 =
     (20:ℝ)•(1:Matrix (PM V) (PM V) ℝ)+(4:ℝ)•zO (zQ 6)+zO (dy 6):=by
 classical
 have h3:(300:ℝ)*(1/((Nat.choose 6 3:ℝ)*zA 3))=1:=by rw[show Nat.choose 6 3=20 by decide,show zA 3=15 by decide];norm_num
 ext p q
 simp only[Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,smul_eq_mul,xy,zO,gb hcard (by omega),mq hcard (by omega)]
 let F:=((univ:Finset V).powersetCard 6).filter fun S=>zh S p∧zh S q∧m5S p q⊆ S
 rw[← mul_assoc,h3,one_mul,show (∑ S∈(univ:Finset V).powersetCard (2*3),if zh S p∧zh S q∧(∀ u∉ S,q.val u=p.val u) then (1:ℝ) else 0)=(F.card:ℝ) by
   rw[← gS];refine sum_congr rfl fun S _ => ?_
   have hi:(∀ u∉ S,q.val u=p.val u)↔m5S p q⊆ S:=⟨fun h u hu=>by by_contra hn;exact (yK p q u).mp hu (h u hn),fun h u hu=>bL fun h1=>hu (h h1)⟩
   simp only[hi]]
 obtain ⟨_,_⟩:=gT p q;have:=gV p q
 by_cases h0:(m5S p q).card=0
 · obtain rfl:=gB h0;rw[show F=((univ:Finset V).powersetCard (2*3)).filter fun S=>zh S p by ext S;simp[F,m5S,kd],mw hcard (by omega) p,show Nat.choose 6 3=20 by decide];simp[h0]
 · have h5:=fV h0
   by_cases h4:(m5S p q).card=4
   · have hs:zi (m5S p q) p⊆ z9 p:=filter_subset _ _
     have ho:(z9 p \ zi (m5S p q) p).card=4:=by rw[card_sdiff_of_subset hs,xz hcard p,mv (k:=2) h4 (bB p q)]
     have h7:F.card=4:=by
       rw[← ho];refine card_bij (fun S _=>S \ m5S p q) (fun S hS=>by
         simp only[F,mem_filter,mem_powersetCard,subset_univ,true_and] at hS
         have h2:(S \ m5S p q).card=2:=by rw[card_sdiff_of_subset hS.2.2.2,hS.1,h4]
         rw[mem_sdiff,zl,zi,mem_filter]
         exact ⟨⟨h2,gU hS.2.1 (bB p q)⟩,fun h=>by obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < (S \ m5S p q).card);exact (mem_sdiff.mp hu).2 (h.2 hu)⟩)
         (fun S1 h1 S2 h2 e=>by simp only[F,mem_filter] at h1 h2;rw[← sdiff_union_of_subset h1.2.2.2,e,sdiff_union_of_subset h2.2.2.2])
         (fun e he=>by
           rw[mem_sdiff,zl,zi,mem_filter] at he
           have hd:Disjoint e (m5S p q):=disjoint_left.mpr fun u hu hU=>he.2 ⟨(zl p e).mpr he.1,by rw[kj he.1.1 p he.1.2 hu];exact insert_subset hU (singleton_subset_iff.mpr (bB p q u hU))⟩
           exact ⟨e ∪ m5S p q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_union_of_disjoint hd, he.1.1, h4]⟩,
             fun u hu=>(mem_union.mp hu).elim (fun h=>mem_union_left _ (he.1.2 u h)) (fun h=>mem_union_right _ (bB p q u h)),
             fun u hu=>(mem_union.mp hu).elim (fun h=>by rw[bL (disjoint_left.mp hd h)];exact mem_union_left _ (he.1.2 u h)) (fun h=>mem_union_right _ (ci p q u h)),
             subset_union_right⟩,union_sdiff_cancel_right hd⟩)
     rw[h7];simp[h5,h4]
   · by_cases h6:(m5S p q).card=6
     · rw[show F={m5S p q} by ext S;simp only[F,mem_filter,mem_powersetCard,subset_univ,true_and,mem_singleton];exact ⟨fun ⟨hS6,_,_,hs⟩=>(eq_of_subset_of_card_le hs (by rw[hS6,h6])).symm,by rintro rfl;exact ⟨h6,bB p q,ci p q,Subset.refl _⟩⟩,card_singleton];simp[h5,h6]
     · rw[show F.card=0 by rw[card_eq_zero,filter_eq_empty_iff];intro S hS ⟨_,_,hs⟩;have:=card_le_card hs;rw[(mem_powersetCard.mp hS).2] at this;omega];simp[h5,h4,h6]
lemma yk (hcard:Fintype.card V=2*6) (hT6:∀ y:PM V→ℝ,y∈ zm 3→ zg (zO (zQ 6)) y≤0) {x:PM V→ℝ} (hx:x∈ zm 3):zg (zO (xb 6)) x≤45*zc x:=by
 let T:=zO (V:=V) (zQ 6);have h4:T.transpose=T:=qg _
 have h7:=ka hcard (by omega:3≤6) h4 (kg (zQ 6))
 have hTr (y) (hy:y∈ zm 3) : -(15:ℝ)*zc y≤ zg T y∧zg T y≤0:=⟨by
   have hs:=qv hcard (by omega:2≤6) y
   have:0≤∑ S∈(univ:Finset V).powersetCard (2*2),zc (p10 (zo S y)):=sum_nonneg fun _ _=>zu _
   have hQ:=gY hcard (by omega) y;have h9:(Nat.choose 6 2:ℝ)=15:=by norm_cast
   push_cast at hQ;nlinarith,hT6 y hy⟩
 let M:Matrix (PM V) (PM V) ℝ:=T+(15/2:ℝ)•1
 have h5:M.transpose=M:=by simp[M,Matrix.transpose_add,Matrix.transpose_smul,h4]
 have hMi (y) (hy:y∈ zm 3):M.mulVec y∈ zm 3:=by simp only[M,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec];exact Submodule.add_mem _ (h7 y hy) (Submodule.smul_mem _ _ hy)
 have hMr (y) (hy:y∈ zm 3) : -(15/2:ℝ)*zc y≤ zg M y∧zg M y≤(15/2:ℝ)*zc y:=by
   have:zg M y=zg T y+(15/2:ℝ)*zc y:=by simp only[M,lb,lc,ld]
   have ⟨a,b⟩:=hTr y hy;constructor<;>linarith
 have h3:zg (M*M) x≤(225/4:ℝ)*zc x:=by
   let u:=M.mulVec x;have h1:=(hMr (u+(15/2:ℝ)•x) (Submodule.add_mem _ (hMi x hx) (Submodule.smul_mem _ _ hx))).2;have h2:=(hMr (u+(-(15/2):ℝ)•x) (Submodule.add_mem _ (hMi x hx) (Submodule.smul_mem _ _ hx))).1
   have hqs (d:ℝ):zg M (d•x)=d^2*zg M x:=by simp only[zg,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul];ring
   have hdu (d:ℝ):dotProduct u (M.mulVec (d•x))=d*zc u:=by simp only[Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,← zv,u]
   have ha:zc (u+(15/2:ℝ)•x)+zc (u+(-(15/2):ℝ)•x)=2*zc u+2*(225/4:ℝ)*zc x:=by
     simp only[zc,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← sum_add_distrib,mul_sum];exact sum_congr rfl fun _ _=>by ring
   rw[kH h5,hdu,hqs] at h1 h2
   rw[show zg (M*M) x=zc u by rw[zg,← Matrix.mulVec_mulVec,zC h5,zv]];linarith
 have h0:zg (M*M) x=zg (T*T) x+15*zg T x+(225/4:ℝ)*zc x:=by
   rw[show M*M=T*T+(15:ℝ)•T+(225/4:ℝ)•(1:Matrix (PM V) (PM V) ℝ) by simp only[M,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one];ext p q;simp;ring]
   simp only[lb,lc,ld]
 have hb:zg (xy 6 3) x=0:=kz hcard (by norm_num:3≤6) (by norm_num:1≤4) (by norm_num) (by norm_num) hx
 have h8:=congr_arg (fun A=>zg A x) (dX hcard);have h6:=congr_arg (fun A=>zg A x) (gW hcard (by omega))
 simp only[lb,lc,ld] at h8 h6;norm_num at h6;have ⟨hlo,_⟩:=hTr x hx;linarith
end BaseCases
end
section
open Finset
noncomputable def qE (n r1:ℕ):ℝ:=
 ((2*(n:ℝ)-1)*(r1:ℝ)-(n:ℝ))/(2*(n:ℝ)*((n:ℝ)-1))
lemma xw (n:ℕ):qE n 2=(3*(n:ℝ)-2)/(2*(n:ℝ)*((n:ℝ)-1)):=by unfold qE;ring
lemma xI {n:ℕ} (hn:2≤ n):0 < qE n 2:=by
 rw[xw];have:(2:ℝ)≤ n:=by exact_mod_cast hn
 exact div_pos (by linarith) (by nlinarith)
noncomputable def kr (m:ℕ):ℝ:=
 if m=3 then 1/4
 else if m≤6 then 1/6
 else if m=7 then 3/20
 else if m=8 then 27/200
 else if m=9 then 121/1000
 else if m=10 then 11/100
 else if m=11 then 1/10
 else 11/(10*(m:ℝ))
lemma qR {m:ℕ} (hm:12≤ m):kr m=11/(10*(m:ℝ)):=by unfold kr;split_ifs<;>first | omega | rfl
lemma xD {m:ℕ} (hm:3≤ m):0≤ kr m∧kr m≤1:=by
 by_cases h12:12≤ m
 · rw [qR h12]; have : (12 : ℝ) ≤ m := by exact_mod_cast h12
   exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
 · interval_cases m<;>norm_num [kr]
lemma wa {m:ℕ} (hm:3≤ m):1/(2*((m:ℝ)-1))≤ kr m:=by
 by_cases h12:12≤ m
 · rw [qR h12]; have : (12 : ℝ) ≤ m := by exact_mod_cast h12
   rw[div_le_div_iff₀ (by linarith) (by linarith)];linarith
 · interval_cases m<;>norm_num [kr]
lemma wB {m:ℕ} (hm:3≤ m):kr m≤ qE (m+2) 2:=by
 rw[xw];by_cases h12:12≤ m
 · rw [qR h12]; have : (12 : ℝ) ≤ m := by exact_mod_cast h12
   push_cast;rw[div_le_div_iff₀ (by linarith) (by nlinarith)];nlinarith
 · interval_cases m<;>norm_num [kr]
lemma wC {m:ℕ} (hm:7≤ m):105/(100*(m:ℝ))≤ kr m:=by
 by_cases h12:12≤ m
 · rw [qR h12]; have : (12 : ℝ) ≤ m := by exact_mod_cast h12
   rw[div_le_div_iff₀ (by linarith) (by linarith)];linarith
 · interval_cases m<;>norm_num [kr]
lemma xZ {a b p:ℝ} (hp:0≤ p) (h:b-a=p):a≤ b:=by linarith
lemma bQ {n c:ℕ} (h:c≤ n):∃ r:ℝ,0≤ r∧(n:ℝ)=r+(c:ℝ):=
 ⟨(n:ℝ)-c,sub_nonneg.mpr (by exact_mod_cast h),by ring⟩
lemma fs {y c:ℝ} (hy0:0≤ y) (hyc:y≤ c) (hy4:y≤4):(1-y)^4≤1-(4-6*c)*y:=
 xZ (p:=6*y*(c-y)+y^3*(4-y)) (add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (pow_nonneg hy0 3) (by linarith))) (by ring)
lemma cX {n:ℕ} (hn:30≤ n):(((n:ℝ)-2)/((n:ℝ)-4/5))^4≤1-(9/2:ℝ)/((n:ℝ)-4/5):=by
 have hR:(30:ℝ)≤ n:=by exact_mod_cast hn
 have hM:(0:ℝ) < n-4/5:=by linarith
 have h:=fs (y:=(6/5:ℝ)/(n-4/5)) (c:=1/24) (by positivity) ((div_le_iff₀ hM).mpr (by linarith)) ((div_le_iff₀ hM).mpr (by linarith))
 have h0:1-(6/5:ℝ)/(n-4/5)=(n-2)/(n-4/5):=by rw[one_sub_div hM.ne'];congr 1;ring
 rw[h0] at h;linarith [show (4-6*(1/24:ℝ))*((6/5:ℝ)/(n-4/5))=(9/2:ℝ)/(n-4/5) by ring]
lemma bf {m:ℕ} (hm:30≤ m):let M:ℝ:=(m:ℝ)-4/5
   let B2:ℝ:=kr (m-2)
   (1/2:ℝ)*B2+B2*(1-1/2)*(((m:ℝ)-2)/M)^4≤ kr m:=by
 dsimp only;have hu:=cX hm;have h0:0≤ kr (m-2):=(xD (by omega)).1
 calc _≤(1/2:ℝ)*kr (m-2)+kr (m-2)*(1-1/2)*(1-(9/2:ℝ)/((m:ℝ)-4/5)):=by
       linarith [mul_le_mul_of_nonneg_left hu (by linarith:0≤ kr (m-2)*(1-1/2))]
   _≤ _:=by
       rw[qR (by omega),qR (by omega),Nat.cast_sub (by omega:2≤ m)]
       obtain ⟨r,hr,hm'⟩:=bQ hm
       refine xZ (p:=(55*r+2002)/(40*(r+28)*(r+30)*(5*r+146))) (by positivity) ?_
       rw[hm'];push_cast;rw[show r+30-4/5=(5*r+146)/5 by ring,show r+30-2=r+28 by ring];field_simp;ring
lemma bg {m:ℕ} (hm:30≤ m):let M:ℝ:=(m:ℝ)-4/5
   let B2:ℝ:=kr (m-3)
   (1/4:ℝ)*B2+B2*(1-1/4)*(((m:ℝ)-3)/M)^4≤ kr m:=by
 dsimp only;have hR:(30:ℝ)≤ m:=by exact_mod_cast hm
 have hM:(0:ℝ) < m-4/5:=by linarith
 have hu:(((m:ℝ)-3)/(m-4/5))^4≤1-(77/10:ℝ)/(m-4/5):=by
   have h:=fs (y:=(11/5:ℝ)/(m-4/5)) (c:=1/12) (by positivity) ((div_le_iff₀ hM).mpr (by linarith)) ((div_le_iff₀ hM).mpr (by linarith))
   rw[show 1-(11/5:ℝ)/(m-4/5)=(m-3)/(m-4/5) by rw[one_sub_div hM.ne'];congr 1;ring] at h
   linarith [show (4-6*(1/12:ℝ))*((11/5:ℝ)/(m-4/5))=(77/10:ℝ)/(m-4/5) by ring]
 have h0:0≤ kr (m-3):=(xD (by omega)).1
 calc _≤(1/4:ℝ)*kr (m-3)+kr (m-3)*(1-1/4)*(1-(77/10:ℝ)/((m:ℝ)-4/5)):=by
       linarith [mul_le_mul_of_nonneg_left hu (by linarith:0≤ kr (m-3)*(1-1/4))]
   _≤ _:=by
       rw[qR (by omega),qR (by omega),Nat.cast_sub (by omega:3≤ m)]
       obtain ⟨r,hr,hm'⟩:=bQ hm
       refine xZ (p:=(1221*r+37686)/(80*(r+27)*(r+30)*(5*r+146))) (by positivity) ?_
       rw[hm'];push_cast;rw[show r+30-4/5=(5*r+146)/5 by ring,show r+30-3=r+27 by ring];field_simp;ring
lemma wD {m k:ℕ} (hm:30≤ m) (hk4:4≤ k) (hkm:2*k≤ m):let M:ℝ:=(m:ℝ)-4/5
   let B1:ℝ:=1/(2*((k:ℝ)-1))
   let B2:ℝ:=kr (m-k)
   B1*B2+B2*(1-B1)*(((m:ℝ)-(k:ℝ))/M)^4 +
     B1*(1-B2)*((k:ℝ)/M)^4 +
     (1-B1)*(1-B2)*((128:ℝ)/(35*(Nat.choose m 4:ℝ)))≤ kr m:=by
 intro M B1 B2;have h2:M=(m:ℝ)-4/5:=rfl
 have hj:(30:ℝ)≤ m:=by exact_mod_cast hm
 have hb:(4:ℝ)≤ k:=by exact_mod_cast hk4
 have h1:2*(k:ℝ)≤ m:=by exact_mod_cast hkm
 have h7:0 < M:=by linarith
 have hd:(0:ℝ) < m-k:=by linarith
 have h3:(0:ℝ) < m:=by linarith
 have hk:(0:ℝ) < k:=by linarith
 have he:0 < B1:=div_pos one_pos (by linarith)
 have h8:B1≤1/6:=by dsimp only[B1];rw[div_le_div_iff₀ (by linarith) (by norm_num)];linarith
 have h0:=xD (by omega:3≤ m-k)
 let x:ℝ:=((k:ℝ)-4/5)/M
 have h9:0≤ x:=div_nonneg (by linarith) h7.le
 have h4:1-x=((m:ℝ)-k)/M:=by dsimp only[x];field_simp;linarith
 have h5:(((m:ℝ)-k)/M)^4≤1-(15/8:ℝ)*x:=
   h4 ▸ xZ (mul_nonneg (mul_nonneg h9 (by have:x≤1/2:=(div_le_iff₀ h7).mpr (by linarith);linarith:0≤1/2-x)) (by positivity:0≤(x-7/4)^2+19/16)) (by ring)
 have hf:B1*B2+B2*(1-B1)*(((m:ℝ)-k)/M)^4≤ kr m-(11/40:ℝ)*k/(m*M):=by
   have hc:B1+(1-B1)*(((m:ℝ)-k)/M)^4≤1-(25/16:ℝ)*x:=by
     linarith [mul_le_mul_of_nonneg_left h5 (by linarith:0≤1-B1),mul_le_mul_of_nonneg_right (by linarith:(25/16:ℝ)≤(1-B1)*(15/8)) h9]
   calc _ ≤ B2 * (1 - (25 / 16 : ℝ) * x) := by linarith [mul_le_mul_of_nonneg_left hc h0.1]
     _≤ _:=by
       have:(0:ℝ)≤ k-4:=by linarith
       refine xZ (p:=(11/160:ℝ)*(5*m*(k-4)+4*k^2+(64/5:ℝ)*k)/(m*(m-k)*M)) (by positivity) ?_
       dsimp only[B2,x];rw[qR (by omega),qR (by omega),Nat.cast_sub (by omega:k≤ m)];field_simp;rw[h2];ring
 have hl:B1*(1-B2)*((k:ℝ)/M)^4≤(1/5:ℝ)*k/(m*M):=by
   calc _ ≤ B1 * ((k : ℝ) / M) ^ 4 := by linarith [mul_le_mul_of_nonneg_right (by linarith [h0.1] : 1 - B2 ≤ 1) (by positivity : 0 ≤ B1 * ((k : ℝ) / M) ^ 4)]
     _≤ _:=by
       dsimp only[B1];have:(0:ℝ) < k-1:=by linarith
       rw[div_pow,div_mul_div_comm,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
       have h6:4*(k:ℝ)^2≤ m^2:=by linarith [mul_le_mul h1 h1 (by positivity) (by linarith)]
       have hc:5*(m:ℝ)^3≤6*M^3:=by
         have hp:=pow_le_pow_left₀ (by positivity) (show 29/30*(m:ℝ)≤ M by linarith) 3
         linarith [show (29/30*(m:ℝ))^3=24389/27000*m^3 by ring,pow_nonneg h3.le 3]
       linarith [mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 5 * (k : ℝ) ^ 2 * m * M),
         mul_le_mul_of_nonneg_left hc (by positivity:0≤(k:ℝ)^2*M),
         mul_le_mul_of_nonneg_right (show 3*(k:ℝ)≤4*(k-1) by linarith) (by positivity:0≤2*(k:ℝ)*M^4)]
 have hn:(1-B1)*(1-B2)*((128:ℝ)/(35*(Nat.choose m 4:ℝ)))≤(3/40:ℝ)*k/(m*M):=by
   set C4:ℝ:=(Nat.choose m 4:ℝ);have ho:0 < C4:=Nat.cast_pos.mpr (Nat.choose_pos (by omega:4≤ m))
   have hg:(1-B1)*(1-B2)≤1:=by linarith [mul_le_mul (show 1-B1≤1 by linarith) (show 1-B2≤1 by linarith [h0.1]) (by linarith [h0.2]) (by norm_num)]
   calc _ ≤ 128 / (35 * C4) := by linarith [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (128 : ℝ) / (35 * C4))]
     _≤ _:=by
       have hh:24*C4=m*(m-1)*(m-2)*(m-3):=by
         have hc:((24*Nat.choose m 4:ℕ):ℝ)=((m*(m-1)*(m-2)*(m-3):ℕ):ℝ):=congr_arg Nat.cast (by
           rw[show (24:ℕ)=Nat.factorial 4 by decide,← Nat.descFactorial_eq_factorial_mul_choose];simp[Nat.descFactorial_succ];ring)
         push_cast [Nat.cast_sub (by omega:1≤ m),Nat.cast_sub (by omega:2≤ m),Nat.cast_sub (by omega:3≤ m)] at hc;exact hc
       rw[div_le_div_iff₀ (by positivity) (by positivity)]
       have hi:(28*27:ℝ)≤(m-2)*(m-3):=mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
       have ha:=mul_le_mul_of_nonneg_left (mul_le_mul hb (mul_le_mul_of_nonneg_left hi (by linarith:(0:ℝ)≤ m-1)) (by linarith) (by linarith)) h3.le
       have hM:=mul_le_mul_of_nonneg_left (show M≤2*(m-1) by linarith) h3.le
       have hq:(3/40:ℝ)*k*(35*C4)=(7/64:ℝ)*(m*(k*((m-1)*((m-2)*(m-3))))):=by
         rw[show (3/40:ℝ)*k*(35*C4)=(7/64:ℝ)*k*(24*C4) by ring,hh];ring
       linarith
 linarith [show (1/5:ℝ)*k/(m*M)+(3/40:ℝ)*k/(m*M)=(11/40:ℝ)*k/(m*M) by ring]
lemma wE {n:ℕ} (hn:30≤ n):let u1:ℝ:=(((n:ℝ)-2)/((n:ℝ)-4/5))^4
   u1*qE (n-2) 2+(1-u1)*((23/25:ℝ)*qE (n-2) 2/2)≤ qE n 2:=by
 dsimp only;have ht:=(xI (by omega:2≤ n-2)).le
 calc _≤(1-(9/2:ℝ)/((n:ℝ)-4/5))*qE (n-2) 2+(1-(1-(9/2:ℝ)/((n:ℝ)-4/5)))*((23/25:ℝ)*qE (n-2) 2/2):=by
       have h1:=mul_le_mul_of_nonneg_right (cX hn) ht;ring_nf at h1 ⊢;linarith
   _≤ _:=by
       rw[xw,xw,Nat.cast_sub (by omega:2≤ n)]
       obtain ⟨r,hr,hn'⟩:=bQ hn
       refine xZ (p:=(129*r^3+11417*r^2+335864*r+3284580)/(40*(r+27)*(r+28)*(r+29)*(r+30)*(5*r+146))) (by positivity) ?_
       rw[hn'];push_cast;rw[show r+30-4/5=(5*r+146)/5 by ring,show r+30-2=r+28 by ring,show r+30-1=r+29 by ring,show r+28-1=r+27 by ring];field_simp;ring
lemma wF {n:ℕ} (hn:30≤ n):let u1:ℝ:=(((n:ℝ)-2)/((n:ℝ)-4/5))^4
   u1*((23/25:ℝ)*qE (n-2) 2)+(1-u1)*(qE (n-2) 2/2) ≤
     (23/25:ℝ)*qE n 2:=by
 dsimp only;have ht:=(xI (by omega:2≤ n-2)).le
 calc _≤(1-(9/2:ℝ)/((n:ℝ)-4/5))*((23/25:ℝ)*qE (n-2) 2)+(1-(1-(9/2:ℝ)/((n:ℝ)-4/5)))*(qE (n-2) 2/2):=by
       have h1:=mul_le_mul_of_nonneg_right (cX hn) ht;ring_nf at h1 ⊢;linarith
   _≤ _:=by
       rw[xw,xw,Nat.cast_sub (by omega:2≤ n)]
       obtain ⟨r,hr,hn'⟩:=bQ hn
       refine xZ (p:=(75*r^3+7763*r^2+257960*r+2781516)/(200*(r+27)*(r+28)*(r+29)*(r+30)*(5*r+146))) (by positivity) ?_
       rw[hn'];push_cast;rw[show r+30-4/5=(5*r+146)/5 by ring,show r+30-2=r+28 by ring,show r+30-1=r+29 by ring,show r+28-1=r+27 by ring];field_simp;ring
end
section
open Finset
open scoped BigOperators Matrix
lemma fX {V:Type*} [Fintype V] [DecidableEq V] {k:ℕ} (h:Fintype.card V=2*k):Nonempty (PM V):=
 Fintype.card_pos_iff.mp (by rw[kI k h];exact vb k)
lemma dQ {V:Type*} [Fintype V] [DecidableEq V] {m k:ℕ} (hc:Fintype.card V=2*m) {S:Finset V} (hS:S∈(univ:Finset V).powersetCard (2*k)):Fintype.card {w:V // w∈ S}=2*k∧Fintype.card {w:V // w∉ S}=2*(m-k):=by
 rw[mem_powersetCard] at hS
 exact ⟨by rw[Fintype.card_coe,hS.2],by rw[Fintype.card_subtype_compl,Fintype.card_coe,hc,hS.2];omega⟩
lemma bq {α β:Type*} [Fintype α] [Fintype β] {M:Matrix β β ℝ} {lo hi:ℝ} {f:α×β→ℝ} (h:∀ a,lo*zc (fun b=>f (a,b))≤ zg M (fun b=>f (a,b))∧zg M (fun b=>f (a,b))≤ hi*zc (fun b=>f (a,b))):lo*zc f≤∑ a,zg M (fun b=>f (a,b))∧∑ a,zg M (fun b=>f (a,b))≤ hi*zc f:=by
 have hn (c:ℝ):c*zc f=∑ a,c*zc (fun b=>f (a,b)):=by rw[← mul_sum];simp[zc,Fintype.sum_prod_type]
 exact ⟨(hn lo).symm ▸ sum_le_sum fun a _=>(h a).1,(hn hi).symm ▸ sum_le_sum fun a _=>(h a).2⟩
lemma cF {α β:Type*} [Fintype α] [Fintype β] {M:Matrix β β ℝ} {c:ℝ} {f:α×β→ℝ}
   (h:∀ a,|zg M (fun b=>f (a,b))|≤ c*zc (fun b=>f (a,b))) :
   |∑ a,zg M (fun b=>f (a,b))|≤ c*zc f:=
 abs_le.mpr<|by simpa only [neg_mul] using bq (lo := -c) (hi:=c) fun a=>by simpa only [neg_mul] using abs_le.mp (h a)
lemma br {V:Type*} [Fintype V] [DecidableEq V] {m k:ℕ} (hc:Fintype.card V=2*m) (hk:1≤ k) (hm:k≤ m) {ν:Multiset ℕ} (hs:ν.sum=m) (hp:∀ t∈ ν,0 < t) (x:PM V→ℝ) (c0 c1 c2 c3:ℝ):∑ S∈(univ:Finset V).powersetCard (2*k),(zW k {k}:ℝ)*(zW (m-k) (ν.erase k):ℝ)*(c0*zc (zo S x)+c1*zc (p10 (zo S x))+c2*zc (p01 (zo S x))+c3*zc (p11 (zo S x)))=(ν.count k:ℝ)*((zW m ν:ℝ)*(c0*zc x+c1*zg (xy m k) x+c2*zg (xy m (m-k)) x+c3*zg (xd m k) x)):=by
 have hv:(ν.count k:ℝ)*(zW m ν:ℝ)=(m.choose k:ℝ)*(zW k {k}:ℝ)*(zW (m-k) (ν.erase k):ℝ):=by
   exact_mod_cast yq hs hp hk hm
 simp only[← mul_sum,sum_add_distrib]
 rw[q5 hc hm x,qv hc hm x,
   kT hc hm x,xs hc hm x,← mul_assoc (ν.count k:ℝ),hv];ring
lemma gq {a b c d:ℝ} : |a+b+c+d|≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le (a+b+c) d,abs_add_le (a+b) c,abs_add_le a b]
lemma dz {α β:Type*} [Fintype α] [Fintype β] [Nonempty β]
   {A:Matrix α α ℝ} {B:Matrix β β ℝ} (hB:B.transpose=B) {b0 c1 c2:ℝ} (hc2:0≤ c2)
   (hB1:∀ b,∑ b',B b b'=b0) (hAb:∀ y,∑ a,y a=0→ |zg A y|≤ c1*zc y)
   (hBb:∀ z,∑ b,z b=0→ |zg B z|≤ c2*zc z)
   {f:α×β→ℝ} (hA0:∀ b,∑ a,f (a,b)=0) (hB0:∀ a,∑ b,f (a,b)=0) :
   |zg (wX A B) f|≤ c1*c2*zc f:=by
 classical
 have h2:B.IsHermitian:=by rwa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
 let eb:=h2.eigenvectorBasis;let lam:=h2.eigenvalues;let c:β→ α→ℝ:=fun j a=>∑ b,eb j b*f (a,b)
 have hBe (b1 b2):B b1 b2=∑ j,lam j*(eb j b1*eb j b2):=by
   have hs:=congr_fun (congr_fun h2.spectral_theorem b1) b2;simp[Unitary.conjStarAlgAut_apply,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.star_eq_conjTranspose] at hs
   rw[hs];exact sum_congr rfl fun _ _=>by dsimp only[eb,lam];ring
 have hq:zg (wX A B) f=∑ j,lam j*zg A (c j):=by
   simp only[zg,Matrix.mulVec,dotProduct,wX,hBe,mul_sum,sum_mul]
   rw[sum_congr rfl (fun _ _=>sum_comm),sum_comm];refine sum_congr rfl fun j _ => ?_
   simp only[c,Fintype.sum_prod_type,mul_sum,sum_mul];refine sum_congr rfl fun _ _ => ?_
   rw[sum_comm];exact sum_congr rfl fun _ _=>sum_comm.trans (sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring)
 have hcs (j):∑ a,c j a=0:=by simp only[c];rw[sum_comm];exact sum_eq_zero fun b _=>by rw[← mul_sum,hA0 b,mul_zero]
 have hn:∑ j,zc (c j)=zc f:=by
   simp only[zc,Fintype.sum_prod_type];rw[sum_comm];refine sum_congr rfl fun a _ => ?_
   let u:EuclideanSpace ℝ β:=(EuclideanSpace.equiv β ℝ).symm fun b=>f (a,b)
   have h5 : ‖u‖^2=∑ b,f (a,b)^2:=by
     rw[← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct];simp[dotProduct,sq,u]
   simpa [c,u,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm] using (eb.sum_sq_inner_right u).trans h5
 have ht (j) : |lam j*zg A (c j)|≤ c2*(c1*zc (c j)):=by
   let s:ℝ:=(∑ b,eb j b)/Fintype.card β;let vp:β→ℝ:=fun b=>eb j b-s
   have h3:∑ b,vp b=0:=by
     simp only[vp,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,s];rw[mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)),sub_self]
   by_cases hvp:zc vp=0
   · have h0 (b):eb j b=s:=sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _=>sq_nonneg _).mp hvp b (mem_univ b)))
     have hc0 (a):c j a=0:=by simp only[c,h0,← mul_sum,hB0 a,mul_zero]
     simp[zg,Matrix.mulVec,dotProduct,hc0,zc]
   · have h1:0 < zc vp:=lt_of_le_of_ne (zu vp) (Ne.symm hvp)
     have hmv (b1):(B *ᵥ vp) b1=lam j*vp b1+s*(lam j-b0):=by
       have h4:=congr_fun (h2.mulVec_eigenvectorBasis j) b1;simp only[Matrix.mulVec,dotProduct,vp,mul_sub,sum_sub_distrib,← sum_mul,hB1] at h4 ⊢;rw[h4];simp[lam];ring
     have h6:zg B vp=lam j*zc vp:=by
       simp only[zg,dotProduct,hmv,mul_add,sum_add_distrib,← sum_mul,h3,zero_mul,add_zero,zc]
       rw[mul_sum];exact sum_congr rfl fun _ _=>by ring
     have hb:=hBb vp h3;rw[h6,abs_mul,abs_of_pos h1] at hb;rw[abs_mul];exact mul_le_mul (le_of_mul_le_mul_right hb h1) (hAb (c j) (hcs j)) (abs_nonneg _) hc2
 rw[hq]
 exact (abs_sum_le_sum_abs _ _).trans<|(sum_le_sum fun j _=>ht j).trans<|le_of_eq<|by
   rw[← hn,mul_sum];exact sum_congr rfl fun _ _=>by ring
lemma yz {V:Type u} [Fintype V] [DecidableEq V] {m k:ℕ}
   (hcard:Fintype.card V=2*m) (hk1:1≤ k) (hkm:k < m)
   {ν:Multiset ℕ} (hsum:ν.sum=m) (hpos:∀ t∈ ν,0 < t) (hk_mem:k∈ ν)
   {B1 B2:ℝ} (hB1_0:0≤ B1) (hB1_1:B1≤1) (hB2_0:0≤ B2) (hB2_1:B2≤1)
   (hA:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*k →
     ∀ y:PM W→ℝ,y∈ zm 0→ |zg (zO ({k}:Multiset ℕ)) y|≤ B1*(zW k {k}:ℝ)*zc y)
   (hB:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*(m-k) →
     ∀ z:PM W→ℝ,z∈ zm 0→ |zg (zO (ν.erase k)) z|≤ B2*(zW (m-k) (ν.erase k):ℝ)*zc z)
   (x:PM V→ℝ) :
   |zg (zO ν) x|≤(zW m ν:ℝ) *
     (B1*B2*zc x
       + B2*(1-B1)*zg (xy m k) x
       + B1*(1-B2)*zg (xy m (m-k)) x
       + (1-B1)*(1-B2)*zg (xd m k) x):=by
 classical
 have _:0≤ B1∧B1≤1∧B2≤1:=⟨hB1_0,hB1_1,hB2_1⟩;have h5:(0:ℝ) < ν.count k:=Nat.cast_pos.mpr (Multiset.count_pos.mpr hk_mem);have h8:(0:ℝ)≤ zW k {k}:=Nat.cast_nonneg _;have h6:(0:ℝ)≤ zW (m-k) (ν.erase k):=Nat.cast_nonneg _
 refine le_of_mul_le_mul_left ?_ h5
 rw [show (ν.count k : ℝ) * |zg (zO ν) x| = |(ν.count k : ℝ) * zg (zO ν) x| by rw [abs_mul, abs_of_pos h5],
   ← kt hcard hsum hpos hk1 x,← br hcard hk1 (le_of_lt hkm) hsum hpos x]
 refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => ?_)
 obtain ⟨h7,h1⟩:=dQ hcard hS;have:=fX h7;have:=fX h1
 let k1:Multiset ℕ:={k};let ν':=ν.erase k;have h0:=xJ (qg k1) (qg ν') (xh h7 k1) (xh h1 ν') (zo S x);dsimp only at h0;set z:=zo S x;set x11:=p11 z
 set x1p:=fun p=>p10 z p-p11 z p;set xp1:=fun p=>p01 z p-p11 z p;set xpp:=fun p=>z p-p10 z p-p01 z p+p11 z p
 have h2:=mul_le_mul_of_nonneg_left (cF (f:=x1p) fun a=>hB h1 _ ((qL _).mpr (h0.2.2.2.2.1 a))) h8
 have h3:=mul_le_mul_of_nonneg_left (cF (f:=xp1 ∘ Prod.swap) fun b=>hA h7 _ ((qL _).mpr (h0.2.2.2.2.2.1 b))) h6
 rw[show zc (xp1 ∘ Prod.swap)=zc xp1 by simp only[zc,Function.comp,Prod.swap,Fintype.sum_prod_type];exact sum_comm] at h3
 have h4:=dz (qg ν') (mul_nonneg hB2_0 h6) (xh h1 ν')
   (fun y hy=>hA h7 y ((qL y).mpr hy)) (fun w hw=>hB h1 w ((qL w).mpr hw))
   (f:=xpp) h0.2.2.2.2.2.2.1 h0.2.2.2.2.2.2.2
 rw[show zc x1p=zc (p10 z)-zc x11 by linarith [h0.2.2.1]] at h2
 rw[show zc xp1=zc (p01 z)-zc x11 by linarith [h0.2.2.2.1]] at h3
 rw[show zc xpp=zc z-zc (p10 z)-zc (p01 z)+zc x11 by linarith [h0.2.1,h0.2.2.1,h0.2.2.2.1]] at h4
 dsimp only[x1p,xp1,xpp,Function.comp,Prod.swap] at h2 h3 h4
 rw[h0.1];refine gq.trans ?_
 rw[abs_of_nonneg (mul_nonneg (mul_nonneg h8 h6) (zu x11)),abs_mul,abs_of_nonneg h8,abs_mul,abs_of_nonneg h6];ring_nf at h2 h3 h4 ⊢;linarith
lemma dA {W:Type*} [Fintype W] [DecidableEq W] (hc:Fintype.card W=2*2) (p q:PM W):zO ({2}:Multiset ℕ) p q=if p=q then 0 else 1:=by
 classical
 let k2:Multiset ℕ:={2}
 have hd:¬ zj k2 p p:=fun hr=>by
   rw[zy,show zL p p=Multiset.replicate 4 1 by simp[zL,kd,hc]] at hr;exact absurd hr (by decide)
 by_cases h:p=q
 · subst h;simp[zO,hd,k2]
 · simp only [zO, if_neg h]; suffices zj k2 p q by simp [this, k2]
   by_contra hn
   have hs:∑ r:PM W,zO k2 p r=2:=by rw[xh hc,kM];norm_num
   let s:=(univ.erase p).erase q;rw[← add_sum_erase _ _ (mem_univ p),← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm h,mem_univ q⟩)] at hs
   have h0:s.card=1:=by rw[card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h,mem_univ q⟩),card_erase_of_mem (mem_univ p),card_univ,kI 2 hc];decide
   have h1:∑ r∈ s,zO k2 p r≤∑ _∈ s,(1:ℝ):=sum_le_sum fun _ _=>by simp only[zO];split_ifs<;>norm_num
   rw[sum_const,h0,nsmul_eq_mul,mul_one] at h1;simp only[zO,hd,hn,↓reduceIte,zero_add] at hs;dsimp only[zO,s] at h1;rw[hs] at h1;norm_num at h1
lemma dB {W1 W2:Type*} [Fintype W1] [Fintype W2] [DecidableEq W1] [DecidableEq W2] (hc:Fintype.card W1=2*2) (B:Matrix (PM W2) (PM W2) ℝ) {f:PM W1×PM W2→ℝ} (h1:∀ b,∑ a,f (a,b)=0):zg (wX (zO ({2}:Multiset ℕ)) B) f = -∑ a,zg B (fun b=>f (a,b)):=by
 simp only[zg,Matrix.mulVec,dotProduct,wX,Fintype.sum_prod_type];simp_rw[← sum_neg_distrib]
 refine sum_congr rfl fun a1 _=>sum_congr rfl fun b1 _ => ?_;rw[← mul_neg];congr 1
 rw[sum_comm,← sum_neg_distrib];refine sum_congr rfl fun b2 _ => ?_
 have ha:∑ a2,zO ({2}:Multiset ℕ) a1 a2*f (a2,b2) = -f (a1,b2):=by
   simp_rw[show ∀ a2,zO ({2}:Multiset ℕ) a1 a2*f (a2,b2)=f (a2,b2)-if a1=a2 then f (a2,b2) else 0 from
     fun a2=>by rw[dA hc];split_ifs<;>ring,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,h1 b2,zero_sub]
 simp_rw[mul_right_comm _ (B b1 b2),← sum_mul,ha];ring
lemma yI {V:Type u} [Fintype V] [DecidableEq V] {n:ℕ} (hcard:Fintype.card V=2*n) (hn:4≤ n) {μ:Multiset ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (h2_mem:2∈ μ) {Mp Mm:ℝ} (hB:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*(n-2)→∀ z:PM W→ℝ,z∈ zm 0→-(Mm*(zW (n-2) (μ.erase 2):ℝ))*zc z≤ zg (zO (μ.erase 2)) z∧zg (zO (μ.erase 2)) z≤(Mp*(zW (n-2) (μ.erase 2):ℝ))*zc z) {x:PM V→ℝ} (hq01:zg (xy n (n-2)) x=0) (hm00:zg (xd n 2) x=0) : -((zW n μ:ℝ)*(Mm*zg (xy n 2) x+(Mp/2)*(zc x-zg (xy n 2) x)))≤ zg (zO μ) x∧zg (zO μ) x≤(zW n μ:ℝ)*(Mp*zg (xy n 2) x+(Mm/2)*(zc x-zg (xy n 2) x)):=by
 classical
 have h3:(0:ℝ) < μ.count 2:=Nat.cast_pos.mpr (Multiset.count_pos.mpr h2_mem)
 have h8:(zW 2 {2}:ℝ)=2:=by rw[kM];norm_num
 let P:=(univ:Finset V).powersetCard (2*2);let k2:Multiset ℕ:={2};let μ':=μ.erase 2
 have h4:∀ S∈ P,zc (p11 (zo S x))=0:=
   (sum_eq_zero_iff_of_nonneg fun _ _=>zu _).mp (by rw[xs hcard (by omega) x,hm00,mul_zero])
 have h5:∀ S∈ P,zc (p01 (zo S x))=0:=
   (sum_eq_zero_iff_of_nonneg fun _ _=>zu _).mp (by rw[kT hcard (by omega) x,hq01,mul_zero])
 let g (c0 c1:ℝ) (S:Finset V):ℝ:=let z:=zo S x;(zW 2 k2:ℝ)*(zW (n-2) μ':ℝ) *
   (c0*zc z+c1*zc (p10 z)+0*zc (p01 z)+0*zc (p11 z))
 let qS (S:Finset V):ℝ:=zg (wX (zO k2) (zO μ')) (zo S x)
 have hS:∀ S∈ P, -g (Mp/2) (Mm-Mp/2) S≤ qS S∧qS S≤ g (Mm/2) (Mp-Mm/2) S:=fun S hS=>by
   have ha:=h4 S hS;have hf:=h5 S hS;obtain ⟨h7,h2⟩:=dQ hcard hS;have:=fX h7;have:=fX h2
   have h1:=xJ (qg k2) (qg μ') (xh h7 k2) (xh h2 μ') (zo S x);dsimp only at h1
   set z:=zo S x;set x1p:=fun p=>p10 z p-p11 z p;set xp1:=fun p=>p01 z p-p11 z p;set xpp:=fun p=>z p-p10 z p-p01 z p+p11 z p
   have h6:zc xp1=0:=by linarith [h1.2.2.2.1]
   have h0 (p):xp1 p=0:=sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _=>sq_nonneg _).mp h6 p (mem_univ p))
   have hb:∑ b,zg (zO k2) (fun a=>xp1 (a,b))=0:=sum_eq_zero fun b _=>by simp[zg,Matrix.mulVec,dotProduct,h0]
   have ⟨h1l,h1u⟩:=bq (f:=x1p) fun a=>hB h2 _ ((qL _).mpr (h1.2.2.2.2.1 a))
   have ⟨hpl,hpu⟩:=bq (f:=xpp) fun a=>hB h2 _ ((qL _).mpr (h1.2.2.2.2.2.2.2 a))
   have hc:qS S=2*∑ a,zg (zO μ') (fun b=>x1p (a,b))-∑ a,zg (zO μ') (fun b=>xpp (a,b)):=by
     dsimp only[qS];rw[h1.1,ha,mul_zero,zero_add,hb,mul_zero,add_zero,dB h7 (zO μ') h1.2.2.2.2.2.2.1,h8];exact (sub_eq_add_neg _ _).symm
   rw[show zc x1p=zc (p10 z) by linarith [h1.2.2.1]] at h1l h1u
   rw[show zc xpp=zc z-zc (p10 z) by linarith [h1.2.1,h1.2.2.1,h1.2.2.2.1]] at hpl hpu
   dsimp only[g];rw[hc,h8];constructor<;>linarith
 have h9:∑ S∈ P,qS S=(μ.count 2:ℝ)*zg (zO μ) x:=kt hcard hsum hpos (by omega:1≤2) x
 have hd:=(sum_le_sum fun S hSm=>(hS S hSm).1).trans_eq h9
 have he:=h9.symm.trans_le (sum_le_sum fun S hSm=>(hS S hSm).2)
 rw[sum_neg_distrib,br hcard (by omega) (by omega) hsum hpos x] at hd
 rw[br hcard (by omega) (by omega) hsum hpos x] at he
 exact ⟨le_of_mul_le_mul_left (by linarith) h3,le_of_mul_le_mul_left (by linarith) h3⟩
end
section
open Finset
open Multiset (cons_erase mem_of_mem_erase exists_mem_of_ne_zero le_sum_of_mem count_pos count_erase_self count_erase_of_ne eq_replicate card_erase_of_mem mem_toFinset pair_comm sum_cons)
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma cj {n r:ℕ} (hc:Fintype.card V=2*n) (hr:r≤ n) (μ:Multiset ℕ) {x:PM V→ℝ} (hx0:x∈ zm 0):∃ u v:PM V→ℝ,u∈ qw r∧u∈ zm 0∧v∈ zm r∧zg (zO μ) x=zg (zO μ) u+zg (zO μ) v∧zc x=zc u+zc v:=by
 obtain ⟨u,hu,v,hv,rfl⟩:=kf (qw r) x
 have h0:v∈ zm r:=(qD r v).mpr hv
 exact ⟨u, v, hu, by rw [show u = (u + v) - v by ext; simp]; exact Submodule.sub_mem _ hx0 (qM hc (Nat.zero_le r) hr h0), h0,
   kE (qg μ) (qw r) (zF hc hr (kg μ)) hu hv,
   zZ (by rw[dotProduct_comm];exact hv u hu)⟩
lemma k9 {n r:ℕ} (hcard:Fintype.card V=2*n) (hr:r≤ n) (μ:Multiset ℕ) (lo hi:ℝ) {x:PM V→ℝ} (hx0:x∈ zm 0) (hsub:∀ u:PM V→ℝ,u∈ qw r→ u∈ zm 0→ lo*zc u≤ zg (zO μ) u∧zg (zO μ) u≤ hi*zc u) (hperp:∀ v:PM V→ℝ,v∈ zm r→ lo*zc v≤ zg (zO μ) v∧zg (zO μ) v≤ hi*zc v):lo*zc x≤ zg (zO μ) x∧zg (zO μ) x≤ hi*zc x:=by
 obtain ⟨u,v,hu,h0,hv,hq,hn⟩:=cj hcard hr μ hx0
 have:=hsub u hu h0;have:=hperp v hv;rw[hq,hn];constructor<;>linarith
lemma xE {n r:ℕ} (hcard:Fintype.card V=2*n) (hr:r≤ n) (μ:Multiset ℕ) (hi:ℝ) {x:PM V→ℝ} (hx0:x∈ zm 0) (hsub:∀ u:PM V→ℝ,u∈ qw r→ u∈ zm 0→ zg (zO μ) u≤ hi*zc u) (hperp:∀ v:PM V→ℝ,v∈ zm r→ zg (zO μ) v≤ hi*zc v):zg (zO μ) x≤ hi*zc x:=by
 obtain ⟨u,v,hu,h0,hv,hq,hn⟩:=cj hcard hr μ hx0
 rw[hq,hn];linarith [hsub u hu h0,hperp v hv]
lemma ks {n r:ℕ} (hcard:Fintype.card V=2*n) (hr:r≤ n) (μ:Multiset ℕ) (B:ℝ)
   {x:PM V→ℝ} (hx0:x∈ zm 0)
   (hsub:∀ u:PM V→ℝ,u∈ qw r→ u∈ zm 0→ |zg (zO μ) u|≤ B*zc u)
   (hperp:∀ v:PM V→ℝ,v∈ zm r→ |zg (zO μ) v|≤ B*zc v) :
   |zg (zO μ) x|≤ B*zc x:=by
 obtain ⟨u,v,hu,h0,hv,hq,hn⟩:=cj hcard hr μ hx0
 rw[hq,hn];linarith [abs_add_le (zg (zO μ) u) (zg (zO μ) v),hsub u hu h0,hperp v hv]
lemma kR {ν:Multiset ℕ} (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0):∀ t∈ ν,2≤ t:=fun t ht=>by
 have:t≠1:=fun h=>by subst h;exact absurd (count_pos.mpr ht) (by omega)
 have:=hpos t ht;omega
lemma jZ {ν:Multiset ℕ} {m k:ℕ} (hsum:ν.sum=m) (hk:k∈ ν):(ν.erase k).sum=m-k:=by have h:=sum_cons k (ν.erase k);rw[cons_erase hk,hsum] at h;omega
lemma bh {ν:Multiset ℕ} {m a:ℕ} (hsum:ν.sum=m) (h2:∀ t∈ ν,2≤ t) (ha:a∈ ν) (hrem:m-a < 4):(a=m∧ν={m})∨(2≤ m-a∧ν={a,m-a}):=by
 have hr:=jZ hsum ha;have:=hsum ▸ le_sum_of_mem ha
 by_cases h0:ν.erase a=0
 · rw[h0] at hr;simp at hr;exact Or.inl ⟨by omega,by rw[← cons_erase ha,h0,show a=m by omega];rfl⟩
 · obtain ⟨b,hb⟩:=exists_mem_of_ne_zero h0
   have:=h2 b (mem_of_mem_erase hb);have:=hr ▸ le_sum_of_mem hb;have h1:=jZ hr hb
   have h3:(ν.erase a).erase b=0:=by_contra fun h=>by
     obtain ⟨c,hc⟩:=exists_mem_of_ne_zero h;have:=h2 c (mem_of_mem_erase (mem_of_mem_erase hc));have:=le_sum_of_mem hc;omega
   rw[h3] at h1;simp at h1
   exact Or.inr ⟨by omega,by rw[← cons_erase ha,← cons_erase hb,h3,show b=m-a by omega];rfl⟩
lemma bs {ν:Multiset ℕ} (hsum:ν.sum=3) (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0):ν={3}:=by
 have h2:=kR hpos hr1
 obtain ⟨a,ha⟩:=exists_mem_of_ne_zero (s:=ν) fun h=>by rw[h] at hsum;simp at hsum
 have:=h2 a ha;rcases bh hsum h2 ha (by omega) with ⟨_,h⟩ | ⟨_,_⟩;exact h;omega
lemma wb {ν:Multiset ℕ} (hsum:ν.sum=4) (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0) (hne2:∃ t∈ ν,t≠2):ν={4}:=by
 have h2:=kR hpos hr1;obtain ⟨a,ha,h0⟩:=hne2
 have:=h2 a ha;rcases bh hsum h2 ha (by omega) with ⟨_,h⟩ | ⟨_,_⟩;exact h;omega
lemma bt {ν:Multiset ℕ} (hsum:ν.sum=5) (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0):ν={5}∨ν={3,2}:=by
 have h2:=kR hpos hr1
 obtain ⟨a,ha⟩:=exists_mem_of_ne_zero (s:=ν) fun h=>by rw[h] at hsum;simp at hsum
 have:=h2 a ha;rcases bh hsum h2 ha (by omega) with ⟨_,h⟩ | ⟨_,h⟩
 · exact Or.inl h
 · right;rcases (by omega:a=3∨a=2) with rfl | rfl;exact h;rw[h];exact pair_comm 2 3
lemma wc {ν:Multiset ℕ} (hsum:ν.sum=6) (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0) (hne2:∃ t∈ ν,t≠2):ν={6}∨ν={4,2}∨ν={3,3}:=by
 have h2:=kR hpos hr1;obtain ⟨a,ha,h0⟩:=hne2
 have:=h2 a ha;rcases bh hsum h2 ha (by omega) with ⟨_,h⟩ | ⟨_,h⟩
 · exact Or.inl h
 · right;rcases (by omega:a=4∨a=3) with rfl | rfl;exact Or.inl h;exact Or.inr h
lemma wd {ν:Multiset ℕ} {m:ℕ} (hsum:ν.sum=m) (hall:∀ t∈ ν,t=2):∃ s:ℕ,m=2*s∧ν=Multiset.replicate s 2:=by
 have hr:ν=Multiset.replicate ν.card 2:=eq_replicate.mpr ⟨rfl,hall⟩
 exact ⟨ν.card,by rw[hr] at hsum;simp at hsum;omega,hr⟩
lemma ck {μ:Multiset ℕ} {n:ℕ} (hsum:μ.sum=n) (hpos:∀ t∈ μ,0 < t) (hr1:μ.count 1=2):let ν:=(μ.erase 1).erase 1
   2≤ n∧μ=ν+{1,1}∧ν.sum=n-2∧(∀ t∈ ν,0 < t)∧ν.count 1=0:=by
 intro ν
 have h1:1∈ μ:=count_pos.mp (by omega)
 have h2:1∈ μ.erase 1:=count_pos.mp (by rw[count_erase_self];omega)
 have he:μ=ν+{1,1}:=by
   have ha:=cons_erase h1;rw[← cons_erase h2] at ha;rw[← ha];change 1 ::ₘ 1 ::ₘ ν=ν+(1 ::ₘ 1 ::ₘ 0);simp only[Multiset.add_cons,Multiset.add_zero]
 have hs:=congr_arg Multiset.sum he;simp at hs
 exact ⟨by omega,he,by omega,fun t ht=>hpos t (mem_of_mem_erase (mem_of_mem_erase ht)),by simp[ν,count_erase_self,hr1]⟩
lemma bM {m:ℕ} {ν:Multiset ℕ} (hm:7≤ m) (hsum:ν.sum=m) (hpos:∀ t∈ ν,0 < t) (hr1:ν.count 1=0) (hne2:∃ t∈ ν,t≠2) (hnot_single:ν≠{m}):(m=9∧ν={3,3,3})∨∃ k∈ ν,2≤ k∧2*k≤ m∧(ν.erase k).sum=m-k∧(∀ t∈ ν.erase k,0 < t)∧(ν.erase k).count 1=0∧(∃ t∈ ν.erase k,t≠2)∧ν.erase k≠{3,3}:=by
 suffices (m=9∧ν={3,3,3})∨∃ k∈ ν,2≤ k∧2*k≤ m∧(∃ t∈ ν.erase k,t≠2)∧ν.erase k≠{3,3} by
   rcases this with h | ⟨k,hk,hd,he,h1,h3⟩
   · exact Or.inl h
   · exact Or.inr ⟨k,hk,hd,he,jZ hsum hk,fun t ht=>hpos t (mem_of_mem_erase ht),
       by rw[count_erase_of_ne (by omega:1≠k),hr1],h1,h3⟩
 have h2:=kR hpos hr1
 have hg:2≤ ν.card:=by
   by_contra hlt;obtain ⟨a,ha⟩:=exists_mem_of_ne_zero (s:=ν) fun h=>by rw[h] at hsum;simp at hsum;omega
   have h0:ν.erase a=0:=by rw[← Multiset.card_eq_zero,card_erase_of_mem ha,Nat.pred_eq_sub_one];omega
   have hν:ν={a}:=by rw[← cons_erase ha,h0];rfl
   rw[hν] at hsum;simp at hsum;exact hnot_single (by rw[hν,hsum])
 by_cases h2m:2∈ ν
 · by_cases h3:ν.erase 2={3,3}
   · have hν : ν = {2, 3, 3} := by rw [← cons_erase h2m, h3]; rfl
     have hh:m=8:=by rw[hν] at hsum;simp at hsum;omega
     have h8:ν.erase 3={2,3}:=by rw[hν];decide
     exact Or.inr ⟨3,by simp[hν],by omega,by omega,by rw[h8];exact ⟨3,by simp,by omega⟩,by rw[h8];decide⟩
   · obtain ⟨t0,hf,h4⟩:=hne2
     exact Or.inr ⟨2,h2m,by omega,by omega,⟨t0,(Multiset.mem_erase_of_ne h4).mpr hf,h4⟩,h3⟩
 · have h9 : ∀ t ∈ ν, 3 ≤ t := fun t ht => by have := h2 t ht; have : t ≠ 2 := fun h => h2m (h ▸ ht); omega
   have h4:ν.toFinset.Nonempty:=by obtain ⟨a,ha,_⟩:=hne2;exact ⟨a,mem_toFinset.mpr ha⟩
   let k:=ν.toFinset.min' h4;have h5:k∈ ν:=mem_toFinset.mp (min'_mem _ h4)
   have h6:∀ t∈ ν,k≤ t:=fun t ht=>min'_le _ t (mem_toFinset.mpr ht)
   have hc:=h9 k h5
   obtain ⟨b,hb⟩:=exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw[card_erase_of_mem h5,Nat.pred_eq_sub_one];omega:0 < (ν.erase k).card))
   have h7:2*k≤ m:=by have:=h6 b (mem_of_mem_erase hb);have:=le_sum_of_mem hb;have:=jZ hsum h5;omega
   by_cases h3:ν.erase k={3,3}
   · have hc' : k ≤ 3 := h6 3 (mem_of_mem_erase (by rw [h3]; simp))
     have hν:ν={3,3,3}:=by rw[← cons_erase h5,h3,show k=3 by omega];rfl
     exact Or.inl ⟨by rw[hν] at hsum;simp at hsum;omega,hν⟩
   · exact Or.inr ⟨k,h5,by omega,h7,⟨b,hb,by have:=h9 b (mem_of_mem_erase hb);omega⟩,h3⟩
end
section
open Finset
def dC (m:ℕ):ℕ×ℕ:=
 if 12≤ m then (11,10*m) else match m with
 | 3=>(1,4) | 4 | 5 | 6=>(1,6) | 7=>(3,20)
 | 8=>(27,200) | 9=>(121,1000) | 10=>(11,100) | _=>(1,10)
lemma cG {m:ℕ} (hm:3≤ m):kr m=((dC m).1:ℝ)/((dC m).2:ℝ)∧(dC m).1≤(dC m).2∧0 < (dC m).2:=by
 by_cases h12:12≤ m
 · refine ⟨by rw[qR h12];simp[dC,h12],by simp[dC,h12];omega,by simp[dC,h12];omega⟩
 · interval_cases m<;>norm_num [kr,dC]
lemma wT (m k:ℕ):(kN 4 m k:ℝ)≤((ko m k).2.2.2:ℝ)/100000:=by simpa using (Rat.cast_le (K:=ℝ)).mpr (yt m k).2.2.2
abbrev cH (m k:ℕ):Prop:=
 let q1:=2*k-2;let p2:=(dC (m-k)).1;let q2:=(dC (m-k)).2
 let pm:=(dC m).1;let qm:=(dC m).2
 let u1:=(ko m k).2.2.2;let u2:=(ko m (m-k)).2.2.2
 let ch:=35*m.choose 4;let m0:=if 4≤ k then 128 else 0
 (p2*100000*ch+p2*(q1-1)*u1*ch+(q2-p2)*u2*ch+(q1-1)*(q2-p2)*100000*m0)*qm ≤
   pm*(q1*q2*100000*ch)
lemma dD:∀ m:Fin 23,∀ k:Fin 13,2*(k.1+2)≤ m.1+7→ cH (m.1+7) (k.1+2):=by decide
lemma cl {m k:ℕ} (hm7:7≤ m) (hm29:m≤29) (hk2:2≤ k) (h2k:2*k≤ m):let B1:ℝ:=1/(2*((k:ℝ)-1))
   let B2:ℝ:=kr (m-k)
   B1*B2+B2*(1-B1)*(kN 4 m k:ℝ)+B1*(1-B2)*(kN 4 m (m-k):ℝ) +
     (1-B1)*(1-B2)*(if 4≤ k then (128:ℝ)/(35*(m.choose 4:ℝ)) else 0)≤ kr m:=by
 intro B1 B2
 have h4:(2:ℝ)≤ k:=by exact_mod_cast hk2
 have h1:0≤ B1∧B1≤1:=⟨div_nonneg zero_le_one (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
 have h2:=xD (by omega:3≤ m-k)
 have h3:B1*B2+B2*(1-B1)*(kN 4 m k:ℝ)+B1*(1-B2)*(kN 4 m (m-k):ℝ) +
     (1-B1)*(1-B2)*(if 4≤ k then (128:ℝ)/(35*(m.choose 4:ℝ)) else 0) ≤
     B1*B2+B2*(1-B1)*(((ko m k).2.2.2:ℝ)/100000) +
     B1*(1-B2)*(((ko m (m-k)).2.2.2:ℝ)/100000) +
     (1-B1)*(1-B2)*(if 4≤ k then (128:ℝ)/(35*(m.choose 4:ℝ)) else 0):=by
   linarith [mul_le_mul_of_nonneg_left (wT m k) (mul_nonneg h2.1 (sub_nonneg.mpr h1.2)),
     mul_le_mul_of_nonneg_left (wT m (m-k)) (mul_nonneg h1.1 (sub_nonneg.mpr h2.2))]
 refine h3.trans ?_
 have h0:=dD ⟨m-7,by omega⟩ ⟨k-2,by omega⟩ (by dsimp only;omega)
 simp only[cH,show m-7+7=m by omega,show k-2+2=k by omega] at h0
 have ⟨hbe2,hbl2,hbp2⟩:=cG (by omega:3≤ m-k)
 have ⟨hbem,_,hbpm⟩:=cG (by omega:3≤ m)
 have hR:=(Nat.cast_le (α:=ℝ)).mpr h0
 push_cast [Nat.cast_sub (by omega:1≤2*k-2),Nat.cast_sub (by omega:2≤2*k),Nat.cast_sub hbl2] at hR
 have:(0:ℝ) < (dC (m-k)).2:=Nat.cast_pos.mpr hbp2;have:(0:ℝ) < (dC m).2:=Nat.cast_pos.mpr hbpm
 have:(0:ℝ) < m.choose 4:=Nat.cast_pos.mpr (Nat.choose_pos (by omega))
 have:(0:ℝ) < (k:ℝ)-1:=by linarith
 dsimp only[B1,B2];rw[hbe2,hbem];split_ifs at hR ⊢
 · field_simp;ring_nf at hR ⊢;linarith
 · field_simp;refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 35*(m.choose 4:ℝ) by positivity);ring_nf at hR ⊢;linarith
lemma bN:(1/4:ℝ)*(1/4)+(1/4)*(1-1/4)*(kN 4 9 3:ℝ)+(1/4)*(1-1/4)*(kN 4 9 6:ℝ)≤ kr 9:=by
 have h0:(((100000+3*(ko 9 3).2.2.2+3*(ko 9 6).2.2.2)*1000:ℕ):ℝ) ≤
     ((121*1600000:ℕ):ℝ):=Nat.cast_le.mpr (by decide)
 rw[show kr 9=121/1000 by norm_num [kr]];push_cast at h0;linarith [wT 9 3,wT 9 6]
lemma yJ:(1/4:ℝ)*(13/40)+(13/40)*(1-1/4)*(kN 4 8 3:ℝ)+(1/4)*(1-13/40)*(kN 4 8 5:ℝ)≤ qE 8 2:=by
 have h0:(((13*100000+39*(ko 8 3).2.2.2+27*(ko 8 5).2.2.2)*56:ℕ):ℝ) ≤
     ((11*16000000:ℕ):ℝ):=Nat.cast_le.mpr (by decide)
 rw[show qE 8 2=11/56 by norm_num [qE]];push_cast at h0;linarith [wT 8 3,wT 8 5]
def bC (n:ℕ):ℕ:=
 if n=6 then 625 else if n=8 then 780 else if n=10 then 855
 else if n=12 then 890 else if n=14 then 905 else if n=16 then 915 else 920
noncomputable def cMm (n:ℕ):ℝ:=(bC n:ℝ)/1000
lemma ft (n:ℕ):(35/100:ℝ)≤ cMm n:=by unfold cMm bC;split_ifs<;>norm_num
lemma cJ (n:ℕ):cMm n≤1:=by unfold cMm bC;split_ifs<;>norm_num
lemma cm (n:ℕ):(1/2:ℝ)≤ cMm n:=by unfold cMm bC;split_ifs<;>norm_num
lemma wp {n:ℕ} (hn:18≤ n):cMm n=23/25:=by unfold cMm bC;split_ifs<;>first | omega | norm_num
lemma cn:cMm 6*qE 6 2=1/6:=by norm_num [cMm,bC,qE]
abbrev wq (n:ℕ):Prop:=
 let u:=(ko n 2).2.2.2;let cp:=bC (n-2);let cc:=bC n
 u≤100000 ∧
   (2000*u+(100000-u)*cp)*(3*n-8)*(n*(n-1))≤200000000*(3*n-2)*((n-2)*(n-3)) ∧
   (2*u*cp+(100000-u)*1000)*(3*n-8)*(n*(n-1))≤200000*cc*(3*n-2)*((n-2)*(n-3))
lemma cY:∀ s:Fin 11,wq (2*(s.1+3)+2):=by decide
lemma bu {s:ℕ} (hs3:3≤ s) (hs13:s≤13):let n:=2*s+2
   let u:ℝ:=(kN 4 n 2:ℝ)
   u*qE (n-2) 2+(1-u)*(cMm (n-2)*qE (n-2) 2/2)≤ qE n 2 ∧
   u*(cMm (n-2)*qE (n-2) 2)+(1-u)*(qE (n-2) 2/2)≤ cMm n*qE n 2:=by
 intro n u
 have h0:wq n:=by simpa [n,show s-3+3=s by omega] using cY ⟨s-3,by omega⟩
 dsimp only[wq] at h0;have hu:u≤((ko n 2).2.2.2:ℝ)/100000:=wT n 2
 have h6:0 < qE (n-2) 2:=xI (by omega)
 have h7:(8:ℝ)≤ n:=by exact_mod_cast (by omega:8≤ n)
 set uR:ℝ:=((ko n 2).2.2.2:ℝ)/100000;have h4:=(Nat.cast_le (α:=ℝ)).mpr h0.2.1;have h5:=(Nat.cast_le (α:=ℝ)).mpr h0.2.2
 push_cast [Nat.cast_sub h0.1, Nat.cast_sub (by omega : 8 ≤ 3 * n), Nat.cast_sub (by omega : 2 ≤ 3 * n),
   Nat.cast_sub (by omega:1≤ n),Nat.cast_sub (by omega:2≤ n),Nat.cast_sub (by omega:3≤ n)] at h4 h5
 have:(0:ℝ) < (n:ℝ)-3:=by linarith
 have:(0:ℝ) < (n:ℝ)-2:=by linarith
 have:(0:ℝ) < (n:ℝ)-1:=by linarith
 have:(0:ℝ) < n:=by linarith
 have h3:qE (n-2) 2=(3*(n:ℝ)-8)/(2*((n:ℝ)-2)*((n:ℝ)-3)):=by
   rw[xw,Nat.cast_sub (by omega:2≤ n)];push_cast;congr 1<;>ring
 constructor
 · have h1 : cMm (n - 2) * qE (n - 2) 2 / 2 ≤ qE (n - 2) 2 := by nlinarith [cJ (n - 2)]
   refine (by nlinarith:_≤ uR*qE (n-2) 2+(1-uR)*(cMm (n-2)*qE (n-2) 2/2)).trans ?_
   rw[h3,xw,cMm];dsimp only[uR];field_simp;ring_nf at h4 ⊢;linarith
 · have h2 : qE (n - 2) 2 / 2 ≤ cMm (n - 2) * qE (n - 2) 2 := by nlinarith [cm (n - 2)]
   refine (by nlinarith:_≤ uR*(cMm (n-2)*qE (n-2) 2)+(1-uR)*(qE (n-2) 2/2)).trans ?_
   rw[h3,xw,cMm,cMm];dsimp only[uR];field_simp;ring_nf at h5 ⊢;linarith
end
section
open Finset
open Multiset (replicate count_replicate_self mem_replicate replicate_add replicate_succ cons_add erase_cons_head mem_add eq_of_mem_replicate exists_mem_of_ne_zero le_sum_of_mem mem_of_mem_erase cons_erase count_pos count_erase_self count_erase_of_ne eq_replicate)
section Assembly
variable {V:Type u} [Fintype V] [DecidableEq V]
lemma fY (n r:ℕ):zU n r=qE n r:=rfl
omit [DecidableEq V] in
lemma gr (A B:Matrix (PM V) (PM V) ℝ) (x:PM V→ℝ):zg (A+B) x=zg A x+zg B x:=by simp only[zg,Matrix.add_mulVec,dotProduct_add]
omit [DecidableEq V] in
lemma gs (c:ℝ) (A:Matrix (PM V) (PM V) ℝ) (x:PM V→ℝ):zg (c•A) x=c*zg A x:=by simp only[zg,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
lemma fu (x:PM V→ℝ):zg (1:Matrix (PM V) (PM V) ℝ) x=zc x:=by simp only[zg,Matrix.one_mulVec,zv]
omit [DecidableEq V] in
lemma dj (n:ℕ) (μ:Multiset ℕ) (x:PM V→ℝ):(0:ℝ)≤(zW n μ:ℝ)*zc x:=mul_nonneg (Nat.cast_nonneg _) (zu x)
lemma fv {n:ℕ} (hc:Fintype.card V=2*n):zO (V:=V) (replicate n 1)=(1:Matrix (PM V) (PM V) ℝ):=by
 ext p q;simp only[zO,Matrix.one_apply]
 have hi:zj (replicate n 1) p q↔p=q:=⟨fun h=>by
   have h0:(p.val*q.val).cycleType=0:=by_contra fun hn=>by
     obtain ⟨t,ht⟩:=exists_mem_of_ne_zero hn;have:=Equiv.Perm.two_le_of_mem_cycleType ht
     have:=eq_of_mem_replicate (show t∈ replicate (n+n) 1 by rw[replicate_add,← h];exact mem_add.mpr (Or.inl ht));omega
   exact Subtype.ext (calc p.val = p.val * (q.val * q.val) := by rw [q.2.1, mul_one]
     _=(p.val*q.val)*q.val:=by rw[mul_assoc]
     _=q.val:=by rw[Equiv.Perm.cycleType_eq_zero.mp h0,one_mul]),
   fun h=>by subst h;rw[zj,kd];simp[hc,replicate_add,two_mul]⟩
 by_cases hpq:p=q
 · rw[if_pos (hi.mpr hpq),if_pos hpq]
 · rw[if_neg (mt hi.mp hpq),if_neg hpq]
lemma bR (hc:Fintype.card V=2*4) (z:PM V→ℝ):54*zg (xd 4 2) z=6*zc z+2*zg (zO (zQ 4)) z+2*zg (zO ({2,2}:Multiset ℕ)) z:=by simpa only [gr,gs,fu] using congr_arg (fun A=>zg A z) (fr hc)
lemma cZ (hc:Fintype.card V=2*4) {v:PM V→ℝ} (hv:v∈ zm 2):zg (zO (zQ 4)) v = -6*zc v:=by
 have h0:zg (xS 2) v=0:=by rw[kX,qV];funext M;exact hv M
 have h1:=congr_arg (fun A=>zg A v) (fq hc);simp only[gr,gs,fu] at h1;linarith
lemma fw {n:ℕ} (r1 r2:ℕ) (hc:Fintype.card V=2*n) (hn:4≤ n) (μ:Multiset ℕ) (hμ:μ.sum=n∧(∀ t∈ μ,0 < t)∧μ.count 1=r1∧μ.count 2=r2) (lo hi:ℝ) (hb:(lo≤ zU n r1∧zU n r1≤ hi)∧(lo≤ z3 n r1 r2∧z3 n r1 r2≤ hi)∧(lo≤ z4 n r1 r2∧z4 n r1 r2≤ hi)) {u:PM V→ℝ} (hu2:u∈ qw 2) (hu0:u∈ zm 0):lo*(zW n μ:ℝ)*zc u≤ zg (zO μ) u∧zg (zO μ) u≤ hi*(zW n μ:ℝ)*zc u:=by
 have h:=kV hc hn hμ.1 hμ.2.1 (lo:=lo) (hi:=hi) (by rw[hμ.2.2.1];exact hb.1) (by rw[hμ.2.2.1,hμ.2.2.2];exact hb.2.1) (by rw[hμ.2.2.1,hμ.2.2.2];exact hb.2.2) hu2 hu0
 exact ⟨by linarith [h.1],by linarith [h.2]⟩
lemma dk (hc:Fintype.card V=2*5) {x:PM V→ℝ} (hx:x∈ zm 2):zg (zO (zQ 5)) x≤0:=
 y9 hc
   (fun {W} _ _ hW y hy=>by
     obtain ⟨u,hu2,v,hvo,rfl⟩:=kf (qw (V:=W) 2) y
     have hv2:v∈ zm 2:=(qD 2 v).mpr hvo
     have hu1:u∈ zm 1:=by simpa using (zm (V:=W) 1).sub_mem hy (qM hW (by omega) (by omega) hv2)
     have hi (μ:Multiset ℕ):=zF hW (by omega:2≤4) (fun π p q=>wr π μ p q)
     have h5:zg (zO ({2,2}:Multiset ℕ)) u=zc u+3*zg (zO (zQ 4)) u:=by
       let w:PM W→ℝ:=u+(3:ℝ)•(zO (zQ 4)).mulVec u-(zO ({2,2}:Multiset ℕ)).mulVec u;have h2:w∈ qw 2:=(qw 2).sub_mem ((qw 2).add_mem hu2 ((qw 2).smul_mem 3 (hi _ u hu2))) (hi _ u hu2)
       have h3:w∈ zm 2:=fun M=>by
         have h0:xc 2 w M=xc 2 u M+(3*xc 2 ((zO (zQ 4)).mulVec u) M-xc 2 ((zO ({2,2}:Multiset ℕ)).mulVec u) M):=by
           simp only[xc,w,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_sum];ring_nf
         have hB (μ:Multiset ℕ) (hs:μ.sum=4) (hp:∀ t∈ μ,0 < t) (c0 c1:ℝ)
             (h:(zW 4 μ:ℝ)*xu 4 (μ.count 1) (μ.count 2)=c0∧(zW 4 μ:ℝ)*xk 4 (μ.count 1) (μ.count 2)=c1) :
             xc 2 ((zO μ).mulVec u) M=∑ F∈ zn (M.val.biUnion id) 2,(if F=M then c0 else c1)*xc 2 u F:=by
           rw[kW hW (by omega) (by omega) (qg μ) (fun π p q=>wr π μ p q) hu1 M]
           exact sum_congr rfl fun F hF=>by rw[wk hW (by omega) hs hp M hF,h.1,h.2]
         have h1:Nat.choose 4 2=6:=by decide
         have hT':=hB (zQ 4) (by decide) (by decide) 0 1 (by rw[be (by omega),show (zQ 4).count 1=2 by decide,show (zQ 4).count 2=1 by decide];simp only[xu,xk,h1,show Nat.choose 2 2=1 by decide];norm_num)
         have hD':=hB {2,2} (by decide) (by decide) 1 3 (by rw[vW,show ({2,2}:Multiset ℕ).count 1=0 by decide,show ({2,2}:Multiset ℕ).count 2=2 by decide];simp only[xu,xk,h1,show Nat.choose 0 2=0 by decide];norm_num)
         have h4:∑ F∈ zn (M.val.biUnion id) 2,(3*((if F=M then (0:ℝ) else 1)*xc 2 u F)-(if F=M then 1 else 3)*xc 2 u F) = -xc 2 u M:=by
           rw[sum_eq_single M]
           · simp
           · intro _ _ h;simp[h]
           · intro h;exact absurd (mem_filter.mpr ⟨mem_univ _,fun e he=>subset_biUnion_of_mem id he⟩) h
         rw[h0,hT',hD',mul_sum,← sum_sub_distrib,h4];ring
       have hd:dotProduct u w=0:=by rw[(qV w).mp (by rw[zv];exact (qD 2 w).mp h3 w h2),dotProduct_zero]
       dsimp only[w] at hd;rw[dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,← zv] at hd;change zc u+3*zg (zO (zQ 4)) u-zg (zO ({2,2}:Multiset ℕ)) u=0 at hd;linarith
     have hT:=kE (qg (zQ 4)) (qw 2) (hi _) hu2 hvo;have hD:=kE (qg ({2,2}:Multiset ℕ)) (qw 2) (hi _) hu2 hvo
     have hN:=zZ (u:=u) (v:=v) (by rw[dotProduct_comm];exact hvo u hu2)
     linarith [bR hW (u+v),bR hW u,bR hW v,cZ hW hv2,kA (m:=4) hv2,zu v])
   (fun hW y hy=>by have h:=yr hW (by omega:2≤3) hy;rw[show zA (3-2)=1 by decide] at h;push_cast at h;linarith) hx
lemma gt {k:ℕ} (hc:Fintype.card V=2*k) (hk:2≤ k) {x:PM V→ℝ} (hx:x∈ zm 0) :
   |zg (zO ({k}:Multiset ℕ)) x|≤(1/(2*((k:ℝ)-1)))*(zW k {k}:ℝ)*zc x:=by
 have h:=vr hc hk hx;rw[abs_le,show (1/(2*((k:ℝ)-1)))*(zW k {k}:ℝ)=(zW k {k}:ℝ)/(2*((k:ℝ)-1)) by ring]
 exact ⟨by linarith [h.1],by linarith [h.2]⟩
lemma c5 {k d:ℕ} {ν:Multiset ℕ} (he:ν.erase k={d}) (hd:2≤ d) {B:ℝ} (hB:1/(2*((d:ℝ)-1))=B):∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*d→∀ {z:PM W→ℝ},z∈ zm 0→ |zg (zO (ν.erase k)) z|≤ B*(zW d (ν.erase k):ℝ)*zc z:=
 fun hW _ hz=>by rw[he,← hB];exact gt hW hd hz
lemma fx {m k r:ℕ} (hc:Fintype.card V=2*m) (h:k≤ m∧r≤ m∧m≤ k+r) {v:PM V→ℝ} (hv:v∈ zm r):zg (xy m k) v≤0*zc v:=by rw[kz hc h.1 (r:=r+1) (by omega) h.2.1 (by omega) hv,zero_mul]
lemma dY {m k:ℕ} (hc:Fintype.card V=2*m) (h:k≤3∧3≤ m) {v:PM V→ℝ} (hv:v∈ zm 3):zg (xd m k) v≤0*zc v:=by rw[xF hc h.1 h.2 hv,zero_mul]
lemma dE {m k:ℕ} (hc:Fintype.card V=2*m) (h:1≤ k∧k≤ m∧4≤ m) {v:PM V→ℝ} (hv:v∈ zm 3):zg (xy m k) v≤(kN 4 m k:ℝ)*zc v:=bH hc h.1 h.2.1 (by omega) (by omega) hv
lemma dl {m k:ℕ} (hc:Fintype.card V=2*m) (hk:2≤ k∧k < m)
   {ν:Multiset ℕ} (hν:ν.sum=m∧(∀ t∈ ν,0 < t)∧k∈ ν) {B2 q1 q2 M0 B:ℝ} (hB2:0≤ B2∧B2≤1)
   (hb2:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*(m-k)→∀ {z:PM W→ℝ},z∈ zm 0→ |zg (zO (ν.erase k)) z|≤ B2*(zW (m-k) (ν.erase k):ℝ)*zc z)
   {v:PM V→ℝ} (hQ1:zg (xy m k) v≤ q1*zc v) (hQ2:zg (xy m (m-k)) v≤ q2*zc v) (hM0:zg (xd m k) v≤ M0*zc v)
   (hstep:(1/(2*((k:ℝ)-1)))*B2+B2*(1-1/(2*((k:ℝ)-1)))*q1+(1/(2*((k:ℝ)-1)))*(1-B2)*q2+(1-1/(2*((k:ℝ)-1)))*(1-B2)*M0≤ B) :
   |zg (zO ν) v|≤ B*(zW m ν:ℝ)*zc v:=by
 set B1:ℝ:=1/(2*((k:ℝ)-1));have:(2:ℝ)≤ k:=by exact_mod_cast hk.1
 have h1:0≤ B1:=div_nonneg zero_le_one (by linarith);have h0:B1≤1:=(div_le_one (by linarith)).mpr (by linarith)
 have h2:=yz hc (by omega) hk.2 hν.1 hν.2.1 hν.2.2 h1 h0 hB2.1 hB2.2 (fun hW _ hy=>gt hW hk.1 hy) hb2 v
 have hc':B1*B2*zc v+B2*(1-B1)*zg (xy m k) v+B1*(1-B2)*zg (xy m (m-k)) v+(1-B1)*(1-B2)*zg (xd m k) v≤ B*zc v:=by
   linarith [mul_le_mul_of_nonneg_left hQ1 (mul_nonneg hB2.1 (sub_nonneg.mpr h0)),mul_le_mul_of_nonneg_left hQ2 (mul_nonneg h1 (sub_nonneg.mpr hB2.2)),
     mul_le_mul_of_nonneg_left hM0 (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hB2.2)),mul_le_mul_of_nonneg_right hstep (zu v)]
 linarith [mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (zW m ν):(0:ℝ)≤ zW m ν)]
lemma gu:∀ m:ℕ,3≤ m→∀ {V:Type u} [Fintype V] [DecidableEq V],Fintype.card V=2*m→∀ {ν:Multiset ℕ},ν.sum=m→(∀ t∈ ν,0 < t)→ ν.count 1=0→(∃ t∈ ν,t≠2)→ ν≠{3,3}→∀ {x:PM V→ℝ},x∈ zm 0→ |zg (zO ν) x|≤ kr m*(zW m ν:ℝ)*zc x:=by
 intro m;induction m using Nat.strongRecOn with
 | ind m IH =>
   intro h6 V _ _ hc ν hs hp hr1 hne2 hne33 x hx0
   by_cases hsg:ν={m};· subst hsg;nlinarith [gt hc (by omega) hx0,wa h6,dj m {m} x]
   by_cases hm3e:m=3;· subst hm3e;exact absurd (bs hs hp hr1) hsg
   by_cases hm4e:m=4;· subst hm4e;exact absurd (wb hs hp hr1 hne2) hsg
   by_cases hm5e:m=5
   · subst hm5e; obtain rfl : ν = {3, 2} := (bt hs hp hr1).resolve_left hsg; rw [show kr 5 = 1 / 6 by norm_num [kr]]
     refine ks hc (by omega : 2 ≤ 5) ({3, 2} : Multiset ℕ) _ hx0
       (fun _ hu2 hu0=>by have h:=wo hc (ν:={3,2}) (by decide) (by decide) (by decide) hu2 hu0;rw[abs_le];constructor<;>linarith)
       (fun v hv2 => dl hc (k := 2) (by omega) (by decide) (B2 := 1 / 4) (q1 := 1 / 3) (by norm_num) (c5 (by decide) (by omega) (by norm_num))
         (by have hQ:=congr_arg (fun A=>zg A v) (bx hc (by omega:2≤5));simp only[gr,gs,fu] at hQ;have hT:zg (zO (2 ::ₘ replicate (5-2) 1)) v≤0:=dk hc hv2;linarith [mul_nonpos_of_nonneg_of_nonpos (by norm_num:(0:ℝ)≤2/(3*(5:ℝ)*((5:ℝ)-1))) hT])
         (fx hc (by omega) hv2) (by rw[kA (m:=5) hv2,zero_mul]) (by norm_num))
   by_cases hm6e:m=6
   · subst hm6e; obtain rfl : ν = {4, 2} := ((wc hs hp hr1 hne2).resolve_left hsg).resolve_right hne33; rw [show kr 6 = 1 / 6 by norm_num [kr]]
     refine ks hc (by omega : 3 ≤ 6) ({4, 2} : Multiset ℕ) _ hx0
       (fun _ hu3 hu0=>by have h:=(vR hc (ν:={4,2}) (by decide) (by decide) (by decide) hu3 hu0).2 (by decide) (by decide);rw[abs_le];constructor<;>linarith)
       (fun v hv3 => dl hc (k := 2) (by omega) (by decide) (B2 := 1 / 6) (q1 := 1) (by norm_num) (c5 (by decide) (by omega) (by norm_num))
         (by simpa using vN hc (by omega:2≤6) v) (fx hc (by omega) hv3) (dY hc (by omega) hv3) (by norm_num))
   have h2:7≤ m:=by omega
   refine ks hc (by omega : 3 ≤ m) ν _ hx0
     (fun u hu3 hu0=>by have h:=vV hc h2 hs hp hr1 hne2 hu3 hu0;rw[abs_le];constructor<;>nlinarith [h.1,h.2,wC h2,dj m ν u])
     (fun v hv3=>by
       rcases bM h2 hs hp hr1 hne2 hsg with ⟨rfl,rfl⟩ | ⟨k,hkm,hk2,h2k,hs',hp',hr1',hne2',hne33'⟩
       · exact dl hc (k := 3) (by omega) (by decide) (B2 := 1 / 4) (by norm_num)
           (fun hW _ hz=>by
             rw[show ({3,3,3}:Multiset ℕ).erase 3={3,3} by decide]
             exact ks hW (by omega : 3 ≤ 6) ({3, 3} : Multiset ℕ) _ hz
               (fun _ hu3 hu0=>by have h:=(vR hW (by decide) (by decide) (by decide) hu3 hu0).1 rfl;rw[abs_le];constructor<;>linarith)
               (fun _ hw3 => dl hW (k := 3) (by omega) (by decide) (B2 := 1 / 4) (by norm_num) (c5 (by decide) (by omega) (by norm_num))
                 (fx hW (by omega) hw3) (fx hW (by omega) hw3) (dY hW (by omega) hw3) (by norm_num)))
           (dE hc (by omega) hv3) (dE hc (by omega) hv3) (dY hc (by omega) hv3)
           (by have h:=bN;rw[show 9-3=6 by rfl];norm_num at h ⊢;linarith)
       · have h3:∀ {W:Type u} [Fintype W] [DecidableEq W],Fintype.card W=2*(m-k)→∀ {z:PM W→ℝ},z∈ zm 0→ |zg (zO (ν.erase k)) z|≤ kr (m-k)*(zW (m-k) (ν.erase k):ℝ)*zc z:=
           fun hW _ hz=>IH (m-k) (by omega) (by omega) hW hs' hp' hr1' hne2' hne33' hz
         have h1:=dE hc (by omega:1≤ k∧k≤ m∧4≤ m) hv3;have h4:=dE hc (by omega:1≤ m-k∧m-k≤ m∧4≤ m) hv3
         by_cases hm29:m≤29
         · exact dl hc (by omega) ⟨hs, hp, hkm⟩ (xD (by omega)) h3 h1 h4
             (by split_ifs with hk4;exact xL hc hk4 h2k hv3;exact dY hc (by omega) hv3) (cl h2 hm29 hk2 h2k)
         · have h0 : 30 ≤ m := by omega
           have h1':zg (xy m k) v≤(((m:ℝ)-(k:ℝ))/((m:ℝ)-4/5))^4*zc v:=
             h1.trans (mul_le_mul_of_nonneg_right (yb h0 (r:=4) (by omega) hk2 (by omega)) (zu v))
           by_cases hk4:4≤ k
           · have h5 := yb h0 (r := 4) (by omega) (k := m - k) (by omega) (by omega)
             rw[Nat.cast_sub (by omega:k≤ m),show (m:ℝ)-((m:ℝ)-(k:ℝ))=(k:ℝ) by ring] at h5
             exact dl hc (by omega) ⟨hs, hp, hkm⟩ (xD (by omega)) h3 h1'
               (h4.trans (mul_le_mul_of_nonneg_right h5 (zu v))) (xL hc hk4 h2k hv3) (wD h0 hk4 h2k)
           · exact dl hc (by omega) ⟨hs, hp, hkm⟩ (xD (by omega)) h3 h1' (fx hc (by omega) hv3) (dY hc (by omega) hv3) (by
               rcases (by omega:k=2∨k=3) with rfl | rfl
               · have h:=bf h0;dsimp only at h;norm_num at h ⊢;linarith
               · have h:=bg h0;dsimp only at h;norm_num at h ⊢;linarith))
lemma gv:∀ s:ℕ,2≤ s→∀ {V:Type u} [Fintype V] [DecidableEq V],let n:=2*s+2;let μ:=replicate s 2+({1,1}:Multiset ℕ)
   Fintype.card V=2*n→∀ {x:PM V→ℝ},x∈ zm 0 →
     -(cMm n*qE n 2)*(zW n μ:ℝ)*zc x≤ zg (zO μ) x∧zg (zO μ) x≤ qE n 2*(zW n μ:ℝ)*zc x:=by
 intro s hs;induction s,hs using Nat.le_induction with
 | base =>
   intro V _ _;dsimp only;intro hc x h5;set μ:=replicate 2 2+({1,1}:Multiset ℕ);rw[cn]
   refine k9 hc (by omega : 3 ≤ 6) μ _ _ h5
     (fun _ hu3 hu0=>(vE (hs:=by omega) (hn:=by omega) hc (hμ:=rfl) hu3 hu0).1 rfl) (fun v hv3=>⟨?_,?_⟩)
   · rw [show μ = 1 ::ₘ 1 ::ₘ ({2, 2} : Multiset ℕ) by dsimp only [μ]; decide]
     exact (vT (m := 4) hc (by decide) (by decide) (by decide) (-(1 / 6)) (7 / 12)
       (fun hW _ hy => k9 hW (by omega : 2 ≤ 4) ({2, 2} : Multiset ℕ) _ _ hy
         (fun _ hu2 hu0 => fw 0 2 hW (by omega) {2, 2} (by decide) (-(1 / 6)) (7 / 12)
           (by simp only[zU,z3,z4,xu,xk,show Nat.choose 4 2=6 by decide,show Nat.choose 0 2=0 by decide];norm_num) hu2 hu0)
         (fun w hw2=>by
           have hb:zg (zO ({2,2}:Multiset ℕ)) w=3*zc w:=by linarith [bR hW w,cZ hW hw2,kA (m:=4) hw2]
           rw[hb,vW];push_cast;constructor<;>linarith [zu w]))
       (qM hc (by omega) (by omega) hv3)).1
   · rw [show μ = xb 6 by dsimp only [μ]; decide]
     have hg:=yk hc (fun y hy=>by
       have hp:=kh hc (μ:=zQ 6) (by decide) (by decide) y
       rw[show (zQ 6).erase 1=zQ 5 by decide,show (zQ 6).count 1=4 by decide] at hp
       have hs:∑ e:xx V,zg (zO (zQ 5)) (ze e y)≤0:=sum_nonpos fun e _ =>
         dk (by rw[Fintype.card_subtype_compl,Fintype.card_coe,e.property,hc]) (kb e hy)
       push_cast at hp;linarith) hv3
     rw[cg,xw];push_cast;linarith [zu v]
 | succ s hs IH =>
   intro V _ _;dsimp only;intro hc x h5;set n:=2*(s+1)+2;set μ:=replicate (s+1) 2+({1,1}:Multiset ℕ)
   refine k9 hc (by omega:3≤ n) μ _ _ h5 (fun u hu3 hu0 => ?_) (fun v hv3 => ?_)
   · have h := (vE (s := s + 1) (n := n) (by omega) rfl hc rfl hu3 hu0).2 (by omega)
     rw[fY] at h;have:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ft n) (xI (by omega:2≤ n)).le) (dj n μ u)
     exact ⟨by linarith [h.1],by linarith [h.2]⟩
   · have h4 : n - 2 = 2 * s + 2 := by omega
     set Mp:ℝ:=qE (n-2) 2;set Mm:ℝ:=cMm (n-2)*qE (n-2) 2;set q:=zg (xy n 2) v
     have h6 := yI hc (by omega : 4 ≤ n) (μ := μ) (by dsimp only [μ, n]; simp; omega)
       (fun t ht=>(mem_add.mp ht).elim (fun h1=>by rw[eq_of_mem_replicate h1];omega) fun h2=>by simp at h2;omega)
       (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩))) (Mp:=Mp) (Mm:=Mm)
       (fun hW _ hz=>by
         rw[show μ.erase 2=replicate s 2+({1,1}:Multiset ℕ) by dsimp only[μ];rw[replicate_succ,cons_add,erase_cons_head]]
         have hI:=IH (h4 ▸ hW) hz;rw[← h4] at hI;exact ⟨by linarith [hI.1],by linarith [hI.2]⟩)
       (kz hc (by omega) (r:=4) (by omega) (by omega) (by omega) hv3)
       (xF hc (by omega) (by omega) hv3)
     have h7:=dE hc (k:=2) (by omega) hv3;have hd:=xI (by omega:2≤ n-2)
     have h8:0≤ Mp-Mm/2:=by dsimp only[Mp,Mm];nlinarith [cJ (n-2)]
     have h9:0≤ Mm-Mp/2:=by dsimp only[Mp,Mm];nlinarith [cm (n-2)]
     set u:ℝ:=(kN 4 n 2:ℝ)
     have h0:u*Mp+(1-u)*(Mm/2)≤ qE n 2∧u*Mm+(1-u)*(Mp/2)≤ cMm n*qE n 2:=by
       by_cases hs13:s+1≤13
       · exact bu (s:=s+1) (by omega) hs13
       · have h3 : 30 ≤ n := by omega
         have hU:=yb h3 (r:=4) (by omega) (k:=2) (by omega) (by omega)
         have h1:=mul_le_mul_of_nonneg_left hU h8;have h2:=mul_le_mul_of_nonneg_left hU h9
         dsimp only[Mp,Mm] at h1 h2 ⊢;rw[wp (by omega:18≤ n-2)] at h1 h2 ⊢;rw[wp (by omega:18≤ n)]
         exact ⟨by linarith [wE h3],by linarith [wF h3]⟩
     have ha:(0:ℝ)≤ zW n μ:=Nat.cast_nonneg _
     have he:Mp*q+(Mm/2)*(zc v-q)≤ qE n 2*zc v:=by linarith [mul_le_mul_of_nonneg_left h7 h8,mul_le_mul_of_nonneg_right h0.1 (zu v)]
     have hf:Mm*q+(Mp/2)*(zc v-q)≤ cMm n*qE n 2*zc v:=by linarith [mul_le_mul_of_nonneg_left h7 h9,mul_le_mul_of_nonneg_right h0.2 (zu v)]
     exact ⟨by linarith [h6.1,mul_le_mul_of_nonneg_left hf ha],by linarith [h6.2,mul_le_mul_of_nonneg_left he ha]⟩
lemma cK {n:ℕ} (hc:Fintype.card V=2*n) (hn:4≤ n) {μ:Multiset ℕ} (hs:μ.sum=n) (hp:∀ t∈ μ,0 < t) (hr1:μ.count 1=2) {x:PM V→ℝ} (hx2:x∈ qw 2) (hx0:x∈ zm 0):zg (zO μ) x≤(zW n μ:ℝ)*qE n 2*zc x:=by
 obtain ⟨u,h0,v,h3,rfl⟩:=kf (qw (V:=V) 1) x
 have h4:v∈ zm 1:=(qD 1 v).mpr h3
 have h5:u∈ zm 0:=by simpa using (zm (V:=V) 0).sub_mem hx0 (qM hc (Nat.zero_le 1) (by omega) h4)
 have h6:v∈ qw 2:=by simpa using (qw (V:=V) 2).sub_mem hx2 (vH hc (by omega) (by omega) h0)
 rw [kE (qg μ) (qw 1) (zF hc (by omega) (fun π p q => wr π μ p q)) h0 h3,
   zZ (by rw[dotProduct_comm];exact h3 u h0)]
 have h1:=vY hc (by omega) hs hp h0 h5;rw[hr1,fY] at h1
 have h2:=wA hc hn hs hp hr1 h6 h4;rw[fY] at h2;linarith
lemma fy:∀ n:ℕ,2≤ n→∀ {V:Type u} [Fintype V] [DecidableEq V],Fintype.card V=2*n→∀ {μ:Multiset ℕ},μ.sum=n→(∀ t∈ μ,0 < t)→2≤ μ.count 1→∀ {x:PM V→ℝ},x∈ zm 0→ zg (zO μ) x≤(zW n μ:ℝ)*qE n (μ.count 1)*zc x:=by
 intro n;induction n using Nat.strongRecOn with
 | ind n IH =>
   intro h4 V _ _ hc μ hs hp hr1 x hx0
   by_cases hall1:∀ t∈ μ,t=1
   · have h1:μ=replicate (Multiset.card μ) 1:=eq_replicate.mpr ⟨rfl,hall1⟩
     have hμr:μ=replicate n 1:=by have:=congr_arg Multiset.sum h1;simp[hs] at this;rwa [← this] at h1
     rw[hμr,fv hc,fu,vB,count_replicate_self,
       show qE n n=1 by unfold qE;have:(2:ℝ)≤ n:=(by exact_mod_cast h4);rw[div_eq_one_iff_eq (by nlinarith)];ring];simp
   by_cases hr12:μ.count 1=2
   · rw[hr12];obtain ⟨_,hμe,hνs,hνp,hν1⟩:=ck hs hp hr12
     set ν:=(μ.erase 1).erase 1;have hν2:=kR hνp hν1
     have hlt2 (s:Multiset ℕ) (h2:∀ t∈ s,2≤ t) (hs':s.sum < 2):s=0:=by_contra fun hn=>by
       obtain ⟨a,ha⟩:=exists_mem_of_ne_zero hn;have:=h2 a ha;have:=le_sum_of_mem ha;omega
     by_cases h4':n=2;· subst h4';rw[show μ=replicate 2 1 by rw[hμe,hlt2 ν hν2 (by omega)];decide,fv hc,fu,vB,xw];norm_num
     by_cases hn3:n=3;· exfalso;rw[hlt2 ν hν2 (by omega)] at hνs;simp at hνs;omega
     by_cases h6:n=4
     · subst h6
       have hνeq:ν={2}:=by
         obtain ⟨a,ha⟩:=exists_mem_of_ne_zero (s:=ν) fun h0=>by rw[h0] at hνs;simp at hνs
         have h8:a=2:=by have:=hν2 a ha;have:=le_sum_of_mem ha;omega
         subst h8;rw[← cons_erase ha,hlt2 (ν.erase 2) (fun t ht=>hν2 t (mem_of_mem_erase ht)) (by have:=jZ hνs ha;omega)];rfl
       refine xE hc (by omega : 2 ≤ 4) μ _ hx0 (fun _ hu2 hu0 => cK hc (by omega) hs hp hr12 hu2 hu0) (fun v hv2 => by
         rw[show μ=zQ 4 by rw[hμe,hνeq];decide,cZ hc hv2];nlinarith [xI (by omega:2≤4),dj 4 (zQ 4) v,zu v])
     have h5:3≤ n-2:=by omega
     by_cases hall2:∀ t∈ ν,t=2
     · obtain ⟨s, hh, hνr⟩ := wd hνs hall2; have h9 : n = 2 * s + 2 := by omega
       subst h9;rw[show μ=replicate s 2+({1,1}:Multiset ℕ) by rw[hμe,hνr]];linarith [(gv s (by omega) hc hx0).2]
     · push Not at hall2
       by_cases h33:ν={3,3}
       · have hd : n = 8 := by rw [h33] at hνs; simp at hνs; omega
         subst hd;rw[show μ={3,3,1,1} by rw[hμe,h33];decide]
         refine xE hc (by omega : 3 ≤ 8) ({3, 3, 1, 1} : Multiset ℕ) _ hx0
           (fun _ hu3 hu0=>by have h:=yn hc rfl hu3 hu0;rw[fY] at h;linarith)
           (fun v hv3=>by
             have h := dl hc (k := 3) (by omega) (ν := {3, 3, 1, 1}) (by decide) (B2 := 13 / 40) (B := qE 8 2) (by norm_num)
               (fun hW _ hz=>by
                 rw[show ({3,3,1,1}:Multiset ℕ).erase 3={3,1,1} by decide]
                 exact ks hW (by omega : 2 ≤ 5) ({3, 1, 1} : Multiset ℕ) _ hz
                   (fun _ hu2 hu0=>by
                     have h := fw 2 0 hW (by omega) {3, 1, 1} (by decide) (-(13 / 40)) (13 / 40)
                       (by simp only[zU,z3,z4,xu,xk,show Nat.choose 5 2=10 by decide,show Nat.choose 2 2=1 by decide];norm_num) hu2 hu0
                     rw[abs_le];constructor<;>linarith)
                   (fun w hw2=>by
                     rw[show ({3,1,1}:Multiset ℕ)=1 ::ₘ 1 ::ₘ ({3}:Multiset ℕ) by decide]
                     have h := vT (m := 3) (ν := {3}) hW (by decide) (by decide) (by decide) (-(1 / 4 : ℝ)) (1 / 4)
                       (fun hW' _ hy=>by have hb:=vr hW' (by omega:2≤3) hy;push_cast at hb;exact ⟨by linarith [hb.1],by linarith [hb.2]⟩) hw2
                     rw[abs_le];constructor<;>nlinarith [h.1,h.2,dj 5 (1 ::ₘ 1 ::ₘ ({3}:Multiset ℕ)) w]))
               (dE hc (by omega) hv3) (dE hc (by omega) hv3) (dY hc (by omega) hv3)
               (by have h:=yJ;rw[show 8-3=5 by rfl];norm_num at h ⊢;linarith)
             linarith [le_abs_self (zg (zO ({3,3,1,1}:Multiset ℕ)) v)])
       · refine xE hc (by omega : 2 ≤ n) μ _ hx0 (fun _ hu2 hu0 => cK hc (by omega) hs hp hr12 hu2 hu0) (fun v hv2 => by
           have h3 := (vT (m := n - 2) (by rw [show n - 2 + 2 = n by omega]; exact hc) hνs hνp hν1 (-kr (n - 2)) (kr (n - 2))
             (fun hW _ hy=>by have hb:=abs_le.mp (gu (n-2) h5 hW hνs hνp hν1 hall2 h33 hy);exact ⟨by linarith [hb.1],by linarith [hb.2]⟩) hv2).2
           rw[← show μ=1 ::ₘ 1 ::ₘ ν by rw[hμe,add_comm];simp,show n-2+2=n by omega] at h3
           have he:=wB h5;rw[show n-2+2=n by omega] at he;nlinarith [dj n μ v])
   · push Not at hall1; obtain ⟨a, h7, hg⟩ := hall1; have hf : (1 : ℕ) ∈ μ := count_pos.mp (by omega)
     have h6:4≤ n:=by
       obtain ⟨r,hr⟩:=Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp (by rw[count_erase_of_ne (Ne.symm hg) _]:μ.count 1≤(μ.erase a).count 1))
       have:=congr_arg Multiset.sum hr;simp at this;have:=jZ hs h7;have:=hp a h7;omega
     exact wM hc (by omega) hs hp (by omega)
       (fun hW _ hy=>IH (n-1) (by omega) (by omega) hW (jZ hs hf) (fun t ht=>hp t (mem_of_mem_erase ht)) (by rw[count_erase_self];omega) hy) hx0
lemma dR {k:ℕ} (hc:Fintype.card V=2*k) (hk:4≤ k) {lo hi:ℝ} (hb:lo≤ z3 k 0 0∧lo≤ z4 k 0 0∧z3 k 0 0≤ hi∧z4 k 0 0≤ hi) {y:PM V→ℝ} (hy2:y∈ qw 2) (hy1:y∈ zm 1):lo*(zW k {k}:ℝ)*zc y≤ zg (zO {k}) y∧zg (zO {k}) y≤ hi*(zW k {k}:ℝ)*zc y:=by
 have h:=va hc hk (μ:={k}) (by simp) (fun _ h=>by simp at h;omega) hy2 hy1
 rw[show ({k}:Multiset ℕ).count 1=0 by simp[show (1:ℕ)≠k by omega],show ({k}:Multiset ℕ).count 2=0 by simp[show (2:ℕ)≠k by omega]] at h
 have:=le_min hb.1 hb.2.1;have:=max_le hb.2.2.1 hb.2.2.2
 exact ⟨by nlinarith [h.1,dj k {k} y],by nlinarith [h.2,dj k {k} y]⟩
end Assembly
lemma main_proof:type_of% @OMA.S_arxiv_2510_17135.main:=by
 intro n hn μ hsum hpos hcase u v huv p q hp hq τ x hxsum;have hc:Fintype.card (Fin (2*n))=2*n:=Fintype.card_fin (2*n)
 have h0:x∈ zm (V:=Fin (2*n)) 0:=by rw[qL];convert hxsum
 rw[show τ=(zW n μ:ℝ)*qE n (μ.count 1) from gE hn μ hsum hpos u v huv p q hp hq,
   show dotProduct x ((OMA.S_arxiv_2510_17135.adjacency μ).mulVec x)=zg (zO (V:=Fin (2*n)) μ) x by unfold zg;rw[bi]]
 change zg (zO (V:=Fin (2*n)) μ) x≤(zW n μ:ℝ)*qE n (μ.count 1)*zc x
 by_cases hr1:2≤ μ.count 1
 · exact fy n hn hc hsum hpos hr1 h0
 · rcases hcase with h2 | ⟨h3,rfl⟩
   · exact absurd h2 hr1
   · have h1 : 3 ≤ n := by by_contra hlt; have : n = 2 := (by omega); subst this; have : ({2 - 1, 1} : Multiset ℕ).count 1 = 2 := (by decide); omega
     rw [show ({n - 1, 1} : Multiset ℕ).count 1 = 1 by simp [show n - 1 ≠ 1 by omega],
       show qE n 1=1/(2*(n:ℝ)) by unfold qE;have:(3:ℝ)≤ n:=(by exact_mod_cast h1);rw[div_eq_div_iff (by nlinarith) (by linarith)];ring]
     exact v4 hc h1 h3
       (fun hW _ hy2 hy1=>dR hW (by omega) (by simp only[z3,z4,xu,xk,show Nat.choose 4 2=6 by decide,show Nat.choose 0 2=0 by decide];norm_num) hy2 hy1)
       (fun hW _ hy2 hy1=>dR hW (by omega) (by simp only[z3,z4,xu,xk,show Nat.choose 5 2=10 by decide,show Nat.choose 0 2=0 by decide];norm_num) hy2 hy1)
       (fun {k} hk {W} _ _ hW y hy=>w3 hW (by omega) hy) h0
end
end P2510
theorem OMA.solution:type_of% @OMA.S_arxiv_2510_17135.main:=P2510.main_proof