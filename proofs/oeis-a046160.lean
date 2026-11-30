import OMAStatements.S_oeis_a046160
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

-- Necessity
namespace OMA.S_oeis_a046160
private def tot (c : Column) := c 0 + c 1 + c 2 + c 3 + c 4
private def d (c : Column) (i : Fin 5) := tot c - 3*c i

private lemma same (c : Column) (i : Fin 5) :
    reflect c i i = c i + d c i := by simp [reflect,d,tot]; omega

private lemma other (c : Column) {i j : Fin 5} (h : j ≠ i) :
    reflect c i j = c j := Function.update_of_ne h ..

private lemma jump (c : Column) (i : Fin 5) : tot (reflect c i) = tot c + d c i := by
  fin_cases i <;> simp [tot,d,reflect] <;> ring

private lemma selfd (c : Column) (i : Fin 5) : d (reflect c i) i = -d c i := by
  unfold d; rw [jump, same]; unfold d; omega

private lemma otherd (c : Column) {i j : Fin 5} (h : j ≠ i) :
    d (reflect c i) j = d c j + d c i := by
  unfold d; rw [jump,other _ h]; unfold d; omega

private lemma twice (c : Column) (i : Fin 5) : reflect (reflect c i) i = c := by
  funext k; by_cases h : k=i
  · subst k; rw [same,selfd,same]; omega
  · rw [other _ h, other _ h]

private lemma braid (c : Column) {i j : Fin 5} (h : i ≠ j) :
    reflect (reflect (reflect c i) j) i = reflect (reflect (reflect c j) i) j := by
  funext k
  by_cases hi : k=i
  · subst k
    rw [same,otherd _ h,other _ h,selfd,otherd _ h.symm,same,
        other _ h,same,other _ h,otherd _ h]
    omega
  · by_cases hj : k=j
    · subst k
      rw [other _ h.symm,same,other _ h.symm,otherd _ h.symm,same,
          other _ h.symm,same,otherd _ h.symm,selfd,otherd _ h]
      omega
    · rw [other _ hi,other _ hj,other _ hi,other _ hj,other _ hi,other _ hj]

private inductive Rise (o : Column) : Column → Prop where
  | start : Rise o o
  | up {c : Column} (i : Fin 5) (prev : Rise o c) (pos : 0 < d c i) :
      Rise o (reflect c i)

private lemma ge_start {o c : Column} (h : Rise o c) : ∀ i, o i ≤ c i := by
  induction h with
  | start => intro i; rfl
  | up j _ hj ih =>
    intro i; by_cases h : i = j
    · subst i; rw [same]; exact le_trans (ih j) (by omega)
    · rw [other _ h]; exact ih i

private lemma ge_total {o c : Column} (h : Rise o c) : tot o ≤ tot c := by
  have gg := ge_start h
  have h0 := gg 0; have h1 := gg 1; have h2 := gg 2; have h3 := gg 3; have h4 := gg 4
  unfold tot; omega

private theorem down {o : Column} (start : ∀ i, 0 ≤ d o i) :
    ∀ {c : Column}, Rise o c → ∀ j, d c j < 0 → Rise o (reflect c j) := by
  suffices aux : ∀ n c, (tot c - tot o).toNat = n →
      Rise o c → ∀ j, d c j < 0 → Rise o (reflect c j) by
    intro c hc j hj; exact aux _ c rfl hc j hj
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hn hc j hj
    cases hc with
    | start => exact False.elim (by have := start j; omega)
    | @up y i hy hi =>
      by_cases e : i=j
      · subst j; rw [twice]; exact hy
      · have h1 := otherd y (Ne.symm e)
        have decY : d y j < 0 := by omega
        have yl : (tot y - tot o).toNat < n := by
          have := ge_total hy; rw [jump] at hn; omega
        have hz := ih _ yl y rfl hy j decY
        have h2 := otherd y e
        have decZ : d (reflect y j) i < 0 := by omega
        have zl : (tot (reflect y j) - tot o).toNat < n := by
          have := ge_total hz; rw [jump]; rw [jump] at hn; omega
        have hw := ih _ zl (reflect y j) rfl hz i decZ
        have posW : 0 < d (reflect (reflect y j) i) j := by
          rw [otherd _ (Ne.symm e), selfd, otherd _ e]; omega
        have hv := Rise.up j hw posW
        have posV : 0 < d (reflect (reflect (reflect y j) i) j) i := by
          rw [otherd _ e,selfd,otherd _ (Ne.symm e),selfd,otherd _ e]; omega
        have hh := Rise.up i hv posV
        rw [← braid y e, twice] at hh
        exact hh

private theorem orbit_ge {o : Column} (hd : ∀ i, 0 ≤ d o i) (w : List (Fin 5)) :
    ∀ i, o i ≤ columnAfter o w i := by
  apply ge_start
  induction w with
  | nil => exact Rise.start
  | cons i w ih =>
    change Rise o (reflect (columnAfter o w) i)
    rcases lt_trichotomy (d (columnAfter o w) i) 0 with h|h|h
    · exact down hd ih i h
    · have fix : reflect (columnAfter o w) i = columnAfter o w := by
        funext j; by_cases e : j=i
        · subst j; rw [same,h,add_zero]
        · exact other _ e
      rwa [fix]
    · exact Rise.up i ih h

private lemma mod_inv (w : List (Fin 5)) :
    (tot (columnAfter bends w)) % 3 = 0 ∧
    ∀ i, columnAfter bends w i % 3 = bends i % 3 := by
  induction w with
  | nil => exact ⟨by decide, fun _ => rfl⟩
  | cons j w ih =>
    rcases ih with ⟨ht, h⟩
    change tot (reflect (columnAfter bends w) j) % 3 = 0 ∧ _
    refine ⟨?_, ?_⟩
    · rw [jump]; unfold d; omega
    · intro i
      change reflect (columnAfter bends w) j i % 3 = bends i % 3
      by_cases e : i=j
      · subst i; rw [same]; unfold d; have := h j; omega
      · rw [other _ e]; exact h i

private def mix (c u : Column) (t : ℤ) : Column := fun i => c i + t*u i

private lemma lin_step (c u : Column) (t : ℤ) (i : Fin 5) :
    reflect (mix c u t) i = mix (reflect c i) (reflect u i) t := by
  funext j; by_cases e : j=i
  · subst j; rw [same]; unfold mix d tot
    rw [same,same]; unfold d tot; ring
  · rw [other _ e]; unfold mix; rw [other _ e,other _ e]

private lemma lin_orbit (c u : Column) (t : ℤ) (w : List (Fin 5)) :
    columnAfter (mix c u t) w = mix (columnAfter c w) (columnAfter u w) t := by
  induction w with
  | nil => rfl
  | cons i w ih => change reflect _ i = mix (reflect _ i) (reflect _ i) t
                   rw [ih,lin_step]

private lemma lower (t : ℤ) (ht : t = 1 ∨ t = -1) (w : List (Fin 5)) (i : Fin 5) :
    bends i + t*weightedHeights i ≤
    columnAfter bends w i + t*columnAfter weightedHeights w i := by
  let o := mix bends weightedHeights t
  have dom : ∀ j, 0 ≤ d o j := by
    rcases ht with h|h <;> subst t <;> intro j <;> fin_cases j <;> decide
  have bound := orbit_ge dom w i
  dsimp only [o] at bound
  rw [lin_orbit] at bound
  exact bound

/-- The complete necessary condition of the unmodified conjecture, including
positivity and exclusion of the equatorial bend 3. -/
theorem offPlane_necessary (b : ℤ) (hb : occursOffPlane b) :
    0 < b ∧ b ≠ 3 ∧ (b % 3 = 0 ∨ b % 3 = 2) := by
  obtain ⟨w,i,eq,hn⟩ := hb
  have h₁ := lower 1 (Or.inl rfl) w i
  have h₂ := lower (-1) (Or.inr rfl) w i
  have hm := (mod_inv w).2 i
  rw [eq] at h₁ h₂ hm
  fin_cases i <;> simp [bends,weightedHeights] at h₁ h₂ hm hn <;> omega


end OMA.S_oeis_a046160

-- EisenOrbit
namespace OMA.S_oeis_a046160
namespace Construct

abbrev E := ℤ × ℤ
abbrev V := E × E
-- Coefficients in Z[rho], rho² = rho−1.
def er (p : E) : E := (-p.2, p.1+p.2)
def en (p : E) : ℤ := p.1^2+p.1*p.2+p.2^2
def vr (p : V) : V := (er p.1, er p.2)
def ns (p : V) : ℤ := en p.1 + en p.2
def nd (p : V) : ℤ := en p.1 - en p.2

def frame (k : ℤ) (f : V → ℤ) (p q : V) : Column :=
  ![k, f p - k, f q - k, f (p+q) - k, f (vr p+q) - k]

def showB := frame (-1) ns
def showH := frame 0 nd
def Reach (x y : Column) : Prop :=
  ∃ (w : List (Fin 5)) (σ : Equiv.Perm (Fin 5)),
  (∀ i, x i = columnAfter bends w (σ i)) ∧
  (∀ i, y i = columnAfter weightedHeights w (σ i))

private lemma refPerm {x a : Column} (σ : Equiv.Perm (Fin 5))
    (h : ∀ i, x i = a (σ i)) (j i : Fin 5) :
    reflect x j i = reflect a (σ j) (σ i) := by
  have hsum : (∑ i, x i) = ∑ i, a i := by
    simp only [h]
    exact Equiv.sum_comp σ a
  have five (f : Column) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_four]
    change f 0 + (f 1 + f 2 + f 3 + f 4) = _
    omega
  rw [five x, five a] at hsum
  by_cases hij : i = j
  · subst i; simp only [reflect,Function.update_self]; rw [hsum,h]
  · simp [reflect, hij, h]

lemma Reach.ref {x y : Column} (r : Reach x y) (i : Fin 5) :
    Reach (reflect x i) (reflect y i) := by
  obtain ⟨w,σ,h,g⟩ := r
  exact ⟨σ i :: w, σ, refPerm σ h i, refPerm σ g i⟩

lemma Reach.perm {x y : Column} (r : Reach x y) (π : Equiv.Perm (Fin 5)) :
    Reach (x ∘ π) (y ∘ π) := by
  obtain ⟨w,σ,h,g⟩ := r
  exact ⟨w,π.trans σ,fun i ↦ h (π i),fun i ↦ g (π i)⟩

def Fr (p q : V) : Prop := Reach (showB p q) (showH p q)

def initialP : V := ((1,0),(0,0))
def initialQ : V := ((0,0),(1,0))

lemma rootFr : Fr initialP initialQ := by
  refine ⟨[],Equiv.refl _,?_,?_⟩ <;> intro i <;> fin_cases i <;> decide

private def cyc : Equiv.Perm (Fin 5) :=
  (Equiv.swap 1 3).trans (Equiv.swap 1 4)

set_option maxHeartbeats 1500000 in
lemma Fr.t {p q : V} (g : Fr p q) : Fr (p+q) q := by
  have h := ((g.ref 1).ref 4).perm cyc
  apply (show
    showB (p+q) q = (reflect (reflect (showB p q) 1) 4) ∘ cyc ∧
    showH (p+q) q = (reflect (reflect (showH p q) 1) 4) ∘ cyc from ?_).elim
  · intro hb hh; unfold Fr; rw [hb,hh]; exact h
  constructor <;> funext i <;> fin_cases i <;>
    simp [showB,showH,frame,reflect,cyc,Equiv.swap_apply_def,vr,er,en,ns,nd] <;> ring

set_option maxHeartbeats 1500000 in
lemma Fr.r {p q : V} (g : Fr p q) : Fr (vr p) q := by
  have h := (g.ref 3).perm (Equiv.swap 3 4)
  apply (show
    showB (vr p) q = (reflect (showB p q) 3) ∘ Equiv.swap 3 4 ∧
    showH (vr p) q = (reflect (showH p q) 3) ∘ Equiv.swap 3 4 from ?_).elim
  · intro hb hh; unfold Fr; rw [hb,hh]; exact h
  constructor <;> funext i <;> fin_cases i <;>
    simp [showB,showH,frame,reflect,Equiv.swap_apply_def,vr,er,en,ns,nd] <;> ring

set_option maxHeartbeats 1500000 in
lemma Fr.s {p q : V} (g : Fr p q) : Fr q p := by
  have h := (g.ref 4).perm (Equiv.swap 1 2)
  apply (show
    showB q p = (reflect (showB p q) 4) ∘ Equiv.swap 1 2 ∧
    showH q p = (reflect (showH p q) 4) ∘ Equiv.swap 1 2 from ?_).elim
  · intro hb hh; unfold Fr; rw [hb,hh]; exact h
  constructor <;> funext i <;> fin_cases i <;>
    simp [showB,showH,frame,reflect,Equiv.swap_apply_def,vr,er,en,ns,nd] <;> ring

lemma Fr.witness {p q : V} (g : Fr p q) (h : nd p ≠ 0) : occursOffPlane (ns p+1) := by
  obtain ⟨w,σ,hb,hh⟩ := g
  refine ⟨w,σ 1,?_,?_⟩
  · simpa [showB,frame] using (hb 1).symm
  · rw [← hh 1]; simpa [showH,frame] using h


def em (a b : E) : E := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1+a.2*b.2)
def ec (z : E) : E := (z.1+z.2,-z.2)
def scale (a : E) (p : V) : V := (em a p.1,em a p.2)
def EDvd (a b : E) : Prop := ∃ k, b = em a k
def Prim (z w : E) : Prop := ∀ d, EDvd d z → EDvd d w → en d=1

private lemma rr3 (p : V) : vr (vr (vr p)) = -p := by
  ext <;> simp [vr,er]
private lemma rr6 (p : V) : vr (vr (vr (vr (vr (vr p))))) = p := by
  rw [rr3,rr3,neg_neg]

lemma Fr.neg {p q : V} (g : Fr p q) : Fr (-p) q := rr3 p ▸ g.r.r.r
lemma Fr.minus {p q : V} (g : Fr p q) : Fr (p-q) q := by
  have f := g.neg.t.neg
  simpa [sub_eq_add_neg,add_comm] using f
lemma Fr.addInt {p q : V} (g : Fr p q) (a : ℤ) : Fr (p+a•q) q := by
  induction a using Int.induction_on with
  | zero => simpa using g
  | succ n ih => simpa only [add_zsmul,one_zsmul,add_assoc] using ih.t
  | pred n ih => simpa only [sub_eq_add_neg,add_zsmul,neg_zsmul,one_zsmul,add_assoc] using ih.minus
private lemma scale_decomp (a : E) (p : V) : scale a p = a.1 • p + a.2 • vr p := by
  ext <;> simp [scale,em,vr,er] <;> ring
lemma Fr.addE {p q : V} (g : Fr p q) (a : E) : Fr (p+scale a q) q := by
  have f := (g.addInt a.1).s.r.s
  have h := (f.addInt a.2).s.r.r.r.r.r.s
  rw [rr6] at h
  simpa only [scale_decomp,add_assoc] using h

private lemma unit_is_rotation {s : E} (hs : en s = 1) (p q : V) (g : Fr p q) :
    Fr (scale s p) q := by
  obtain ⟨a,b⟩ := s
  change a^2+a*b+b^2=1 at hs
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> by_contra! h <;>
      nlinarith [sq_nonneg (a+2*b), mul_self_le_mul_self (by omega : (0:ℤ) ≤ 2) (show 2 ≤ max a (-a) by omega),sq_nonneg (2*a+b)]
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> by_contra! h <;>
      nlinarith [sq_nonneg (2*a+b),sq_nonneg (a+2*b),mul_self_le_mul_self (by omega : (0:ℤ) ≤ 2) (show 2 ≤ max b (-b) by omega)]
  have D : ∀ (x : ℤ), -1 ≤ x ∧ x ≤ 1 → x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases D a ha with rfl|rfl|rfl <;> rcases D b hb with rfl|rfl|rfl <;> norm_num at hs
  · convert g.neg using 1 <;> ext <;> simp [scale,em]
  · convert g.r.r using 1 <;> ext <;> simp [scale,em,vr,er] <;> ring
  · convert g.r.neg using 1 <;> ext <;> simp [scale,em,vr,er] <;> ring
  · convert g.r using 1 <;> ext <;> simp [scale,em,vr,er] <;> ring
  · convert g.r.r.neg using 1 <;> ext <;> simp [scale,em,vr,er] <;> ring
  · convert g using 1 <;> ext <;> simp [scale,em]

lemma norm_pos {w : E} (hw : w ≠ 0) : 0 < en w := by
  obtain ⟨a,b⟩ := w
  change (a,b) ≠ ((0:ℤ),(0:ℤ)) at hw

  by_cases ha : a=0
  · subst a; have hb : b ≠ 0 := by intro hh; apply hw; rw [hh]
    simpa [en] using sq_pos_of_ne_zero hb
  · change 0 < a^2+a*b+b^2
    nlinarith [sq_pos_of_ne_zero ha,sq_nonneg (a+2*b)]
lemma norm_mult (z w : E) : en (em z w) = en z*en w := by simp [en,em]; ring
lemma norm_conj (z : E) : en (ec z) = en z := by simp [en,ec]; ring

lemma e_division (z w : E) (hw : w ≠ 0) :
    ∃ s : E, en (z-em s w) < en w := by
  let D := en w
  have hD : 0 < D := norm_pos hw
  let m := D.toNat
  have hm : (m:ℤ)=D := Int.toNat_of_nonneg hD.le
  have hmp : 0 < m := by omega
  let k := em z (ec w)
  let s : E := (k.1.bdiv m,k.2.bdiv m)
  let r : E := z - em s w
  let x := k.1.bmod m
  let y := k.2.bmod m
  have hx : D*s.1+x=k.1 := by simpa only [s,x,←hm] using Int.bdiv_add_bmod k.1 m
  have hy : D*s.2+y=k.2 := by simpa only [s,y,←hm] using Int.bdiv_add_bmod k.2 m
  have hmod : em r (ec w) = (x,y) := by
    have h : em r (ec w) = (k.1-D*s.1,k.2-D*s.2) := by
      ext <;> simp [r,k,D,ec,em,en] <;> ring
    rw [h]; congr 1 <;> omega
  have hxlo : -D ≤ 2*x := by have := Int.le_bmod (x:=k.1) hmp; omega
  have hylo : -D ≤ 2*y := by have := Int.le_bmod (x:=k.2) hmp; omega
  have hxhi : 2*x ≤ D := by have := Int.bmod_le (x:=k.1) hmp; omega
  have hyhi : 2*y ≤ D := by have := Int.bmod_le (x:=k.2) hmp; omega
  have nx := mul_nonneg (show 0 ≤ D-2*x by omega) (show 0 ≤ D+2*x by omega)
  have ny := mul_nonneg (show 0 ≤ D-2*y by omega) (show 0 ≤ D+2*y by omega)
  have hnorm : en r * D = x^2+x*y+y^2 := by
    change en r * en w = en (x,y)
    rw [← norm_conj w, ← norm_mult, hmod]
  refine ⟨s, ?_⟩
  change en r < D
  apply (Int.mul_lt_mul_right hD).mp
  nlinarith [sq_nonneg (x-y),sq_pos_of_pos hD]

lemma primitive_frame (z w : E) (prim : Prim z w) (p q : V) (f : Fr p q) :
    ∃ t : V, Fr (scale z p + scale w q) t := by
  by_cases hw : w = 0
  · subst w
    have hz := prim z ⟨(1,0),by ext <;> simp [em]⟩ ⟨(0,0),by ext <;> simp [em]⟩
    exact ⟨q, by simpa [scale,em] using unit_is_rotation hz p q f⟩
  · obtain ⟨s,hs⟩ := e_division z w hw
    let r := z-em s w
    have prim' : Prim w r := by
      intro d hdw hdr
      obtain ⟨h,hh⟩ := hdw
      obtain ⟨k,hk⟩ := hdr
      have hzr : z = r + em s w := by simp [r]
      apply prim d ?_ ⟨h,hh⟩
      refine ⟨k+em s h, ?_⟩
      rw [hzr,hk,hh]
      ext <;> simp [em] <;> ring
    obtain ⟨t,hh⟩ := primitive_frame w r prim' (q+scale s p) p (f.s.addE s)
    refine ⟨t, ?_⟩
    convert hh using 1
    ext <;> simp [r,scale,em] <;> ring
termination_by (en w).toNat
decreasing_by exact (Int.toNat_lt_toNat (norm_pos hw)).2 hs

theorem primitive_unequal_occurs (z w : E) (prim : Prim z w) (hne : en z ≠ en w) :
    occursOffPlane (en z + en w + 1) := by
  obtain ⟨t,hh⟩ := primitive_frame z w prim initialP initialQ rootFr
  have h : scale z initialP + scale w initialQ = (z,w) := by
    ext <;> simp [scale,em,initialP,initialQ]
  rw [h] at hh
  apply hh.witness
  exact sub_ne_zero.mpr hne

end Construct
end OMA.S_oeis_a046160

-- Unequal
namespace OMA.S_oeis_a046160.Construct

def Bez (z w : E) : Prop := ∃ s t : E, em z s + em w t = (1,0)

lemma en_nonneg (z : E) : 0 ≤ en z := by
  by_cases h : z=0
  · subst z; decide
  · exact (norm_pos h).le
lemma edvd_comb {d z w : E} (hz : EDvd d z) (hw : EDvd d w) (s t : E) :
    EDvd d (em z s + em w t) := by
  obtain ⟨k,rfl⟩ := hz; obtain ⟨l,rfl⟩ := hw
  exact ⟨em k s+em l t,by ext <;> simp [em] <;> ring⟩
lemma bez_prim {z w : E} (h : Bez z w) : Prim z w := by
  obtain ⟨s,t,h⟩ := h
  intro d hz hw
  obtain ⟨k,hk⟩ := edvd_comb hz hw s t
  rw [h] at hk
  have H : 1 = en d * en k := by rw [← norm_mult,←hk]; decide
  have hd : en d ≤ 1 := by
    apply Int.le_of_dvd (by decide : (0:ℤ)<1)
    exact ⟨_,H⟩
  have hd0 := en_nonneg d
  by_contra! hne
  have : en d = 0 := by omega
  simp [this] at H

private lemma en_even {z : E} (h : 2 ∣ en z) : 2 ∣ z.1 ∧ 2 ∣ z.2 := by
  obtain ⟨a,b⟩ := z
  obtain ⟨k,hk⟩ := h
  change a^2+a*b+b^2=2*k at hk
  have ha := Int.emod_add_mul_ediv a 2
  have hb := Int.emod_add_mul_ediv b 2
  rcases Int.emod_two_eq a with hx|hx <;> rcases Int.emod_two_eq b with hy|hy
  all_goals try omega
  all_goals rw [← ha,← hb,hx,hy] at hk
  all_goals ring_nf at hk; omega

private lemma edvd_two_of_even {z : E} (h : 2 ∣ en z) : EDvd (2,0) z := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := en_even h
  exact ⟨(s,t), by ext <;> simp [em,hs,ht]⟩

def dx (u a b : E) := a-em b (ec u)
def dy (u a b : E) := em a u+b
lemma dnorm (u a b : E) (hu : en u=1) :
    en (dx u a b) + en (dy u a b) = 2*(en a+en b) := by
  calc
   _ = (1+en u)*(en a+en b) := by simp [dx,dy,en,em,ec]; ring
   _ = _ := by rw [hu]; ring

private lemma norm_four_choices {d k : E} (h : (2,0)=em d k) :
    en d=1 ∨ 2 ∣ en d := by
  have hm : 4 = en d*en k := by rw [← norm_mult,←h]; decide
  have hx : en d ∣ 4 := ⟨_,hm⟩
  have hd := Int.le_of_dvd (by decide : 0 < (4:ℤ)) hx
  have hd0 := en_nonneg d
  have : en d ≠ 0 := by intro he; simp [he] at hm
  have : en d ≠ 3 := by intro he; rw [he] at hm; omega
  omega

lemma double_prim {u a b : E} (hu : en u=1) (bz : Bez a b)
    (ho : (en a+en b)%2=1) : Prim (dx u a b) (dy u a b) := by
  obtain ⟨s,t,hst⟩ := bz
  intro d hx hy
  have h2a := edvd_comb hx hy (1,0) (ec u)
  have h2b := edvd_comb hx hy (-u) (1,0)
  have ha : em (dx u a b) (1,0) + em (dy u a b) (ec u) = em a (2,0) := by
    calc
     _ = em a (1+en u,0) := by ext <;> simp [dx,dy,em,ec,en] <;> ring
     _ = _ := by rw [hu]; rfl
  have hb : em (dx u a b) (-u) + em (dy u a b) (1,0) = em b (2,0) := by
    calc
     _ = em b (1+en u,0) := by ext <;> simp [dx,dy,em,ec,en] <;> ring
     _ = _ := by rw [hu]; rfl
  rw [ha] at h2a; rw [hb] at h2b
  have g := edvd_comb h2a h2b s t
  have hg : em (em a (2,0)) s + em (em b (2,0)) t = (2,0) := by
    calc _ = em (em a s+em b t) (2,0) := by ext <;> simp [em] <;> ring
         _ = _ := by rw [hst]; decide
  rw [hg] at g
  obtain ⟨k,hk⟩ := g
  rcases norm_four_choices hk with he|he
  · exact he
  · obtain ⟨s,hs⟩ := hx; obtain ⟨t,ht⟩ := hy
    obtain ⟨p,hp⟩ := edvd_two_of_even he
    have hn := dnorm u a b hu
    rw [hs,ht,norm_mult,norm_mult,hp,norm_mult] at hn
    change 4 * en p * en s + 4 * en p * en t = 2 * (en a+en b) at hn
    have : en a + en b = 2*(en p*en s+en p*en t) := by linarith
    omega

private lemma doubled_diff (a b : E) (ha : a≠0) (hb : b≠0) :
    ∃ u : E, en u=1 ∧ en (dx u a b) ≠ en (dy u a b) := by
  let c := em a (ec b)
  have hc : 0 < en c := by
    rw [show en c = en a*en b by rw [←norm_conj b,norm_mult]]
    exact Int.mul_pos (norm_pos ha) (norm_pos hb)
  by_cases h : en (dx (1,0) a b) ≠ en (dy (1,0) a b)
  · exact ⟨(1,0),rfl,h⟩
  refine ⟨(0,1),by decide, ?_⟩
  intro h1
  have t : en (dx (1,0) a b)-en (dy (1,0) a b) = -2*(2*c.1+c.2) := by
    simp [dx,dy,em,en,ec,c];ring
  have s : en (dx (0,1) a b)-en (dy (0,1) a b) = -2*(c.1-c.2) := by
    simp [dx,dy,em,en,ec,c];ring
  have hcz : c.1=0 ∧ c.2=0 := by push Not at h; omega
  change 0 < c.1^2 + c.1*c.2 + c.2^2 at hc
  simp [hcz.1,hcz.2] at hc


lemma none_zero_unless_one {a b : E} (pb : Prim a b) (h : en a + en b ≠ 1) : a≠0 ∧ b≠0 := by
  constructor
  · intro ha; subst a
    have hp := pb b ⟨0,by ext <;> simp [em]⟩ ⟨(1,0),by ext <;> simp [em]⟩
    exact h (by rw [hp]; decide)
  · intro hb; subst b
    have hp := pb a ⟨(1,0),by ext <;> simp [em]⟩ ⟨0,by ext <;> simp [em]⟩
    exact h (by rw [hp]; decide)

/-- Only number-theoretic input: a representation by a unimodular pair of Eisenstein integers. -/
theorem complete_sufficiency
    (reps : ∀ n : ℤ, 0<n → n%3 ≠ 0 → ∃ a b : E, Bez a b ∧ en a + en b = n)
    (B : ℤ) (hB : 0<B) (hex : B≠3) (hres : B%3=0 ∨ B%3=2) : occursOffPlane B := by
  let n := B-1
  have hn : 0<n := by dsimp [n]; omega
  have h3 : n%3≠0 := by dsimp [n]; omega
  by_cases hs : n%4=2
  · let m := n/2
    have hm : 0<m := by dsimp [m]; omega
    have hm3 : m%3≠0 := by dsimp [m]; omega
    have hm1 : m≠1 := by dsimp [m,n]; dsimp [n] at hs; omega
    have heven : 2*m=n := by dsimp [m]; omega
    have hmod : m%2=1 := by dsimp [m]; omega
    obtain ⟨a,b,pb,hab⟩ := reps m hm hm3
    obtain ⟨ha,hb⟩ := none_zero_unless_one (bez_prim pb) (by omega)
    obtain ⟨u,hu,hne⟩ := doubled_diff a b ha hb
    have hprim := double_prim hu pb (by omega)
    have hh := primitive_unequal_occurs _ _ hprim hne
    rw [dnorm u a b hu,hab,heven] at hh
    simpa [n] using hh
  · obtain ⟨a,b,pb,hab⟩ := reps n hn h3
    have hprim := bez_prim pb
    have hne : en a ≠ en b := by
      intro heq
      have hdiv : 2 ∣ en a := by omega
      have hp := hprim (2,0) (edvd_two_of_even hdiv) (edvd_two_of_even (heq ▸ hdiv))
      change (4:ℤ)=1 at hp; contradiction
    have hh := primitive_unequal_occurs _ _ hprim hne
    rw [hab] at hh; simpa [n] using hh

end OMA.S_oeis_a046160.Construct

-- ModNorm
namespace OMA.S_oeis_a046160.Descent
open Polynomial FiniteField
private def F {R : Type*} [CommRing R] (a b : R) : R := a^2 + a*b + b^2 + 1

private theorem prime_sol (p:ℕ) (hp : p.Prime) (h3 : p ≠ 3) :
    ∃ a b : ZMod p, F a b = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd with e|hodd
  · subst p; exact ⟨1,0, by norm_num [F]; exact (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl _)⟩
  have nn : (3 : ZMod p) ≠ 0 := by
    change ¬ ((3 : ℕ) : ZMod p) = 0
    rwa [ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
  let f : (ZMod p)[X] := X^2
  let g : (ZMod p)[X] := C 3 * X^2 + C 1
  have df : degree f = 2 := degree_X_pow 2
  have dg0 := degree_C_mul_X_pow 2 nn
  have dg : degree g = 2 := by
    dsimp [g]; rw [degree_add_C (by rw [dg0]; decide),dg0]; rfl
  obtain ⟨u,v,h⟩ : ∃ u v, f.eval u + g.eval v = 0 :=
    exists_root_sum_quadratic df dg (by rw [ZMod.card,hodd])
  refine ⟨u-v,2*v,?_⟩
  simp only [f,g,eval_X,eval_C,eval_pow,eval_mul,eval_add] at h
  unfold F; linear_combination h

private theorem mod_to_dvd {p : ℕ} (z : ℤ) (hz : (z : ZMod p) = 0) : (p:ℤ) ∣ z :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

private theorem reg_sol (p : ℕ) (hp : p.Prime) (h3 : p ≠ 3) :
    ∃ a b : ℤ, (p:ℤ) ∣ F a b ∧ ¬ (p:ℤ) ∣ 2*a+b := by
  have : Fact p.Prime := ⟨hp⟩
  have nn : (3 : ZMod p) ≠ 0 := by
    change ¬ ((3 : ℕ) : ZMod p) = 0
    rwa [ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
  obtain ⟨u,v,h⟩ := prime_sol p hp h3
  have reg (a b : ZMod p) (hab : F a b = 0) (ha : 2*a+b ≠ 0) :
      ∃ a b : ℤ, (p:ℤ) ∣ F a b ∧ ¬ (p:ℤ) ∣ 2*a+b := by
    refine ⟨a.val,b.val, mod_to_dvd _ ?_,?_⟩
    · simpa [F] using hab
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using ha
  by_cases hh : 2*u+v = 0
  · refine reg v u (by unfold F at *; linear_combination h) ?_
    intro hv
    have e : (3:ZMod p)*u = 0 := by linear_combination 2*hh-hv
    have u0 : u=0 := (mul_eq_zero.mp e).resolve_left nn
    have v0 : v=0 := by simpa [u0] using hh
    simp [F,u0,v0] at h
  · exact reg u v h hh

private lemma correction (p : ℕ) (hp : p.Prime) (d g : ℤ) (hd : ¬ (p : ℤ) ∣ d) :
    ∃ t : ℤ, (p:ℤ) ∣ g + t*d := by
  have : Fact p.Prime := ⟨hp⟩
  have nn : (d : ZMod p) ≠ 0 := fun h => hd (mod_to_dvd _ h)
  let t := -(g:ZMod p) / (d:ZMod p)
  refine ⟨t.val, mod_to_dvd _ ?_⟩
  push_cast
  simp [t,nn]

private lemma reg_lift (p : ℕ) (hp : p.Prime) (h3 : p ≠ 3) (k : ℕ) :
    ∃ a b : ℤ, (p:ℤ)^(k+1) ∣ F a b ∧ ¬ (p:ℤ) ∣ 2*a+b := by
  induction k with
  | zero => simpa using reg_sol p hp h3
  | succ k ih =>
    obtain ⟨a,b,⟨g,hg⟩,hd⟩ := ih
    let m := (p:ℤ)^(k+1)
    have ev : F a b = m * g := hg
    obtain ⟨t,⟨c,hc⟩⟩ := correction p hp (2*a+b) g hd
    have hm : m = p^k * (p:ℤ) := by exact pow_succ _ _
    refine ⟨a + m*t,b,?_,?_⟩
    · refine ⟨c + t^2 * (p:ℤ)^k, ?_⟩
      rw [pow_succ]; change F (a+m*t) b = m*p*(c+t^2*(p:ℤ)^k)
      unfold F at ev ⊢
      calc
        _ = m * ((g+t*(2*a+b))+m*t^2) := by linear_combination ev
        _ = _ := by rw [hc]; nth_rw 2 [hm]; ring
    · intro hn; apply hd
      obtain ⟨q,hq⟩ := hn
      refine ⟨q - 2*(p:ℤ)^k*t,?_⟩
      rw [hm] at hq; linear_combination hq

private lemma mod_crt {m n : ℕ} (hh : m.Coprime n)
    (hm : ∃ a b : ℤ, (m:ℤ) ∣ F a b) (hn : ∃ a b : ℤ, (n:ℤ) ∣ F a b)
    (hmn : m*n ≠ 0) :
    ∃ a b : ℤ, ((m*n:ℕ):ℤ) ∣ F a b := by
  have : NeZero (m*n) := ⟨hmn⟩
  obtain ⟨a,b,h₁⟩ := hm
  obtain ⟨c,d,h₂⟩ := hn
  let e := ZMod.chineseRemainder hh
  let x := e.symm ((a : ZMod m), (c : ZMod n))
  let y := e.symm ((b : ZMod m), (d : ZMod n))
  refine ⟨x.val,y.val, mod_to_dvd _ ?_⟩
  suffices h : F x y = 0 by simpa [F] using h
  apply e.injective
  simp only [F,map_add,map_mul,map_pow,map_one,map_zero,x,y,RingEquiv.apply_symm_apply]
  apply Prod.ext
  · change ((a:ZMod m)^2 + _ + _ + 1 = 0)
    simpa [F] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₁
  · change ((c:ZMod n)^2 + _ + _ + 1 = 0)
    simpa [F] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₂

/-- For every modulus coprime to 3 the Eisenstein norm represents minus one. -/
theorem neg_one_norm_mod (n : ℕ) (h : ¬ 3 ∣ n) :
    ∃ a b : ℤ, (n:ℤ) ∣ (a^2+a*b+b^2+1) := by
  change ∃ a b : ℤ, (n:ℤ) ∣ F a b
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact False.elim (h (dvd_zero _))
  | prime_pow p k hp =>
    cases k with
    | zero => exact ⟨0,0,by simp⟩
    | succ k =>
      have h3 : p ≠ 3 := by
        rintro rfl; apply h; exact dvd_pow_self _ (by omega)
      obtain ⟨a,b,hd,_⟩ := reg_lift p hp h3 k
      exact ⟨a,b,by exact_mod_cast hd⟩
  | coprime m n hm hn hc im inn =>
    exact mod_crt hc (im (fun d => h (dvd_mul_of_dvd_left d _)))
      (inn (fun d => h (dvd_mul_of_dvd_right d _))) (Nat.mul_ne_zero (by omega) (by omega))


end OMA.S_oeis_a046160.Descent

-- Lattice
namespace OMA.S_oeis_a046160.Descent
open Construct

def qm (q v : V) : V :=
  (Construct.em q.1 v.1 - Construct.em q.2 (ec v.2), Construct.em q.1 v.2 + Construct.em q.2 (ec v.1))
private def qc (q : V) : V := (ec q.1,-q.2)
private def qi (n : ℤ) : V := ((n,0),(0,0))
private def mulE (n : ℤ) (a : E) : E := (n*a.1,n*a.2)
private def mulV (n : ℤ) (q : V) : V := (mulE n q.1, mulE n q.2)
private def oneE : E := (1,0)
private def qnorm := Construct.ns
private lemma assoc_q (a b c : V) : qm (qm a b) c = qm a (qm b c) := by
  ext <;> simp [qm,ec,Construct.em] <;> ring
private lemma mult_q (a b : V) : ns (qm a b) = ns a * ns b := by
  simp [qm,ns,en,Construct.em,ec]; ring
private lemma conj_q (a : V) : ns (qc a) = ns a := by simp [qc,ns,en,ec]; ring
private lemma qsub (a b c : V) : qm a (b-c) = qm a b - qm a c := by
  ext <;> simp [qm,Construct.em,ec] <;> ring
private lemma qsub' (a b c : V) : qm (b-c) a = qm b a - qm c a := by
  ext <;> simp [qm,Construct.em,ec] <;> ring
private lemma qadd' (a b c : V) : qm (b+c) a = qm b a + qm c a := by
  ext <;> simp [qm,Construct.em,ec] <;> ring
private lemma qpos {w : V} (hw : w ≠ 0) : 0 < ns w := by
  have h (a : E) : 0 ≤ en a := by
    by_cases ha : a=0
    · rw [ha]; decide
    · exact (norm_pos ha).le
  change 0 < en w.1 + en w.2
  by_cases hz : w.1=0
  · have : w.2≠0 := fun ha => hw (Prod.ext hz ha)
    have := norm_pos this; have := h w.1; omega
  · have := norm_pos hz; have := h w.2; omega

/-- Hexagonal rounding in two steps: round b, then round a with the b residual.
This yields 16*N(error) ≤ 7*m², uniformly and including ties. -/
private lemma roundE (m : ℤ) (hm : 0<m) (z : E) :
    ∃ s : E, 16 * en (z - mulE m s) ≤ 7*m^2 := by
  let k := m.toNat
  have hk : (k:ℤ)=m := Int.toNat_of_nonneg hm.le
  have hkp : 0 < k := by omega
  let b := z.2.bdiv k
  let y := z.2.bmod k
  have hY : m*b+y=z.2 := by simpa only [b,y,←hk] using Int.bdiv_add_bmod z.2 k
  have ylo : -m ≤ 2*y := by have := Int.le_bmod (x:=z.2) hkp; omega
  have yhi : 2*y ≤ m := by have := Int.bmod_le (x:=z.2) hkp; omega
  let t := 2*z.1+y
  let a := t.bdiv (2*k)
  let v := t.bmod (2*k)
  have h2k : ((2*k:ℕ):ℤ)=2*m := by simp [hk]
  have h2kp : 0 < 2*k := by omega
  have hV : 2*m*a+v=t := by simpa only [a,v,←h2k] using Int.bdiv_add_bmod t (2*k)
  have vlo : -m ≤ v := by have := Int.le_bmod (x:=t) h2kp; omega
  have vhi : v ≤ m := by have := Int.bmod_le (x:=t) h2kp; omega
  have s1 := mul_nonneg (show 0 ≤ m-2*y by omega) (show 0 ≤ m+2*y by omega)
  have s2 := mul_nonneg (show 0 ≤ m-v by omega) (show 0 ≤ m+v by omega)
  refine ⟨(a,b),?_⟩
  have id : 16*en (z-mulE m (a,b))=4*v^2+12*y^2 := by
    have hx : v=2*(z.1 - m*a)+y := by dsimp [t] at hV; linarith
    rw [hx, ← show z.2 - m*b = y by omega]
    simp [en,mulE]; ring
  rw [id]
  nlinarith

private lemma qdivision (q y : V) (hq : q ≠ 0) :
    ∃ t : V, ns (y-qm q t) < ns q := by
  let m := ns q
  have hm : 0 < m := qpos hq
  let v := qm (qc q) y
  obtain ⟨a,ha⟩ := roundE m hm v.1
  obtain ⟨b,hb⟩ := roundE m hm v.2
  let t : V := (a,b)
  have id : qm (qc q) (y-qm q t) = v - mulV m t := by
    rw [qsub]; unfold v
    congr 1
    ext <;> simp [qc,qm,mulV,mulE,ns,m,en,ec,Construct.em] <;> ring
  have e := congrArg ns id
  rw [mult_q,conj_q] at e
  change m*ns (y-qm q t) = en (v.1-mulE m a)+en (v.2-mulE m b) at e
  refine ⟨t,?_⟩
  change ns (y-qm q t) < m
  apply (Int.mul_lt_mul_left hm).mp
  nlinarith [sq_pos_of_pos hm]

private def gen (x : E) : V := (x,oneE)

private def Good (n : ℤ) (x : E) (y : V) : Prop :=
  ∃ a b : V, y = qm (gen x) a + qm (qi n) b

private def dotE (a b : E) : ℤ := 2*a.1*b.1 + a.1*b.2 + a.2*b.1 + 2*a.2*b.2
private lemma nn_add (n : ℤ) (u v : V) :
    ns (u+ qm (qi n) v) = ns u + n*(dotE u.1 v.1 + dotE u.2 v.2 + n*ns v) := by
  simp [ns,qm,qi,en,Construct.em,ec,dotE]; ring

private lemma ngen {n : ℤ} {x : E} (hx : n ∣ en x + 1) {y : V} (h : Good n x y) :
    n ∣ ns y := by
  obtain ⟨a,b,rfl⟩ := h
  rw [nn_add,mult_q]
  have g : ns (gen x) = en x + 1 := by simp [ns,gen,oneE,en]
  rw [g]
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_right _ _)

private lemma good_submul {n : ℤ} {x : E} {y q : V}
    (hy : Good n x y) (hq : Good n x q) (t : V) : Good n x (y-qm q t) := by
  obtain ⟨a,b,rfl⟩ := hy
  obtain ⟨c,d,rfl⟩ := hq
  refine ⟨a - qm c t, b - qm d t,?_⟩
  rw [qadd',assoc_q,assoc_q,qsub,qsub]; abel

private lemma genGood (n : ℤ) (x : E) : Good n x (gen x) :=
  ⟨qi 1,qi 0, by ext <;> simp [qm,gen,qi,Construct.em,ec]⟩
private lemma nGood (n : ℤ) (x : E) : Good n x (qi n) :=
  ⟨qi 0,qi 1,by ext <;> simp [qm,gen,qi,Construct.em,ec]⟩

/-- An Eisenstein quaternion generator of the right ideal generated by the
integer n and by (x,1). It divides both generators on the left, and its
positive norm is divisible by n. -/
theorem generator (n : ℤ) (hn : 0 < n) (x : E) (hx : n ∣ en x + 1) :
    ∃ q U W : V, 0 < ns q ∧ n ∣ ns q ∧
      qm q U=((n,0),(0,0)) ∧ qm q W=(x,(1,0)) := by
  classical
  let P (m : ℕ) := ∃ q : V, Good n x q ∧ 0 < ns q ∧ (ns q).toNat = m
  have seed : ∃ m, P m := by
    refine ⟨_,qi n,nGood n x, ?_,rfl⟩
    apply qpos
    intro h; have e := congrArg (fun v : V => v.1.1) h
    change n = 0 at e; omega
  obtain ⟨q,hq,hpos,hqmin⟩ := Nat.find_spec seed
  have qnz : q≠0 := by
    intro e; rw [e] at hpos; revert hpos; decide
  have span {y : V} (hy : Good n x y) : ∃ s : V, qm q s = y := by
    obtain ⟨s,hs⟩ := qdivision q y qnz
    refine ⟨s,?_⟩
    by_contra neq
    have hne : y-qm q s ≠ 0 := sub_ne_zero.mpr (Ne.symm neq)
    have hmore := qpos hne
    have p : P (ns (y-qm q s)).toNat := ⟨_,good_submul hy hq s,hmore,rfl⟩
    have := Nat.find_min' seed p
    omega
  obtain ⟨u,hu⟩ := span (nGood n x)
  obtain ⟨w,hw⟩ := span (genGood n x)
  exact ⟨q,u,w,hpos,ngen hx hq,hu,hw⟩

end OMA.S_oeis_a046160.Descent

-- LastMile
namespace OMA.S_oeis_a046160.Descent
open Construct
private lemma quatDet (q u v : V) :
    Construct.em (qm q u).1 (ec (qm q v).2) - Construct.em (qm q v).1 (ec (qm q u).2) =
    let d := Construct.em u.1 (ec v.2) - Construct.em v.1 (ec u.2)
    (ns q*d.1,ns q*d.2) := by
  ext <;> simp [qm,Construct.em,ec,ns,en] <;> ring

theorem has_primitive_rep (n : ℤ) (hn : 0<n) (h3 : n%3 ≠ 0) :
    ∃ a b : E, Bez a b ∧ en a + en b=n := by
  have hn' : (n.toNat:ℤ)=n := Int.toNat_of_nonneg hn.le
  obtain ⟨a,b,hh⟩ := neg_one_norm_mod n.toNat (by omega)
  rw [hn'] at hh
  let x := (a,b)
  obtain ⟨q,U,W,hq,hnq,hU,hW⟩ := generator n hn x hh
  let d := Construct.em U.1 (ec W.2) - Construct.em W.1 (ec U.2)
  have hD := quatDet q U W
  rw [hU,hW] at hD
  change Construct.em (n,0) (ec (1,0)) - Construct.em x (ec (0,0)) = (ns q*d.1,ns q*d.2) at hD
  have hf := congrArg Prod.fst hD
  have hqn : ns q ∣ n := ⟨d.1, by simpa [Construct.em,ec] using hf⟩
  have hqeq : ns q=n := le_antisymm (Int.le_of_dvd hn hqn) (Int.le_of_dvd hq hnq)
  refine ⟨q.1,q.2,?_,hqeq⟩
  exact ⟨W.2,ec W.1,congrArg Prod.snd hW⟩
end OMA.S_oeis_a046160.Descent

open OMA.S_oeis_a046160 in
theorem OMA.solution : type_of% @OMA.S_oeis_a046160.main := by
  intro b
  exact ⟨offPlane_necessary b, fun ⟨h₁,h₂,h₃⟩ ↦
    Construct.complete_sufficiency Descent.has_primitive_rep b h₁ h₂ h₃⟩
