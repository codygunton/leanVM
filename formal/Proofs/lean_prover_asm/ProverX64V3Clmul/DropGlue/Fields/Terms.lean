module

public import ProverX64V3Clmul.DropGlue.Fields.Fns
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsTerms

/-!
# The drop glue of `basis::Terms` (x86-64)

`Terms` frees two `Vec`s, its patterns with their `Vec`s, its rings by a call of their drop (`rings`), and the repeat tags. `Cx.glue` is the call of another drop from a drop of `Fields.Kit`; `ringsLay`: what the drop of
the rings frees and reads is the same from memory that agrees on them. `termsDrop_spec`: the drop gives back the blocks of `termsFree`, each once, leaves the hole alone, and no run of it stops.
-/

namespace ProverX64V3Clmul.DropGlue.Fields

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue.RowSet (upToL)

set_option Elab.async false

@[expose] public section

/-- The patterns of a `Terms`, at 48. -/
def tPats : Rows := ⟨48, 120, [⟨0, false⟩, ⟨24, false⟩, ⟨48, false⟩, ⟨72, false⟩, ⟨96, false⟩], 104, 5, false, 1⟩

/-- `basis::Terms`: its code, frame and registers; the parts are in `termsFree`. -/
def terms : Fn := ⟨Whir.BasisTermsTerms.code, Whir.BasisTermsTerms.entryLabel, f5, 120, .rbx, .r14, []⟩

/-- The rings of the `Terms` at `a`. -/
abbrev tRings (a : BitVec 64) : BitVec 64 := a + BitVec.ofNat 64 72

/-- **The addresses that the drop frees**, in order: `gamma`, `ranges`, the patterns, the rings, the repeat tags. -/
def termsFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  Fld.free ⟨0, false⟩ d a ++ Fld.free ⟨24, false⟩ d a ++ tPats.free d a ++ Fld.free ⟨48, false⟩ d a ++ rings.free d (tRings a) ++ Fld.free ⟨96, false⟩ d a

/-- What it reads in the value's blocks, and that no `Vec` has more elements than its capacity. -/
def termsReads (d : DataMem) (a : BitVec 64) : List HeapBlock := Part.reads d a (.rows tPats) ++ rings.reads d (tRings a)
def termsOk (d : DataMem) (a : BitVec 64) : Prop := Part.ok d a (.rows tPats) ∧ rings.okAt d (tRings a)

/-- **The contract of `Terms`' drop.** -/
def TermsDropSpecH [Host] (rt : Runtime) (S : Nat) : Prop := GlueSpecH Whir.BasisTermsTerms.entryLabel 120 termsOk termsFree termsReads rt S

end

public section

/-- **The blocks of the code.** -/
theorem terms_chk : (terms.Head ∧ terms.Ent) ∧
    FldChk terms.code f5 120 (oF .rbx true) (oR .rbx) ⟨0, false⟩ 7 2 (.load 1 8 8) 11 false ∧ FldChk terms.code f5 120 (oF .rbx false) (oR .rbx) ⟨24, false⟩ 11 3 (.load 1 32 8) 16 false ∧
    RowsChk terms.code f5 120 .rbx .r14 (oF .rbx false) 16 tPats ∧ FldChk terms.code f5 120 (oF .rbx false) (oR .rbx) ⟨48, false⟩ 55 3 (.reg .r14) 60 false ∧
    Obj.Call terms.code f5 120 60 3 rings.entry (.ptr 1 72) ∧ 63 ≤ terms.code.length ∧ EndChk terms.code f5 120 (oF .rbx false) (oR .rbx) ⟨96, false⟩ 63 2 7 (.load 1 104 8) := by
  and_intros <;> decide +kernel

/-! ## The rings' layout -/

open ProverX64V3Clmul.DropGlue.Obj (AgreeOn Lay flatMap_congr)

theorem fsFree_congr {d d' : DataMem} {a : BitVec 64} {z : Nat} (h : AgreeOn d d' a z) : ∀ {fs : List Fld}, (∀ f ∈ fs, f.neg = false ∧ f.o + 16 ≤ z) → fsFree fs d' a = fsFree fs d a := fun {fs} hf ↦
  flatMap_congr fun f hm ↦ by
    obtain ⟨h1, h2⟩ := hf f hm
    simp only [Fld.free, h1, Bool.false_eq_true, ite_false]
    exact (h.sub (o := f.o) (m := 16) h2).vec (Nat.le_refl _)

/-- **What the drop of the rings frees and reads**, for a drop that calls it. -/
theorem ringsLay : Lay 24 rings.okAt rings.free rings.reads := by
  have hz : ∀ c : BitVec 64, c + BitVec.ofNat 64 0 = c := fun c ↦ BitVec.add_zero c
  have hfr : ∀ d c, rings.free d c = upToL (fun i ↦ fsFree [⟨0, false⟩, ⟨24, false⟩, ⟨56, false⟩, ⟨80, false⟩] d (ptrOf d c 1 + BitVec.ofNat 64 (120 * i))) (fieldOf d c 2) ++ vecFree d c := fun d c ↦ by
    simp only [Fn.free, rings, List.flatMap_cons, List.flatMap_nil, List.append_nil, Part.free, Rows.free, Rows.freeTo, hz]
  have hrd : ∀ d c, rings.reads d c = if fieldOf d c 2 = 0 then [] else [(ptrOf d c 1, 120 * fieldOf d c 2)] := fun d c ↦ by
    simp only [Fn.reads, rings, List.flatMap_cons, List.flatMap_nil, List.append_nil, Part.reads, hz]
  have hok : ∀ d c, rings.okAt d c ↔ VecOk d c := fun d c ↦ by
    simp [Fn.okAt, rings, Part.ok]
  refine ⟨fun {d d' c} ho hr ↦ ?_, fun {d c} h r hr ↦ ?_⟩
  · have f0 := ho.field (k := 0) (by decide)
    have f1 := ho.field (k := 1) (by decide)
    have f2 := ho.field (k := 2) (by decide)
    have hp : ptrOf d' c 1 = ptrOf d c 1 := by simp only [ptrOf, f1]
    rw [hrd] at hr
    refine ⟨?_, by rw [hrd, hrd, f2, hp], fun h ↦ by rw [hok] at h ⊢; simp only [VecOk, f0, f2]; exact h⟩
    rw [hfr, hfr, f2, hp, ho.vec (by decide)]
    refine congrArg (· ++ vecFree d c) (flatMap_congr fun i hi ↦ ?_)
    have hi := List.mem_range.mp hi
    rw [ite_eq_right (by omega)] at hr
    exact fsFree_congr (z := 120) ((hr _ (List.mem_singleton_self _)).sub (o := 120 * i) (m := 120) (by show 120 * i + 120 ≤ 120 * _; omega)) (by decide)
  · rw [hok] at h
    rw [hrd] at hr
    by_cases h0 : fieldOf d c 2 = 0
    · rw [ite_eq_left h0] at hr; cases hr
    · rw [ite_eq_right h0, List.mem_singleton] at hr
      subst hr
      have h : fieldOf d c 2 ≤ fieldOf d c 0 := h
      refine ⟨by show 0 < 120 * _; omega, ?_⟩
      rw [hfr]
      refine List.mem_append_right _ ?_
      rw [vecFree, ite_eq_right (by omega)]
      exact List.mem_singleton_self _

/-! ## The call of a drop -/

variable [Host] {code : List Directive} {F : Fr} {N k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState}
  {A : List (BitVec 64)} {bl : List Blk} {m0 mp : MachineData} {st : MachineState} {R : MachineState → Prop}

/-- **A call of the drop of the field at `o`**, the value in RBX: the field's blocks given back. -/
theorem Cx.glue (C : Cx code F N k rt S Sf σ A bl m0 mp) {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) (hr : st.data.regs.get64 .rbx = reg m0 .rdi) {entry : Label} {size : Nat}
    {ok : DataMem → BitVec 64 → Prop} {free : DataMem → BitVec 64 → List (BitVec 64)} {reads : DataMem → BitVec 64 → List HeapBlock} (Ly : Lay size ok free reads) {Sc : Nat}
    (hs : GlueSpecH entry size ok free reads rt (Sc + 8)) (hSc : Sc + 8 ≤ S) {o a w : Nat} (hT : Obj.Call code F N a w entry (.ptr 1 (o : Int))) (hlen : a + w ≤ code.length) (hw : 0 < w)
    (ho : o + size ≤ N) (hsz : 0 < size) (hok : ok m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o)) (hreads : ∀ r ∈ reads m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2)
    (hpre : pre ++ free m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) <+: A) (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp (pre ++ free m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o)).length st' → st'.data.regs.get64 .rbx = reg m0 .rdi → st'.pc = Host.addrOf (k + (a + w)) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have O : Obj.Cx (seqCfg rt) code F N k rt S Sf σ A bl m0 mp := ⟨C.hp, grant_seq (freeFn_seq C.hfree), C.hSf, C.hN, C.V, C.P, C.hA, C.hal⟩
  exact O.glue (pre := pre) ⟨I.tail, hr, I.kept⟩ Ly (fun σ bl m hm ↦ hs σ bl m hm.1) hSc hT rfl hlen hw ho hsz C.hpos hok hreads hpre hpc fun st' I' hpc' ↦ cont st' ⟨I'.tail, I'.kept⟩ I'.rbx hpc'

/-- **The run after the prologue**, for any code that passes the checks. -/
theorem Cx.terms {P : Rows} {er : Label} {okr : DataMem → BitVec 64 → Prop} {fr : DataMem → BitVec 64 → List (BitVec 64)} {rr : DataMem → BitVec 64 → List HeapBlock} (Ly : Lay 24 okr fr rr)
    (hP : P.o = 48 ∧ P.e 16 = 55) (h0 : FldChk code f5 120 (oF .rbx true) (oR .rbx) ⟨0, false⟩ 7 2 (.load 1 8 8) 11 false)
    (h24 : FldChk code f5 120 (oF .rbx false) (oR .rbx) ⟨24, false⟩ 11 3 (.load 1 32 8) 16 false) (hR : RowsChk code f5 120 .rbx .r14 (oF .rbx false) 16 P)
    (h48 : FldChk code f5 120 (oF .rbx false) (oR .rbx) ⟨48, false⟩ 55 3 (.reg .r14) 60 false) (hC : Obj.Call code f5 120 60 3 er (.ptr 1 72)) (hlen : 63 ≤ code.length)
    (hL : EndChk code f5 120 (oF .rbx false) (oR .rbx) ⟨96, false⟩ 63 2 7 (.load 1 104 8)) (C : Cx code f5 120 k rt S Sf σ A bl m0 mp)
    (hs : GlueSpecH er 24 okr fr rr rt (Sf + 48 + 8)) (hS : Sf + 56 ≤ S)
    (hA : Fld.free ⟨0, false⟩ m0.dmem (reg m0 .rdi) ++ Fld.free ⟨24, false⟩ m0.dmem (reg m0 .rdi) ++ P.free m0.dmem (reg m0 .rdi) ++ Fld.free ⟨48, false⟩ m0.dmem (reg m0 .rdi) ++
      fr m0.dmem (reg m0 .rdi + BitVec.ofNat 64 72) ++ Fld.free ⟨96, false⟩ m0.dmem (reg m0 .rdi) = A)
    (hok : VecOk m0.dmem (reg m0 .rdi + BitVec.ofNat 64 48)) (hok' : okr m0.dmem (reg m0 .rdi + BitVec.ofNat 64 72))
    (hreads : ∀ r ∈ Part.reads m0.dmem (reg m0 .rdi) (.rows P), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2) (hreads' : ∀ r ∈ rr m0.dmem (reg m0 .rdi + BitVec.ofNat 64 72), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2)
    (I : Inv f5 rt S σ bl m0 mp ([] : List (BitVec 64)).length st) (hrb : st.data.regs.get64 .rbx = reg m0 .rdi) (hrd : st.data.regs.get64 .rdi = reg m0 .rdi) (hpc : st.pc = Host.addrOf (k + 7)) :
    Eventually (step1 Host.exe) (Done f5 rt S σ bl m0) st := by
  obtain ⟨hPo, hPe⟩ := hP
  have hcs : ∀ y ∈ oR Reg64.rbx, y.1 ∈ cs := by decide
  have hld : ∀ {o : Nat} {st : MachineState} {n : Nat}, Inv f5 rt S σ bl m0 mp n st → o + 16 ≤ 120 → ∀ m : MachineData, m.dmem = st.data.dmem → (∀ r ∈ cs, m.regs.get64 r = st.data.regs.get64 r) → ∀ ret,
      (Sym.load 1 (o + 8) 8).eval (E f5 m0 m (reg m0 .rdi) 120 ret) = ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 1 := fun {o st n} I ho m hm _ ret ↦ by
    have hA1 : Area f5 m0 (⟨m, 0⟩ : MachineState).data.dmem (reg m0 .rdi) 120 := by rw [hm]; exact C.obj I
    exact hA1.field (o := o) (i := 1) ho ret
  have e48 : Fld.free ⟨48, false⟩ m0.dmem (reg m0 .rdi) = vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 48) := by simp only [Fld.free, Bool.false_eq_true, ite_false]
  refine C.fld (pre := []) I h0 (C.obj I) (fun st' I' ↦ C.obj I') (oF_regs hrb fun _ ↦ hrd) (oR_regs hrb) hcs (hld I (by decide))
    (by rw [← hA, List.nil_append]; simp only [List.append_assoc]; exact List.prefix_append _ _) hpc fun st1 I1 kp1 hpc1 ↦ ?_
  rw [List.nil_append] at I1
  have r1 := (kp1 .rbx (by decide)).trans hrb
  refine C.fld I1 h24 (C.obj I1) (fun st' I' ↦ C.obj I') (oF_regs r1 fun h ↦ by cases h) (oR_regs r1) hcs (hld I1 (by decide))
    (by rw [← hA]; simp only [List.append_assoc]; exact ⟨_, by rw [List.append_assoc]⟩) hpc1 fun st2 I2 kp2 hpc2 ↦ ?_
  have r2 := (kp2 .rbx (by decide)).trans r1
  refine C.rows hR I2 r2 (oF_regs r2 fun h ↦ by cases h) (by rw [hPo]; exact hok) (fun hne ↦ hreads _ (by rw [Part.reads, ite_eq_right hne]; exact List.mem_singleton_self _))
    (by rw [hPo, ← e48, ← hA]; exact ⟨fr m0.dmem (reg m0 .rdi + BitVec.ofNat 64 72) ++ Fld.free ⟨96, false⟩ m0.dmem (reg m0 .rdi), (List.append_assoc ..).symm⟩) hpc2 fun st3 I3 r3 b3 hpc3 ↦ ?_
  rw [hPe] at hpc3
  rw [hPo] at b3
  refine C.fld I3 h48 (C.obj I3) (fun st' I' ↦ C.obj I') (oF_regs r3 fun h ↦ by cases h) (oR_regs r3) hcs (fun m _ hm _ ↦ (hm .r14 (by decide)).trans b3)
    (by rw [← hA]; exact ⟨fr m0.dmem (reg m0 .rdi + BitVec.ofNat 64 72) ++ Fld.free ⟨96, false⟩ m0.dmem (reg m0 .rdi), (List.append_assoc ..).symm⟩) hpc3 fun st4 I4 kp4 hpc4 ↦ ?_
  have r4 := (kp4 .rbx (by decide)).trans r3
  refine C.glue I4 r4 Ly hs (by omega) (o := 72) hC hlen (by decide) (by decide) (by decide) hok' hreads' (by rw [← hA]; exact List.prefix_append _ _) hpc4 fun st5 I5 r5 hpc5 ↦ ?_
  exact C.fin I5 hL (oF_regs r5 fun h ↦ by cases h) (oR_regs r5) hcs (hld I5 (by decide)) hA hpc5

/-- **`drop_glue::<basis::Terms>` meets its contract**, placed at `k`, with the rings' drop placed and `free`'s contract: the two frames' bytes of stack above `free`'s. -/
theorem termsDrop_spec (hp : Placed Whir.BasisTermsTerms.code k) {kr : Nat} (hr : Placed Whir.BasisRingVec.code kr) (hfree : FreeSpec rt Sf) (hS : Sf + 104 ≤ S) : TermsDropSpecH rt S := by
  obtain ⟨hE, h0, h24, hR, h48, hC, hlen, hL⟩ := terms_chk
  have hsr : GlueSpecH rings.entry 24 rings.okAt rings.free rings.reads rt (Sf + 48 + 8) := rings_spec hr hfree (by omega)
  exact Fn.enter (f := terms) hE hp hfree (by show Sf + 40 + 8 ≤ S; omega) fun C hA hok hreads I hrb hrd hpc ↦
    C.terms ringsLay ⟨rfl, rfl⟩ h0 h24 hR h48 hC hlen hL hsr (by show Sf + 56 ≤ S - 48; omega) hA hok.1 hok.2 (fun r h ↦ hreads r (List.mem_append_left _ h))
      (fun r h ↦ hreads r (List.mem_append_right _ h)) I hrb hrd hpc

end

#guard_axioms termsDrop_spec

end ProverX64V3Clmul.DropGlue.Fields
