module

public import ProverAsm.Contract.Whir.RecBack
public import ProverAsm.Whir.Rec.Return.Walks
import all ProverAsm.Whir.Rec.Return.Walks
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Heavy

/-!
# The return: the last directives (x86-64)

`leave`: from directive 8293 the code restores the caller's registers and returns with BPL in AL.
-/

namespace ProverAsm.Whir.Rec.Return

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Model.Transcript (ProverState)

set_option linter.unusedSectionVars false

public section

theorem trunc_mod (x : BitVec 64) : (UnOp.trunc.apply .W32 x).toNat % 256 = x.toNat % 256 := by
  show (BitVec.setWidth 64 (BitVec.setWidth 32 x)).toNat % 256 = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat}
  {own K : List (BitVec 64 × Nat)} {k : Nat} {ps : ProverState} {al : Nat} {st : MachineState}

/-- **The caller's registers and the return.** -/
theorem leave (hp : Placed recCode k) (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hS : recFrame + 8 ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own st.data) (hK : ∀ b ∈ K, b ∈ own) (hKn : K.Nodup) (ht : TranscriptAt K a.ps ps st.data)
    (hbp : (reg st.data .rbp).toNat % 256 = al) (hpc : st.pc = Host.addrOf (k + 8293)) : Eventually (step1 Host.exe) (RecReturned rt S σ T pool wp tb cell sc a m0 ps al) st := by
  have hfr : recFrame = 7816 := rfl
  have hF := H.sub (n := recFrame) (by omega)
  have hR := H.rsp
  have push : ∀ x ≤ recFrame, fr m0 (recFrame - x) = rspOf m0 - BitVec.ofNat 64 x := fun x hx ↦ by
    have hx' := H.sub (n := x) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [fr, toNat_add_ofNat _ _ (by omega), hF, hx']
    omega
  have hw : ∀ {o x : Nat} {r : Reg64}, (r, rspOf m0 - BitVec.ofNat 64 x) ∈ pushed m0 → o = recFrame - x → x ≤ recFrame → FrWord m0 o (reg m0 r).toNat st.data := fun hm e hx ↦ by
    unfold FrWord
    rw [e, push _ hx]
    exact hk.saved _ hm
  -- The return address.
  have hra : Mapped st.data.dmem (rspOf m0) 8 := fun i hi ↦ hk.stk_map H (H.stkR.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, WordAt st.data.dmem (rspOf m0) 8 v.toNat := ⟨_, word_self hra⟩
  have hret : retOf m0 = Int64.ofBitVec v := by
    rw [← hk.ret]
    exact LibcWitness.retOf_word (m := {st.data with regs := m0.regs}) hv
  have hE0 : Extra S m0 st.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, 0, reg m0 .rbx, reg m0 .r12, reg m0 .r13, reg m0 .r14, reg m0 .r15, reg m0 .rbp, v]
  have hA : WideAt m0 recFrame [] atR g := rfl
  refine seg_walk H hS hp hk wR hA hE0 hpc (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ (.refl _) ⟨fun st' hl _ ↦ ?_, trivial⟩
  · simp only [atR, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, hw (o := 7768) (x := 48) (r := .rbx) (by simp [pushed]) rfl (by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, hw (o := 7776) (x := 40) (r := .r12) (by simp [pushed]) rfl (by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, hw (o := 7784) (x := 32) (r := .r13) (by simp [pushed]) rfl (by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, hw (o := 7792) (x := 24) (r := .r14) (by simp [pushed]) rfl (by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, hw (o := 7800) (x := 16) (r := .r15) (by simp [pushed]) rfl (by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, hw (o := 7808) (x := 8) (r := .rbp) (by simp [pushed]) rfl (by decide)⟩⟩
    · refine ⟨rfl, .inl ⟨rfl, by decide, ?_⟩⟩
      show FrWord m0 7816 v.toNat st.data
      unfold FrWord
      rw [show (7816 : Nat) = recFrame - 0 from rfl, push 0 (by decide), show rspOf m0 - BitVec.ofNat 64 0 = rspOf m0 from BitVec.sub_zero _]
      exact hv
  · have hwf : (atR.envAt k g st.data).WFRo := wide_wf H hk hS hA hE0
    have same : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ hl.1.sameOutside_within hwf (show writesWithin wR.S0 [] = true by decide +kernel) q fun ⟨_, hp', _⟩ ↦ by cases hp'
    have rg : ∀ {r : Reg64} {x : NativeRustcX64.Sym}, wR.S0.reg r = some x → reg st'.data r = x.eval (atR.envAt k g st.data) := fun h ↦ hl.1.regs _ _ h
    obtain ⟨freed, hfr, hD, hKo⟩ := hk.run
    have hsame : SameOutside st.data.dmem st'.data.dmem fun _ ↦ False := fun q _ ↦ same q
    have hkept : Kept st.data.dmem st'.data.dmem := fun q hq ↦ by rw [same q]; exact hq
    obtain ⟨sp, bufs, t1, t2, t3⟩ := ht
    refine .done _ ⟨hl.2.2.trans hret.symm, (rg (r := .rsp) (x := .ptr 0 7832) (by decide +kernel)).trans ?_, ?_, ⟨fun r hr ↦ ?_, fun q hq hm ↦ hkept q (hKo q (fun hx ↦ hq (hx.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, hfr r hr, hin⟩)) hm)⟩,
      hl.1.df.trans hk.df, hk.inTask.of_agree fun i _ ↦ same _, fun q hq ↦ (same q).trans (hk.mem q hq),
      ⟨σ', lines, K, (hD.keep hkept hsame (fun _ hx ↦ hx.elim) (fun _ _ _ _ hx ↦ hx) fun _ _ hx ↦ hx).freed_mono hfr, ⟨sp, bufs, t1, Eqs.proverState (own := K) (fun _ _ ↦ same _) (fun _ _ q _ ↦ same q) t3 t2, t3⟩, hKn,
        fun b hb ↦ ⟨hk.own.live b (hK b hb), fun q hq ↦ hk.own_src (hK b hb) hq, hk.offLines b (hK b hb)⟩⟩⟩
    · show rspOf m0 - BitVec.ofNat 64 7824 + BitVec.ofNat 64 7832 = _
      rw [show (7832 : Nat) = 7824 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    · rw [rg (r := .rax) (x := .un .trunc .W32 (.reg .rbp)) (by decide +kernel)]
      exact (trunc_mod _).trans hbp
    · cases r <;> try exact absurd hr (by decide)
      · exact rg (r := .rbx) (x := .var 20) (by decide +kernel)
      · exact rg (r := .rbp) (x := .var 25) (by decide +kernel)
      · exact rg (r := .r12) (x := .var 21) (by decide +kernel)
      · exact rg (r := .r13) (x := .var 22) (by decide +kernel)
      · exact rg (r := .r14) (x := .var 23) (by decide +kernel)
      · exact rg (r := .r15) (x := .var 24) (by decide +kernel)

#guard_axioms leave

end

end ProverAsm.Whir.Rec.Return
