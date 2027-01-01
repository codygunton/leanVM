import ProverX64V3Clmul.Shim.ExecuteJoin.StartLeft
import ProverX64V3Clmul.Shim.Start

/-!
# The return of `leanvm_prover_execute` after `start` refused (x86-64)

**`started_refused`**: `StartedRefused`. `start` has left a status in its slot, and for a valid input it is 4, "out of memory". The code puts it into EAX, gives the stack back and returns. Nothing is freed, as `start` leaves no block of its own.

- `StartLeft.frame_byte`, `StartLeft.saved`: the entry's own frame is as at the call of `start`, but for the slot.
- `Kept.of_mem`: what the process keeps depends on the memory only.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Execute.ExecOnce (KeptState)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open ProverAsm.Runtime.Hrk (eq64 walk_run wfRo_split load_word load_reg wordAt_self)

set_option Elab.async false

/-- After `start`. Region `0`: the frame of 976 bytes and the return address. -/
def startedS : SState := init [984] [(.rsp, .ptr 0 8)]

sym_walk wRefused := run ProverX64V3Clmul.Prove.LeanvmProverExecute.code ProverX64V3Clmul.Prove.LeanvmProverExecute.jumpTargets [14] 12 startedS

section
variable [Host] {c : Call} {k : Nat} {m1 d d' : MachineData} {σ : RtState} {M : BitVec 64 → Prop} {t : Option GPowHdr}

/-- **What the process keeps depends on the memory only.** -/
theorem Kept.of_mem (h : Kept c σ M t d) (e : d'.dmem = d.dmem) : Kept c σ M t d' := by
  obtain ⟨h1, K, h3, h4, h5, h6⟩ := h
  have same : ∀ {I : Image}, ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → d'.dmem.get? q = d.dmem.get? q := fun _ _ _ _ ↦ by rw [e]
  have src : ∀ q, SrcByte σ d' q → SrcByte σ d q := fun q hq ↦ by
    unfold SrcByte at hq ⊢
    rwa [e] at hq
  exact ⟨e ▸ h1, {
    ready := e ▸ K.ready
    safe := K.safe
    map := e ▸ K.map
    image := e ▸ K.image
    hole := e ▸ K.hole
    file := e ▸ K.file
    loader := K.loader.of_same same
    execFile := e ▸ K.execFile
    table := e ▸ K.table
    tableApart := K.tableApart
    keys := K.keys
    objects := ⟨K.objects.1, fun q hq ↦ K.objects.2 q (src q hq)⟩ }, h3, h4, h5, h6⟩

/-- **A byte of the entry's frame, off the slot, is as at the call of `start`.** -/
theorem StartLeft.frame_byte (L : StartLeft c m1 d σ t) (hc : c.Legal) (hA : AtStart c k ⟨m1, Kraken.label! startLabel⟩) {q : BitVec 64} (h1 : (rspOf c.m).toNat - 976 ≤ q.toNat) (h2 : q.toNat < (rspOf c.m).toNat + 8)
    (hs : ¬ ((rspOf c.m).toNat - 904 ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat - 608)) : d.dmem.get? q = m1.dmem.get? q := by
  have hrt := hc.run
  have g1 := hrt.1.1
  have g2 := hrt.1.2.1
  have hroom := hc.room.start
  have hS : c.S + 976 ≤ c.n := by unfold Call.S entryFrame at *; omega
  have hsp : (rspOf m1).toNat = (rspOf c.m).toNat - 976 := by rw [show rspOf m1 = _ from hA.frame.rsp]; exact toNat_sub_of_le (S := 976) (by omega)
  have hba : (c.base + 64#64).toNat = (rspOf c.m).toNat - 904 := by
    unfold Call.base
    rw [show rspOf c.m - 968#64 + 64#64 = rspOf c.m - 904#64 by bv_omega]
    exact toNat_sub_of_le (S := 904) (by omega)
  have hq : scratchRet c.m c.n q := by rw [scratchRet_iff g1 g2]; omega
  have hm : (c.m.dmem.get? q).isSome := by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact hrt.1.2.2 i hi
  refine L.post.1.2.2.2.1 q ?_
  rintro (h | h | (h | h | h) | h)
  · exact hrt.2.2.2.1 q hq h
  · rw [scratch_iff (by rw [hsp]; omega), hsp] at h
    omega
  · rw [Sym.inRange_iff (by omega), hba] at h
    omega
  · obtain ⟨i, hi, rfl⟩ := range_offset h
    refine (hc.out _ ?_).2.1 hq
    rw [at', ProverAsm.Runtime.add_ofNat_add]
    exact inRange_add (by omega)
  · obtain ⟨r, hr, hx⟩ := stat_image (written_stat h)
    exact hc.apart q (.inr (.inr (.inr hq))) (.inr ⟨r, (List.mem_append.1 hr).elim (fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _), hx⟩)
  · exact ProverAsm.Runtime.not_none_of_some (hA.mapped q hm) h

/-- **The caller's registers are in the frame, and the return address is above it**, at the return of `start`. -/
theorem StartLeft.saved (L : StartLeft c m1 d σ t) (hc : c.Legal) (hA : AtStart c k ⟨m1, Kraken.label! startLabel⟩) :
    (∀ s ∈ savedSlots, ProverAsm.Runtime.WordAt d.dmem (rspOf c.m - BitVec.ofNat 64 s.2) 8 (reg c.m s.1).toNat) ∧ ProverAsm.Runtime.WordAt d.dmem (rspOf c.m) 8 (retOf c.m).toBitVec.toNat := by
  have g1 := hc.run.1.1
  have g2 := hc.run.1.2.1
  have hroom := hc.room.start
  have hS : 976 ≤ c.n := by unfold entryFrame at hroom; omega
  constructor
  · intro s hs
    have h8 : 8 ≤ s.2 ∧ s.2 ≤ 48 := (by decide : ∀ s ∈ savedSlots, 8 ≤ s.2 ∧ s.2 ≤ 48) s hs
    refine (hA.frame.saved s hs).of_agree fun i hi ↦ ?_
    have e : (rspOf c.m - BitVec.ofNat 64 s.2 + BitVec.ofNat 64 i).toNat = (rspOf c.m).toNat - s.2 + i := by rw [toNat_add_of_lt (by rw [toNat_sub_of_le (by omega)]; omega), toNat_sub_of_le (by omega)]
    exact L.frame_byte hc hA (by omega) (by omega) (by omega)
  · refine (Hrk.wordAt_ret (m := c.m) fun i hi ↦ stackOk_mapped hc.run.1 (by rw [scratchRet_iff g1 g2, toNat_add_of_lt (by omega)]; omega)).of_agree fun i hi ↦ ?_
    have e : (rspOf c.m + BitVec.ofNat 64 i).toNat = (rspOf c.m).toNat + i := toNat_add_of_lt (by omega)
    rw [L.frame_byte hc hA (by omega) (by omega) (by omega)]
    exact hA.frame.back _ (inRange_add hi)

end

/-- **The entry's code from `start`'s return with a status.** -/
theorem started_refused [Host] : StartedRefused := by
  intro c k m1 st hAll hp hc hA hback hpost h0
  obtain ⟨σ, t, L⟩ := started_left hc hA hpost
  have hsl : reg m1 .rdi = c.base + 64#64 := hA.slot
  rw [hsl] at h0
  have h4 : fieldOf st.data.dmem (c.base + 64#64) 1 % 2 ^ 32 = 4 := by
    obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h⟩ := L.result
    rcases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput c.x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o with s | ⟨p, o'⟩
    · rw [hs] at h
      exact h.2.trans (ProverAsm.Model.Shim.start_error_allocFailed hc.valid a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 o s hs)
    · rw [hs] at h
      exact absurd h0 h.1
  refine ⟨⟨hsl ▸ h0, hsl ▸ h4⟩, ?_⟩
  have g1 := hc.run.1.1
  have g2 := hc.run.1.2.1
  have hroom := hc.room.start
  have hS : 976 ≤ c.n := by unfold entryFrame at hroom; omega
  have hb : (rspOf c.m - 976#64).toNat = (rspOf c.m).toNat - 976 := toNat_sub_of_le (S := 976) (by omega)
  have hmap : Mapped st.data.dmem (rspOf c.m - 976#64) 984 := fun i hi ↦ by
    have hq : scratchRet c.m c.n (rspOf c.m - 976#64 + BitVec.ofNat 64 i) := by
      rw [scratchRet_iff g1 g2, toNat_add_of_lt (by omega)]
      omega
    exact (L.mapped _ (stackOk_mapped hc.run.1 hq) (hc.run.2.2.2.1 _ hq)).1
  obtain ⟨hsv, hra⟩ := L.saved hc hA
  let env : Env := Env.ofMachine st.data [(rspOf c.m - 976#64, 984)] (fun _ ↦ 0) 0
  have hwf : env.WFRo := wfRo_split [(rspOf c.m - 976#64, 984)] [] rfl rfl (fun r hr ↦ by
    simp only [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨hmap, by show (rspOf c.m - 976#64).toNat + 984 ≤ 2 ^ 64; omega⟩) (List.pairwise_singleton _ _) nofun
  have hsp : rspOf st.data = rspOf c.m - 976#64 + 8#64 := hback.2.trans (by rw [show rspOf m1 = _ from hA.frame.rsp]; rfl)
  have hm0 : Match env startedS st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hsp, trivial⟩ (labels := []) trivial (bounds := []) trivial (aliases := []) trivial
  have field : ∀ {o j : Nat}, o = 72 + 8 * j → o + 8 ≤ 984 → (Sym.load 0 o 8).eval env = BitVec.ofNat 64 (fieldOf st.data.dmem (c.base + 64#64) j) := fun {o j} ho hle ↦ by
    have e : rspOf c.m - 976#64 + BitVec.ofNat 64 o = c.base + 64#64 + BitVec.ofNat 64 (8 * j) := by
      subst ho
      unfold Call.base
      bv_omega
    refine load_word (env := env) e (wordAt_self fun i hi ↦ ?_)
    rw [← e, addr_add]
    exact hmap _ (by omega)
  refine walk_run hp wRefused hwf (fun lf hlf ↦ ?_) (hback.1.trans hA.frame.ret) hm0 [] (fun lf hlf ↦ ?_) fun lf hlf out g hk hs ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> heavy_decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  swap
  · have h := of_decide_eq_false (eq64.symm.trans g.2.1.1)
    rw [field (j := 0) rfl (by decide), h0] at h
    exact absurd rfl h
  obtain ⟨hm, -, hpc⟩ := g
  have hd : out.data.dmem = st.data.dmem := Std.ExtHashMap.ext_getElem? fun q ↦ hs q (by rintro ⟨_, hx, -⟩; cases hx)
  have slotw : ∀ s ∈ savedSlots, (Sym.load 0 (976 - s.2) 8).eval env = reg c.m s.1 := fun s hs' ↦ by
    have h8 : 8 ≤ s.2 ∧ s.2 ≤ 48 := (by decide : ∀ s ∈ savedSlots, 8 ≤ s.2 ∧ s.2 ≤ 48) s hs'
    exact load_reg (env := env) (by show rspOf c.m - 976#64 + BitVec.ofNat 64 (976 - s.2) = _; bv_omega) (hsv s hs')
  refine .done _ ⟨⟨?_, ?_⟩, ?_, by rw [hd]; exact L.written, { df := hm.df.trans L.df, saved := fun r hr ↦ ?_, frame := hd ▸ L.frame, mapped := fun q h1 h2 _ _ ↦ by rw [hd]; exact (L.mapped q h1 h2).1, kept := ⟨_, _, _, L.kept.of_mem hd⟩ }⟩
  · rw [show out.pc = _ from hpc, load_reg (env := env) (r := 0) (off := 976) (x := (retOf c.m).toBitVec) (BitVec.sub_add_cancel _ _) hra]
    exact Int64.ofBitVec_toBitVec _
  · exact (hm.regs .rsp (.ptr 0 984) (by heavy_decide)).trans (by show rspOf c.m - 976#64 + 984#64 = _; bv_omega)
  · show (reg out.data .rax).toNat % 2 ^ 32 = 4
    have e : rspOf c.m - 976#64 + 80#64 = c.base + 64#64 + BitVec.ofNat 64 (8 * 1) := by unfold Call.base; bv_omega
    have hw : (Sym.load 0 80 4).eval env = BitVec.ofNat 64 (wordOf st.data.dmem (c.base + 64#64 + BitVec.ofNat 64 (8 * 1)) 4) := load_word (env := env) e (wordAt_self fun i hi ↦ by
      rw [← e, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, addr_add]
      exact hmap _ (by omega))
    rw [show reg out.data .rax = _ from hm.regs .rax (.load 0 80 4) (by heavy_decide), hw, ProverX64V3Clmul.Shim.wordOf_four, show wordOf st.data.dmem (c.base + 64#64 + BitVec.ofNat 64 (8 * 1)) 8 % 2 ^ 32 = 4 from h4]
    rfl
  · cases r <;> first
      | (cases hr; done)
      | exact (hm.regs .rbx (.load 0 928 8) (by heavy_decide)).trans (slotw (.rbx, 48) (by simp [savedSlots]))
      | exact (hm.regs .rbp (.load 0 968 8) (by heavy_decide)).trans (slotw (.rbp, 8) (by simp [savedSlots]))
      | exact (hm.regs .r12 (.load 0 936 8) (by heavy_decide)).trans (slotw (.r12, 40) (by simp [savedSlots]))
      | exact (hm.regs .r13 (.load 0 944 8) (by heavy_decide)).trans (slotw (.r13, 32) (by simp [savedSlots]))
      | exact (hm.regs .r14 (.load 0 952 8) (by heavy_decide)).trans (slotw (.r14, 24) (by simp [savedSlots]))
      | exact (hm.regs .r15 (.load 0 960 8) (by heavy_decide)).trans (slotw (.r15, 16) (by simp [savedSlots]))

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.started_refused
