module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Tab
public import ProverAsm.Contract.Layout.F64Inv
import ProverAsm.Heavy

/-!
# The call of `F64::inv` in `prove_layer` (x86-64)

`LRun.inv`: from the callee's entry to its return, with `inv64` of RDI in RAX; the run is the same but for the callee's stack.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Contract.Layout.F64Inv (InvTablesPre InvTablesPost InvTablesSpec invTables)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Field.Inv (invStack)
open ProverAsm.FieldE (inv64)
open LeanVM.Parameters LeanVM.Protocol.Compile

public section

theorem invTables_mem : ∀ t ∈ invTables, t ∈ proveImageAll.tables := by decide +kernel

theorem invTables_pos : ∀ t ∈ invTables, 0 < t.2.length := by decide +kernel

variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {R : MachineState → Prop}

/-- **A call of `F64::inv`.** -/
theorem LRun.inv (hinv : InvTablesSpec invStack) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! ProverX64V3Clmul.Field.F64Inv.entryLabel)
    (cont : ∀ st', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl sp' pf' pv σc st'.data →
      LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16)] st.data σc st'.data → reg st'.data .rax = inv64 (reg st.data .rdi) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hSi : Fits c invStack := Nat.le_trans (by decide) he.room
  obtain ⟨hrt, hcr, hSi'⟩ := h.callPre he hr hdf hSi
  have hpre : InvTablesPre invStack st.data := by
    refine ⟨hrt.1, Nat.le_refl _, hcr.1, fun t ht ↦ ?_⟩
    obtain ⟨b1, b2, b3⟩ := h.tableAt he (l := t.1) (bs := t.2) (invTables_mem t ht)
    have hr : (addrOf t.1, t.2.length) ∈ proveImageAll.fixed := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, invTables_mem t ht, rfl⟩)))
    have hN := he.link.noWrap _ (List.mem_append_left _ hr)
    have hs := hrt.1
    refine ⟨⟨b1, b2⟩, fun i hi ↦ (b3 _ (inRange_at hi)).1, hN, ?_⟩
    have hsn : NoWrap (rspOf st.data - BitVec.ofNat 64 invStack) (invStack + 8) := by
      have a1 := hs.1
      have a2 := hs.2.1
      unfold NoWrap
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans a1), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt a1 (BitVec.isLt _))]
      omega
    exact apartB (a := (addrOf t.1, t.2.length)) (b := (rspOf st.data - BitVec.ofNat 64 invStack, invStack + 8)) hN hsn (invTables_pos t ht) (Nat.succ_pos _) fun q hq hs ↦
      (b3 q hq).2.2 (scratchRet_stk he.frameOk.1 ‹_› hSi' hs)
  refine Eventually.bind (Spec.apply hinv hpc hpre) fun st' ⟨h1, h2, hsv, hax, hsame, hdf'⟩ ↦ ?_
  have hk : ∀ q, scratch st.data invStack q → scratchRet c.m0 c.N q := fun q hq ↦ he.stk_ret (scratchRet_stk he.frameOk.1 hr hSi' (scratch_ret hq))
  have hF : Skip.Frame c.rt σc σc (scratch st.data invStack) (fun _ ↦ False) st.data st'.data := by
    refine Skip.Frame.of_heap_writes h.frame.2.1 h.frame.2.2.1 h.frame.2.2.2.2.2.1 hsv.2 hsame (fun q hq ho ↦ h.fix_off he (.inl (hk q hq)) (.inl ho)) (fun q hq ↦ h.stackMapped he (hk q hq))
      fun l hl i hi hq ↦ (h.got_off he hl hi).1 (hk _ hq)
  obtain ⟨a1, a2⟩ := h.after (D := fun _ ↦ False) (bl' := bl) he hr hdf hSi hF h2 (hdf'.trans hdf) (hsv.1 .rbp rfl) (List.mem_singleton_self _) (fun q hq ↦ .inl hq) (fun _ hq ↦ hq.elim) (fun _ hq ↦ hq.elim)
    (fun _ hb ↦ .inl hb) (fun _ hb ↦ .inl hb) (fun b hb ↦ ⟨(h.blocks b hb).1, .inl hb⟩) h.blApart
  exact cont st' h1 (fun r hr ↦ hsv.1 r hr) a1 (a2.sub fun q hq ↦ ⟨hq, id, id⟩) hax

end

#guard_axioms LRun.inv

end ProverX64V3Clmul.KeccakGkr.ProveLayer
