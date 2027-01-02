module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Tables
import ProverAsm.Heavy

/-!
# `open`, the slices: `BitFold::new` on the low table (x86-64)

`LowAt.fold`: directives `1943` to `1949`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt drive)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.BitFold (newLabel newStack)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

public section

section
variable [Host] {k S Sq Sf i : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {inP ptP : BitVec 64} {x : StepState}

/-- **`BitFold::new`** on the low table. -/
theorem LowAt.fold (L : SliceLib c S Sq Sf) (hp : Placed openCode k) (he : OEntry c) (hrl : x.rs.length = c.nv) {loP : BitVec 64} (A7 : AtL k c lines ((loP, 6144) :: c.baseB inP ptP) sp pf pv σ 1943 st) (H : LowAt c inP ptP x loP st.data) (h0 : Reaches s st)
    (cont : ∀ st' σ' nbP tbP, AtL k c lines ((nbP, 49152) :: (tbP, 198912) :: (loP, 6144) :: c.baseB inP ptP) sp pf pv σ' 1949 st' → FoldAt c inP ptP x loP nbP tbP st'.data → Stay c (c.baseB inP ptP) taR st.data.dmem st'.data.dmem → Reaches s st' →
      Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have hP := he.facts.steps
  have hnv : c.nv = c.P + 4 := rfl
  have h8 : (x.rs.take 8).length = 8 := by rw [List.length_take]; omega
  have mlo : (loP, 6144) ∈ (loP, 6144) :: c.baseB inP ptP := List.mem_cons_self ..
  refine A7.go hp he [] [] (vals [loP, BitVec.ofNat 64 256]) (Host.addrOf (k + 1949)).toBitVec (known := []) (dead := []) (walkOk.ex oktaF) trivial trivial ap_nil trivial ⟨H.vec.2.1.at, H.vec.2.2.at, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩
    ⟨ours0 rfl, trivial⟩ ⟨fun s8 W8 _ ↦ ?_, trivial⟩
  have A8 := W8.call he A7 (ours0 rfl) (l := newLabel) (j := 1949) rfl rfl
  have Y8 : Stay c ((loP, 6144) :: c.baseB inP ptP) taR st.data.dmem s8.data.dmem := (stay_of he A7.run W8.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩).fit (fun _ h ↦ h) (by decide)
  have hlo : ((eqTable (x.rs.take 8)).toList).length = 256 := by rw [Array.length_toList, ProverAsm.Mle.eqTable_size, h8]; rfl
  have at8 : BytesAt s8.data.dmem loP ((eqTable (x.rs.take 8)).toList.flatMap E.toBytes) := by
    refine (esAt_of (a := loP) hlo (A8.run.block_reg he mlo).2.2.1 ((H.tab.same Y8.bl mlo (Nat.le_refl _)).congr fun i hi ↦ ?_)).2
    rw [← ProverAsm.Mle.eqTable_getD _ (by rw [h8]; exact hi)]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  refine A8.bitFold L.fold L.foldF he (h0.trans W8.reach) call1948 hlo (o := 272) ((W8.regs (.rdi, .ptr 0 272) (by simp [toTaF])).trans (ev_ptrV 272)) (by decide) (by decide) mlo (Nat.le_refl _) (W8.regs (.rsi, .var 0) (by simp [toTaF]))
    (W8.regs (.rdx, .var 1) (by simp [toTaF])) at8 fun s9 σ9 tbP nbP A9 K9 F9 N9 B9 r9 ↦ ?_
  have Y9 : Stay c ((loP, 6144) :: c.baseB inP ptP) taR s8.data.dmem s9.data.dmem := (K9.stay B9).fit (fun _ h ↦ h) (by decide)
  have Y89 : Stay c ((loP, 6144) :: c.baseB inP ptP) [(0, 16), (272, 328)] st.data.dmem s9.data.dmem := ((stay_of he A7.run W8.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩).fit (fun _ h ↦ h) (by decide)).trans (K9.stay B9)
  have hsb : ∀ b ∈ c.baseB inP ptP, b ∈ (loP, 6144) :: c.baseB inP ptP := fun _ h ↦ List.mem_cons_of_mem _ h
  have Y := Y89.fit hsb (dr' := taR) (by decide)
  have M := H.low_keep hrl Y89 (by decide)
  have sm : ∀ (r : Reg64), calleeSaved r = true → reg s9.data r = reg s8.data r := K9.regs
  refine cont s9 σ9 nbP tbP A9 ⟨⟨M.1, (sm .r13 rfl).trans ((W8.regs (.r13, .reg .r13) (by simp [toTaF, same])).trans H.r13), M.2.1, M.2.2.1, M.2.2.2.1, M.2.2.2.2⟩, (sm .rbx rfl).trans (W8.regs (.rbx, .var 0) (by simp [toTaF])),
    (sm .r15 rfl).trans ((W8.regs (.r15, .ptr 0 272) (by simp [toTaF])).trans (ev_ptrV 272)), F9, fun e he' h hh i hi ↦ ?_⟩ Y r9
  have := N9 e he' h hh i hi
  rwa [Array.toArray_toList] at this

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.LowAt.fold
