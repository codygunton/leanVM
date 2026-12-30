import ProverAsm.FrozenTry.Old
import ProverX64V3Clmul.Execute.ExecOnce.WholeImageOf

namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

open ProverX64V3Clmul.Execute.ExecOnce (proveAll_sameRest)

/-- The loader's part of the whole image: the rest is read-only objects. -/
theorem loader_all [Kraken.Labels] {off : Nat} {m : MachineData} (h : LoaderAt proveImage off m) : LoaderAt proveImageAll off m where
  got l hl := h.got l (proveAll_sameRest.got l hl)
  weak l hl := h.weak l (proveAll_sameRest.weak l hl)
  tls l hl := h.tls l (proveAll_sameRest.tls l hl)
  scratch := h.scratch
  cxa := h.cxa

/-- The stacks that the frozen clauses allow: the KECCAK fill's claim (51544 bytes of frame at least, below the fill's 72464 and the drain's call) goes below `S`. -/
example : ∃ S Sr Sd Si S2 Sm budget : Nat, Sr = budget ∧ Sr + 136 ≤ S ∧ Sd + drainFrame + 8 ≤ S ∧ Si + 8 ≤ S ∧ max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S ∧
    budget ≤ Sd + drainFrame ∧ 40 ≤ Sd ∧ budget ≤ S2 ∧ ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328 ∧ S2 + 2728 ≤ Sd ∧ Sd + 768 ≤ S ∧ Sm + 488 ≤ S ∧ budget + 4312 ≤ Sd ∧
    72464 + Sd + drainFrame + 8 ≤ S ∧ Sr + 72464 + 8 ≤ S ∧ Si + 72464 + 8 ≤ S ∧ Sr + 56 ≤ S ∧ budget = 2048 ∧ Si = 4096 ∧ S < 72464 + 51544 :=
  ⟨114984, 2048, 42384, 4096, 39656, 2048, 2048, by decide⟩

theorem try09 [Host] : P09 := by
  intro rt S Sr Ss Sd Si k σ tb tlsOff x pi κ img steps hold a m hk hcodes F C
  refine p09 hk hcodes F C ⟨⟨?linkAll, ?fileAll, loader_all F.loader, ?imageAll, ?imageOffFrameAll⟩, ?buildLink, ?record, ?objs, ?setup, ?tables, ?layout, ?threads⟩ ⟨F.tables, ?complete⟩ ?claimStack

theorem try10 [Host] : P10 := by
  intro rt S Sr Ss Sd Si S2 Sm k drop σ tb tlsOff x pi κ img steps hold a m hk hcodes F C K hcpyM hpow hdropc hSr
  simp only [forall_const]
  refine p10 hk hcodes F C K hcpyM (hpow rfl) hdropc hSr ⟨⟨?linkAll, ?fileAll, loader_all F.loader, ?imageAll, ?imageOffFrameAll⟩, ?buildLink, ?record, ?objs, ?setup, ?tables, ?layout, ?threads⟩ ⟨?claimStack, ?claimStack2⟩

example : (1 : Nat) = 2 := rfl

end ProverAsm.Wave0.Build
