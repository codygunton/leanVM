module

public import ProverAsm.Contract.Prove.Handoff.FromEntry
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# From `leanvm_prover_prove`'s entry to the end of its build

**`prove_to_packets`**: a legal call of Prove runs from its entry through `cpu::prove` and `execute_with` to the cuts of the build in `prove_execution` (`PacketCuts`: the window
at 1856, the build's end at 2656, the trace's drop at 2658), or to one of the other ends (`PacketsEnd`). The premises are those of `prove_to_ood`, with two differences: the input
is valid, and each run that `execute_with` returns is one of the input's own program (`RunsProg`, in the place of `ProveModel.known` and `.span`).

**Open**, beside the placed code, the linked file, the library and the legal call: the contracts of `start` and of `execute_once`, and `RunsProg`.
-/

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Execution Blocks Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs)
open ProverX64V3Clmul.Shim (StartProgram)
open ProverX64V3Clmul.Shim.StartK (StartSpecK startWrites)

public section

/-- **The ends of the run** from Prove's entry `b`, with `prove_execution` at `cd`:

- `build`: this call reached `prove_execution`'s entry `mx` (`runs`) with `AtExecution` and `TABLES` built, and from there the cuts of the build, `FrontErr` or a stop (`run`), for
  the run `e` that `execute_with` returned (`ran`);
- `returned`: `cpu::prove`'s return to Prove. The clause gives the state there. It does not say why the call returned, nor what it returned;
- `final`: Prove's return with an error of the input, or a failed allocation (`FinalK`). -/
inductive PacketsEnd [CallShape] [Host] {Block : Type} (C : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop
  | build {σ program bl m σ1 e ks ebl kbl cold T pool wp sc} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {mx : MachineData}
      (at_ : AtProve b tb cell off Hm x σ program bl m)
      (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩)
      (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
      (tables : TablesBuilt mx.dmem)
      (ran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
      (run : FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps mx
        (fun σ' hold a m1 ↦ PacketCuts b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1) st)
  | returned {σ program bl m} (at_ : AtProve b tb cell off Hm x σ program bl m) (pc : st.pc = retOf m) (rsp : rspOf st.data = rspOf m + 8#64)
      (post : ∃ σ' H', CallPost b.rt b.S σ σ' (fun p ↦ InRange (reg m .rdi) 296 p ∨ HeldMem σ (Hm m.dmem) p) (fun p ↦ False ∨ HeldMem σ (Hm m.dmem) p) m st.data ∧
        st.data.df = false ∧ (readyVocab tb cell off b.σ₀ b.m0).Sh.At σ' st.data.dmem H')
  | final (end_ : FinalK C b tb x st)

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {Rel : OnceRel RunTrace Block}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- A function of the shim is in the program. -/
theorem isa_placed (h : ListPlaced) (i : Nat) {l : String} {F : Program} (hi : ProverAsm.Statement.X64.isaFns[i]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨ProverAsm.Statement.X64.isaFns, by simp [ProverAsm.Statement.X64.proverDirs], List.mem_of_getElem? hi⟩)

/-- **`leanvm_prover_prove` from its entry to the cuts of its build**, for each legal call with a valid input. -/
theorem prove_to_packets
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library.
    (B : ProveLibrary b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t) (hv : ProverAsm.Statement.ValidInput x)
    -- The contracts of `start` and of `execute_once`, and the executor's model.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hone : ∀ σ program bl m, SharedCall shimRepr tb cell off b.σ₀ b.m0 (callMem tb M t m.dmem) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb cell off b.σ₀ b.m0) shimRepr Rel (runRepr Block) b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb M t m.dmem) p) σ m)
    (honce : ∀ program, OnceRuns C Rel x program) (hX : ∀ program, StartProgram x program → RunsProg C x program) :
    Eventually (step1 Host.exe) (PacketsEnd C b tb cell off cd (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  have h1 := B.build
  have h2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  refine (untie (G := fun _ ↦ False) (.refl _) ((prove_to_execution_run (C := C) (XR := runRepr Block) (Rel := Rel) (So := So) (Sc := b.S - 1024) K I.hyp I.image I.hole I.ready I.safe I.mapped I.cellEq
    I.inputHole I.apart hp hstart L.path I.keys I.inputMapped I.live hlib'.2.2.2.2.2.2.2.2.1 hdrop honce hone hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by omega) (by omega)).mono
    fun _ hs ↦ .inr hs)).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with h | ⟨σ, program, bl, m, a1, a2, a3, a4, h | ⟨r1, r2, r3⟩⟩ | h
  · exact h.elim
  · have A : AtProve b tb cell off (callMem tb M t) x σ program bl m := ⟨a1, a2, a3, a4⟩
    obtain ⟨mx, pc⟩ := st
    obtain rfl : pc = Host.addrOf cd := h.1.1.trans (hcd.label (j := 0) rfl)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hran, hrun⟩ := prove_execution_packets K L E B hv (hX program a1) A h.1 h.2
    exact hrun.mono fun _ hx ↦ .build A hr h.1 h.2 hran hx
  · exact .done _ (.returned ⟨a1, a2, a3, a4⟩ r1 r2 r3)
  · exact .done _ (.final h)

end

end

#guard_axioms prove_to_packets

end ProverAsm.Contract.Prove.Handoff
