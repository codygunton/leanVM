module

public import ProverAsm.Contract.Prove.ReturnsWarm
public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Witness.EntryLoaded
public import ProverAsm.Commit.X64.Keep.CommitCode
public import ProverAsm.Commit.X64.Keep.StackBudget
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import ProverAsm.Witness.CallerCall
public import ProverAsm.Witness.ColdCall
public import ProverAsm.Witness.ColdLibFacts
public import ProverAsm.Witness.ColdLibHolds
public import ProverAsm.Witness.LaterCall
import ProverAsm.Contract.Prove.RunCode
import ProverAsm.Runtime.LibcWitness.RoomRun
import all ProverAsm.Contract.Prove.FirstCall
import ProverX64V3Clmul.Execute.ExecOnce.WholeImageOf
import LeanVM.Prover.ExecuteSound
import LeanVM.Prover.Witness
import LeanVM.Protocol.Extraction.Merkle
import ProverAsm.Heavy

/-!
# A legal entry of Prove with a witness, cold and warm, on one host (x86-64)

`ProveEntry` lists what the caller's row from Prove's entry to the out-of-domain sample (directive 3748) asks of its call: the placed code, the image, the C entry's premises, the
runtime's contracts, the stacks, the input with its witness, and `WarmPre`.

- **`warmPre_of_legal`**: a legal call (`LegalCall`) with the runtime's contracts meets `WarmPre`, with the pool's state that its memory shows.
- **`prove_entry_cold`**, **`prove_entry_warm`**: the list holds on `ColdLib.host2`, with no premise, at a first call (no pool, `TOPOLOGY` not detected) and at a later one (a pool of
  two threads).

**They are consistency examples on a model library**, with the limits of `Witness/ColdCall.lean`: a program of one instruction, no real process. On this host the setup of a fresh
`TOPOLOGY` stops, so nothing here says that a call returns.
-/

namespace ProverEnd

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open LeanVM LeanVM.Prover LeanVM.Semantics
open ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Commit.X64.Keep (commitCode jobStack commitStack CommitCode)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (argR wInput)

public section

attribute [local instance high] instLabelsOfHost

/-- **The premises of the row at Prove's entry**, in its order, with the image, the runtime and the pool's state of a legal call (`ready`). -/
structure ProveEntry [Host] (rt : Runtime) (S0 Sw S n : Nat) (σ0 : RtState) (tb cell : BitVec 64) (o : Nat) (x : ProverAsm.Statement.Input) (W : Witness)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (init : MachineData) (ra : Int64) (ke k ka kn ks kf kg kc : Nat) : Prop where
  shim : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code ke
  body : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k
  alloc : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka
  new : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn
  standard : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks
  finish : Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf
  grow : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg
  once : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc
  code : ProverAsm.Commit.X64.Absorb.CodePlaced commitCode
  image : CallImage proveImage σ0 tb o n 1 R buf cap init
  abi : ProverAsm.Statement.EntryPre S0 Sw n 1 x R σ0.own buf cap init ra
  runtime : RuntimeAt rt σ0 tb cell o S0 Sw init σ0.own
  stack : commitStack S0 ≤ S ∧ jobStack S0 ≤ Sw
  space : S + 2936 + 8 + 1024 + ProverX64V3Clmul.Shim.frameSize ≤ n
  bcmp : BcmpSpecDf S0
  valid : ProverAsm.Statement.ValidInput x ∧ x.RateOk
  hole : HoleUnmapped init.dmem
  witness : ∃ e, x.execution = .ok e ∧ witness? x.prog x.input e = some W
  ready : ∃ M P, WarmPre proveImage S0 Sw n 1 x R buf cap init ra rt σ0 tb cell o M P

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off S Sw : Nat}
  {t : Option ProverX64V3Clmul.Hints.GPowHdr}

/-- An input in `R` is one in the data memory of `R`. -/
theorem inMem (I : ProveInput b x R) : ProveInput b x (InMem R b.m0.dmem) :=
  { I with input := inputAt_mapped I.input, areas := fun p hp ↦ I.areas p hp.1, got := fun p hp ↦ I.got p (hp.imp_left And.left) }

omit [Host] in
/-- The return address of a call: eight bytes that are data memory. -/
theorem ret_exists {m : MachineData} {n : Nat} (h : StackOk m n) :
    ∃ ra : Int64, BytesAt m.dmem (rspOf m) (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec ra.toBitVec)) := by
  have hm : ∀ i < 8, (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    have h1 := h.2.2 (n + i) (by omega)
    rwa [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, BitVec.sub_add_cancel] at h1
  let bs : List UInt8 := (List.range 8).map fun i ↦ (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).getD 0
  have hl : bs.length = 8 := by simp [bs]
  refine ⟨Int64.ofBitVec (LeanVM.Extraction.bytesWord bs).toBitVec, ?_⟩
  rw [show UInt64.ofBitVec (Int64.ofBitVec (LeanVM.Extraction.bytesWord bs).toBitVec).toBitVec = LeanVM.Extraction.bytesWord bs from rfl,
    LeanVM.Extraction.MerkleProofs.wordBytes_bytesWord hl]
  intro i hi
  have hi' : i < 8 := hl ▸ hi
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hm i hi')
  simp only [bs, List.getElem_map, List.getElem_range, hv, Option.getD_some]

/-- **A legal call meets `WarmPre`**, with the pool's state that its memory shows, if the runtime's contracts hold at a budget of at most the call's stack. -/
theorem warmPre_of_legal (h : LegalCall b x R tb cell off M t) (I : ProveInput b x R) (hR : RuntimeContracts b.rt S Sw tb cell off) (hS : S ≤ ProverX64V3Clmul.Shim.frameSize + b.S) :
    ∃ ra P, WarmPre proveImage S Sw (ProverX64V3Clmul.Shim.frameSize + b.S) 1 x R b.buf b.cap b.m0 ra b.rt b.σ₀ tb cell off M P := by
  obtain ⟨ra, hra⟩ := ret_exists I.rt.1
  obtain ⟨P, hP, hPm⟩ := h.ready.toReadyState.poolSt
  have e : 1 * b.cap = b.cap := Nat.one_mul _
  refine ⟨ra, P, {
    entry := ⟨I.input, I.output, I.rt.1, I.align, I.df, hra, ⟨b.rt, b.σ₀, tb, cell, off, hR, ProverX64V3Clmul.KeccakGkr.RtPre.mono I.rt hS, rfl⟩, ?_, ?_, ?_, h.hole⟩
    contracts := hR
    image := h.image.of_sub prove_sub_all
    ready := h.ready.toReadyState
    safe := fun p hp ↦ ⟨(h.safe p hp).1, (h.safe p hp).2.1, fun ⟨r, hr, hq⟩ ↦ (h.safe p hp).2.2 ⟨r, prove_sub_all.all hr, hq⟩⟩
    apart := fun p hp hM ↦ h.apart p (.inl (.inl (.inl hM))) hp
    pool := hP
    poolMem := hPm }⟩
  · rw [e]; exact I.areas
  · rw [e]; exact I.out
  · rw [e]; exact I.buf

end

/-! ## The program's witness -/

/-- The model program's execution: two cells, no step. -/
theorem executes_small : ∃ ex, wInput.execution = .ok ex ∧ ex.logMemorySize = 1 ∧ ex.stepCount = 0 := by
  obtain ⟨C, hC, hs⟩ := CallInput.ctx_w
  have hm : ∃ m : Exec.Mem, ((Exec.Mem.mk #[] #[] #[] #[] (max wInput.adv.mainFrame 2)).put 0 wInput.input.word0).bind (·.put 1 wInput.input.word1) = .ok m ∧ m.used = 2 := by
    generalize wInput.input.word0 = a
    generalize wInput.input.word1 = b
    exact ⟨_, rfl, rfl⟩
  obtain ⟨m, hm, hu⟩ := hm
  unfold ProverAsm.Statement.Input.execution Exec.execute
  rw [hC]
  simp only [bind, Except.bind] at hm ⊢
  rw [ite_eq_right (show ¬ Exec.maxCells ≤ wInput.adv.mainFrame by decide)]
  simp only [pure, Except.pure]
  simp only [hm, Except.mapError]
  rw [CallInput.loop_end C _ _ ⟨by rw [hs], rfl⟩]
  refine ⟨_, rfl, ?_, rfl⟩
  show Nat.log2 m.used.nextPowerOfTwo = 1
  rw [hu, Nat.nextPowerOfTwo_eq_self (n := 2) (Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo Nat.isPowerOfTwo_one)]
  decide +kernel

/-- **The model input has a witness.** -/
theorem witness_w : ∃ W e, wInput.execution = .ok e ∧ witness? wInput.prog wInput.input e = some W := by
  obtain ⟨e, he, hl, hc⟩ := executes_small
  have h0 : ∀ op, e.opcodeCount op = 0 := fun op ↦ by
    unfold Execution.opcodeCount
    rw [hc]
    rfl
  have hsz : e.committedSize ≤ 2 ^ 30 := by
    simp only [Execution.committedSize, h0, hl, show wInput.prog.logSize = 0 from rfl]
    decide +kernel
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 ((isSome_witness?_iff wInput.prog wInput.input e).2 ⟨Exec.execute_sound he, hsz⟩)
  exact ⟨W, e, he, hW⟩

/-! ## The two states -/

attribute [local instance high] host2

open ProverAsm.Witness.PlaceCells WarmProve in
/-- The thread-locals have their places on the host, each apart from the others. -/
private theorem thread_cells : (∀ c ∈ warmLocals, (c.1, startOf Place.All.cellsAt c.1) ∈ Place.All.cellsAt ∧ startOf Place.All.cellsAt c.1 + c.2 ≤ 152) ∧
    ∀ a ∈ warmLocals, ∀ b ∈ warmLocals, a ≠ b → startOf Place.All.cellsAt a.1 + a.2 ≤ startOf Place.All.cellsAt b.1 ∨ startOf Place.All.cellsAt b.1 + b.2 ≤ startOf Place.All.cellsAt a.1 := by
  constructor <;> decide +kernel

/-- The thread-locals of the host are in the thread's block, apart. -/
theorem threads2 : WarmProve.ThreadFacts (PlaceCells.startOf Place.All.cellsAt) := ⟨fun l hl ↦ ⟨cells2 (thread_cells.1 l hl).1, (thread_cells.1 l hl).2⟩, thread_cells.2⟩

/-- The list at a legal call of the model host. -/
private theorem entry_of {b : ProverX64V3Clmul.Shim.Ctx} {R M : BitVec 64 → Prop} {off S0 Sw : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr}
    (h : LegalCall b wInput R tbP (tbP + addrOf workerIdDtpoffLabel) off M t) (I : ProveInput b wInput R) (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hR : RuntimeContracts b.rt S0 Sw tbP (tbP + addrOf workerIdDtpoffLabel) off) (hS : S0 ≤ 1312) (hb : b.S = 130160) (hw : 51888 ≤ Sw) :
    ∃ S n W ra k ka kn ks kf kg kc, ProveEntry b.rt S0 Sw S n b.σ₀ tbP (tbP + addrOf workerIdDtpoffLabel) off wInput W R b.buf b.cap b.m0 ra b.k k ka kn ks kf kg kc := by
  obtain ⟨k, hp⟩ := execution2
  have hc := PlacedCode.runCode list2 more2 hp
  obtain ⟨ka, hka⟩ := hc.alloc
  have hC := CommitCode.of_placed hc.commit
  obtain ⟨kn, hkn⟩ := hC.builderNew
  obtain ⟨ks, hks⟩ := hC.standard
  obtain ⟨kf, hkf⟩ := hC.builderFinish
  obtain ⟨kg, hkg⟩ := hC.finishGrow
  obtain ⟨kc, hkc⟩ := (ProverAsm.Commit.X64.Absorb.AbsorbCode.of_placed (hc.commit.mono (List.subset_append_left _ _))).onceClosure
  obtain ⟨_, hl⟩ := libc_in
  obtain ⟨W, e, he, hW⟩ := witness_w
  have hfr : ProverX64V3Clmul.Shim.frameSize = 912 := rfl
  obtain ⟨-, h2, -, h4⟩ := ProverAsm.Commit.X64.Keep.stack_eqs S0
  obtain ⟨ra, P, hP⟩ := warmPre_of_legal h I hR (by omega)
  exact ⟨commitStack S0, ProverX64V3Clmul.Shim.frameSize + b.S, W, ra, k, ka, kn, ks, kf, kg, kc, {
    shim := hk
    body := hp
    alloc := hka
    new := hkn
    standard := hks
    finish := hkf
    grow := hkg
    once := hkc
    code := hc.commit
    image := hP.image
    abi := hP.entry
    runtime := ⟨hR, ProverX64V3Clmul.KeccakGkr.RtPre.mono I.rt (by omega), rfl⟩
    stack := ⟨Nat.le_refl _, by omega⟩
    space := by omega
    bcmp := bcmp_df hl dfKept2
    valid := ⟨CallInput.valid_input, CallInput.rate_ok⟩
    hole := h.hole
    witness := ⟨e, he, hW⟩
    ready := ⟨M, P, hP⟩ }⟩

/-- **At a first call** the list holds, with no premise: there is no pool. -/
theorem prove_entry_cold : ∃ rt S0 Sw S n σ0 o W R buf cap init ra ke k ka kn ks kf kg kc,
    ProveEntry rt S0 Sw S n σ0 tbP (tbP + addrOf workerIdDtpoffLabel) o wInput W R buf cap init ra ke k ka kn ks kf kg kc ∧ PoolUninit init.dmem := by
  obtain ⟨_, _, B, Sw, -, hB, hSw, -, hR, -⟩ := cold_holds (Sl := 0) (lib := 0) (by decide) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  obtain rfl : B = 1312 := hB
  obtain ⟨ke, hke⟩ := prove2
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨hI, -, -⟩ := ColdCall.premisesF (B := 1312) hostFacts2 hX hke
  have I := inMem (ColdCall.inputF (k := ke) (B := 1312) (G := Place.All.slotOf) (C := PlaceCells.startOf Place.All.cellsAt) hostFacts2)
  obtain ⟨S, n, W, ra, k, ka, kn, ks, kf, kg, kc, h⟩ := entry_of hI I hke hR (Nat.le_refl _) rfl (by omega)
  exact ⟨_, _, Sw, S, n, _, _, W, _, _, _, _, ra, ke, k, ka, kn, ks, kf, kg, kc, h, (ColdCall.firstF hostFacts2 hX).once (poolLabel, 8) (by decide +kernel)⟩

/-- **At a later call** the list holds, with no premise: the pool has two threads. -/
theorem prove_entry_warm : ∃ rt S0 Sw S n σ0 o W R buf cap init ra ke k ka kn ks kf kg kc,
    ProveEntry rt S0 Sw S n σ0 tbP (tbP + addrOf workerIdDtpoffLabel) o wInput W R buf cap init ra ke k ka kn ks kf kg kc ∧ ¬ PoolUninit init.dmem ∧ TopologyAt 2 init.dmem := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨_, _, B, Sw, -, hB, hSw, -, hR, -⟩ := cold_holds (Sl := 0) (lib := 0) (by decide) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  obtain rfl : B = 1312 := hB
  obtain ⟨ke, hke⟩ := prove2
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨-, hTop, hU, -, -, -, hIn, -, hI, -⟩ := LaterCall.premisesL hostFacts2 threads2 hX hke
  let b : ProverX64V3Clmul.Shim.Ctx := { LaterCall.bL ke Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) with rt := wrt 1312 }
  have hI' : LegalCall b wInput _ tbP _ _ _ none := { hI with hyp := { hI.hyp with rt := hI.hyp.rt } }
  have I' : ProveInput b wInput _ := { inMem hIn with rt := hIn.rt }
  obtain ⟨S, n, W, ra, k, ka, kn, ks, kf, kg, kc, h⟩ := entry_of hI' I' hke hR (Nat.le_refl _) rfl (by omega)
  exact ⟨_, _, Sw, S, n, _, _, W, _, _, _, _, ra, ke, k, ka, kn, ks, kf, kg, kc, h, hU, hTop⟩

end

#guard_axioms warmPre_of_legal
#guard_axioms prove_entry_cold
#guard_axioms prove_entry_warm

end ProverEnd
