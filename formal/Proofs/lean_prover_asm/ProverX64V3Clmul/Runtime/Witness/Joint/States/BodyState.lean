import ProverX64V3Clmul.Runtime.Witness.Joint.States.CommitFacts
import ProverX64V3Clmul.Runtime.Witness.Joint.States.Kit
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverX64V3Clmul.Shim.StartK.Contract
import ProverAsm.Heavy

/-!
# A state inside `prove_execution`, with two threads

What each example state at a cut of `prove_execution` shares:

- The process is that of `Grown.lean`: an earlier call has set up the pool and built `gpow`'s tables. The call `mxC` starts in that state (`dxC`), with the caller's `Program` in memory.
- `Proc … sizes own es`: the process at the cut. It has in addition the heap blocks `own`, of the sizes `sizes` in the order of their allocation, and the bytes `es`, each region in the body's frame, in the word below it (a
  callee's return address) or in a held block.
- `Proc.kept`: all clauses of `ExecKept` hold at each machine with this memory and RSP.

The entry `mxC` is the same process with no new block, so `ExecKept` is a real step: each held block was the runtime's at the entry.
-/

namespace ProverAsm.Witness.BodyState

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Layout
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.CommitTwo ProverAsm.Witness.BusTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve
open ProverAsm.Witness.Commit (Ent w LayOk)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.ColdFill ProverAsm.Witness.Grown
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.WriterStart (image_where ownK)
open ProverAsm.Witness.LayoutHeap (toB)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted blocksAt)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.BusInputs
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000
/-! ## The machines -/

theorem rg {q : BitVec 64} (A n : Nat) (h : A + n ≤ 2 ^ 64) (h0 : A < 2 ^ 64) : InRange (BitVec.ofNat 64 A) n q ↔ A ≤ q.toNat ∧ q.toNat < A + n := by
  have e : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h0
  have : InRange (BitVec.ofNat 64 A) n q ↔ (BitVec.ofNat 64 A).toNat ≤ q.toNat ∧ q.toNat < (BitVec.ofNat 64 A).toNat + n := NativeRustcX64.Sym.inRange_iff (by rw [e]; exact h)
  rwa [e] at this

/-- The bytes of the stack below RSP. -/
abbrev sC : Nat := 0x200000

/-- **The call**: its stack, and the addresses of the result, of the program, of the execution and of the blocks. -/
def mxC (d : DataMem) : MachineData := { regs := { rsp := 0x3FF008, rdi := 0x102000, rsi := 0x100000, rdx := 0x103000, rcx := 0x104000 }, dmem := d }

/-- A machine at the cut. -/
def mB (r : Reg64s) (d : DataMem) : MachineData := { regs := r, dmem := d }

/-- The machine for which `Grown.lean` says what a byte is: its stack is elsewhere. -/
def mgC (d : DataMem) : MachineData := { regs := { rsp := 0x800008 }, dmem := d }

theorem rspM (d : DataMem) : rspOf (mxC d) = 0x3FF008#64 := rfl

/-- The lowest address of the stack. -/
theorem lowM (d : DataMem) : rspOf (mxC d) - BitVec.ofNat 64 sC = BitVec.ofNat 64 0x1FF008 := by rw [rspM]; decide

theorem xf_eq (d : DataMem) (o : Nat) : xf (mxC d) o = fA o := by
  unfold fA xf
  rw [BitVec.ofNat_add, rspM, show (0x3FF008#64 - 2936#64 : BitVec 64) = BitVec.ofNat 64 0x3FE490 by decide]

theorem stk {d : DataMem} {q : BitVec 64} (h : scratchRet (mxC d) sC q) : 0x1FF008 ≤ q.toNat ∧ q.toNat < 0x3FF010 := by
  unfold scratchRet at h
  rw [lowM] at h
  exact ProverAsm.Runtime.LibcWitness.rgN (A := 0x1FF008) (n := 0x200008) h (by decide)

theorem scr_iff {d : DataMem} {q : BitVec 64} : scratch (mxC d) sC q ↔ 0x1FF008 ≤ q.toNat ∧ q.toNat < 0x3FF008 := by
  unfold scratch
  rw [lowM]
  exact rg 0x1FF008 0x200000 (by decide) (by decide)

/-! ## The blocks -/

theorem nodup_of {l : List (BitVec 64 × Nat)} (h : LayOk l) (h0 : ∀ b ∈ l, 0 < b.2) : l.Nodup :=
  h.2.imp_of_mem fun {a b} ha _ hab e ↦ by subst e; have := h0 a ha; omega


/-! ## The state of the process -/

section
variable [Host] [End] {R : Reg64s} {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {sizes : List Nat} {own : List (BitVec 64 × Nat)} {es : List Ent}

/-- The entry's memory: that of a later call, with the caller's `Program`. -/
noncomputable def dxC (G C : Label → Nat) (W : Witness) : DataMem := mem (dT G C) (progE W)

/-- The memory at the cut. -/
def dmB (d : DataMem) (W : Witness) (es : List Ent) : DataMem := mem d (progE W ++ es)

/-- **The blocks and the bytes of a cut's state**: the sizes of the blocks, the blocks, and the bytes written since the entry. -/
structure Parts (W : Witness) (sizes : List Nat) (own : List (BitVec 64 × Nat)) (es : List Ent) : Prop where
  honest : Honest W
  args : Grown.Args sizes (progE W ++ es)
  blocks : ∀ b, b ∈ blocksAt 0x10100750 sizes ↔ b ∈ own
  lay : LayOk own
  at' : ∀ r ∈ own, 0x10100760 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x1c000000
  pos : ∀ r ∈ own, 0 < r.2
  rest : ∀ e ∈ es, (0x3FE480 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x3FF008) ∨ (e.1, e.2.1) ∈ own
  saved : ∀ o ∈ [2888, 2896, 2904, 2912, 2920, 2928], ((fA o, 8, w 0) : Ent) ∈ es

/-- **What the process is**: after an earlier call, with the blocks handed out (`heap`). -/
structure Proc (G C : Label → Nat) (σ : RtState) (d : DataMem) (W : Witness) (sizes : List Nat) (own : List (BitVec 64 × Nat)) (es : List Ent) : Prop where
  hF : HostFacts G C
  hT : ThreadFacts C
  parts : Parts W sizes own es
  heap : Heap G C σ d sizes

variable (P : Proc G C σ d W sizes own es)
include P

theorem Proc.now : Grown.At G C 0x400000 σ d sizes (progE W ++ es) (mgC (dmB d W es)) := ⟨P.hF, P.hT, P.parts.args, P.heap, rfl, rfl, Nat.le_refl _⟩

theorem Proc.args0 : Grown.Args [] (progE W) where
  pos _ h := absurd h List.not_mem_nil
  room := by decide
  len e he := P.parts.args.len e (List.mem_append_left _ he)
  lay := by show LayOk [(0x100088#64, 16), (0x101000#64, 256)]; decide
  place e he := .inl (by
    have : (e.1, e.2.1) ∈ [(0x100088#64, 16), (0x101000#64, 256)] := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
    exact (show ∀ r ∈ [(0x100088#64, 16), (0x101000#64, 256)], 0x100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x400000 by decide) _ this)

/-- The entry is such a state, with no new block. -/
theorem Proc.entry : Grown.At G C 0x400000 σL (dT G C) [] (progE W) (mgC (dxC G C W)) := by
  obtain ⟨-, h2, h3⟩ := rtT (B := 0) P.hF
  exact ⟨P.hF, P.hT, P.args0, ⟨WarmState.heapT P.hF, h2, h3, fun b ↦ ⟨.inr, fun h ↦ h.elim (fun h ↦ absurd h List.not_mem_nil) id⟩, fun _ h ↦ h, fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl, fun _ h ↦ h, fun _ _ ↦ rfl,
    ⟨rfl, rfl⟩⟩, rfl, rfl, Nat.le_refl _⟩

theorem Proc.holds {e : Ent} (he : e ∈ es) : HoldsAt (dmB d W es) e.1 e.2.2 := P.now.holds (List.mem_append_right _ he)

theorem Proc.some {p : BitVec 64} (h : p.toNat < 0x40001000) : ((dmB d W es).get? p).isSome := P.now.some h

theorem Proc.mapped {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 0x40001000) : Mapped (dmB d W es) a n := fun i hi ↦ P.some (by
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := a) hi)
  omega)

theorem Proc.ownAt {p : BitVec 64} (h : (held σ).own p) : (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000) ∨ 2 ^ 62 ≤ p.toNat := P.now.ownAt h

/-- A byte of a held block was the runtime's. -/
theorem Proc.blk {p : BitVec 64} (h : InRegions own p) : (σL.own p ∧ ¬ (held σ).own p) ∧ 0x10100760 ≤ p.toNat ∧ p.toNat < 0x1c000000 := by
  obtain ⟨b, hb, h⟩ := h
  have h1 := P.parts.at' _ hb
  have h2 := (NativeRustcX64.Sym.inRange_iff (by omega)).1 h
  exact ⟨P.now.block_own ((P.parts.blocks _).2 hb) h, by omega, by omega⟩

theorem Proc.live {b : BitVec 64 × Nat} : b ∈ (held σ).live ↔ b ∈ own ∨ b ∈ σL.live := by
  rw [← P.parts.blocks b]
  exact P.heap.live b

/-- **Off the frame and the runtime's bytes the memory is the entry's.** -/
theorem Proc.same {p : BitVec 64} (h1 : p.toNat < 0x3FE480 ∨ 0x3FF008 ≤ p.toNat) (h2 : ¬ σL.own p) : (dmB d W es).get? p = (dxC G C W).get? p := by
  have A := P.now
  have B := P.entry
  by_cases hp : ∃ e ∈ progE W, InRange e.1 e.2.1 p
  · obtain ⟨e, he, hp⟩ := hp
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
    have hi : i < e.2.2.length := by rw [P.args0.len e he]; exact hi
    exact (A.holds (List.mem_append_left _ he) i hi).trans (B.holds he i hi).symm
  · have hp : ∀ e ∈ progE W, ¬ InRange e.1 e.2.1 p := fun e he h ↦ hp ⟨e, he, h⟩
    refine ((mem_out A.args fun e he hx ↦ ?_).trans (A.heap.same p h2)).trans (mem_out B.args hp).symm
    rcases List.mem_append.1 he with he | he
    · exact hp e he hx
    · rcases P.parts.rest e he with h | h
      · have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hx
        omega
      · exact h2 (P.blk ⟨_, h, hx⟩).1.1

/-! ## What the clauses need of a byte -/

/-- A byte of the caller's frames or of a held block is off all that the process shares. -/
theorem Proc.ok {p : BitVec 64} (h : (0x100000 ≤ p.toNat ∧ p.toNat < 0x400000) ∨ InRegions own p) :
    Ok C 0x400000 σ (mgC (dmB d W es)) p ∧ p ≠ tbP + addrOf inTaskDtpoffLabel ∧ ¬ LateMem (held σ) 2 (scW C).tbs p ∧ (∀ i < 2, ¬ TlsByte (scW C) i p) ∧ ¬ FixedByte p := by
  have A := P.now
  have o : Ok C 0x400000 σ (mgC (dmB d W es)) p := by
    rcases h with h | ⟨b, hb, h⟩
    · exact A.arg_ok (r := (0x100000#64, 0x300000)) ⟨by decide, .inl (by decide)⟩ ((rg 0x100000 0x300000 (by decide) (by decide)).2 (by omega))
    · exact A.arg_ok (r := b) ⟨P.parts.pos _ hb, .inr ((P.parts.blocks _).2 hb)⟩ h
  have hn : (0x100000 ≤ p.toNat ∧ p.toNat < 0x400000) ∨ (0x10100760 ≤ p.toNat ∧ p.toNat < 0x1c000000) := h.imp id fun h ↦ (P.blk h).2
  refine ⟨o, fun e ↦ ?_, fun hx ↦ o.work (.inr ?_), fun i hi hx ↦ by have := WarmState.tls_at P.hT hi hx; omega, fun ⟨r, hr, hx⟩ ↦ by have := image_where P.hF (List.mem_append_left _ hr) hx; omega⟩
  · have := ProverAsm.Witness.WriterStart.task_at P.hF ProverAsm.Witness.WriterStart.task_self
    rw [← e] at this
    omega
  · rcases hx with hx | ⟨i, h0, hi, hx⟩
    · exact .inr ⟨Nat.le_refl _, hx⟩
    · exact .inl ⟨i, hi, .inr hx⟩

/-! ## `gpow`'s tables -/

theorem Proc.gpt {i : Nat} (hi : i < 56) : (dmB d W es).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (dT G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
  have := static_low P.hF two_statics.2.1 (ProverAsm.Runtime.inRange_add hi)
  dsimp only at this
  exact P.now.same (.inr ⟨by omega, WarmState.free_own (by omega)⟩)

theorem Proc.pows : gPowBlocks (dmB d W es) = ProverAsm.Witness.LaterCall.bufs := (gPowBlocks_same fun _ hi ↦ P.gpt hi).trans (blocksT P.hF)

theorem Proc.tables : GPowTablesAt (held σ) (dmB d W es) ∧ TablesBuilt (dmB d W es) := by
  have h := gPowTables_same (tablesT P.hF).1 (fun _ hi ↦ P.gpt hi) fun p hp ↦ by
    rw [blocksT P.hF] at hp
    have := ProverAsm.Witness.LaterCall.bufs_at hp
    exact P.now.same (.inr ⟨by omega, WarmState.bufs_own P.hF hp⟩)
  refine ⟨⟨fun i hi ho ↦ ?_, ProverX64V3Clmul.Shim.StartK.GPowTablesMem.mono h.2 fun b hb ↦ P.live.2 (.inr hb)⟩, (wordOf_congr fun i hi ↦ ?_).trans (tablesT P.hF).2⟩
  · have := static_low P.hF two_statics.2.1 (ProverAsm.Runtime.inRange_add hi)
    dsimp only at this
    have := P.ownAt ho
    omega
  · rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact P.gpt (by omega)

/-- A byte of the tables, by address. -/
theorem Proc.pow_at {p : BitVec 64} (h : PowByte (dmB d W es) p) : (InRange (addrOf gPowTablesLabel) 56 p ∧ 0x1000000 ≤ p.toNat ∧ p.toNat < 0x5000000) ∨ (InRegions ProverAsm.Witness.LaterCall.bufs p ∧ 0x100004D0 ≤ p.toNat ∧ p.toNat < 0x101004E0) := by
  rcases h with h | h
  · exact .inl ⟨h, static_low P.hF two_statics.2.1 h⟩
  · rw [P.pows] at h
    exact .inr ⟨h, ProverAsm.Witness.LaterCall.bufs_at h⟩

/-- No thread writes the tables. -/
theorem Proc.pow_calm {p : BitVec 64} (h : PowByte (dmB d W es) p) : ¬ (DispatchReads pE wE 2 cellW (dmB d W es) p ∨ WorkerMem (held σ) wE 2 tbE (dmB d W es) p) := fun hx ↦ by
  have hb := P.now.back hx
  rcases P.pow_at h with ⟨h, h1⟩ | ⟨-, h1⟩
  · rcases work_at P.hF hb with h2 | ⟨i, hi, h2⟩ | ⟨s, hs, hne, h2⟩
    · omega
    · have := word_at P.hT hi h2
      omega
    · have a1 := WarmProve.static_rg P.hF two_statics.2.1 h
      have a2 := WarmProve.static_rg P.hF hs h2
      have a3 := (WarmProve.static_at P.hF hs).2.2.2
      by_cases hl : s.1 = gPowTablesLabel
      · refine hne (Prod.ext hl ?_)
        exact (show ∀ s ∈ proveImageAll.statics, s.1 = gPowTablesLabel → s.2 = 56 by decide +kernel) s hs hl
      · have := ProverAsm.Witness.ImageWindows.idxAddr_apart (L := ProverAsm.Witness.ImageWindows.proveLabels) (ProverAsm.Witness.ImageWindows.static_labels hs) (ProverAsm.Witness.ImageWindows.static_labels two_statics.2.1) hl
        dsimp only at a1 this
        omega
  · have := work_low P.hF P.hT hb
    omega

/-! ## What the cut keeps -/

theorem Proc.pool {p : BitVec 64} (h : PoolMem pE wE 2 (dmB d W es) p) : PoolMem pE wE 2 (dxC G C W) p :=
  (ProverX64V3Clmul.Runtime.poolMem_congr_of (fun _ p hp ↦ (P.now.arr p hp).trans (P.entry.arr p hp).symm) p).1 h

theorem Proc.late {p : BitVec 64} (h : LateMem (held σ) 2 (scW C).tbs p) : LateMem (held σL) 2 (scW C).tbs p := by
  unfold LateMem StartMem at h ⊢
  rwa [show (held σ).thr = (held σL).thr from P.heap.threads.2] at h

/-- **The frame.** -/
theorem Proc.frame : FrameKept sC (mxC (dxC G C W)) (held σ) (mB R (dmB d W es)) where
  rule := by rw [rspM]; decide
  stack := by
    refine ⟨show sC ≤ (0x3FF008#64 : BitVec 64).toNat by decide, show (0x3FF008#64 : BitVec 64).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩
    show Mapped (dmB d W es) (rspOf (mxC (dxC G C W)) - BitVec.ofNat 64 sC) (sC + 8)
    rw [lowM]
    exact P.mapped (by decide)
  low := by rw [rspM]; decide
  own p hp ho := by have := stk hp; have := P.ownAt ho; omega
  live b hb := by
    have hm : NoWrap b.1 b.2 ∧ ∀ i < b.2, ¬ (b.1 + BitVec.ofNat 64 i).toNat < 0x10000000 := by
      refine ⟨(P.now.live.2.2 b hb).2.1, fun i hi hx ↦ ?_⟩
      rcases P.live.1 hb with h | h
      · have := (P.blk ⟨b, h, ProverAsm.Runtime.inRange_add hi⟩).2
        omega
      · have := ProverAsm.Witness.WriterStart.live_at h (ProverAsm.Runtime.inRange_add hi)
        omega
    have h0 : 0 < b.2 := (P.now.live.2.2 b hb).2.2.2.2.1
    have := hm.2 0 h0
    rw [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _] at this
    refine ⟨hm.1, .inr ?_⟩
    rw [lowM, show (BitVec.ofNat 64 0x1FF008).toNat = 0x1FF008 from rfl]
    show 0x1FF008 + 0x200008 ≤ _
    omega
  got l hl i hi hx := by
    have := stk hx
    obtain ⟨e, -, h1⟩ := P.hF.slot l (List.mem_append_right _ hl)
    rw [e, ProverAsm.Witness.EntryLoaded.nat_add (by omega)] at this
    omega

/-- A byte of the image, by address. -/
theorem Proc.img {p : BitVec 64} (h : InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tbP) p) :
    p.toNat < 4744 ∨ (0x1000000 ≤ p.toNat ∧ p.toNat < 0x5000000) ∨ (0x30000000 ≤ p.toNat ∧ p.toNat < 0x300000A0) :=
  have ⟨_, hr, h⟩ := h
  WarmState.img_at P.hF hr h

/-- **The image.** -/
theorem Proc.image : ImageKept (mxC (dxC G C W)) tbP cellW (held σ) 2 pE wE (scW C) (mB R (dmB d W es)) where
  same p := fun ⟨r, hr, hp⟩ ↦ by
    have := image_where P.hF (List.mem_append_left _ hr) hp
    exact P.same (by omega) (WarmState.free_own (by omega))
  off p hp := by
    have h := P.img hp
    refine ⟨P.some (by omega), fun ho ↦ by have := P.ownAt ho; omega, fun b hb hx ↦ ?_⟩
    rcases P.live.1 hb with hb | hb
    · have := (P.blk ⟨b, hb, hx⟩).2
      omega
    · have := ProverAsm.Witness.WriterStart.live_at hb hx
      omega
  threads i hi p hp := fun ⟨r, hr, hx⟩ ↦ by
    have := image_where P.hF (List.mem_append_left _ hr) hx
    have := WarmState.tls_at P.hT hi hp
    omega
  places _ := (WarmProve.pool_places (G := G) P.hF P.hT).of_mem ⟨P.heap.threads.1.trans rfl, P.heap.threads.2.trans rfl⟩ fun p hp ↦
    (ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ p hp ↦ by
      have h := ProverAsm.Runtime.LibcWitness.rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hp (by decide)) (by decide)
      exact ((P.now.arr p hp).trans (dT_heap (by omega))).trans (ProverAsm.Witness.LaterCall.dL_high P.hF (by omega) (by omega))) p).mp hp

/-- **The call's own memory is apart from what it shares.** -/
theorem Proc.apart : ApartKept sC (mxC (dxC G C W)) (held σ) 2 pE wE tbP cellW (scW C) own (mB R (dmB d W es)) where
  mine p hp := by
    have hp : (0x100000 ≤ p.toNat ∧ p.toNat < 0x400000) ∨ InRegions own p := hp.imp_left fun h ↦ by have := stk h; omega
    have hn : (0x100000 ≤ p.toNat ∧ p.toNat < 0x400000) ∨ (0x10100760 ≤ p.toNat ∧ p.toNat < 0x1c000000) := hp.imp id fun h ↦ (P.blk h).2
    obtain ⟨h1, h2, h3, h4, h5⟩ := P.ok hp
    exact ⟨fun h ↦ h1.work (.inl h), fun h ↦ h1.work (.inr h), h4, h2, fun _ h ↦ h5 (WarmProve.ro_fixed h), fun h ↦ by rcases P.pow_at h with h | h <;> omega⟩
  powers p hp := by
    have h := P.pow_at hp
    have hc := P.pow_calm hp
    refine ⟨P.some (by omega), fun ho ↦ ?_, fun hx ↦ by have := regs_low P.hT hx; omega, fun hx ↦ hc (.inl (.inl hx)), fun _ hx ↦ hc (.inr ?_), fun e ↦ ?_⟩
    · rcases h with h | h
      · have := P.ownAt ho
        omega
      · rcases ho with ho | ho
        · exact WarmState.bufs_own P.hF h.1 (P.heap.own p ho)
        · have := ho.1
          omega
    · rcases hx with hx | ⟨i, h0, hi, hx⟩
      · exact .inr ⟨Nat.le_refl _, hx⟩
      · exact .inl ⟨i, hi, .inr hx⟩
    · have := ProverAsm.Witness.WriterStart.task_at P.hF ProverAsm.Witness.WriterStart.task_self
      rw [← e] at this
      omega

omit [Host] [End] P in
/-- A byte of the image is none of the runtime's at the entry, in no live block and in no object of the call. -/
theorem off_run {q : BitVec 64} (h : q.toNat < 4744 ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x40000000)) : OffRun (held σL) sC 0 (fun _ ↦ False) 0 0 (mxC d) q := by
  refine ⟨fun ho ↦ ho.elim (fun ho ↦ by have := ownK ho; omega) fun ho ↦ by have := ho.1; omega, fun b hb hx ↦ by have := ProverAsm.Witness.WriterStart.live_at hb hx; omega, ?_⟩
  rintro (hx | hx | hx | hx)
  · exact hx
  · have hx : InRange (BitVec.ofNat 64 0x100000) 32 q := hx
    have := ProverAsm.Runtime.LibcWitness.rgN hx (by decide)
    omega
  · exact absurd hx (Nat.not_lt_zero _)
  · have := stk hx
    omega

/-- **The linked file's image at the entry.** -/
theorem Proc.callImage : CallImage proveImageAll (held σL) tbP (C scratchDtpoffLabel) sC 0 (fun _ ↦ False) 0 0 (mxC (dxC G C W)) where
  link := link_ok P.hF
  file := P.entry.file
  loader := (loaded P.hF).loader.of_same fun _ hr _ hq ↦ (P.entry.fixSame hr hq).trans ((dT_fixed P.hF hr hq).trans (dC_fixed P.hF hr hq))
  held := {
    held := fun r hr ↦ ⟨fun i hi ↦ P.entry.some (by have := image_where P.hF hr (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦ off_run (by have := image_where P.hF hr hq; omega)⟩
    cells := fun r hr ↦ by
      obtain ⟨A, e, h1, h2⟩ := cell_at P.hF hr
      have key : ∀ q, InRange r.1 r.2 q → 0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0 := fun q hq ↦ by
        rw [e] at hq
        have := ProverAsm.Runtime.LibcWitness.rgN hq (by omega)
        omega
      exact ⟨fun i hi ↦ P.entry.some (by have := key _ (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦ off_run (by have := key q hq; omega)⟩
    cellsNoWrap := (EntryProve.held_apart P.hF).cellsNoWrap
    cellsGot := (EntryProve.held_apart P.hF).cellsGot
    cellsOff := (EntryProve.held_apart P.hF).cellsOff
    cellsApart := (EntryProve.held_apart P.hF).cellsApart }

omit [Host] [End] P in
/-- Each byte that the code may change is one of `ExecWrites`. -/
theorem lines_none {i : Nat} {p : BitVec 64} : ¬ InRange (lineBlock ((scW C).lines i)).1 (lineBlock ((scW C).lines i)).2 p := WarmProve.no_line (i := i)

/-- **What the cut keeps of the call.** -/
theorem Proc.kept {δ : Nat} (hR : R.rsp.toBitVec = fA 0 - BitVec.ofNat 64 δ) : ExecKept ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (held σ) 2 pE wE (scW C) own δ (mB R (dmB d W es)) where
  rsp := by rw [xf_eq]; exact hR
  df := rfl
  saved r hr := by
    rw [xf_eq]
    have h : ∀ r ∈ [(Reg64.rbx, 2888), (.r12, 2896), (.r13, 2904), (.r14, 2912), (.r15, 2920), (.rbp, 2928)], r.2 ∈ [2888, 2896, 2904, 2912, 2920, 2928] := by decide
    have h' : (reg (mxC (dxC G C W)) r.1).toNat = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [h']
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Witness.Commit.usizeAt_of (P.holds (P.parts.saved _ (h r hr))) (by decide))
  ret := ProverX64V3Clmul.Runtime.retOf_congr rfl fun i hi ↦ by
    have := (rg 0x3FF008 8 (by decide) (by decide)).1 (ProverAsm.Runtime.inRange_add hi)
    show (dmB d W es).get? (BitVec.ofNat 64 0x3FF008 + _) = (dxC G C W).get? (BitVec.ofNat 64 0x3FF008 + _)
    exact P.same (.inr this.1) (WarmState.free_own (.inl (by omega)))
  rt := have h := P.now.rt; ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  live b hb _ _ _ := P.live.2 (.inr hb)
  ready := P.now.ready
  tbs := ⟨WarmProve.tb_eq.symm, rfl⟩
  samePool _ := ⟨rfl, rfl, rfl, rfl⟩
  count _ h := nomatch h
  inTask := by rw [WarmProve.tb_eq]; exact P.now.inTask
  tables := P.tables
  hole p hp _ := P.now.hole p hp
  mem p hp := by
    have h1 : ¬ scratch (mxC (dxC G C W)) sC p := fun h ↦ hp (.inl h)
    rw [scr_iff] at h1
    exact P.same (by omega) fun h ↦ hp (.inr (.inl (.inl h)))
  source p hp := by
    have unm : (dmB d W es).get? p |>.isNone → ((dxC G C W).get? p).isNone := fun h ↦ by
      rcases Nat.lt_or_ge p.toNat 0x40001000 with h1 | h1
      · have := P.some h1
        rw [Option.isNone_iff_eq_none.1 h] at this
        cases this
      · rwa [P.same (.inr (by omega)) (WarmState.free_own (.inr (.inl (by omega))))] at h
    rcases hp with (h | h | ⟨i, -, h⟩) | (h | ⟨-, h⟩) | ⟨i, hi, h⟩ | h
    · exact .inr (.inl (h.imp (P.heap.own p) id))
    · exact .inr (.inr (.inl (unm h)))
    · exact absurd h lines_none
    · exact .inr (.inr (.inr (.inl (.inr (.inr (.inl (P.pool h)))))))
    · exact .inr (.inr (.inr (.inl (late_returnW (Nat.le_refl 2) (P.late h)))))
    · exact .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩)))))))
    · exact .inr (.inl (.inl (P.blk h).1.1))
  taken b hb hl h0 := by
    refine hb.elim (fun hb ↦ ?_) .inr
    have h1 := (P.blk ⟨b, hb, inRange_self h0⟩).1.1
    exact absurd (by rwa [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _]) ((rtT (B := 0) P.hF).2.1.1 b hl 0 h0)
  offLines b hb hx := by
    obtain ⟨i, -, e⟩ := List.mem_map.1 hx
    exact lines_none (C := C) (i := i) (p := b.1) (by rw [e]; exact inRange_self (P.parts.pos _ hb))
  frame := P.frame
  image := P.image
  result := by
    have hr : reg (mxC (dxC G C W)) .rdi = BitVec.ofNat 64 0x102000 := rfl
    have hn : ∀ {p : BitVec 64}, InRange (reg (mxC (dxC G C W)) .rdi) 296 p → 0x102000 ≤ p.toNat ∧ p.toNat < 0x102128 := fun h ↦ ProverAsm.Runtime.LibcWitness.rgN (A := 0x102000) (n := 296) h (by decide)
    refine ⟨by rw [hr]; unfold NoWrap; decide, fun l hl i hi hx ↦ ?_, fun p hp ↦ ?_⟩
    · have h1 := hn hx
      obtain ⟨e, -, h2⟩ := P.hF.slot l (List.mem_append_right _ hl)
      rw [e, ProverAsm.Witness.EntryLoaded.nat_add (by omega)] at h1
      omega
    · have h1 := hn hp
      obtain ⟨o, h2, h3, h4, h5⟩ := P.ok (p := p) (.inl (by omega))
      refine ⟨o.mapped, fun h ↦ by have := stk h; omega, o.own, fun b hb hx ↦ ?_, o.regs, fun h ↦ by have := P.img h; omega, fun h ↦ o.work (.inl h), fun h ↦ o.work (.inr h), h2⟩
      rcases P.live.1 hb with hb | hb
      · have := (P.blk ⟨b, hb, hx⟩).2
        omega
      · have := ProverAsm.Witness.WriterStart.live_at hb hx
        omega
  apart := P.apart
  own := ⟨fun b hb ↦ P.live.2 (.inl hb), P.parts.lay.2.imp fun h ↦ h, fun b hb ↦ (P.frame (R := R)).live b (P.live.2 (.inl hb))⟩
end

#guard_axioms Proc.kept

end ProverAsm.Witness.BodyState
