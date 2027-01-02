import ProverX64V3Clmul.Runtime.Witness.Joint.States.CommitFacts
import ProverX64V3Clmul.Runtime.Witness.Joint.States.Kit
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverX64V3Clmul.Shim.StartK.Contract
import ProverAsm.Heavy

/-!
# `prove_execution` at the end of the commitment, with two threads

**`commit_returned_two`**: all clauses of `CommitReturned` (`Shim/ProveJoin/BusInputs/Start.lean`) hold together at one state, with a ready pool of two threads whose second worker is there.

- The process is that of `Grown.lean`: an earlier call has set up the pool and built `gpow`'s tables. The call `mxC` starts in that state. The state at directive 3748 has in addition the heap blocks `ownC` and the bytes of `CommitBytes.lean`.
- The input is that of `SmallInput.lean`, a run of one step. The witness, its commitment, the out-of-domain claim and the transcript are the specification's.
- The library is `holeLib`, which is code on the host `host2`, with the prover's functions placed.

**What it does not show**: that a run of the prover comes to this state. The state is built.
-/

namespace ProverAsm.Witness.CommitTwo

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Layout
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BusTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve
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

/-- The body at the cut. -/
def mdC (d : DataMem) : MachineData := { regs := { rsp := 0x3FE490 }, dmem := d }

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

theorem own_pos {b : BitVec 64 × Nat} (hb : b ∈ ownC) : 0 < b.2 := by
  rcases List.mem_append.1 hb with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact chain_at.2.2 c.2.1 (List.mem_map_of_mem (f := fun b : ProverAsm.Witness.LayoutHeap.Blk ↦ b.2.1) hc)
  · exact (show ∀ b ∈ regsR, 0 < b.2 by decide +kernel) b h

theorem nodup_of {l : List (BitVec 64 × Nat)} (h : LayOk l) (h0 : ∀ b ∈ l, 0 < b.2) : l.Nodup :=
  h.2.imp_of_mem fun {a b} ha _ hab e ↦ by subst e; have := h0 a ha; omega

/-- The blocks that the opening takes. -/
def takP : List (BitVec 64 × Nat) := [(aProof, 248), (aEv, 528), (aTb, 67584), (aNodes, 131040), (aCw, 917504), (aQ, 409600), (aZ, 384)]

theorem filter_own : (ownC.filter fun c ↦ c.1 = aQ ∨ c.1 = aZ) = [(aQ, 409600), (aZ, 384)] := by
  unfold ownC
  rw [List.filter_append, List.filter_eq_nil_iff.2 fun r hr ↦ ?_]
  · decide +kernel
  · have h := toB_at hr
    have h1 : aQ.toNat = 0x1010e2e0 := rfl
    have h2 : aZ.toNat = 0x10282d20 := rfl
    have h0 := own_pos (List.mem_append_left _ hr)
    simp only [decide_eq_true_eq]
    rintro (e | e) <;> rw [e] at h <;> omega

theorem cols_ok : colsB.Nodup ∧ takP.Nodup ∧ (∀ c ∈ colsB, c ∈ regsR ∧ 0x1010e2d0 ≤ c.1.toNat ∧ c ∉ takP) ∧ ∀ c ∈ takP, c ∈ regsR ∧ 0x1010e2d0 ≤ c.1.toNat := by decide +kernel

/-! ## The state of the process -/

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K}

/-- The entry's memory: that of a later call, with the caller's `Program`. -/
noncomputable def dxC (G C : Label → Nat) (W : Witness) : DataMem := mem (dT G C) (progE W)

/-- The memory at the cut. -/
def dmC (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) : DataMem := mem d (esC W z ps sp q)

/-- **What the process is**: after an earlier call, with the blocks handed out (`heap`), on the values `V`. -/
structure Proc (G C : Label → Nat) (σ : RtState) (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) : Prop where
  hF : HostFacts G C
  hT : ThreadFacts C
  vals : Vals W z ps sp q
  heap : Heap G C σ d sizesC

variable (P : Proc G C σ d W z ps sp q)
include P

theorem Proc.now : Grown.At G C 0x400000 σ d sizesC (esC W z ps sp q) (mgC (dmC d W z ps sp q)) := ⟨P.hF, P.hT, argsC P.vals, P.heap, rfl, rfl, Nat.le_refl _⟩

theorem Proc.args0 : Grown.Args [] (progE W) where
  pos _ h := absurd h List.not_mem_nil
  room := by decide
  len e he := es_len P.vals e (List.mem_append_left _ he)
  lay := by show LayOk [(0x100088#64, 16), (0x101000#64, 256)]; decide
  place e he := .inl (by
    have : (e.1, e.2.1) ∈ [(0x100088#64, 16), (0x101000#64, 256)] := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
    exact (show ∀ r ∈ [(0x100088#64, 16), (0x101000#64, 256)], 0x100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x400000 by decide) _ this)

/-- The entry is such a state, with no new block. -/
theorem Proc.entry : Grown.At G C 0x400000 σL (dT G C) [] (progE W) (mgC (dxC G C W)) := by
  obtain ⟨-, h2, h3⟩ := rtT (B := 0) P.hF
  exact ⟨P.hF, P.hT, P.args0, ⟨WarmState.heapT P.hF, h2, h3, fun b ↦ ⟨.inr, fun h ↦ h.elim (fun h ↦ absurd h List.not_mem_nil) id⟩, fun _ h ↦ h, fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl, fun _ h ↦ h, fun _ _ ↦ rfl,
    ⟨rfl, rfl⟩⟩, rfl, rfl, Nat.le_refl _⟩

theorem Proc.inMem : InMem (dmC d W z ps sp q) W z ps sp q := fun _ he ↦ P.now.holds he

theorem Proc.some {p : BitVec 64} (h : p.toNat < 0x40001000) : ((dmC d W z ps sp q).get? p).isSome := P.now.some h

theorem Proc.mapped {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 0x40001000) : Mapped (dmC d W z ps sp q) a n := fun i hi ↦ P.some (by
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := a) hi)
  omega)

theorem Proc.ownAt {p : BitVec 64} (h : (held σ).own p) : (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000) ∨ 2 ^ 62 ≤ p.toNat := P.now.ownAt h

/-- A byte of a held block was the runtime's. -/
theorem Proc.blk {p : BitVec 64} (h : InRegions ownC p) : (σL.own p ∧ ¬ (held σ).own p) ∧ 0x10100760 ≤ p.toNat ∧ p.toNat < 0x12000000 := by
  obtain ⟨b, hb, h⟩ := h
  have h1 := own_at hb
  have h2 := (NativeRustcX64.Sym.inRange_iff (by omega)).1 h
  exact ⟨P.now.block_own (by rw [show blocksAt 0x10100750 sizesC = ownC from own_eq]; exact hb) h, by omega, by omega⟩

theorem Proc.live {b : BitVec 64 × Nat} : b ∈ (held σ).live ↔ b ∈ ownC ∨ b ∈ σL.live := by
  rw [← own_eq]
  exact P.heap.live b

omit [Host] [End] P in
/-- A byte written after the entry is of the frame or of a held block. -/
theorem rest_at {e : Ent} (he : e ∈ fw.map (fun p ↦ ((fA p.1, 8, w p.2) : Ent)) ++ ([(fA 960, 240, spB sp), (fA 1896, 208, (ProverAsm.Witness.LayoutHeap.layoutW hp0 L1).flatMap w), (fA 2392, 24, z.2.toBytes)] ++ heapE W z ps q)) :
    (0x3FE490 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x3FF008) ∨ (e.1, e.2.1) ∈ ownC := by
  have h : (e.1, e.2.1) ∈ (fw.map (fun p ↦ (fA p.1, 8)) ++ [(fA 960, 240), (fA 1896, 208), (fA 2392, 24)]) ++ ownC := by
    have := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
    unfold heapE at this
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil] at this
    rw [List.append_assoc]
    exact this
  refine (List.mem_append.1 h).imp (fun h ↦ ?_) id
  exact (show ∀ r ∈ fw.map (fun p ↦ (fA p.1, 8)) ++ [(fA 960, 240), (fA 1896, 208), (fA 2392, 24)], 0x3FE490 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FF008 by decide +kernel) _ h

/-- **Off the frame and the runtime's bytes the memory is the entry's.** -/
theorem Proc.same {p : BitVec 64} (h1 : p.toNat < 0x3FE490 ∨ 0x3FF008 ≤ p.toNat) (h2 : ¬ σL.own p) : (dmC d W z ps sp q).get? p = (dxC G C W).get? p := by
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
    · rcases rest_at he with h | h
      · have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hx
        omega
      · exact h2 (P.blk ⟨_, h, hx⟩).1.1

/-! ## What the clauses need of a byte -/

/-- A byte of the caller's frames or of a held block is off all that the process shares. -/
theorem Proc.ok {p : BitVec 64} (h : (0x100000 ≤ p.toNat ∧ p.toNat < 0x400000) ∨ InRegions ownC p) :
    Ok C 0x400000 σ (mgC (dmC d W z ps sp q)) p ∧ p ≠ tbP + addrOf inTaskDtpoffLabel ∧ ¬ LateMem (held σ) 2 (scW C).tbs p ∧ (∀ i < 2, ¬ TlsByte (scW C) i p) ∧ ¬ FixedByte p := by
  have A := P.now
  have o : Ok C 0x400000 σ (mgC (dmC d W z ps sp q)) p := by
    rcases h with h | ⟨b, hb, h⟩
    · exact A.arg_ok (r := (0x100000#64, 0x300000)) ⟨by decide, .inl (by decide)⟩ ((rg 0x100000 0x300000 (by decide) (by decide)).2 (by omega))
    · exact A.arg_ok (r := b) ⟨own_pos hb, .inr (by rw [show blocksAt 0x10100750 sizesC = ownC from own_eq]; exact hb)⟩ h
  have hn : (0x100000 ≤ p.toNat ∧ p.toNat < 0x400000) ∨ (0x10100760 ≤ p.toNat ∧ p.toNat < 0x12000000) := h.imp id fun h ↦ (P.blk h).2
  refine ⟨o, fun e ↦ ?_, fun hx ↦ o.work (.inr ?_), fun i hi hx ↦ by have := WarmState.tls_at P.hT hi hx; omega, fun ⟨r, hr, hx⟩ ↦ by have := image_where P.hF (List.mem_append_left _ hr) hx; omega⟩
  · have := ProverAsm.Witness.WriterStart.task_at P.hF ProverAsm.Witness.WriterStart.task_self
    rw [← e] at this
    omega
  · rcases hx with hx | ⟨i, h0, hi, hx⟩
    · exact .inr ⟨Nat.le_refl _, hx⟩
    · exact .inl ⟨i, hi, .inr hx⟩

/-! ## `gpow`'s tables -/

theorem Proc.gpt {i : Nat} (hi : i < 56) : (dmC d W z ps sp q).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (dT G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
  have := static_low P.hF two_statics.2.1 (ProverAsm.Runtime.inRange_add hi)
  dsimp only at this
  exact P.now.same (.inr ⟨by omega, WarmState.free_own (by omega)⟩)

theorem Proc.pows : gPowBlocks (dmC d W z ps sp q) = ProverAsm.Witness.LaterCall.bufs := (gPowBlocks_same fun _ hi ↦ P.gpt hi).trans (blocksT P.hF)

theorem Proc.tables : GPowTablesAt (held σ) (dmC d W z ps sp q) ∧ TablesBuilt (dmC d W z ps sp q) := by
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
theorem Proc.pow_at {p : BitVec 64} (h : PowByte (dmC d W z ps sp q) p) : (InRange (addrOf gPowTablesLabel) 56 p ∧ 0x1000000 ≤ p.toNat ∧ p.toNat < 0x5000000) ∨ (InRegions ProverAsm.Witness.LaterCall.bufs p ∧ 0x100004D0 ≤ p.toNat ∧ p.toNat < 0x101004E0) := by
  rcases h with h | h
  · exact .inl ⟨h, static_low P.hF two_statics.2.1 h⟩
  · rw [P.pows] at h
    exact .inr ⟨h, ProverAsm.Witness.LaterCall.bufs_at h⟩

/-- No thread writes the tables. -/
theorem Proc.pow_calm {p : BitVec 64} (h : PowByte (dmC d W z ps sp q) p) : ¬ (DispatchReads pE wE 2 cellW (dmC d W z ps sp q) p ∨ WorkerMem (held σ) wE 2 tbE (dmC d W z ps sp q) p) := fun hx ↦ by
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

theorem Proc.pool {p : BitVec 64} (h : PoolMem pE wE 2 (dmC d W z ps sp q) p) : PoolMem pE wE 2 (dxC G C W) p :=
  (ProverX64V3Clmul.Runtime.poolMem_congr_of (fun _ p hp ↦ (P.now.arr p hp).trans (P.entry.arr p hp).symm) p).1 h

theorem Proc.late {p : BitVec 64} (h : LateMem (held σ) 2 (scW C).tbs p) : LateMem (held σL) 2 (scW C).tbs p := by
  unfold LateMem StartMem at h ⊢
  rwa [show (held σ).thr = (held σL).thr from P.heap.threads.2] at h

/-- **The frame.** -/
theorem Proc.frame : FrameKept sC (mxC (dxC G C W)) (held σ) (mdC (dmC d W z ps sp q)) where
  rule := by rw [rspM]; decide
  stack := by
    refine ⟨show sC ≤ (0x3FF008#64 : BitVec 64).toNat by decide, show (0x3FF008#64 : BitVec 64).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩
    show Mapped (dmC d W z ps sp q) (rspOf (mxC (dxC G C W)) - BitVec.ofNat 64 sC) (sC + 8)
    rw [lowM]
    exact P.mapped (by decide)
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
theorem Proc.image : ImageKept (mxC (dxC G C W)) tbP cellW (held σ) 2 pE wE (scW C) (mdC (dmC d W z ps sp q)) where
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
theorem Proc.apart : ApartKept sC (mxC (dxC G C W)) (held σ) 2 pE wE tbP cellW (scW C) ownC (mdC (dmC d W z ps sp q)) where
  mine p hp := by
    have hp : (0x100000 ≤ p.toNat ∧ p.toNat < 0x400000) ∨ InRegions ownC p := hp.imp_left fun h ↦ by have := stk h; omega
    have hn : (0x100000 ≤ p.toNat ∧ p.toNat < 0x400000) ∨ (0x10100760 ≤ p.toNat ∧ p.toNat < 0x12000000) := hp.imp id fun h ↦ (P.blk h).2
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
/-- Each byte that the code may change is one of `ExecWrites`. -/
theorem lines_none {i : Nat} {p : BitVec 64} : ¬ InRange (lineBlock ((scW C).lines i)).1 (lineBlock ((scW C).lines i)).2 p := WarmProve.no_line (i := i)

/-- **What the cut keeps of the call.** -/
theorem Proc.kept : ExecKept ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (held σ) 2 pE wE (scW C) ownC 0 (mdC (dmC d W z ps sp q)) where
  rsp := by rw [xf_eq, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]; unfold fA; rfl
  df := rfl
  saved r hr := by
    rw [xf_eq]
    have h : ∀ r ∈ [(Reg64.rbx, 2888), (.r12, 2896), (.r13, 2904), (.r14, 2912), (.r15, 2920), (.rbp, 2928)], (r.2, 0) ∈ fw := by decide +kernel
    have h' : (reg (mxC (dxC G C W)) r.1).toNat = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [h']
    exact wordAt P.inMem (h r hr)
  ret := ProverX64V3Clmul.Runtime.retOf_congr rfl fun i hi ↦ by
    have := (rg 0x3FF008 8 (by decide) (by decide)).1 (ProverAsm.Runtime.inRange_add hi)
    show (dmC d W z ps sp q).get? (BitVec.ofNat 64 0x3FF008 + _) = (dxC G C W).get? (BitVec.ofNat 64 0x3FF008 + _)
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
    have unm : (dmC d W z ps sp q).get? p |>.isNone → ((dxC G C W).get? p).isNone := fun h ↦ by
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
    exact lines_none (C := C) (i := i) (p := b.1) (by rw [e]; exact inRange_self (own_pos hb))
  frame := P.frame
  image := P.image
  apart := P.apart
  own := ⟨fun b hb ↦ P.live.2 (.inl hb), own_lay.2.imp fun h ↦ h, fun b hb ↦ P.frame.live b (P.live.2 (.inl hb))⟩

/-! ## The commitment -/

theorem Proc.commitment : CommitmentKept ownC 2 sInput W z (mxC (dxC G C W)) aQ q ⟨aEv, aTb, aNodes⟩ aZ (mdC (dmC d W z ps sp q)) := by
  obtain ⟨hm, hl⟩ := mu_of P.vals.honest
  have H := P.inMem
  have t : ∀ b ∈ takP, b ∈ ownC := fun b hb ↦ List.mem_append_right _ (cols_ok.2.2.2 b hb).1
  unfold CommitmentKept
  rw [xf_eq, xf_eq, hm, hl]
  refine ⟨hm ▸ P.vals.cut, stack_at H P.vals, .inr ⟨(aQ, 409600), t _ (by simp [takP]), rfl, by rw [P.vals.len]⟩, committed_at H P.vals (P.mapped (by decide +kernel)),
    .inr ⟨(aZ, 384), t _ (by simp [takP]), rfl, by rw [P.vals.point]⟩, fun b hb ↦ ?_, backing_at H P.vals, P.vals.len⟩
  rw [show (mdC (dmC d W z ps sp q)).dmem = dmC d W z ps sp q from rfl, data_blocks H] at hb
  refine t b ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp [takP]

/-- The transcript's arguments. -/
abbrev psC (ps : ProverState) (sp : Sponge) : ProverAsm.Statement.Bus.X64.PsArgs := ⟨sp, ps.proof, [], ⟨⟨248, aProof⟩, ⟨0, 8⟩, []⟩⟩

theorem Proc.taken : takenLater ownC (psC ps sp).heap ⟨aEv, aTb, aNodes⟩ aQ aZ (mxC (dxC G C W)) (mdC (dmC d W z ps sp q)) = takP := by
  unfold takenLater
  rw [xf_eq, show (mdC (dmC d W z ps sp q)).dmem = dmC d W z ps sp q from rfl, data_blocks P.inMem, filter_own]
  rfl

/-- The blocks of the `Layout`, as its drop frees them. -/
abbrev layC (d : DataMem) : List (BitVec 64 × Nat) := ProverAsm.Contract.Bus.LayoutDrop.layoutBlocks L1 d (fA 1896)

theorem Proc.lay_mem {b : BitVec 64 × Nat} (h : b ∈ layC (dmC d W z ps sp q)) : b ∈ ownC ∧ b.1.toNat < 0x1010e2d0 := by
  have h := (lay_perm P.inMem).subset h
  have h1 := toB_at h
  have h2 := own_pos (List.mem_append_left regsR h)
  exact ⟨List.mem_append_left _ h, by omega⟩

/-! ## The state -/

/-- **All clauses of `CommitReturned` hold at the state.** -/
theorem Proc.returned (cd : Nat) : CommitReturned cd sInput ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) W z ps (held σ) 2 pE wE (scW C) ownC
    (psC ps sp) aQ q ⟨aEv, aTb, aNodes⟩ aZ colsB (layC (dmC d W z ps sp q)) L1 0x100000 0x101000 ⟨mdC (dmC d W z ps sp q), Host.addrOf (cd + commitEnd)⟩ := by
  have H := P.inMem
  have V := P.vals
  have hl := (rows_of V.honest)
  have t : ∀ b ∈ takP, b ∈ ownC := fun b hb ↦ List.mem_append_right _ (cols_ok.2.2.2 b hb).1
  have hk : W.rows.getD opKeccak 0 = 0 := by rw [hl]; rfl
  obtain ⟨l1, l2, l3, -⟩ := layoutMem V.honest
  exact {
    pc := rfl
    start := V.start
    kept := P.kept
    transcript := by
      refine ⟨V.holds, rfl, rfl, ?_, fun b hb ↦ ?_⟩
      · rw [xf_eq]
        exact ps_at H V (P.live.2 (.inl (t _ (by simp [takP])))) (P.mapped (by decide)) (P.now.file.table _ ProverAsm.Witness.TwoState.rc_table).1
      · obtain rfl := List.mem_singleton.1 (show b ∈ [(aProof, 248)] from hb)
        exact t _ (by simp [takP])
    commitment := P.commitment
    layoutAt := by rw [xf_eq]; exact ⟨layout_at H, l1, l2, l3⟩
    sides := fun d' hd ↦ by
      rw [xf_eq] at hd
      obtain ⟨h1, h2, h3⟩ := sides_at H V.honest (fun b hb ↦ by have := toB_at hb; unfold NoWrap; omega) hd
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> rw [xf_eq]
      · exact h1
      · exact h2
      · exact h3
    columnsAt := by rw [xf_eq, xf_eq]; exact columns_at H V.honest
    virtual := fun s hs ↦ by rw [xf_eq]; exact virt_at H V.honest s hs
    program := by
      rw [xf_eq]
      obtain ⟨c1, c2, c3⟩ := code_at H V.honest
      refine ⟨by unfold NoWrap; decide, wordAt H (by decide +kernel), ProverAsm.Bus.X64.wordAt_of_usizeAt c1, ProverAsm.Bus.X64.wordAt_of_usizeAt c2, c3, by decide, by decide, fun p hp ↦ ?_⟩
      rw [V.honest.code_length] at hp
      have hn : 0x100000 ≤ p.toNat ∧ p.toNat < 0x102000 := by
        rcases hp with hp | hp
        · have := ProverAsm.Runtime.LibcWitness.rgN (A := 0x100000) (n := 152) hp (by decide); omega
        · have := ProverAsm.Runtime.LibcWitness.rgN (A := 0x101000) (n := 8 * 32) hp (by decide); omega
      obtain ⟨o, h2, h3, -⟩ := P.ok (p := p) (.inl (by omega))
      exact ⟨⟨o.mapped, fun h ↦ by have := stk h; omega, o.own, o.regs, fun h ↦ by have := (P.blk h).2; omega, fun h ↦ o.work (.inl (.inl h)), fun _ ↦ h3, h2⟩, o.got, fun ⟨r, hr, hx⟩ ↦ by have := P.img ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hx⟩; omega, o.work⟩
    bound := by rw [xf_eq]; exact wordAt H (by decide +kernel)
    shape := by rw [xf_eq, xf_eq, xf_eq, hk]; exact ⟨wordAt H (by decide +kernel), wordAt H (by decide +kernel), wordAt H (by decide +kernel)⟩
    input := fun p hp ↦ by
      rw [xf_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact wordAt H (by decide +kernel)
    result := by rw [xf_eq]; exact wordAt H (v := 0x102000) (by decide +kernel)
    threads := by unfold FewThreads; decide
    held := by
      rw [P.taken]
      refine ⟨fun c hc ↦ ?_, List.nodup_append'.2 ⟨cols_ok.1, (lay_perm H).nodup_iff.2 (nodup_of layB_apart fun b hb ↦ own_pos (List.mem_append_left _ hb)), fun c hc hx ↦ ?_⟩, cols_ok.2.1, fun c hc hx ↦ ?_⟩
      · exact (List.mem_append.1 hc).elim (fun h ↦ List.mem_append_right _ (cols_ok.2.2.1 c h).1) fun h ↦ (P.lay_mem h).1
      · have := (cols_ok.2.2.1 c hc).2.1
        have := (P.lay_mem hx).2
        omega
      · rcases List.mem_append.1 hx with h | h
        · exact (cols_ok.2.2.1 c h).2.2 hc
        · have := (cols_ok.2.2.2 c hc).2
          have := (P.lay_mem h).2
          omega }

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **There is such a process.** -/
theorem proc_exists [End] : ∃ σ d W z ps sp q, Proc slotOf (startOf cellsAt) σ d W z ps sp q := by
  obtain ⟨W, z, ps, sp, q, V⟩ := vals_exist
  obtain ⟨σ, d, h⟩ := heap_exists hostFacts2 (argsC V)
  exact ⟨σ, d, W, z, ps, sp, q, hostFacts2, threads2, V, h⟩

/-- **`CommitReturned` can hold**: with the library `holeLib`, whose contracts hold, on a host with the prover's code, and with a ready pool of two threads whose second worker is there. -/
theorem commit_returned_two : ∃ cd S σ pool wp tb cell off sc mx W z ps σ' pool' wp' sc' own t q stack bufs zb columns layout L program bytes st, Placed execCode cd ∧
    CommitReturned cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx W z ps σ' 2 pool' wp' sc' own t q stack bufs zb columns layout L program bytes st ∧
    PoolReady σ' 2 pool' wp' cell sc' st.data.dmem ∧ σ'.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨σ, d, W, z, ps, sp, q, P⟩ := proc_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  exact ⟨cd, _, _, _, _, _, _, _, _, _, W, z, ps, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, P.returned cd, P.now.ready, P.now.second⟩

#guard_axioms commit_returned_two

end ProverAsm.Witness.CommitTwo
