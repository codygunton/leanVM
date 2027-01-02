import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Args
import ProverX64V3Clmul.Runtime.Witness.Joint.WarmState
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Runtime.LibcWitness.DispatchRoom
import ProverAsm.Witness.LinkPlaced
import ProverX64V3Clmul.Runtime.Join
import ProverX64V3Clmul.Runtime.OwnFrame
import ProverX64V3Clmul.Shim.StartK.PNewPre
import ProverAsm.Heavy

/-!
# A state at directive 118 with a pool of two threads, for a run with a row in each table

**`warm_all_run`**: at one state `WarmStart` holds, and with it the other premises of the build's rows on the state: the transcript's seed (`SeedIn`, for each seed), the rate, the blocks that the
caller keeps (`Keeps`). The state is `WarmState.lean`'s with the run of `Args.lean`: eight instructions, one page of memory, a row in each of the six tables, the lanes of one `KECCAK`.

- The pool is the one of a later call of the prover: two threads, set up, and the second worker is in the runtime's state (`tls_oneL`). The host is the two-thread model host, where the library is
  code (`LibcWitness`); nothing here says where that code is.
- The page, the chunks and rows of the trace, the counts and the lanes are blocks that the library hands out after the later call's (`granted`), so they are live. The page's bytes are a function of
  the run's memory; nothing evaluates them.

**What it does not show**: that a run of the prover comes to this state. The state is built.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE own2)
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out mapped_of w z noWrap_of)
open ProverAsm.Witness.LayoutBuild (rsp ex pg bk fr1Ws sB length_ws usz_ws wordAt_ws wordOf_ws holds_z wordAt_z toNat_off inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL dL bufs own_sub)
open ProverAsm.Witness.ColdFill ProverAsm.Witness.LayoutHeap
open ProverAsm.Witness.WriterStart (low_of ownK live_at image_where)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts)
open XmssAsm.Witness (HoldsAt)
open ProverAsm.Contract.Transcript (piBytes piWords)
open ProverAsm.Witness.WarmState (Seed piA heapT free_own bufs_own heldS held_at length_pi tls_at img_at)

set_option maxRecDepth 100000

/-- The bump value of the later call's heap. -/
local notation "hpB" => (0x10100750 : Nat)

/-- The bump value before the layout's blocks. -/
local notation "hpL" => (0x10300CF0 : Nat)

/-! ## Bytes -/

/-- The four bytes of a `u32`, little-endian. -/
def u4 (n : Nat) : List UInt8 := (List.range 4).map fun i ↦ UInt8.ofNat (n / 256 ^ i)

/-- A word in listed bytes: its digits. -/
theorem wordAt_le {d : DataMem} {a b : BitVec 64} {l : List UInt8} (h : HoldsAt d a l) (o n v : Nat) (hb : b = a + BitVec.ofNat 64 o) (hv : v < 256 ^ n)
    (he : ∀ i < n, l[o + i]? = some (UInt8.ofNat (v / 256 ^ i))) : ProverAsm.Runtime.WordAt d b n v := by
  subst hb
  refine wordAt_of_digits hv fun i hi ↦ ?_
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 (he i hi)
  rw [ProverAsm.Runtime.add_ofNat_add, h _ hl, e]

/-- A part of listed bytes. -/
theorem holds_part {d : DataMem} {a b : BitVec 64} {l s : List UInt8} (h : HoldsAt d a l) (o : Nat) (hb : b = a + BitVec.ofNat 64 o) (he : ∀ i < s.length, l[o + i]? = s[i]?) : HoldsAt d b s := fun i hi ↦ by
  subst hb
  have e := he i hi
  rw [List.getElem?_eq_getElem hi] at e
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 e
  rw [ProverAsm.Runtime.add_ofNat_add, h _ hl, e]

/-- The 48 bytes of an instruction. -/
def opB : ProverAsm.Model.Witness.Tables.Op → List UInt8
  | .xor x y v => [0, 0, 0, 0] ++ u4 x ++ u4 y ++ u4 v ++ z 32
  | .mul x y v => [1, 0, 0, 0] ++ u4 x ++ u4 y ++ u4 v ++ z 32
  | .set o k => [2, 0, 0, 0] ++ u4 o ++ k.toBytes ++ z 16
  | .deref x y v mode => [3, derefModeByte mode, 0, 0] ++ u4 x ++ u4 y ++ u4 v ++ z 32
  | .jump x y v => [4, 0, 0, 0] ++ u4 x ++ u4 y ++ u4 v ++ z 32
  | .keccak mm tail b8 cap out x f => [5, boolByte f.odd, boolByte f.outOdd, boolByte f.val, boolByte f.state, boolByte f.two, 0, 0] ++ u4 (mm 0) ++ u4 (mm 1) ++ u4 (mm 2) ++ u4 (mm 3) ++ u4 tail ++
      u4 b8 ++ u4 cap ++ u4 out ++ u4 (x 0) ++ u4 (x 1)

/-- The program's bytes. -/
def insB : List UInt8 := opsN.toList.flatMap opB

/-- The rows' bytes, by table. -/
def rowB (t : Nat) : List UInt8 :=
  [u4 0 ++ u4 0 ++ u4 0 ++ u4 0 ++ u4 0 ++ u4 0 ++ u4 6 ++ u4 0 ++ u4 4 ++ u4 3 ++ u4 3 ++ u4 0, u4 1 ++ u4 0 ++ u4 1 ++ u4 1 ++ u4 1 ++ u4 0, u4 2 ++ u4 0 ++ u4 0 ++ u4 0,
    u4 3 ++ u4 0 ++ u4 1 ++ u4 2 ++ u4 0 ++ u4 0, u4 4 ++ u4 0 ++ u4 3 ++ u4 2 ++ u4 2 ++ u4 0, z 152 ++ w 27 ++ u4 5 ++ u4 0 ++ u4 0 ++ u4 0].getD t []

/-- The `32` bytes of a cell. -/
def cellB (c : ProverAsm.Model.Witness.Columns.Cell) : List UInt8 := c.word.toBytes ++ u4 c.count ++ z 4

/-- The page's bytes. -/
def pageB : List UInt8 := (List.range (2 ^ 16)).flatMap fun i ↦ cellB (cellN i)

/-! ## The blocks -/

/-- The page. -/
abbrev pageA : BitVec 64 := 0x10100B60
/-- The buffer of the pages' addresses. -/
abbrev pagesA : BitVec 64 := 0x10100A60
/-- The lanes. -/
abbrev lanesA : BitVec 64 := 0x10100A80
/-- The bytecode's counts. -/
abbrev bcA : BitVec 64 := 0x10100760

/-- The program's instructions: a block of the caller, which the build does not free. -/
abbrev ins : BitVec 64 := 0x10300B70

/-- The chunks' `Vec`s' buffers and the rows, by table: the address, the rows, a row's bytes. -/
def tabsA : List (Nat × Nat × Nat × Nat) := [(0x10100790, 0x101007C0, 2, 24), (0x10100800, 0x10100830, 1, 24), (0x10100860, 0x10100890, 1, 16), (0x101008B0, 0x101008E0, 1, 24),
  (0x10100910, 0x10100940, 1, 24), (0x10100970, 0x101009A0, 1, 176)]

/-- The trace's blocks: two for each table, then the counts. -/
def traceA : List (BitVec 64 × Nat) := (tabsA.flatMap fun x ↦ [(BitVec.ofNat 64 x.1, 24), (BitVec.ofNat 64 x.2.1, x.2.2.2 * x.2.2.1)]) ++ [(bcA, 32)]

/-- The blocks that the build frees. -/
def takenA : List (BitVec 64 × Nat) := [(pageA, 32 * 2 ^ 16), (pagesA, 8), (lanesA, 200)]

/-- The run's blocks with their bytes, in the order of their allocation. -/
def runE : List Ent := (bcA, 32, (List.replicate 7 (u4 1)).flatten ++ u4 0) ::
  ((List.range 6).flatMap fun t ↦ let x := tabsA.getD t (0, 0, 0, 0)
    [(BitVec.ofNat 64 x.1, 24, [x.2.2.1, x.2.1, x.2.2.1].flatMap w), (BitVec.ofNat 64 x.2.1, x.2.2.2 * x.2.2.1, rowB t)]) ++
  [(pagesA, 8, [pageA.toNat].flatMap w), (lanesA, 200, ((List.range 25).map fun l ↦ (stateN.toArray.getD l 0).toNat).flatMap w), (pageA, 32 * 2 ^ 16, pageB), (ins, 384, insB)]

/-- Their addresses and sizes. -/
def runR : List (BitVec 64 × Nat) := (bcA, 32) :: (tabsA.flatMap fun x ↦ [(BitVec.ofNat 64 x.1, 24), (BitVec.ofNat 64 x.2.1, x.2.2.2 * x.2.2.1)]) ++ [(pagesA, 8), (lanesA, 200), (pageA, 32 * 2 ^ 16), (ins, 384)]

/-- The blocks' sizes. -/
def sizes : List Nat := runR.map (·.2) ++ (layoutH hpL LN).map (·.2.1)

/-- The bump value after the blocks. -/
def hE : Nat := layoutN hpL LN

/-! ## The memory -/

/-- The execution's words: one page of `32` cells, no unconstrained read, the six tables, the counts, the cycles, the cells used. -/
def execE : List Nat := [1, pagesA.toNat, 1, 32, 0, 4, 0] ++ (tabsA.flatMap fun x ↦ [1, x.1, 1, x.2.2.1]) ++ [8, bcA.toNat, 8, 6, 7, 24]

/-- The frame's first words: the public input's address at `472`, the program's length at `112`. -/
def frWs : List Nat := (fr1Ws.set 59 piA.toNat).set 14 8

/-- The program's header. -/
def pgWs : List Nat := [8, ins.toNat, 8]

/-- The lanes' header. -/
def bkWs : List Nat := [1, lanesA.toNat, 1]

/-- The frame, the objects that the build reads, the seed. -/
def entsA (s : Seed) : List Ent := [(rsp, 2432, frWs.flatMap w), (rsp + 2432#64, 208, (layoutW hpL LN).flatMap w), (rsp + 2640#64, 248, z 248),
  (pg, 24, pgWs.flatMap w), (ex, 296, execE.flatMap w), (bk, 24, bkWs.flatMap w),
  (pg + 184#64, 32, LeanVM.Protocol.KeccakHash.digestBytes s.1), (piA, 48, piBytes s.2)]

/-- All regions: these, the run's blocks and the layout's. -/
def entsE (s : Seed) : List Ent := (entsA s ++ runE) ++ (layoutH hpL LN).map fun b ↦ (BitVec.ofNat 64 b.1, b.2.1, b.2.2.flatMap w)

/-- The memory over the heap's `d`. Irreducible, so that no check evaluates its bytes. -/
@[irreducible] def dE (s : Seed) (d : DataMem) : DataMem := storeAll d (entsE s)

/-- The state at 118: `LayoutBuild.lean`'s registers, the rate `1` in R13. -/
def mS (s : Seed) (d : DataMem) : MachineData := { regs := { sB.regs with r13 := 1 }, dmem := dE s d, fsBase := ProverAsm.Runtime.LibcWitness.modelTp }

/-- The objects that the build reads. -/
def readsE : List (BitVec 64 × Nat) := [(ex, 296), (bk, 24), (pg, 24), (ins, 384)]

/-- The blocks' addresses. -/
abbrev placesN : Places := ⟨pageA, pagesA, lanesA⟩

/-- The arguments. The bytes that they are read from: the objects, the run's blocks, the layout and its blocks. -/
def argsS : BuildArgs := argsN placesN fun p ↦ InRegions (readsE ++ runR ++ [(rsp + 2432#64, 208)] ++ (layoutH hpL LN).map toB) p

/-! ## Where the blocks are -/

theorem hE_le : hpL ≤ hE ∧ hE ≤ 0x10400000 := by
  have h1 := (layout_chain LN hpL).le
  have h2 := layoutN_le LN hpL
  have h3 := ln_room
  unfold hE
  omega

/-- A block of the layout, by address. -/
theorem blk_at {b : Blk} (hb : b ∈ layoutH hpL LN) : 0x10300D00 ≤ b.1 ∧ b.1 + b.2.1 ≤ 0x10400000 ∧ b.2.1 = 8 * b.2.2.length := by
  have h1 := (layout_chain LN hpL).at b hb
  have h2 := hE_le
  unfold hE at h2
  omega

theorem runR_at : ∀ r ∈ runR, 0x10100760 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x10300CF0 ∧ 0 < r.2 := by decide

theorem blocksAt_append : ∀ (l l' : List Nat) (h : Nat), blocksAt h (l ++ l') = blocksAt h l ++ blocksAt (nexts h l) l' ∧ nexts h (l ++ l') = nexts (nexts h l) l'
  | [], _, _ => ⟨rfl, rfl⟩
  | n :: l, l', h => ⟨congrArg (_ :: ·) (blocksAt_append l l' (bumpNext h n)).1, (blocksAt_append l l' (bumpNext h n)).2⟩

theorem runR_blocks : blocksAt hpB (runR.map (·.2)) = runR ∧ nexts hpB (runR.map (·.2)) = hpL := by decide

theorem blocks_eq : blocksAt hpB sizes = runR ++ (layoutH hpL LN).map toB := by
  unfold sizes
  rw [(blocksAt_append _ _ _).1, runR_blocks.1, runR_blocks.2, (ProverAsm.Witness.WarmState.blocksAt_chain (layout_chain LN hpL)).1]

theorem nexts_eq : nexts hpB sizes = hE := by
  unfold sizes
  rw [(blocksAt_append _ _ _).2, runR_blocks.2, (ProverAsm.Witness.WarmState.blocksAt_chain (layout_chain LN hpL)).2.1]
  rfl

theorem sizes_pos : ∀ n ∈ sizes, 0 < n := fun n hn ↦ by
  rcases List.mem_append.1 hn with hn | hn
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
    exact (runR_at r hr).2.2
  · exact (ProverAsm.Witness.WarmState.blocksAt_chain (layout_chain LN hpL)).2.2 n hn

/-! ## The regions -/

variable {s : Seed}

theorem length_E (e : E) : e.toBytes.length = 24 := by
  have h : ∀ x : K, x.toBytes.length = 8 := fun _ ↦ NativeRustc.length_wordBytes _
  simp [E.toBytes, h]

theorem length_cell (c : ProverAsm.Model.Witness.Columns.Cell) : (cellB c).length = 32 := by
  simp [cellB, length_E, u4]

theorem length_cells (f : Nat → ProverAsm.Model.Witness.Columns.Cell) (n : Nat) : ((List.range n).flatMap fun i ↦ cellB (f i)).length = 32 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, length_cell]; omega

theorem runE_eq : runE.map (fun e ↦ (e.1, e.2.1)) = runR := by decide

theorem runE_len : ∀ e ∈ runE, e.2.2.length = e.2.1 := by
  have h : ∀ e ∈ runE.take 14, e.2.2.length = e.2.1 := by decide +kernel
  intro e he
  rw [show runE = runE.take 14 ++ [(lanesA, 200, ((List.range 25).map fun l ↦ (stateN.toArray.getD l 0).toNat).flatMap w), (pageA, 32 * 2 ^ 16, pageB), (ins, 384, insB)] from rfl] at he
  rcases List.mem_append.1 he with he | he
  · exact h e he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [length_ws]; simp
    · exact length_cells _ _
    · decide +kernel

theorem runE_at {e : Ent} (he : e ∈ runE) : 0x10100760 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10300CF0 := by
  have h : (e.1, e.2.1) ∈ runR := runE_eq ▸ List.mem_map.2 ⟨e, he, rfl⟩
  exact ⟨(runR_at _ h).1, (runR_at _ h).2.1⟩

theorem entsA_at : ∀ e ∈ entsA s, e.2.2.length = e.2.1 ∧ 0x100000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x220018 := by
  have hw : ((layoutW hpL LN).flatMap w).length = 208 := by rw [length_ws, layoutW_length]
  intro e he
  simp only [entsA, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by rw [length_ws]; decide, by decide⟩
  · exact ⟨hw, (by decide : 0x100000 ≤ (rsp + 2432#64).toNat ∧ (rsp + 2432#64).toNat + 208 ≤ 0x220018)⟩
  · exact ⟨List.length_replicate .., by decide⟩
  · exact ⟨by rw [length_ws]; decide, by decide⟩
  · exact ⟨by rw [length_ws]; decide, by decide⟩
  · exact ⟨by rw [length_ws]; decide, by decide⟩
  · exact ⟨ProverAsm.Commit.X64.Finish.length_digestBytes _, (by decide : 0x100000 ≤ (pg + 184#64).toNat ∧ (pg + 184#64).toNat + 32 ≤ 0x220018)⟩
  · exact ⟨length_pi _, (by decide : 0x100000 ≤ piA.toNat ∧ piA.toNat + 48 ≤ 0x220018)⟩

theorem entsE_at : ∀ e ∈ entsE s, e.2.2.length = e.2.1 ∧ ((0x100000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x220018) ∨ (0x10100760 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10400000)) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · have := entsA_at e he
      exact ⟨this.1, .inl this.2⟩
    · have := runE_at he
      exact ⟨runE_len e he, by omega⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    have := blk_at hb
    have e' : (BitVec.ofNat 64 b.1).toNat = b.1 := by rw [BitVec.toNat_ofNat]; omega
    dsimp only
    rw [length_ws, e']
    omega

theorem layOkE : LayOk ((entsE s).map fun e ↦ (e.1, e.2.1)) := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    have := (entsE_at e he).2
    dsimp only
    omega
  · rw [List.pairwise_map, entsE, List.pairwise_append]
    refine ⟨?_, ?_, fun a ha b hb ↦ ?_⟩
    · have : ((entsA s ++ runE).map fun e ↦ (e.1, e.2.1)).Pairwise fun r r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat := by
        rw [List.map_append, runE_eq]
        show ([(rsp, 2432), (rsp + 2432#64, 208), (rsp + 2640#64, 248), (pg, 24), (ex, 296), (bk, 24), (pg + 184#64, 32), (piA, 48)] ++ runR : List (BitVec 64 × Nat)).Pairwise _
        decide
      exact List.pairwise_map.1 this
    · rw [List.pairwise_map]
      refine (layout_chain LN hpL).apart.imp_of_mem fun {a b} ha hb h ↦ .inl ?_
      have h1 := blk_at ha
      have h2 := blk_at hb
      dsimp only
      rw [nat_ofNat (by omega), nat_ofNat (by omega)]
      exact h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      have h1 : a.1.toNat + a.2.1 ≤ 0x10300CF0 := (List.mem_append.1 ha).elim (fun h ↦ by have := entsA_at a h; omega) fun h ↦ (runE_at h).2
      have h2 := blk_at hc
      dsimp only
      rw [nat_ofNat (by omega)]
      omega

/-! ## The heap with the blocks -/

section
variable [Host] [End] {G C : Label → Nat} {S B : Nat} {q : BitVec 64} {σ : RtState} {d : DataMem}

/-- **The runtime's state after the blocks**, over the later call's. -/
abbrev Grown (G C : Label → Nat) (σ : RtState) (d : DataMem) : Prop := Granted σL σ (dT G C) d (nexts hpB sizes) (blocksAt hpB sizes)

theorem grown (hF : HostFacts G C) : ∃ σ d, Grown G C σ d := by
  obtain ⟨-, h2, h3⟩ := rtT (B := 0) hF
  exact granted sizes σL (dT G C) hpB (heapT hF) h2 h3 sizes_pos (by rw [nexts_eq]; have := hE_le; omega)

section
variable (H : Grown G C σ d)
include H

theorem live_iff {b : BitVec 64 × Nat} : b ∈ σ.live ↔ (b ∈ runR ∨ b ∈ (layoutH hpL LN).map toB) ∨ b ∈ σL.live := by
  rw [H.live b, blocks_eq, List.mem_append]

omit [Host] [End] H in
/-- A new block, by address. -/
theorem new_at {b : BitVec 64 × Nat} (hb : b ∈ runR ∨ b ∈ (layoutH hpL LN).map toB) (h : InRange b.1 b.2 q) : 0x10100760 ≤ q.toNat ∧ q.toNat < 0x10400000 := by
  rcases hb with hb | hb
  · have h1 := runR_at b hb
    have := inRange_bound rfl h (by omega)
    omega
  · obtain ⟨b, hc, rfl⟩ := List.mem_map.1 hb
    have h1 := blk_at hc
    have := rgN (A := b.1) (n := b.2.1) h (by omega)
    omega

theorem liveE {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (h : InRange b.1 b.2 q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := by
  rcases (live_iff H).1 hb with hb | hb
  · have := new_at hb h
    omega
  · exact live_at hb h

theorem ownE (h : σ.own q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := ownK (H.own q h)

/-! ## The memory -/

omit [Host] [End] H in
/-- Off the regions the memory is the heap's. -/
theorem outE (h : ∀ e ∈ entsE s, ¬ InRange e.1 e.2.1 q) : (dE s d).get? q = d.get? q := by
  unfold dE
  refine get?_storeAll_out q (entsE s) _ fun e he i hi e' ↦ h e he (e' ▸ ?_)
  rw [(entsE_at e he).1] at hi
  exact ProverAsm.Runtime.inRange_add hi

omit [Host] [End] H in
/-- A region, by address. -/
theorem ent_at {e : Ent} (he : e ∈ entsE s) (h : InRange e.1 e.2.1 q) : (0x100000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (0x10100760 ≤ q.toNat ∧ q.toNat < 0x10400000) := by
  have h1 := (entsE_at e he).2
  have := inRange_bound rfl h (by omega)
  omega

/-- **Off the arguments and the runtime's bytes the memory is that of the later call.** -/
theorem sameE (hF : HostFacts G C) (h : q.toNat < 0x100000 ∨ (0x220018 ≤ q.toNat ∧ ¬ σL.own q)) : (dE s d).get? q = (dT G C).get? q := by
  have hn : ¬ σL.own q := h.elim (fun h ↦ free_own (.inl (by omega))) (·.2)
  refine (outE fun e he hx ↦ ?_).trans (H.same q hn)
  have h1 := ent_at he hx
  have hend : heapEnd = 0x20000000 := rfl
  exact hn ((heapT hF).free q (by omega) (by omega)).1

/-- The runtime's bytes are the heap's. -/
theorem ownE_same (h : σ.own q) : (dE s d).get? q = d.get? q := by
  refine outE fun e he hx ↦ ?_
  have h1 := ownE H h
  have key : ∀ b : BitVec 64 × Nat, (b ∈ runR ∨ b ∈ (layoutH hpL LN).map toB) → ¬ InRange b.1 b.2 q := fun b hb hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact H.apart.1 b ((live_iff H).2 (.inl hb)) i hi h
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · have h2 := (entsA_at e he).2
      have := inRange_bound rfl hx (by omega)
      omega
    · exact key (e.1, e.2.1) (.inl (runE_eq ▸ List.mem_map.2 ⟨e, he, rfl⟩)) hx
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    exact key _ (.inr (List.mem_map_of_mem hb)) hx

omit [Host] [End] H in
theorem holdE {e : Ent} (he : e ∈ entsE s) : HoldsAt (dE s d) e.1 e.2.2 := by
  unfold dE
  exact holdsAt_storeAll (entsE s) _ (fun e he ↦ (entsE_at e he).1) layOkE e he

theorem keptE : Kept (dT G C) (dE s d) := fun q hq ↦ by
  by_cases h1 : ∃ e ∈ entsE s, InRange e.1 e.2.1 q
  · obtain ⟨e, he, hq⟩ := h1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [holdE he i (by rw [(entsE_at e he).1]; exact hi)]
    rfl
  · rw [outE fun e he hx ↦ h1 ⟨e, he, hx⟩]
    exact H.kept q hq

omit [Host] [End] H in
theorem keptD : Kept d (dE s d) := fun q hq ↦ by
  by_cases h1 : ∃ e ∈ entsE s, InRange e.1 e.2.1 q
  · obtain ⟨e, he, hq⟩ := h1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [holdE he i (by rw [(entsE_at e he).1]; exact hi)]
    rfl
  · rw [outE fun e he hx ↦ h1 ⟨e, he, hx⟩]
    exact hq

theorem someE (h : q.toNat < 0x40001000) : ((dE s d).get? q).isSome := keptE H q (dT_some h)

omit [Host] [End] H in
theorem entA {e : Ent} (i : Nat) (h : (entsA s)[i]? = some e) : HoldsAt (dE s d) e.1 e.2.2 := holdE (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? h)))

omit [Host] [End] H in
theorem e_fr1 : HoldsAt (dE s d) rsp (frWs.flatMap w) := entA (e := (rsp, 2432, frWs.flatMap w)) 0 rfl
omit [Host] [End] H in
theorem e_lay : HoldsAt (dE s d) (BitVec.ofNat 64 0x100980) ((layoutW hpL LN).flatMap w) := entA (e := (rsp + 2432#64, 208, (layoutW hpL LN).flatMap w)) 1 rfl
omit [Host] [End] H in
theorem e_pg : HoldsAt (dE s d) pg (pgWs.flatMap w) := entA (e := (pg, 24, pgWs.flatMap w)) 3 rfl
omit [Host] [End] H in
theorem e_ins : HoldsAt (dE s d) ins insB := holdE (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 16) rfl)))
omit [Host] [End] H in
theorem e_ex : HoldsAt (dE s d) ex (execE.flatMap w) := entA (e := (ex, 296, execE.flatMap w)) 4 rfl
omit [Host] [End] H in
theorem e_bk : HoldsAt (dE s d) bk (bkWs.flatMap w) := entA (e := (bk, 24, bkWs.flatMap w)) 5 rfl
omit [Host] [End] H in
theorem e_run {e : Ent} (i : Nat) (h : runE[i]? = some e) : HoldsAt (dE s d) e.1 e.2.2 := holdE (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? h)))

omit [Host] [End] H in
theorem e_iv : HoldsAt (dE s d) (pg + 184#64) (LeanVM.Protocol.KeccakHash.digestBytes s.1) := entA (s := s) (e := (pg + 184#64, 32, LeanVM.Protocol.KeccakHash.digestBytes s.1)) 6 rfl
omit [Host] [End] H in
theorem e_pi : HoldsAt (dE s d) piA (piBytes s.2) := entA (s := s) (e := (piA, 48, piBytes s.2)) 7 rfl

omit [Host] [End] H in
/-- **The layout is in memory, and its blocks are the library's.** -/
theorem layoutE : LayoutAt (dE s d) (rsp + 2432#64) LN ∧ ∀ b ∈ layoutBlocks LN (dE s d) (rsp + 2432#64), b ∈ (layoutH hpL LN).map toB := by
  have h := hE_le
  unfold hE at h
  refine layout_ok (a := 0x100980) (h := hpL) e_lay (fun b hb ↦ ?_) ln_small (by decide) (by omega)
  exact holdE (e := (BitVec.ofNat 64 b.1, b.2.1, b.2.2.flatMap w)) (List.mem_append_right _ (List.mem_map_of_mem (f := fun b : Blk ↦ ((BitVec.ofNat 64 b.1, b.2.1, b.2.2.flatMap w) : Ent)) hb))

/-! ## The runtime -/

theorem liveApartE : LiveApart σ (dE s d) :=
  ⟨H.apart.1, H.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ keptD _ ((H.apart.2.2 b hb).1 i hi), (H.apart.2.2 b hb).2⟩⟩

omit [Host] [End] H in
theorem rspS : rspOf (mS s d) = 0x100000#64 := rfl

omit [Host] [End] H in
theorem scrS (hS : S ≤ 0x40000) (h : scratchRet (mS s d) S q) : 0xC0000 ≤ q.toNat ∧ q.toNat < 0x100008 := by
  unfold scratchRet at h
  rw [show rspOf (mS s d) = BitVec.ofNat 64 0x100000 from rfl, low_of (a := 0x100000) (by omega) (by decide)] at h
  have := rgN h (by omega)
  omega

theorem rtE (hF : HostFacts G C) (hS : S ≤ 0x40000) : RtPre (wrt B) S σ (mS s d) := by
  refine ⟨⟨show S ≤ 0x100000 by omega, show 0x100000 + 8 ≤ 2 ^ 64 by decide, fun i hi ↦ ?_⟩, ⟨_, H.inv.frame fun p hp ↦ ownE_same H hp⟩, liveApartE H, fun q hq ho ↦ ?_,
    ⟨fun l hl ↦ ⟨(H.got.1 l hl).1.of_agree fun i hi ↦ outE fun e he hx ↦ ?_, (H.got.1 l hl).2⟩, H.got.2⟩, fun l hl i hi hs ↦ ?_⟩
  · have := scrS (s := s) (d := d) hS (ProverAsm.Runtime.inRange_add hi)
    exact someE H (by omega)
  · have := scrS hS hq
    have := ownE H ho
    omega
  · have h1 := ent_at he hx
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at h1
    omega
  · have := scrS hS hs
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega

/-! ## The pool -/

theorem arrE (hF : HostFacts G C) : ∀ q, InRange wE (workerBytes * 2) q → (dE s d).get? q = (dT G C).get? q := fun q hq ↦ by
  have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
  exact sameE H hF (.inr ⟨by omega, free_own (by omega)⟩)

theorem not_yet (hF : HostFacts G C) {i : Nat} (hi : i < 2) : ¬ ProverAsm.Runtime.WordAt (dE s d) (onceAddr wE i) 4 0 := fun hw ↦ by
  have ha : ∀ i < 2, ∀ j < 4, 0x10000310 ≤ (onceAddr wE i + BitVec.ofNat 64 j).toNat ∧ (onceAddr wE i + BitVec.ofNat 64 j).toNat < 0x10000340 := by decide
  refine absurd (hw.of_agree fun j hj ↦ ?_) (ProverAsm.Witness.WarmProve.not_started (G := G) (C := C) hi)
  have := ha i hi j hj
  rw [sameE H hF (.inr ⟨by omega, free_own (by omega)⟩), dT_heap (by omega)]
  exact (ProverAsm.Witness.LaterCall.dL_high hF (by omega) (by omega)).symm

theorem backE (hF : HostFacts G C) (h : DispatchReads pE wE 2 cellW (dE s d) q ∨ WorkerMem σ wE 2 tbE (dE s d) q) :
    DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q := by
  have key := fun h ↦ (ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ ↦ arrE (s := s) H hF) q).mp h
  rcases h with (h | h) | ⟨i, hi, ⟨-, -, hw, -⟩ | h⟩ | ⟨h2, h⟩
  · exact .inl (.inl (key h))
  · exact .inl (.inr h)
  · exact absurd hw (not_yet H hF hi)
  · exact .inr (.inl ⟨i, hi, .inr h⟩)
  · unfold StartMem at h
    rw [H.threads.2] at h
    exact .inr (.inr ⟨h2, h⟩)

/-- A byte where the pool and its threads work, by address. -/
theorem workE (hF : HostFacts G C) (hT : ThreadFacts C) (h : PoolLate σ pE wE 2 tbE (dE s d) q) :
    (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000428) ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) := by
  have h : DispatchReads pE wE 2 cellW (dE s d) q ∨ WorkerMem σ wE 2 tbE (dE s d) q := by
    rcases h with h | ⟨h2, h | ⟨i, -, hi, h⟩⟩
    · exact .inl (.inl h)
    · exact .inr (.inr ⟨h2, h⟩)
    · exact .inr (.inl ⟨i, hi, .inr h⟩)
  have := work_low hF hT (backE H hF h)
  omega

theorem readyE (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σ 2 pE wE cellW (scW C) (dE s d) := by
  refine PoolReady.of_agree_lines (poolT hF hT) H.threads (liveApartE H) (fun i hi q hq ↦ someE H ?_) (fun q hq _ ↦ sameE H hF (.inr ?_)) (fun _ _ _ h ↦ (live_iff H).2 (.inr h))
    (fun _ h _ ↦ (live_iff H).2 (.inr h)) (fun q _ h ↦ .inl (H.own q h)) (fun b hb ↦ ((live_iff H).1 hb).symm.imp_right fun hb i hi q hq hx ↦ ?_)
    fun q ⟨i, _, hi, hx⟩ ↦ sameE H hF (.inr ?_)
  · have := word_at hT hi hq
    omega
  · rcases hq with hq | ⟨i, hi, h⟩
    · have := work_low hF hT (.inl hq)
      exact ⟨by omega, free_own (by omega)⟩
    · have := regs_low hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩
      exact ⟨by omega, free_own (by omega)⟩
  · have := tls_at hT hi hq
    have := new_at hb hx
    omega
  · have := word_at hT hi (.inl hx)
    exact ⟨by omega, free_own (by omega)⟩

theorem placesE (hF : HostFacts G C) (hT : ThreadFacts C) : PoolPlaces σ 2 pE wE cellW (scW C) (dE s d) :=
  (ProverAsm.Witness.WarmProve.pool_places (G := G) hF hT).of_mem ⟨H.threads.1.trans rfl, H.threads.2.trans rfl⟩ fun q hq ↦
    (ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ q hq ↦ by
      have h := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
      rw [arrE H hF q hq, dT_heap (by omega)]
      exact ProverAsm.Witness.LaterCall.dL_high hF (by omega) (by omega)) q).mp hq

/-! ## `TABLES` -/

theorem gptE (hF : HostFacts G C) {i : Nat} (hi : i < 56) : (dE s d).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (dT G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
  have := static_low hF two_statics.2.1 (ProverAsm.Runtime.inRange_add hi)
  dsimp only at this
  exact sameE H hF (.inr ⟨by omega, free_own (by omega)⟩)

theorem blocksE (hF : HostFacts G C) : gPowBlocks (dE s d) = bufs := (gPowBlocks_same fun _ hi ↦ gptE H hF hi).trans (blocksT hF)

theorem tablesE (hF : HostFacts G C) : GPowTablesAt σ (dE s d) ∧ TablesBuilt (dE s d) := by
  have h := gPowTables_same (tablesT hF).1 (fun _ hi ↦ gptE (s := s) H hF hi) fun q hq ↦ by
    rw [blocksT hF] at hq
    have := ProverAsm.Witness.LaterCall.bufs_at hq
    exact sameE (s := s) H hF (.inr ⟨by omega, bufs_own hF hq⟩)
  refine ⟨⟨fun i hi ho ↦ h.1 i hi (H.own _ ho), ProverX64V3Clmul.Shim.StartK.GPowTablesMem.mono h.2 fun b hb ↦ (live_iff H).2 (.inr hb)⟩, (wordOf_congr fun i hi ↦ ?_).trans (tablesT hF).2⟩
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact gptE H hF (by omega)

theorem placedE (hF : HostFacts G C) (hT : ThreadFacts C) : PoolPlaced σ 2 pE wE cellW (scW C) (dE s d) := by
  have h := placementT hF hT
  refine ⟨fun q hq ↦ h.scratch q (backE H hF hq), fun h2 ↦ ?_, h.tables, fun q hq ↦ ?_⟩
  · have := h.starts h2
    unfold StartApart StartMem at this ⊢
    rwa [H.threads.2]
  · rw [blocksE H hF] at hq
    have := h.buffers q ((blocksT hF).symm ▸ hq)
    exact ⟨fun hx ↦ this.1 (backE H hF hx), this.2⟩

/-! ## The image -/

theorem fixE (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : (dE s d).get? q = (dT G C).get? q := by
  have := image_where hF (List.mem_append_left _ hr) hq
  refine sameE H hF ?_
  rcases this with h | h
  · exact .inl (by omega)
  · exact .inr ⟨by omega, free_own (by omega)⟩

/-! ## The arguments -/

omit [Host] [End] H in
theorem exec_mS : proveBuildLoc.exec (mS s d) = ex := by
  show BitVec.ofNat 64 (wordOf (dE s d) (off rsp 192) 8) = ex
  rw [wordOf_ws (b := off rsp 192) e_fr1 24 ex.toNat (by decide +kernel) (by decide) (by decide +kernel) (by decide)]
  decide

omit [Host] [End] H in
theorem off_zero (a : BitVec 64) : off a 0 = a := BitVec.add_zero a

omit [Host] [End] H in
/-- A `Vec` in words `k` to `k + 2` of a region, full. -/
theorem vec_ws {a b : BitVec 64} {l : List Nat} (h : HoldsAt d a (l.flatMap w)) (k n : Nat) (p : BitVec 64) (hk : k + 2 < l.length) (hb : b = a + BitVec.ofNat 64 (8 * k)) (h0 : l[k] = n)
    (h1 : l[k + 1] = p.toNat) (h2 : l[k + 2] = n) (hn : n < 2 ^ 63) (hp : p ≠ 0 ∧ p.toNat % 8 = 0) : ProverAsm.Statement.Commit.VecAt d b p n :=
  ⟨n, usz_ws h k n (by omega) hb h0 (by omega), usz_ws h (k + 1) _ (by omega) (ProverAsm.Witness.LayoutBuild.addr_step hb 1) h1 p.isLt,
    usz_ws h (k + 2) n hk (ProverAsm.Witness.LayoutBuild.addr_step hb 2) h2 (by omega), Nat.le_refl _, hn, hp⟩

omit [Host] [End] H in
/-- A table of rows in one chunk. -/
theorem rows_at {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop} {b c r : BitVec 64} {rows : Array α} (hs : rows.size < 2 ^ 14) (nb : NoWrap b 32) (v : ProverAsm.Statement.Commit.VecAt d b c 1)
    (u : UsizeAt d (off b 24) rows.size) (nc : NoWrap c 24) (v' : ProverAsm.Statement.Commit.VecAt d c r rows.size)
    (hr : ∀ i (h : i < rows.size), NoWrap (off r (size * i)) size ∧ rowAt d (off r (size * i)) rows[i]) : RowsAt size rowAt d b rows :=
  ⟨nb, u, c, 1, v, fun i h ↦ by
    have e1 : i / 2 ^ 14 = 0 := Nat.div_eq_of_lt (by omega)
    have e2 : i % 2 ^ 14 = i := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, Nat.mul_zero, off_zero]
    exact ⟨Nat.one_pos, nc, r, rows.size, v', h, hr i h⟩⟩

omit [Host] [End] H in
/-- The blocks of a table in one chunk. -/
theorem rowsBlocks_one {a c r : BitVec 64} {size n : Nat} (h0 : wordOf d a 8 = 1) (h1 : wordOf d (off a 8) 8 = c.toNat) (h2 : wordOf d (off a 16) 8 = 1) (k0 : wordOf d c 8 = n)
    (k1 : wordOf d (off c 8) 8 = r.toNat) (hn : n ≠ 0) : rowsBlocks d a size = [(c, 24), (r, size * n)] := by
  simp [rowsBlocks, ownedBlock, h0, h1, h2, k0, k1, hn]

omit [Host] [End] H in
/-- Entry `i` of blocks of `32` bytes. -/
theorem flat_get (f : Nat → List UInt8) (hf : ∀ i, (f i).length = 32) : ∀ n i j, i < n → j < 32 → ((List.range n).flatMap f)[32 * i + j]? = (f i)[j]?
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, j, h, hj => by
    have hl : ∀ n, ((List.range n).flatMap f).length = 32 * n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hf]; omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hi : i < n
    · rw [List.getElem?_append_left (by rw [hl]; omega), flat_get f hf n i j hi hj]
    · obtain rfl : i = n := by omega
      rw [List.getElem?_append_right (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]

omit [Host] [End] H in
/-- A `u32`'s bytes are its word. -/
theorem wordAt_u4 {a : BitVec 64} {n : Nat} (h : HoldsAt d a (u4 n)) (hn : n < 2 ^ 32) : ProverAsm.Runtime.WordAt d a 4 n :=
  wordAt_le h 0 4 n (BitVec.add_zero a).symm hn fun i hi ↦ by simp [u4, hi]

omit [Host] [End] H in
/-- **The page is in memory.** -/
theorem page_at : ∀ i < 2 ^ 16, CellAt (dE s d) (off pageA (32 * i)) (cellN i) := by
  intro i hi
  have h := e_run (s := s) (d := d) (e := (pageA, 32 * 2 ^ 16, pageB)) 15 rfl
  have hc : HoldsAt (dE s d) (off pageA (32 * i)) (cellB (cellN i)) := holds_part h (32 * i) rfl fun j hj ↦ by
    rw [length_cell] at hj
    exact flat_get (fun i ↦ cellB (cellN i)) (fun _ ↦ length_cell _) _ i j hi hj
  have e : cellB (cellN i) = (cellN i).word.toBytes ++ (u4 (cellN i).count ++ z 4) := List.append_assoc _ _ _
  rw [e] at hc
  refine ⟨holds_part hc 0 (BitVec.add_zero _).symm fun j hj ↦ ?_, wordAt_u4 (holds_part hc 24 rfl fun j hj ↦ ?_) ?_⟩
  · rw [Nat.zero_add, List.getElem?_append_left hj]
  · have hj : j < 4 := by simpa [u4] using hj
    rw [List.getElem?_append_right (by rw [length_E]; omega), length_E, Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa [u4] using hj)]
  · show cntN i < 2 ^ 32
    unfold cntN
    split_ifs <;> decide

local macro "u32% " h:term:max o:num v:num : term => `(wordAt_le $h $o 4 $v (by decide) (by decide) (by decide +kernel))

omit [Host] [End] H in
theorem trace_at : TraceAt (dE s d) (off ex 56) traceN #[1, 1, 1, 1, 1, 1, 1, 0] 6 := by
  have hex := e_ex (s := s) (d := d)
  have c0 := e_run (s := s) (d := d) (e := (0x10100790, 24, [2, 0x101007C0, 2].flatMap w)) 1 rfl
  have r0 := e_run (s := s) (d := d) (e := (0x101007C0, 48, rowB 0)) 2 rfl
  have c1 := e_run (s := s) (d := d) (e := (0x10100800, 24, [1, 0x10100830, 1].flatMap w)) 3 rfl
  have r1 := e_run (s := s) (d := d) (e := (0x10100830, 24, rowB 1)) 4 rfl
  have c2 := e_run (s := s) (d := d) (e := (0x10100860, 24, [1, 0x10100890, 1].flatMap w)) 5 rfl
  have r2 := e_run (s := s) (d := d) (e := (0x10100890, 16, rowB 2)) 6 rfl
  have c3 := e_run (s := s) (d := d) (e := (0x101008B0, 24, [1, 0x101008E0, 1].flatMap w)) 7 rfl
  have r3 := e_run (s := s) (d := d) (e := (0x101008E0, 24, rowB 3)) 8 rfl
  have c4 := e_run (s := s) (d := d) (e := (0x10100910, 24, [1, 0x10100940, 1].flatMap w)) 9 rfl
  have r4 := e_run (s := s) (d := d) (e := (0x10100940, 24, rowB 4)) 10 rfl
  have c5 := e_run (s := s) (d := d) (e := (0x10100970, 24, [1, 0x101009A0, 1].flatMap w)) 11 rfl
  have r5 := e_run (s := s) (d := d) (e := (0x101009A0, 176, rowB 5)) 12 rfl
  have bc := e_run (s := s) (d := d) (e := (bcA, 32, (List.replicate 7 (u4 1)).flatten ++ u4 0)) 0 rfl
  refine ⟨rows_at (c := 0x10100790) (r := 0x101007C0) (by decide) (by unfold NoWrap; decide) (vec_ws hex 7 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (usz_ws hex 10 _ (by decide) (by decide) (by decide) (by decide)) (by unfold NoWrap; decide) (vec_ws c0 0 2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun i hi ↦ ?_,
    rows_at (c := 0x10100800) (r := 0x10100830) (by decide) (by unfold NoWrap; decide) (vec_ws hex 11 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (usz_ws hex 14 _ (by decide) (by decide) (by decide) (by decide)) (by unfold NoWrap; decide) (vec_ws c1 0 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun i hi ↦ ?_,
    rows_at (c := 0x10100860) (r := 0x10100890) (by decide) (by unfold NoWrap; decide) (vec_ws hex 15 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (usz_ws hex 18 _ (by decide) (by decide) (by decide) (by decide)) (by unfold NoWrap; decide) (vec_ws c2 0 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun i hi ↦ ?_,
    rows_at (c := 0x101008B0) (r := 0x101008E0) (by decide) (by unfold NoWrap; decide) (vec_ws hex 19 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (usz_ws hex 22 _ (by decide) (by decide) (by decide) (by decide)) (by unfold NoWrap; decide) (vec_ws c3 0 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun i hi ↦ ?_,
    rows_at (c := 0x10100910) (r := 0x10100940) (by decide) (by unfold NoWrap; decide) (vec_ws hex 23 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (usz_ws hex 26 _ (by decide) (by decide) (by decide) (by decide)) (by unfold NoWrap; decide) (vec_ws c4 0 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun i hi ↦ ?_,
    rows_at (c := 0x10100970) (r := 0x101009A0) (by decide) (by unfold NoWrap; decide) (vec_ws hex 27 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (usz_ws hex 30 _ (by decide) (by decide) (by decide) (by decide)) (by unfold NoWrap; decide) (vec_ws c5 0 1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun i hi ↦ ?_,
    ⟨bcA, ⟨8, usz_ws hex 31 _ (by decide) (by decide) (by decide) (by decide), usz_ws hex 32 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws hex 33 _ (by decide) (by decide) (by decide) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩, fun i hi ↦ ?_⟩,
    usz_ws hex 34 _ (by decide) (by decide) (by decide) (by decide)⟩
  · have hi : i < 2 := hi
    interval_cases i
    · exact ⟨by unfold NoWrap; decide, u32% r0 0 0, u32% r0 4 0, u32% r0 8 0, u32% r0 12 0, u32% r0 16 0, u32% r0 20 0⟩
    · exact ⟨by unfold NoWrap; decide, u32% r0 24 6, u32% r0 28 0, u32% r0 32 4, u32% r0 36 3, u32% r0 40 3, u32% r0 44 0⟩
  · have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact ⟨by unfold NoWrap; decide, u32% r1 0 1, u32% r1 4 0, u32% r1 8 1, u32% r1 12 1, u32% r1 16 1, u32% r1 20 0⟩
  · have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact ⟨by unfold NoWrap; decide, u32% r2 0 2, u32% r2 4 0, u32% r2 8 0, u32% r2 12 0⟩
  · have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact ⟨by unfold NoWrap; decide, u32% r3 0 3, u32% r3 4 0, u32% r3 8 1, u32% r3 12 2, u32% r3 16 0, u32% r3 20 0⟩
  · have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact ⟨by unfold NoWrap; decide, u32% r4 0 4, u32% r4 4 0, u32% r4 8 3, u32% r4 12 2, u32% r4 16 2, u32% r4 20 0⟩
  · have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    refine ⟨by unfold NoWrap; decide, rfl, fun j hj ↦ ?_, rfl, fun j hj ↦ ?_, wordAt_le r5 152 8 27 (by decide) (by decide) (by decide +kernel), u32% r5 160 5, u32% r5 164 0, u32% r5 168 0⟩
    · exact wordAt_le r5 (8 * j) 8 _ (by rw [Nat.mul_zero, off_zero]) ((by decide : ∀ j < 4, ((Array.replicate 4 (0 : UInt64)).getD j 0).toNat < 256 ^ 8) j hj)
        ((by decide +kernel : ∀ j < 4, ∀ i < 8, (rowB 5)[8 * j + i]? = some (UInt8.ofNat (((Array.replicate 4 (0 : UInt64)).getD j 0).toNat / 256 ^ i))) j hj)
    · exact wordAt_le r5 (32 + 4 * j) 4 _ (by rw [Nat.mul_zero, off_zero]) ((by decide : ∀ j < 30, (Array.replicate 30 0).getD j 0 < 256 ^ 4) j hj)
        ((by decide +kernel : ∀ j < 30, ∀ i < 4, (rowB 5)[32 + 4 * j + i]? = some (UInt8.ofNat ((Array.replicate 30 0).getD j 0 / 256 ^ i))) j hj)
  · have hi : i < 8 := hi
    exact wordAt_le bc (4 * i) 4 _ rfl ((by decide : ∀ i (h : i < 8), (#[1, 1, 1, 1, 1, 1, 1, 0] : Array Nat)[i] < 256 ^ 4) i hi)
      ((by decide +kernel : ∀ i (h : i < 8), ∀ j < 4, ((List.replicate 7 (u4 1)).flatten ++ u4 0)[4 * i + j]? = some (UInt8.ofNat ((#[1, 1, 1, 1, 1, 1, 1, 0] : Array Nat)[i] / 256 ^ j))) i hi)

omit [Host] [End] H in
theorem prog_at : ∀ i (h : i < opsN.size), OpAt (dE s d) (off ins (48 * i)) opsN[i] := by
  have hp : ∀ i < 8, HoldsAt (dE s d) (off ins (48 * i)) (opB (opsN.getD i default)) := fun i hi ↦ holds_part e_ins (48 * i) rfl
    ((by decide +kernel : ∀ i < 8, ∀ j < (opB (opsN.getD i default)).length, insB[48 * i + j]? = (opB (opsN.getD i default))[j]?) i hi)
  have hm : ∀ i < 8, Mapped (dE s d) (off ins (48 * i)) 48 ∧ NoWrap (off ins (48 * i)) 48 := fun i hi ↦
    ⟨mapped_of (hp i hi) 48 ((by decide +kernel : ∀ i < 8, 48 ≤ (opB (opsN.getD i default)).length) i hi), (by unfold NoWrap; decide : ∀ i < 8, NoWrap (off ins (48 * i)) 48) i hi⟩
  intro i hi
  have hi : i < 8 := hi
  have h := hp i hi
  have m := hm i hi
  have tag : ∀ b, (opB (opsN.getD i default))[0]? = some b → HoldsAt (dE s d) (off ins (48 * i)) [b] := fun b hb ↦ holds_part (s := [b]) h 0 (BitVec.add_zero _).symm fun j hj ↦ by
    have hj : j < 1 := hj
    obtain rfl : j = 0 := by omega
    exact hb
  interval_cases i
  · exact ⟨m.1, m.2, tag _ rfl, u32% h 4 0, u32% h 8 1, u32% h 12 2⟩
  · exact ⟨m.1, m.2, tag _ rfl, u32% h 4 0, u32% h 8 1, u32% h 12 2⟩
  · exact ⟨m.1, m.2, tag _ rfl, u32% h 4 4, holds_part h 8 rfl (by decide +kernel)⟩
  · exact ⟨m.1, m.2, holds_part h 0 (BitVec.add_zero _).symm (by decide +kernel), u32% h 4 4, u32% h 8 0, u32% h 12 3⟩
  · exact ⟨m.1, m.2, tag _ rfl, u32% h 4 0, u32% h 8 1, u32% h 12 2⟩
  · refine ⟨m.1, m.2, tag _ rfl, ⟨holds_part h 1 rfl (by decide +kernel), holds_part h 6 (by decide) (by decide +kernel)⟩, fun j ↦ ?_, u32% h 24 9, u32% h 28 13, u32% h 32 14, u32% h 36 22, fun j ↦ ?_⟩
    · fin_cases j
      · exact u32% h 8 5
      · exact u32% h 12 6
      · exact u32% h 16 7
      · exact u32% h 20 8
    · fin_cases j
      · exact u32% h 40 18
      · exact u32% h 44 20
  · exact ⟨m.1, m.2, tag _ rfl, u32% h 4 0, u32% h 8 1, u32% h 12 2⟩
  · exact ⟨m.1, m.2, tag _ rfl, u32% h 4 0, u32% h 8 1, u32% h 12 2⟩

omit [Host] [End] H in
theorem atE : argsS.At proveBuildLoc (mS s d) (dE s d) := by
  have hex := e_ex (s := s) (d := d)
  have hpg := e_pg (s := s) (d := d)
  have hbk := e_bk (s := s) (d := d)
  rw [BuildArgs.At, exec_mS, show proveBuildLoc.blocks (mS s d) = bk from rfl, show proveBuildLoc.program (mS s d) = pg from rfl, show proveBuildLoc.layout (mS s d) = rsp + 2432#64 from rfl]
  refine ⟨⟨⟨by unfold NoWrap; decide, usz_ws hex 3 _ (by decide) (by decide) (by decide) (by decide),
      vec_ws hex 0 1 pagesA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), by unfold NoWrap; decide, fun p hp ↦ ?_⟩,
    usz_ws hex 0 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 4 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 5 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 6 _ (by decide) (by decide) (by decide) (by decide), trace_at,
    usz_ws hex 35 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 36 _ (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨ins, vec_ws hpg 0 8 ins (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), prog_at⟩,
    ⟨vec_ws hbk 0 1 lanesA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), fun x hx l hl ↦ ?_⟩,
    usz_ws hbk 0 _ (by decide) (by decide) (by decide) (by decide), layoutE.1⟩
  · have hp : p < 1 := hp
    obtain rfl : p = 0 := by omega
    refine ⟨pageN_size, usz_ws (e_run (e := (pagesA, 8, [pageA.toNat].flatMap w)) 13 rfl) 0 _ (by decide) (by decide) rfl (BitVec.isLt _), by decide, by unfold NoWrap; decide, fun i hi ↦ ?_⟩
    show CellAt (dE s d) (off pageA (32 * i)) (pageN.getD i _)
    rw [pageN_get hi]
    exact page_at i hi
  · have hx : x < 1 := hx
    obtain rfl : x = 0 := by omega
    have h := e_run (s := s) (d := d) (e := (lanesA, 200, ((List.range 25).map fun l ↦ (stateN.toArray.getD l 0).toNat).flatMap w)) 14 rfl
    refine wordAt_ws h l _ (by simpa using hl) (by rw [Nat.mul_zero, Nat.zero_add]; rfl) ?_ (UInt64.toNat_lt _)
    rw [List.getElem_map, List.getElem_range]
    show (stateN.toArray.getD l 0).toNat = (stateN[l]).toNat
    simp [Array.getD_eq_getD_getElem?, hl]

omit [Host] [End] H in
theorem reads_eq : buildReads proveBuildLoc (mS s d) = readsE := by
  have h8 : wordOf (mS s d).dmem (off pg 8) 8 = ins.toNat := wordOf_ws (b := off pg 8) e_pg 1 _ (by decide) (by decide) (by decide) (by decide)
  have h16 : wordOf (mS s d).dmem (off pg 16) 8 = 8 := wordOf_ws (b := off pg 16) e_pg 2 8 (by decide) (by decide) (by decide) (by decide)
  rw [buildReads, exec_mS, show proveBuildLoc.blocks (mS s d) = bk from rfl, show proveBuildLoc.program (mS s d) = pg from rfl, h8, h16]
  rfl

omit [Host] [End] H in
theorem trace_eq : traceBlocks (mS s d).dmem (off (proveBuildLoc.exec (mS s d)) 56) = traceA := by
  rw [exec_mS]
  show traceBlocks (dE s d) (off ex 56) = _
  have e := fun k (hk : k < execE.length) (b : BitVec 64) (hb : b = ex + BitVec.ofNat 64 (8 * k)) ↦
    wordOf_ws (n := execE[k]) (e_ex (s := s) (d := d)) k hk hb rfl ((by decide : ∀ x ∈ execE, x < 2 ^ 64) _ (List.getElem_mem hk))
  have c0 := e_run (s := s) (d := d) (e := (0x10100790, 24, [2, 0x101007C0, 2].flatMap w)) 1 rfl
  have c1 := e_run (s := s) (d := d) (e := (0x10100800, 24, [1, 0x10100830, 1].flatMap w)) 3 rfl
  have c2 := e_run (s := s) (d := d) (e := (0x10100860, 24, [1, 0x10100890, 1].flatMap w)) 5 rfl
  have c3 := e_run (s := s) (d := d) (e := (0x101008B0, 24, [1, 0x101008E0, 1].flatMap w)) 7 rfl
  have c4 := e_run (s := s) (d := d) (e := (0x10100910, 24, [1, 0x10100940, 1].flatMap w)) 9 rfl
  have c5 := e_run (s := s) (d := d) (e := (0x10100970, 24, [1, 0x101009A0, 1].flatMap w)) 11 rfl
  rw [traceBlocks,
    rowsBlocks_one (c := 0x10100790) (r := 0x101007C0) (n := 2) ((e 7 (by decide) _ (by decide)).trans rfl) ((e 8 (by decide) _ (by decide)).trans rfl) ((e 9 (by decide) _ (by decide)).trans rfl)
      (wordOf_ws c0 0 2 (by decide) (by decide) rfl (by decide)) (wordOf_ws c0 1 _ (by decide) (by decide) rfl (by decide)) (by decide),
    rowsBlocks_one (c := 0x10100800) (r := 0x10100830) (n := 1) ((e 11 (by decide) _ (by decide)).trans rfl) ((e 12 (by decide) _ (by decide)).trans rfl) ((e 13 (by decide) _ (by decide)).trans rfl)
      (wordOf_ws c1 0 1 (by decide) (by decide) rfl (by decide)) (wordOf_ws c1 1 _ (by decide) (by decide) rfl (by decide)) (by decide),
    rowsBlocks_one (c := 0x10100860) (r := 0x10100890) (n := 1) ((e 15 (by decide) _ (by decide)).trans rfl) ((e 16 (by decide) _ (by decide)).trans rfl) ((e 17 (by decide) _ (by decide)).trans rfl)
      (wordOf_ws c2 0 1 (by decide) (by decide) rfl (by decide)) (wordOf_ws c2 1 _ (by decide) (by decide) rfl (by decide)) (by decide),
    rowsBlocks_one (c := 0x101008B0) (r := 0x101008E0) (n := 1) ((e 19 (by decide) _ (by decide)).trans rfl) ((e 20 (by decide) _ (by decide)).trans rfl) ((e 21 (by decide) _ (by decide)).trans rfl)
      (wordOf_ws c3 0 1 (by decide) (by decide) rfl (by decide)) (wordOf_ws c3 1 _ (by decide) (by decide) rfl (by decide)) (by decide),
    rowsBlocks_one (c := 0x10100910) (r := 0x10100940) (n := 1) ((e 23 (by decide) _ (by decide)).trans rfl) ((e 24 (by decide) _ (by decide)).trans rfl) ((e 25 (by decide) _ (by decide)).trans rfl)
      (wordOf_ws c4 0 1 (by decide) (by decide) rfl (by decide)) (wordOf_ws c4 1 _ (by decide) (by decide) rfl (by decide)) (by decide),
    rowsBlocks_one (c := 0x10100970) (r := 0x101009A0) (n := 1) ((e 27 (by decide) _ (by decide)).trans rfl) ((e 28 (by decide) _ (by decide)).trans rfl) ((e 29 (by decide) _ (by decide)).trans rfl)
      (wordOf_ws c5 0 1 (by decide) (by decide) rfl (by decide)) (wordOf_ws c5 1 _ (by decide) (by decide) rfl (by decide)) (by decide),
    ownedBlock, e 31 (by decide) (off (off ex 56) 192) (by decide), e 32 (by decide) (off (off (off ex 56) 192) 8) (by decide)]
  rfl

omit [Host] [End] H in
theorem taken_eq : argsS.taken = takenA := rfl

omit [Host] [End] H in
theorem taken_sub {b : BitVec 64 × Nat} (h : b ∈ argsS.taken) : b ∈ runR := (by decide : ∀ b ∈ takenA, b ∈ runR) b (taken_eq ▸ h)

omit [Host] [End] H in
theorem trace_sub {b : BitVec 64 × Nat} (h : b ∈ traceA) : b ∈ runR := (by decide : ∀ b ∈ traceA, b ∈ runR) b h

omit [Host] [End] H in
theorem regions_eq : argRegions argsS (mS s d) = readsE ++ takenA ++ traceA := by
  rw [argRegions, reads_eq, taken_eq, trace_eq, List.append_assoc]

omit [Host] [End] H in
theorem regions_sub {r : BitVec 64 × Nat} (h : r ∈ argRegions argsS (mS s d)) : r ∈ readsE ++ runR := by
  rw [regions_eq] at h
  exact (by decide : ∀ r ∈ readsE ++ takenA ++ traceA, r ∈ readsE ++ runR) r h

omit [Host] [End] H in
/-- The layout's blocks are new blocks. -/
theorem lay_sub {b : BitVec 64 × Nat} (hb : b ∈ layoutBlocks argsS.layout (mS s d).dmem (proveBuildLoc.layout (mS s d))) : b ∈ (layoutH hpL LN).map toB := layoutE.2 b hb

omit [Host] [End] H in
/-- The caller's regions, by address. -/
theorem caller_at {r : BitVec 64 × Nat} (hr : r ∈ callerRegions argsS (mS s d)) (hq : InRange r.1 r.2 q) :
    (0x200000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (0x10100760 ≤ q.toNat ∧ q.toNat < 0x10400000) := by
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 (regions_sub hr) with hr | hr
    · have hb : ∀ r ∈ readsE, (0x200000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x220018) ∨ r ∈ runR := by decide
      rcases hb r hr with h1 | h1
      · have := inRange_bound rfl hq (by omega)
        omega
      · exact .inr (new_at (.inl h1) hq)
    · exact .inr (new_at (.inl hr) hq)
  · exact .inr (new_at (.inr (lay_sub hr)) hq)

omit [Host] [End] H in
/-- The stack and the frame, by address. -/
theorem frame_at (hS : S ≤ 0x40000) (hq : InRange (frameRegion S (mS s d)).1 (frameRegion S (mS s d)).2 q) : 0xC0000 ≤ q.toNat ∧ q.toNat < 0x100B48 := by
  have hq : InRange (rspOf (mS s d) - BitVec.ofNat 64 S) (S + 2888) q := hq
  rw [show rspOf (mS s d) = BitVec.ofNat 64 0x100000 from rfl, low_of (a := 0x100000) (by omega) (by decide)] at hq
  have := rgN hq (by omega)
  omega

/-! ## The premise -/

/-- **`WarmStart` holds at this state.** -/
theorem warm_of_grown (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    WarmStart (wrt B) S σ tbP (C scratchDtpoffLabel) progN imgN stepsN argsS 2 pE wE (scW C) (mS s d) := by
  have e8 : rspOf (mS s d) - BitVec.ofNat 64 8 = BitVec.ofNat 64 0xFFFF8 := by rw [rspS]; decide
  have fr8 : ∀ {q}, InRange (rspOf (mS s d) - BitVec.ofNat 64 8) (2888 + 8) q → 0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48 := fun {q} h ↦ by
    rw [e8] at h
    have := rgN (A := 0xFFFF8) (n := 2896) h (by decide)
    omega
  have lo : ∀ b ∈ σ.live, 0x10000020 ≤ b.1.toNat := fun b hb ↦ (H.inv.live b hb).1
  have both : ∀ {r : BitVec 64 × Nat} {q}, r ∈ frameRegion S (mS s d) :: callerRegions argsS (mS s d) → InRange r.1 r.2 q →
      (0xC0000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (0x10100760 ≤ q.toNat ∧ q.toNat < 0x10400000) := fun hr hq ↦ by
    rcases List.mem_cons.1 hr with rfl | hr
    · have := frame_at hS hq
      omega
    · have := caller_at hr hq
      omega
  exact {
    rows := rows_run
    counters := counters_run
    layout := layout_run
    admitted := admitted_run
    args := atE.atStart (liveApartE H) fun b hb ↦ (live_iff H).2 (.inl (.inl (taken_sub hb)))
    liveIn := by
      show wordOf (dE s d) (off rsp 112) 8 = wordOf (dE s d) (off pg 16) 8
      rw [wordOf_ws (b := off rsp 112) e_fr1 14 8 (by decide +kernel) (by decide) (by decide +kernel) (by decide), wordOf_ws (b := off pg 16) e_pg 2 8 (by decide) (by decide) (by decide) (by decide)]
    eight := h8
    frame := {
      low := by rw [rspS]; decide
      top := by rw [rspS]; unfold NoWrap; decide
      map := fun i hi ↦ someE H (by
        have := rgN (A := 0x100000) (n := 2888) (ProverAsm.Runtime.inRange_add hi) (by decide)
        exact Nat.lt_trans this.2 (by decide))
      own := fun i hi ho ↦ by
        have := fr8 (ProverAsm.Runtime.inRange_add hi)
        have := ownE H ho
        unfold off at this
        omega
      got := ProverAsm.Witness.WarmProve.got_off hF fun q hq ↦ by have := fr8 hq; omega
      live := fun b hb ↦ by
        have := lo b hb
        unfold Apart
        rw [e8, nat_ofNat (by decide)]
        omega }
    stackOffLive := fun b hb ↦ by
      have := lo b hb
      unfold Apart
      rw [show rspOf (mS s d) = BitVec.ofNat 64 0x100000 from rfl, low_of (a := 0x100000) (by omega) (by decide), nat_ofNat (by omega)]
      omega
    align := by rw [rspS]; decide
    df := rfl
    runtime := rtE H hF hS
    link := linkC hF
    buildLink := build_link hF
    file := (fileT hF).of_same fun _ hr _ hq ↦ fixE H hF hr hq
    loader := (loaded hF).loader.of_same fun _ hr _ hq ↦ (fixE H hF hr hq).trans ((dT_fixed hF hr hq).trans (dC_fixed hF hr hq))
    image := fun r hr ↦ ⟨fun i hi ↦ someE H (by have := img_at hF hr (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦
      ⟨fun ho ↦ by have := img_at hF hr hq; have := ownE H ho; omega, fun b hb hx ↦ by have := img_at hF hr hq; have := liveE H hb hx; omega⟩⟩
    imageOffFrame := fun q ⟨r, hr, hq⟩ ⟨r', hr', hx⟩ ↦ by
      obtain rfl := List.mem_singleton.1 hr'
      have := img_at hF hr hq
      have := frame_at hS hx
      omega
    hole := fun p hp ↦ by
      have hp : 2 ^ 62 ≤ p.toNat := hp.1
      show ((dE s d).get? p).isNone
      rw [sameE H hF (.inr ⟨by omega, free_own (by omega)⟩), dT_get, ite_eq_right (by omega)]
      rfl
    tables := (tablesE H hF).1
    built := (tablesE H hF).2
    tablesOff := fun q hq ⟨r, hr, hx⟩ ↦ by
      have hq : InRegions (gPowBlocks (dE s d)) q := hq
      rw [blocksE H hF] at hq
      have := ProverAsm.Witness.LaterCall.bufs_at hq
      have := caller_at hr hx
      omega
    owned := fun b hb ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hb with hb | hb
        · exact (live_iff H).2 (.inl (.inl (taken_sub hb)))
        · rw [trace_eq] at hb
          exact (live_iff H).2 (.inl (.inl (trace_sub hb)))
      · exact (live_iff H).2 (.inl (.inr (lay_sub hb)))
    layoutOffTaken := fun q ⟨r, hr, hq⟩ ⟨r', hr', hx⟩ ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (lay_sub hr)
      have h1 := blk_at hb
      have h2 := runR_at _ (taken_sub hr')
      have := rgN (A := b.1) (n := b.2.1) hq (by omega)
      have := inRange_bound rfl hx (by omega)
      omega
    regions := by
      rw [regions_eq]
      have hall : ∀ r ∈ readsE ++ takenA ++ traceA, NoWrap r.1 r.2 ∧ 0x200000 ≤ r.1.toNat ∧ (r ∈ readsE → r.1.toNat + r.2 ≤ 0x220018 ∨ r ∈ runR) := by unfold NoWrap; decide
      refine ⟨fun r hr ↦ ⟨⟨(hall r hr).1, ?_⟩, fun i hi ho ↦ ?_, ProverAsm.Witness.WarmProve.got_off hF fun q hq ↦ ?_⟩, ?_⟩
      · have h1 := (hall r hr).2.1
        unfold Apart
        rw [show rspOf (mS s d) = BitVec.ofNat 64 0x100000 from rfl, low_of (a := 0x100000) (by omega) (by decide), nat_ofNat (by omega)]
        omega
      · rcases List.mem_append.1 (regions_sub (s := s) (d := d) (regions_eq ▸ hr)) with hr' | hr'
        · rcases (hall r hr).2.2 hr' with h1 | h1
          swap
          · exact H.apart.1 _ ((live_iff H).2 (.inl (.inl h1))) i hi ho
          have h2 := inRange_bound rfl (ProverAsm.Runtime.inRange_add (a := r.1) hi) (by omega)
          have h3 := ownE H ho
          unfold off at h3
          omega
        · exact H.apart.1 _ ((live_iff H).2 (.inl (.inl hr'))) i hi ho
      · have := caller_at (s := s) (d := d) (List.mem_append_left _ (regions_eq ▸ hr)) hq
        omega
      · unfold Apart
        decide
    frameOff := fun q ⟨r, hr, hq⟩ ⟨r', hr', hx⟩ ↦ by
      obtain rfl := List.mem_singleton.1 hr
      have := rgN (A := 0x100000) (n := 2888) hq (by decide)
      have := caller_at (List.mem_append_left _ hr') hx
      omega
    readsOff := fun q hq ⟨r', hr', hx⟩ ↦ by
      obtain ⟨r, hr, hq⟩ := warmList_image hq
      have := img_at hF hr hq
      have := caller_at (List.mem_append_left _ (List.mem_append_left _ hr')) hx
      omega
    tbs := rfl
    offEq := rfl
    ready := readyE H hF hT
    places := fun _ ↦ placesE H hF hT
    placed := placedE H hF hT
    inTask := (show ProverAsm.Runtime.WordAt (dT G C) (tbP + addrOf inTaskDtpoffLabel) 1 0 from (entryT (B := 0) (S := 0) hF hT (by decide)).inTask).of_agree fun i hi ↦ by
      have := ProverAsm.Witness.WriterStart.task_at hF (ProverAsm.Runtime.inRange_add hi)
      exact sameE H hF (.inr ⟨by omega, free_own (by omega)⟩)
    scratchOff := fun q hq ⟨r, hr, hx⟩ ↦ by
      have := regs_low hT hq
      have := both hr hx
      omega
    offPool := fun b hb q hq hx ↦ by
      have := workE H hF hT hx
      have := both hb hq
      omega
    tlsOffImage := (ProverAsm.Witness.WriterStart.baseK hF hT hS).cells
    thread := fun _ h0 ↦ absurd h0 (not_yet H hF (by decide)) }

end

/-- **The transcript's seed is in place.** -/
theorem seed_of_grown (H : Grown G C σ d) (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x40000) :
    SeedIn S σ 2 pE wE tbP (scW C) s.1 s.2 piA (mS s d) := by
  have at_ : ∀ {q}, InRegions (seedRegions piA (mS s d)) q → 0x2000B8 ≤ q.toNat ∧ q.toNat < 0x202030 := fun {q} ⟨r, hr, hq⟩ ↦ by
    have hr : r ∈ [(pg + 184#64, 32), (piA, 48)] := hr
    have h1 := (by decide : ∀ r ∈ ([(pg + 184#64, 32), (piA, 48)] : List (BitVec 64 × Nat)), 0x2000B8 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x202030) r hr
    have := inRange_bound rfl hq (by omega)
    omega
  exact {
    slot := wordOf_ws (b := off rsp 472) (e_fr1 (s := s) (d := d)) 59 piA.toNat (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    iv := e_iv
    pi := e_pi
    noWrap := (by unfold NoWrap; decide : ∀ r ∈ ([(pg + 184#64, 32), (piA, 48)] : List (BitVec 64 × Nat)), NoWrap r.1 r.2)
    off := fun q hq ↦ by
      have h1 := at_ hq
      refine ⟨⟨fun ho ↦ ?_, fun b hb hx ↦ ?_⟩, fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have := ownE H ho
        omega
      · have := liveE H hb hx
        omega
      · have := frame_at hS hx
        omega
      · have := ProverAsm.Witness.WriterStart.task_at hF hx
        omega
    scratch := fun q hq hx ↦ by
      have := regs_low hT hq
      have := at_ hx
      omega
    offPool := fun b hb q hq hx ↦ by
      have := workE H hF hT hx
      have := at_ ⟨b, hb, hq⟩
      omega }

/-- **The caller's blocks are kept.** -/
theorem keeps_of_grown (H : Grown G C σ d) (hF : HostFacts G C) (hT : ThreadFacts C) :
    ProverAsm.Contract.Prove.EntryImage.Keeps σ 2 pE wE (scW C) argsS heldS (mS s d) where
  live b hb := (live_iff H).2 (.inr (by rw [ProverAsm.Witness.LaterCall.live_eqL]; exact List.mem_append_left _ hb))
  freed q hq := fun ⟨r, hr, hx⟩ ↦ by
    have hr : r ∈ runR := (List.mem_append.1 hr).elim taken_sub fun h ↦ trace_sub (trace_eq ▸ h)
    have := held_at hq
    have := new_at (.inl hr) hx
    omega
  scratch q hq hx := by
    have := regs_low hT hq
    have := held_at hx
    omega
  offPool b hb q hq hx := by
    have := workE H hF hT hx
    have := held_at ⟨b, hb, hq⟩
    omega

omit [Host] [End] in
/-- The layout's blocks are none of the trace's. -/
theorem lay_trace : ∀ b ∈ layoutBlocks argsS.layout (mS s d).dmem (proveBuildLoc.layout (mS s d)),
    b ∉ traceBlocks (mS s d).dmem (off (proveBuildLoc.exec (mS s d)) 56) := fun b hb hx ↦ by
  rw [trace_eq] at hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (lay_sub hb)
  have h1 := blk_at hc
  have h2 := runR_at _ (trace_sub hx)
  have h3 : (toB c).1.toNat = c.1 := nat_ofNat (by omega)
  omega

/-- **The premises on the state of the build's rows, at one state**: `WarmStart`, the lanes' buffer, the span, the transcript's seed (each one), the rate, the caller's blocks. -/
theorem warm_all_run (s : Seed) (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    ∃ σ m, WarmStart (wrt B) S σ tbP (C scratchDtpoffLabel) progN imgN stepsN argsS 2 pE wE (scW C) m ∧ argsS.LanesHeld ∧ argsS.run.span < 2 ^ 60 ∧
      SeedIn S σ 2 pE wE tbP (scW C) s.1 s.2 piA m ∧ (1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4) ∧
      ProverAsm.Contract.Prove.EntryImage.Keeps σ 2 pE wE (scW C) argsS heldS m ∧
      ∀ b ∈ layoutBlocks argsS.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) := by
  obtain ⟨σ, d, H⟩ := grown (G := G) (C := C) hF
  exact ⟨σ, mS s d, warm_of_grown H hF hT h8 hS, (by decide : lanesA ≠ 0), (by rw [show argsS.run.span = 24 from rfl]; decide), seed_of_grown H hF hT hS,
    (by decide : 1 ≤ 1 ∧ 1 ≤ 4), keeps_of_grown H hF hT, lay_trace⟩

end

#guard_axioms warm_all_run

end ProverX64V3Clmul.Runtime.Witness.BuildRun
