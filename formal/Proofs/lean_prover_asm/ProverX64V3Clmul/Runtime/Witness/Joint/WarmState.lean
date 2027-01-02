module

public import ProverX64V3Clmul.Runtime.Witness.Joint.WriterStart
public import ProverX64V3Clmul.Runtime.Witness.Joint.Grants
public import ProverAsm.Contract.Prove.WarmStart
public import ProverAsm.Contract.Prove.WarmEnd
import ProverAsm.Commit.X64.Finish.Nodes
public import ProverAsm.Witness.EmptyRun
import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Runtime.LibcWitness.DispatchRoom
import ProverAsm.Witness.LinkPlaced
import ProverX64V3Clmul.Runtime.Join
import ProverX64V3Clmul.Runtime.OwnFrame
import ProverX64V3Clmul.Shim.StartK.PNewPre
import ProverAsm.Heavy

/-!
# A state at directive 118 with a pool of two threads that meets `WarmStart` (x86-64)

**`warm_start_two`**: `WarmStart` holds at a state, with each of its clauses, on each host with the facts `HostFacts` and `ThreadFacts`; `warm_start_met`: on the host
`host2`, where the prover's code is placed. `warm_all_two`: at such a state the other premises of the build's rows on the state hold too: the transcript's seed (`SeedIn`, for
each seed), the rate, and the blocks that the caller keeps (`Keeps`). `WarmStops.lean` adds the code and the library.

- The pool, the runtime's base and `TABLES` are those of a later call of the prover (`FillTwo.lean`, `Witness/LaterCall.lean`): two threads, worker `1` not started.
- The run is the one of `Witness/EmptyRun.lean`: one instruction, no step, two cells of memory that are `0`. The layout is the one that `layout_of` has for it.
- The layout's heap blocks and the bytecode counts' buffer are blocks that the library hands out after the later call's (`granted`), so they are live.
- The frame is at `0x100000`, the objects that the build reads at `0x200000` to `0x220018` (`WriterStart.lean`'s addresses).

**What it does not show**: that a run of the prover comes to this state. The state is built, not reached. The trace is empty and no page of memory is there, so nothing is said of
a start that holds rows, pages or lanes.
-/

namespace ProverAsm.Witness.WarmState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE own2)
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out mapped_of w z noWrap_of)
open ProverAsm.Witness.LayoutBuild (rsp ex pg ins bk fr1Ws pgWs bkWs argsB sB trace0 length_ws usz_ws wordOf_ws vecEmpty rowsEmpty holds_z wordAt_z rowsBlocks_nil toNat_off inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add wProg)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL dL bufs own_sub)
open ProverAsm.Witness.ColdFill ProverAsm.Witness.LayoutHeap ProverAsm.Witness.EmptyRun
open ProverAsm.Witness.WriterStart (low_of ownK live_at image_where)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts)
open XmssAsm.Witness (HoldsAt)
open ProverAsm.Contract.Transcript (piBytes piWords)

set_option maxRecDepth 100000

/-- The bump value of the later call's heap. -/
local notation "hpB" => (0x10100750 : Nat)

/-- The buffer of the bytecode's counts: one `u32`. -/
local notation "bcP" => (0x10100760 : Nat)

/-- The bump value before the layout's blocks. -/
local notation "hpL" => (0x10100770 : Nat)

@[expose] public section

/-! ## The blocks -/

/-- The blocks' sizes. -/
def sizes : List Nat := 4 :: (layoutH hpL L0).map (·.2.1)

/-- The bump value after the blocks. -/
def hE : Nat := layoutN hpL L0

/-! ## The memory -/

/-- The execution's words: those of `LayoutBuild.lean`, with two cells of memory and the counts' buffer in the heap. -/
def execE : List Nat := [0, 8, 0, 2, 0, 4, 0] ++ (List.replicate 6 [0, 8, 0, 0]).flatten ++ [1, bcP, 1, 1, 0, 0]

/-- The transcript's seed: the program's digest and the public input's. -/
abbrev Seed := LeanVM.Protocol.Digest256 × LeanVM.Protocol.Digest256

/-- The address of the public input's digest. -/
abbrev piA : BitVec 64 := 0x202000

/-- The frame's first words: those of `LayoutBuild.lean`, with the public input's address at `472`. -/
def frWs : List Nat := fr1Ws.set 59 piA.toNat

/-- The frame, the objects that the build reads, the counts' buffer, the seed. -/
def entsA (s : Seed) : List Ent := [(rsp, 2432, frWs.flatMap w), (rsp + 2432#64, 208, (layoutW hpL L0).flatMap w), (rsp + 2640#64, 248, z 248),
  (pg, 24, pgWs.flatMap w), (ins, 48, z 48), (ex, 296, execE.flatMap w), (bk, 24, bkWs.flatMap w), (BitVec.ofNat 64 bcP, 4, z 4),
  (pg + 184#64, 32, LeanVM.Protocol.KeccakHash.digestBytes s.1), (piA, 48, piBytes s.2)]

/-- All regions: these and the layout's heap blocks. -/
def entsE (s : Seed) : List Ent := entsA s ++ (layoutH hpL L0).map fun b ↦ (BitVec.ofNat 64 b.1, b.2.1, b.2.2.flatMap w)

/-- The memory over the heap's `d`. Irreducible, so that no check evaluates its bytes. -/
@[irreducible] def dE (s : Seed) (d : DataMem) : DataMem := storeAll d (entsE s)

/-- The state at 118: `LayoutBuild.lean`'s registers, the rate `1` in R13. -/
def mS (s : Seed) (d : DataMem) : MachineData := { regs := { sB.regs with r13 := 1 }, dmem := dE s d, fsBase := sB.fsBase }

/-- The objects that the build reads. -/
def readsE : List (BitVec 64 × Nat) := [(ex, 296), (bk, 24), (pg, 24), (ins, 48)]

/-- The arguments. The bytes that they are read from: the objects, the counts, the layout and its blocks. -/
def argsS : BuildArgs := argsE fun p ↦ InRegions (readsE ++ [(BitVec.ofNat 64 bcP, 4), (rsp + 2432#64, 208)] ++ (layoutH hpL L0).map toB) p

end

public section

/-! ## Where the blocks are -/

theorem hE_le : hpL ≤ hE ∧ hE ≤ 0x10200000 := by
  have h1 := (layout_chain L0 hpL).le
  have h2 := layoutN_le L0 hpL
  have h3 := l0_room
  unfold hE
  omega

/-- A block of the layout, by address. -/
theorem blk_at {b : Blk} (hb : b ∈ layoutH hpL L0) : 0x10100780 ≤ b.1 ∧ b.1 + b.2.1 ≤ 0x10200000 ∧ b.2.1 = 8 * b.2.2.length := by
  have h1 := (layout_chain L0 hpL).at b hb
  have h2 := hE_le
  unfold hE at h2
  omega

theorem blocksAt_chain : ∀ {l : List Blk} {h h' : Nat}, Chain h l h' → blocksAt h (l.map (·.2.1)) = l.map toB ∧ nexts h (l.map (·.2.1)) = h' ∧ ∀ n ∈ l.map (·.2.1), 0 < n
  | [], _, _, h => ⟨rfl, h, fun _ h ↦ by cases h⟩
  | b :: l, h, h', ⟨a, h0, _, hc⟩ => by
    obtain ⟨h1, h2, h3⟩ := blocksAt_chain hc
    refine ⟨?_, h2, fun n hn ↦ ?_⟩
    · show (BitVec.ofNat 64 (h + 16), b.2.1) :: blocksAt _ (l.map (·.2.1)) = toB b :: l.map toB
      rw [h1, toB, a]
    · rcases List.mem_cons.1 hn with rfl | hn
      · exact h0
      · exact h3 n hn

theorem blocks_eq : blocksAt hpB sizes = (BitVec.ofNat 64 bcP, 4) :: (layoutH hpL L0).map toB := by
  show (BitVec.ofNat 64 (hpB + 16), 4) :: blocksAt (bumpNext hpB 4) _ = _
  rw [show bumpNext hpB 4 = hpL by decide, (blocksAt_chain (layout_chain L0 hpL)).1]

theorem nexts_eq : nexts hpB sizes = hE := by
  show nexts (bumpNext hpB 4) _ = _
  rw [show bumpNext hpB 4 = hpL by decide, (blocksAt_chain (layout_chain L0 hpL)).2.1]
  rfl

theorem sizes_pos : ∀ n ∈ sizes, 0 < n := fun n hn ↦ by
  rcases List.mem_cons.1 hn with rfl | hn
  · decide
  · exact (blocksAt_chain (layout_chain L0 hpL)).2.2 n hn

/-! ## The regions -/

variable {s : Seed}

set_option linter.unusedSectionVars false in
theorem length_pi (v : LeanVM.Protocol.Digest256) : (piBytes v).length = 48 := by simp [piBytes, piWords, LeanVM.Protocol.KeccakHash.wordBytes]

theorem entsA_at : ∀ e ∈ entsA s, e.2.2.length = e.2.1 ∧ ((0x100000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x220018) ∨ (e.1.toNat = bcP ∧ e.2.1 = 4)) := by
  have hw : ((layoutW hpL L0).flatMap w).length = 208 := by rw [length_ws, layoutW_length]
  intro e he
  simp only [entsA, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by rw [length_ws]; decide, by decide⟩
  · exact ⟨hw, .inl (by decide : 0x100000 ≤ (rsp + 2432#64).toNat ∧ (rsp + 2432#64).toNat + 208 ≤ 0x220018)⟩
  · exact ⟨List.length_replicate .., by decide⟩
  · exact ⟨by rw [length_ws]; decide, by decide⟩
  · exact ⟨List.length_replicate .., by decide⟩
  · exact ⟨by rw [length_ws]; decide, by decide⟩
  · exact ⟨by rw [length_ws]; decide, by decide⟩
  · exact ⟨List.length_replicate .., by decide⟩
  · exact ⟨ProverAsm.Commit.X64.Finish.length_digestBytes _, .inl (by decide : 0x100000 ≤ (pg + 184#64).toNat ∧ (pg + 184#64).toNat + 32 ≤ 0x220018)⟩
  · exact ⟨length_pi _, .inl (by decide : 0x100000 ≤ piA.toNat ∧ piA.toNat + 48 ≤ 0x220018)⟩

theorem entsE_at : ∀ e ∈ entsE s, e.2.2.length = e.2.1 ∧ ((0x100000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x220018) ∨ (bcP ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10200000)) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · have := entsA_at e he
    exact ⟨this.1, by omega⟩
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
    · have : ((entsA s).map fun e ↦ (e.1, e.2.1)).Pairwise fun r r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat := by
        show ([(rsp, 2432), (rsp + 2432#64, 208), (rsp + 2640#64, 248), (pg, 24), (ins, 48), (ex, 296), (bk, 24), (BitVec.ofNat 64 bcP, 4), (pg + 184#64, 32), (piA, 48)] : List (BitVec 64 × Nat)).Pairwise _
        decide
      exact List.pairwise_map.1 this
    · rw [List.pairwise_map]
      refine (layout_chain L0 hpL).apart.imp_of_mem fun {a b} ha hb h ↦ .inl ?_
      have h1 := blk_at ha
      have h2 := blk_at hb
      dsimp only
      rw [nat_ofNat (by omega), nat_ofNat (by omega)]
      exact h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      have h1 := (entsA_at a ha).2
      have h2 := blk_at hc
      dsimp only
      rw [nat_ofNat (by omega)]
      omega

/-! ## The heap with the blocks -/

section
variable [Host] [End] {G C : Label → Nat} {S B : Nat} {q : BitVec 64} {σ : RtState} {d : DataMem}

/-- **The runtime's state after the blocks**, over the later call's. -/
abbrev Grown (G C : Label → Nat) (σ : RtState) (d : DataMem) : Prop := Granted σL σ (dT G C) d (nexts hpB sizes) (blocksAt hpB sizes)

theorem heapT (hF : HostFacts G C) : HeapInv σL (dT G C) hpB :=
  (LaterCall.heapL (G := G) (C := C) hF).1.frame fun _ hp ↦ dT_heap (own2 (own_sub hp)).1

theorem grown (hF : HostFacts G C) : ∃ σ d, Grown G C σ d := by
  obtain ⟨-, h2, h3⟩ := rtT (B := 0) hF
  exact granted sizes σL (dT G C) hpB (heapT hF) h2 h3 sizes_pos (by rw [nexts_eq]; have := hE_le; omega)

omit [Host] [End] in
/-- None of these bytes is the runtime's. -/
theorem free_own (h : q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat ∨
    ((0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000380) ∧ ¬ (0x10000300 ≤ q.toNat ∧ q.toNat < 0x10000310) ∧ ¬ (0x10000340 ≤ q.toNat ∧ q.toNat < 0x10000350)) ∨
    (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428)) : ¬ σL.own q := fun ho ↦ by
  have := own2 (own_sub ho)
  omega

theorem bufs_own (hF : HostFacts G C) (h : InRegions bufs q) : ¬ σL.own q := by
  obtain ⟨b, hb, hq⟩ := h
  have hl : b ∈ σL.live := by
    rw [LaterCall.live_eqL]
    simp only [bufs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact (rtT (B := 0) hF).2.1.1 b hl i hi

section
variable (H : Grown G C σ d)
include H

theorem live_iff {b : BitVec 64 × Nat} : b ∈ σ.live ↔ (b = (BitVec.ofNat 64 bcP, 4) ∨ b ∈ (layoutH hpL L0).map toB) ∨ b ∈ σL.live := by
  rw [H.live b, blocks_eq, List.mem_cons]

omit [Host] [End] H in
/-- A new block, by address. -/
theorem new_at {b : BitVec 64 × Nat} (hb : b = (BitVec.ofNat 64 bcP, 4) ∨ b ∈ (layoutH hpL L0).map toB) (h : InRange b.1 b.2 q) : bcP ≤ q.toNat ∧ q.toNat < 0x10200000 := by
  rcases hb with rfl | hb
  · have := rgN (A := bcP) (n := 4) h (by decide)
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
theorem ent_at {e : Ent} (he : e ∈ entsE s) (h : InRange e.1 e.2.1 q) : (0x100000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (bcP ≤ q.toNat ∧ q.toNat < 0x10200000) := by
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
  have key : ∀ b : BitVec 64 × Nat, (b = (BitVec.ofNat 64 bcP, 4) ∨ b ∈ (layoutH hpL L0).map toB) → ¬ InRange b.1 b.2 q := fun b hb hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact H.apart.1 b ((live_iff H).2 (.inl hb)) i hi h
  rcases List.mem_append.1 he with he | he
  · rcases (entsA_at e he).2 with h2 | ⟨h2, h3⟩
    · have := inRange_bound rfl hx (by omega)
      omega
    · have e1 : e.1 = BitVec.ofNat 64 bcP := BitVec.eq_of_toNat_eq (by rw [h2]; decide)
      rw [e1, h3] at hx
      exact key _ (.inl rfl) hx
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
theorem entA {e : Ent} (i : Nat) (h : (entsA s)[i]? = some e) : HoldsAt (dE s d) e.1 e.2.2 := holdE (List.mem_append_left _ (List.mem_of_getElem? h))

omit [Host] [End] H in
theorem e_fr1 : HoldsAt (dE s d) rsp (frWs.flatMap w) := entA (e := (rsp, 2432, frWs.flatMap w)) 0 rfl
omit [Host] [End] H in
theorem e_lay : HoldsAt (dE s d) (BitVec.ofNat 64 0x100980) ((layoutW hpL L0).flatMap w) := entA (e := (rsp + 2432#64, 208, (layoutW hpL L0).flatMap w)) 1 rfl
omit [Host] [End] H in
theorem e_pg : HoldsAt (dE s d) pg (pgWs.flatMap w) := entA (e := (pg, 24, pgWs.flatMap w)) 3 rfl
omit [Host] [End] H in
theorem e_ins : HoldsAt (dE s d) ins (z 48) := entA (e := (ins, 48, z 48)) 4 rfl
omit [Host] [End] H in
theorem e_ex : HoldsAt (dE s d) ex (execE.flatMap w) := entA (e := (ex, 296, execE.flatMap w)) 5 rfl
omit [Host] [End] H in
theorem e_bk : HoldsAt (dE s d) bk (bkWs.flatMap w) := entA (e := (bk, 24, bkWs.flatMap w)) 6 rfl
omit [Host] [End] H in
theorem e_bc : HoldsAt (dE s d) (BitVec.ofNat 64 bcP) (z 4) := entA (e := (BitVec.ofNat 64 bcP, 4, z 4)) 7 rfl

omit [Host] [End] H in
theorem e_iv : HoldsAt (dE s d) (pg + 184#64) (LeanVM.Protocol.KeccakHash.digestBytes s.1) := entA (s := s) (e := (pg + 184#64, 32, LeanVM.Protocol.KeccakHash.digestBytes s.1)) 8 rfl
omit [Host] [End] H in
theorem e_pi : HoldsAt (dE s d) piA (piBytes s.2) := entA (s := s) (e := (piA, 48, piBytes s.2)) 9 rfl

omit [Host] [End] H in
/-- **The layout is in memory, and its blocks are the library's.** -/
theorem layoutE : LayoutAt (dE s d) (rsp + 2432#64) L0 ∧ ∀ b ∈ layoutBlocks L0 (dE s d) (rsp + 2432#64), b ∈ (layoutH hpL L0).map toB := by
  have h := hE_le
  unfold hE at h
  refine layout_ok (a := 0x100980) (h := hpL) e_lay (fun b hb ↦ ?_) l0_small (by decide) (by omega)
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
  refine absurd (hw.of_agree fun j hj ↦ ?_) (WarmProve.not_started (G := G) (C := C) hi)
  have := ha i hi j hj
  rw [sameE H hF (.inr ⟨by omega, free_own (by omega)⟩), dT_heap (by omega)]
  exact (LaterCall.dL_high hF (by omega) (by omega)).symm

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

omit [End] H in
theorem tls_at (hT : ThreadFacts C) {i : Nat} (hi : i < 2) (h : TlsByte (scW C) i q) :
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := by
  rcases h with h | h
  · exact regs_low hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩
  · exact word_at hT hi h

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
  (WarmProve.pool_places (G := G) hF hT).of_mem ⟨H.threads.1.trans rfl, H.threads.2.trans rfl⟩ fun q hq ↦
    (ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ q hq ↦ by
      have h := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
      rw [arrE H hF q hq, dT_heap (by omega)]
      exact LaterCall.dL_high hF (by omega) (by omega)) q).mp hq

/-! ## `TABLES` -/

theorem gptE (hF : HostFacts G C) {i : Nat} (hi : i < 56) : (dE s d).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (dT G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
  have := static_low hF two_statics.2.1 (ProverAsm.Runtime.inRange_add hi)
  dsimp only at this
  exact sameE H hF (.inr ⟨by omega, free_own (by omega)⟩)

theorem blocksE (hF : HostFacts G C) : gPowBlocks (dE s d) = bufs := (gPowBlocks_same fun _ hi ↦ gptE H hF hi).trans (blocksT hF)

theorem tablesE (hF : HostFacts G C) : GPowTablesAt σ (dE s d) ∧ TablesBuilt (dE s d) := by
  have h := gPowTables_same (tablesT hF).1 (fun _ hi ↦ gptE (s := s) H hF hi) fun q hq ↦ by
    rw [blocksT hF] at hq
    have := LaterCall.bufs_at hq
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

omit [End] H in
/-- A byte of the image, by address. -/
theorem img_at (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ imageList tbP) (hq : InRange r.1 r.2 q) :
    q.toNat < 4744 ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := by
  rcases List.mem_append.1 hr with hr | hr
  · have := image_where hF hr hq
    omega
  · obtain ⟨A, e, h1, h2⟩ := cell_at hF hr
    rw [e] at hq
    have := rgN hq (by omega)
    omega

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
theorem atE : argsS.At proveBuildLoc (mS s d) (dE s d) := by
  have hex := e_ex (s := s) (d := d)
  have hpg := e_pg (s := s) (d := d)
  have hins := e_ins (s := s) (d := d)
  have hbk := e_bk (s := s) (d := d)
  rw [BuildArgs.At, exec_mS, show proveBuildLoc.blocks (mS s d) = bk from rfl, show proveBuildLoc.program (mS s d) = pg from rfl, show proveBuildLoc.layout (mS s d) = rsp + 2432#64 from rfl]
  refine ⟨⟨⟨by unfold NoWrap; decide, usz_ws hex 3 _ (by decide) (by decide) (by decide) (by decide),
      vecEmpty hex 0 (by decide) (by decide) (by decide) (by decide) (by decide), by unfold NoWrap; decide,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    usz_ws hex 0 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 4 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 5 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 6 _ (by decide) (by decide) (by decide) (by decide),
    ⟨rowsEmpty _ _ hex 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      ⟨BitVec.ofNat 64 bcP, ⟨1, usz_ws hex 31 _ (by decide) (by decide) (by decide) (by decide), usz_ws hex 32 _ (by decide) (by decide) (by decide) (by decide),
        usz_ws hex 33 _ (by decide) (by decide) (by decide) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩, fun i hi ↦ by
          have hi : i < 1 := hi
          obtain rfl : i = 0 := by omega
          exact wordAt_z e_bc 0 4 (by decide) (by decide)⟩,
      usz_ws hex 34 _ (by decide) (by decide) (by decide) (by decide)⟩,
    usz_ws hex 35 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 36 _ (by decide) (by decide) (by decide) (by decide)⟩, ?_, ?_,
    usz_ws hbk 0 _ (by decide) (by decide) (by decide) (by decide), ?_⟩
  · refine ⟨ins, ⟨1, usz_ws hpg 0 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws hpg 1 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws hpg 2 _ (by decide) (by decide) (by decide) (by decide), by decide, by decide, by decide, by decide⟩, fun i hi ↦ ?_⟩
    have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact ⟨mapped_of hins 48 (by decide), by unfold NoWrap; decide, holds_z hins 0 1 (by decide) (by decide),
      wordAt_z hins 4 4 (by decide) (by decide), wordAt_z hins 8 4 (by decide) (by decide), wordAt_z hins 12 4 (by decide) (by decide)⟩
  · exact ⟨vecEmpty hbk 0 (by decide) (by decide) (by decide) (by decide) (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact layoutE.1

omit [Host] [End] H in
theorem reads_eq : buildReads proveBuildLoc (mS s d) = readsE := by
  have h8 : wordOf (mS s d).dmem (off pg 8) 8 = ins.toNat := wordOf_ws (b := off pg 8) e_pg 1 _ (by decide) (by decide) (by decide) (by decide)
  have h16 : wordOf (mS s d).dmem (off pg 16) 8 = 1 := wordOf_ws (b := off pg 16) e_pg 2 1 (by decide) (by decide) (by decide) (by decide)
  rw [buildReads, exec_mS, show proveBuildLoc.blocks (mS s d) = bk from rfl, show proveBuildLoc.program (mS s d) = pg from rfl, h8, h16]
  rfl

omit [Host] [End] H in
theorem trace_eq : traceBlocks (mS s d).dmem (off (proveBuildLoc.exec (mS s d)) 56) = [(BitVec.ofNat 64 bcP, 4)] := by
  rw [exec_mS]
  show traceBlocks (dE s d) (off ex 56) = _
  have e := fun k (hk : k < execE.length) (b : BitVec 64) (hb : b = ex + BitVec.ofNat 64 (8 * k)) ↦
    wordOf_ws (n := execE[k]) (e_ex (s := s) (d := d)) k hk hb rfl ((by decide : ∀ x ∈ execE, x < 2 ^ 64) _ (List.getElem_mem hk))
  rw [traceBlocks,
    rowsBlocks_nil ((e 7 (by decide) (off ex 56) (by decide)).trans rfl) ((e 9 (by decide) (off (off ex 56) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 11 (by decide) (off (off ex 56) 32) (by decide)).trans rfl) ((e 13 (by decide) (off (off (off ex 56) 32) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 15 (by decide) (off (off ex 56) 64) (by decide)).trans rfl) ((e 17 (by decide) (off (off (off ex 56) 64) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 19 (by decide) (off (off ex 56) 96) (by decide)).trans rfl) ((e 21 (by decide) (off (off (off ex 56) 96) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 23 (by decide) (off (off ex 56) 128) (by decide)).trans rfl) ((e 25 (by decide) (off (off (off ex 56) 128) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 27 (by decide) (off (off ex 56) 160) (by decide)).trans rfl) ((e 29 (by decide) (off (off (off ex 56) 160) 16) (by decide)).trans rfl),
    ownedBlock, e 31 (by decide) (off (off ex 56) 192) (by decide), e 32 (by decide) (off (off (off ex 56) 192) 8) (by decide)]
  rfl

omit [Host] [End] H in
theorem taken_eq : argsS.taken = [] := taken_empty

omit [Host] [End] H in
theorem regions_eq : argRegions argsS (mS s d) = readsE ++ [(BitVec.ofNat 64 bcP, 4)] := by
  rw [argRegions, reads_eq, taken_eq, trace_eq]
  rfl

omit [Host] [End] H in
/-- The layout's blocks are new blocks. -/
theorem lay_sub {b : BitVec 64 × Nat} (hb : b ∈ layoutBlocks argsS.layout (mS s d).dmem (proveBuildLoc.layout (mS s d))) : b ∈ (layoutH hpL L0).map toB := layoutE.2 b hb

omit [Host] [End] H in
/-- The caller's regions, by address. -/
theorem caller_at {r : BitVec 64 × Nat} (hr : r ∈ callerRegions argsS (mS s d)) (hq : InRange r.1 r.2 q) :
    (0x200000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (bcP ≤ q.toNat ∧ q.toNat < 0x10200000) := by
  rcases List.mem_append.1 hr with hr | hr
  · rw [regions_eq] at hr
    rcases List.mem_append.1 hr with hr | hr
    · have hb : ∀ r ∈ readsE, 0x200000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x220018 := by decide
      have h1 := hb r hr
      have := inRange_bound rfl hq (by omega)
      omega
    · exact .inr (new_at (.inl (List.mem_singleton.1 hr)) hq)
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
    WarmStart (wrt B) S σ tbP (C scratchDtpoffLabel) wProg img0 #[] argsS 2 pE wE (scW C) (mS s d) := by
  have e8 : rspOf (mS s d) - BitVec.ofNat 64 8 = BitVec.ofNat 64 0xFFFF8 := by rw [rspS]; decide
  have fr8 : ∀ {q}, InRange (rspOf (mS s d) - BitVec.ofNat 64 8) (2888 + 8) q → 0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48 := fun {q} h ↦ by
    rw [e8] at h
    have := rgN (A := 0xFFFF8) (n := 2896) h (by decide)
    omega
  have lo : ∀ b ∈ σ.live, 0x10000020 ≤ b.1.toNat := fun b hb ↦ (H.inv.live b hb).1
  have both : ∀ {r : BitVec 64 × Nat} {q}, r ∈ frameRegion S (mS s d) :: callerRegions argsS (mS s d) → InRange r.1 r.2 q →
      (0xC0000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (bcP ≤ q.toNat ∧ q.toNat < 0x10200000) := fun hr hq ↦ by
    rcases List.mem_cons.1 hr with rfl | hr
    · have := frame_at hS hq
      omega
    · have := caller_at hr hq
      omega
  exact {
    rows := rows_empty
    counters := counters_empty
    layout := layout_empty
    admitted := admitted_empty
    args := atE.atStart (liveApartE H) fun b hb ↦ by rw [taken_eq] at hb; exact absurd hb List.not_mem_nil
    liveIn := by
      show wordOf (dE s d) (off rsp 112) 8 = wordOf (dE s d) (off pg 16) 8
      rw [wordOf_ws (b := off rsp 112) e_fr1 14 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide), wordOf_ws (b := off pg 16) e_pg 2 1 (by decide) (by decide) (by decide) (by decide)]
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
      got := WarmProve.got_off hF fun q hq ↦ by have := fr8 hq; omega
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
      have := LaterCall.bufs_at hq
      have := caller_at hr hx
      omega
    owned := fun b hb ↦ by
      rw [taken_eq, trace_eq, List.nil_append] at hb
      exact (live_iff H).2 (.inl ((List.mem_append.1 hb).imp List.mem_singleton.1 lay_sub))
    layoutOffTaken := fun q _ ⟨r, hr, _⟩ ↦ by
      rw [taken_eq] at hr
      exact absurd hr List.not_mem_nil
    regions := by
      rw [regions_eq]
      refine ⟨fun r hr ↦ ⟨⟨?_, ?_⟩, fun i hi ho ↦ ?_, WarmProve.got_off hF fun q hq ↦ ?_⟩, ?_⟩
      · exact (by unfold NoWrap; decide : ∀ r ∈ readsE ++ [(BitVec.ofNat 64 bcP, 4)], NoWrap r.1 r.2) r hr
      · have h1 : 0x200000 ≤ r.1.toNat := (by decide : ∀ r ∈ readsE ++ [(BitVec.ofNat 64 bcP, 4)], 0x200000 ≤ r.1.toNat) r hr
        unfold Apart
        rw [show rspOf (mS s d) = BitVec.ofNat 64 0x100000 from rfl, low_of (a := 0x100000) (by omega) (by decide), nat_ofNat (by omega)]
        omega
      · rcases List.mem_append.1 hr with hr | hr
        · have h1 := (by decide : ∀ r ∈ readsE, r.1.toNat + r.2 ≤ 0x220018) r hr
          have h2 := inRange_bound rfl (ProverAsm.Runtime.inRange_add (a := r.1) hi) (by omega)
          have h3 := ownE H ho
          unfold off at h3
          omega
        · obtain rfl := List.mem_singleton.1 hr
          exact H.apart.1 _ ((live_iff H).2 (.inl (.inl rfl))) i hi ho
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
      have := WriterStart.task_at hF (ProverAsm.Runtime.inRange_add hi)
      exact sameE H hF (.inr ⟨by omega, free_own (by omega)⟩)
    scratchOff := fun q hq ⟨r, hr, hx⟩ ↦ by
      have := regs_low hT hq
      have := both hr hx
      omega
    offPool := fun b hb q hq hx ↦ by
      have := workE H hF hT hx
      have := both hb hq
      omega
    tlsOffImage := (WriterStart.baseK hF hT hS).cells
    thread := fun _ h0 ↦ absurd h0 (not_yet H hF (by decide)) }

end

/-- The blocks that the caller keeps: `TABLES`' buffers and the input's block. -/
abbrev heldS : List (BitVec 64 × Nat) := [LaterCall.inputBlock, (0x100804E0#64, 0x80000), (0x100004D0#64, 0x80000)]

omit [Host] [End] in
theorem held_at (hq : InRegions heldS q) : 0x100004D0 ≤ q.toNat ∧ q.toNat < 0x10100750 := by
  obtain ⟨r, hr, hq⟩ := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · have := rgN (A := 0x101004F0) (n := 0x260) hq (by decide)
    omega
  · have := rgN (A := 0x100804E0) (n := 0x80000) hq (by decide)
    omega
  · have := rgN (A := 0x100004D0) (n := 0x80000) hq (by decide)
    omega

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
      · have := WriterStart.task_at hF hx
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
  live b hb := (live_iff H).2 (.inr (by rw [LaterCall.live_eqL]; exact List.mem_append_left _ hb))
  freed q hq := fun ⟨r, hr, hx⟩ ↦ by
    rw [taken_eq, trace_eq, List.nil_append] at hr
    have := held_at hq
    have := new_at (.inl (List.mem_singleton.1 hr)) hx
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
  obtain ⟨c, hc, e⟩ := List.mem_map.1 (lay_sub hb)
  have h1 := blk_at hc
  have h2 := congrArg (·.1.toNat) (e.trans (List.mem_singleton.1 hx))
  have h2 : (BitVec.ofNat 64 c.1).toNat = (BitVec.ofNat 64 bcP).toNat := h2
  rw [nat_ofNat (by omega), nat_ofNat (by decide)] at h2
  omega

/-- **The premises on the state of the build's rows, at one state**: `WarmStart`, the lanes' buffer, the span, the transcript's seed (each one), the rate, the caller's blocks. -/
theorem warm_all_two (s : Seed) (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    ∃ σ m, WarmStart (wrt B) S σ tbP (C scratchDtpoffLabel) wProg img0 #[] argsS 2 pE wE (scW C) m ∧ argsS.LanesHeld ∧ argsS.run.span < 2 ^ 60 ∧
      SeedIn S σ 2 pE wE tbP (scW C) s.1 s.2 piA m ∧ (1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4) ∧
      ProverAsm.Contract.Prove.EntryImage.Keeps σ 2 pE wE (scW C) argsS heldS m ∧
      ∀ b ∈ layoutBlocks argsS.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) := by
  obtain ⟨σ, d, H⟩ := grown (G := G) (C := C) hF
  exact ⟨σ, mS s d, warm_of_grown H hF hT h8 hS, (by decide : (8 : BitVec 64) ≠ 0), (by decide : max (max 0 1) 1 < 2 ^ 60), seed_of_grown H hF hT hS,
    (by decide : 1 ≤ 1 ∧ 1 ≤ 4), keeps_of_grown H hF hT, lay_trace⟩

/-- **A state at 118 with a pool of two threads that meets `WarmStart`**, on each host with the facts. -/
theorem warm_start_two (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    ∃ σ m, WarmStart (wrt B) S σ tbP (C scratchDtpoffLabel) wProg img0 #[] argsS 2 pE wE (scW C) m := by
  obtain ⟨σ, d, H⟩ := grown (G := G) (C := C) hF
  exact ⟨σ, mS (default, default) d, warm_of_grown H hF hT h8 hS⟩

end

end

/-! ## On the host -/

public section

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **`WarmStart` is met on `host2`**, for each stack of the C library and each stack of the build from `8` to `0x40000` bytes. -/
theorem warm_start_met {S B : Nat} (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    ∃ σ tb off a T pool wp sc m, 2 ≤ T ∧ WarmStart (wrt B) S σ tb off wProg img0 #[] a T pool wp sc m := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨σ, m, h⟩ := warm_start_two (B := B) hostFacts2 threads2 h8 hS
  exact ⟨σ, _, _, _, 2, _, _, _, m, Nat.le_refl 2, h⟩

end

#guard_axioms warm_all_two
#guard_axioms warm_start_two
#guard_axioms warm_start_met

end ProverAsm.Witness.WarmState
