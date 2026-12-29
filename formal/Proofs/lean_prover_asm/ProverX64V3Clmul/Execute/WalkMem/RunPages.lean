module

public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverAsm.Contract.Layout.Build
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The `Mem`'s pages as the build reads them

- `cellAt_build`: a cell of the executor's `Mem` is the build's `Cell`, its state byte left out;
- `MemFullAt.runPage`: the clause `Contract.Prove.RunAt32.page` of each page of a `Mem` whose blocks are live. A page is
  a block that `Mem::grow`'s `calloc` handed out, and no live block is at address 0 (`LiveMapped`);
- `WalkMemRet.runPages`: `walk::<Mem>`'s return gives the clause for each page.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.TranscriptTier (Region)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan Stop ExecError walk walkEmits)
open ProverAsm.Model.Hints (GPow)

public section

/-- **A cell of the `Mem` as the build reads it**: its word's 24 bytes and its count. -/
theorem cellAt_build {d : DataMem} {a : BitVec 64} {c : ProverAsm.Model.Execute.Cell} (h : SegRun.CellAt d a c) :
    ProverAsm.Contract.Layout.CellAt d a ⟨c.word, c.count⟩ := by
  have limb : ∀ {b : BitVec 64} {k : K}, WordAt d b 8 k.lane.toNat → BytesAt d b k.toBytes := fun {b k} hw ↦ by
    have := (ProverAsm.Bus.X64.usizeAt_of_wordAt hw k.lane.toNat_lt).2
    rwa [show k.lane.toNat.toUInt64 = k.lane from UInt64.ofNat_toNat] at this
  have len : ∀ k : K, k.toBytes.length = 8 := fun k ↦ by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  refine ⟨?_, h.count⟩
  show BytesAt d a (c.word.c0.toBytes ++ c.word.c1.toBytes ++ c.word.c2.toBytes)
  refine ProverAsm.Transcript.X64Tier.BytesAt.append
    (ProverAsm.Transcript.X64Tier.BytesAt.append (limb h.c0) ?_) ?_
  · rw [len]
    exact limb h.c1
  · rw [List.length_append, len, len]
    exact limb h.c2

/-- **A page of a `Mem` whose blocks are live, as the build reads it** (`Contract.Prove.RunAt32.page`): its pointer in
the
page table, not null, its bytes not wrapping around, its `2^16` cells. -/
theorem MemFullAt.runPage {σ : RtState} {d : DataMem} {a : BitVec 64} {h : MemHdrs} {x : Mem GPow}
    (hM : MemFullAt d a h x) (hb : ∀ b ∈ h.blocks x, b ∈ σ.live) (hL : LiveMapped σ d) {p : Nat} (hp : p < x.pages) :
    UsizeAt d (off h.pt.ptr (8 * p)) (h.pg p).toNat ∧ h.pg p ≠ 0 ∧ NoWrap (h.pg p) (32 * 2 ^ 16) ∧
      ∀ i < 2 ^ 16, ProverAsm.Contract.Layout.CellAt d (off (h.pg p) (32 * i))
        ⟨(x.cells (2 ^ 16 * p + i)).word, (x.cells (2 ^ 16 * p + i)).count⟩ := by
  have hmem : (h.pg p, pageBytes) ∈ h.blocks x := by
    unfold MemHdrs.blocks pageRegs
    simp only [List.append_assoc]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩))
  obtain ⟨-, hn, h0, -⟩ := hL _ (hb _ hmem)
  refine ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt (hM.mem.pages.ptr p hp) (h.pg p).isLt, h0, hn, fun i hi ↦ ?_⟩
  have hc := hM.mem.pages.cell (2 ^ 16 * p + i) (by unfold SegRun.pageCells; omega)
  unfold SegRun.cellAddr SegRun.pageCells SegRun.cellBytes at hc
  rw [show (2 ^ 16 * p + i) / 65536 = p by omega, show (2 ^ 16 * p + i) % 65536 = i by omega] at hc
  exact cellAt_build hc

/-- **The pages at `walk::<Mem>`'s return**: where the model's walk ends without an error, the `Mem` holds its state,
and each page is as the build reads it, its pointer not null. -/
theorem WalkMemRet.runPages [Kraken.Labels] {K : MemWalkKit} {rt : Runtime} {S : Nat} {σ : RtState} {plan : Plan}
    {prog : LeanIsaProgram} {x : Mem GPow × Run × Array KeccakState} {es : List ProverAsm.Model.Trace.Emit}
    {stop : Stop} {bl : List Region} {m m' : MachineData} (h : WalkMemRet K rt S σ plan prog x es stop bl m m')
    {b : Bool} {m1 : Mem GPow} {r1 : Run} {ks1 : Array KeccakState}
    (hw : (walk plan stop x.2.2 x.1 x.2.1 : Except ExecError (Bool × Mem GPow × Run × Array KeccakState)) =
      .ok (b, m1, r1, ks1)) :
    ∃ hm : MemHdrs, MemFullAt m'.dmem (reg m .rdx) hm m1 ∧ ∀ p < m1.pages,
      UsizeAt m'.dmem (off hm.pt.ptr (8 * p)) (hm.pg p).toNat ∧ hm.pg p ≠ 0 ∧ NoWrap (hm.pg p) (32 * 2 ^ 16) ∧
        ∀ i < 2 ^ 16, ProverAsm.Contract.Layout.CellAt m'.dmem (off (hm.pg p) (32 * i))
          ⟨(m1.cells (2 ^ 16 * p + i)).word, (m1.cells (2 ^ 16 * p + i)).count⟩ := by
  obtain ⟨σ', bl', eb, tn, tb', hrt, -, -, hlive, -, -, -, hr⟩ := h
  rw [hw] at hr
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, -, -, -, -, -, -, hbl, -⟩ := hr.2.1.objs
  refine ⟨hm, hM, fun p hp ↦ hM.runPage (σ := σ') (fun c hcm ↦ (hlive c).mpr (.inr ?_)) hrt.2.2.1.2.2 hp⟩
  rw [hbl]
  simp only [List.append_assoc]
  exact List.mem_append_left _ hcm

end

#guard_axioms MemFullAt.runPage
#guard_axioms WalkMemRet.runPages

end ProverX64V3Clmul.Execute.WalkMem
