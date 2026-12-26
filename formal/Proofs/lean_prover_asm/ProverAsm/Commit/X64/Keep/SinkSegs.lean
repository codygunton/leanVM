module

public import ProverAsm.Commit.X64.Keep.SegStartRep
public import ProverAsm.Commit.X64.Keep.SinkExcl
public import ProverAsm.Commit.X64.Keep.SinkRealize

/-!
# The Merkle sink's segments after the claim

`SinkWin.Segs` for the boundaries `SinkWin.Case`: right after the claim (`1`, `ClaimB`); right after a `lock xadd` that
filled its unit or left it short, or returned (`2` to `65`, `FillB`, `DoneB`, `RetDone`); returned (`66`, `RetDone`).

- `seg`: from `1` the block's hashing and first climb (`claimed_seg`); from `2` to `65` a round (`fill_seg`), the return
  after an arrival short of its unit (`done_seg`), or nothing (`RetDone.seg`);
- `stable`: `ClaimB.stable`, `FillRun.stable`, `DoneRun.stable`;
- `done`: `RetDone`;
- `excl`: `merkle_excl`.

`SinkWin.Env` holds what these need of the window beyond `SinkWin.Ok`: the program's functions placed, the callees'
confined contracts and the stack they need, the builder's levels and tables, and the blocks' rows as the model's.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime
  ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Statement.Keccak (hashManyStack leafHashStack)
open ProverAsm.Keccak.X64 (HashManySpecIn)

@[expose] public section

/-! ## The segments' steps -/

/-- The segment after the claim is three steps, each of the next `63` two, the last one. -/
theorem blockSegs_getD {α : Type} (f : α → α) {b : Nat} (h1 : 1 ≤ b) (h2 : b < 66) :
    (blockSegs f).getD b [] = if b = 1 then [f, f, f] else if b = 65 then [f] else [f, f] := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  unfold blockSegs
  rw [List.getD_cons_succ]
  cases b with
  | zero => rfl
  | succ b =>
    rw [List.getD_cons_succ, ite_eq_right (by omega), List.getD_eq_getElem?_getD]
    by_cases hb : b < 63
    · rw [List.getElem?_append_left (by simpa using hb), List.getElem?_replicate, ite_eq_left hb,
        ite_eq_right (by omega)]
      rfl
    · obtain rfl : b = 63 := by omega
      rw [List.getElem?_append_right (by simp)]
      simp

section
variable [Host] {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {cx : Ctx} {p np up : BitVec 64} {uptr : Nat → BitVec 64}
  {N cut : Nat} {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {first0 wt : Nat} {f : Nat} {xs : List K}

/-- The call's stack is mapped at its entry, by `absorb`'s precondition after the closure's tail jump. -/
theorem DoneRun.stack_mapped {Rd Wr : BitVec 64 → Prop} {m : MachineData} {st : MachineState}
    (h : DoneRun rt S Rd Wr m st) {q : BitVec 64} (hq : scratchRet m S q) : (m.dmem.get? q).isSome := by
  obtain ⟨m1, ka, kq, lanes, σA, st0, np, up, ups, fp, done0, first, xs, C, Out, Hc, g, -, -, ht, hpre, -⟩ := h
  have hq1 : scratchRet m1 S q := by unfold scratchRet at hq ⊢; rw [Sink.rspOf_tail ht]; exact hq
  have h1 := scratchRet_isSome (Absorb.apre_rt hpre).1 hq1
  rwa [ht.1] at h1

/-- **The return after an arrival short of its unit**: from `DoneB` the call returns (`DoneRun.ret`), at `RetDone` of
the model's state itself, memory changed only on the call's stack. -/
theorem done_seg (hL : Layout p np uptr N cut Arena Free) (hJh : ∀ q, Hdr p q ∨ InBuilder np uptr N cut q → J q)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {Rd Wr : BitVec 64 → Prop} {c : Claim}
    {i : Nat} {m0 : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h : DoneB rt S sink J H j f xs (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) Rd Wr c
      (first0 + i) m0 st s) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun st₁ ↦
      RetDone rt H (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) first0 c i m0 st₁ s ∧
        CallF rt S sink J H j f xs m0 st₁.data.dmem ∧ Moved S np uptr N cut m0 st.data.dmem st₁.data.dmem) st := by
  obtain ⟨⟨σ₀, hcall, hfresh⟩, hrep, hlater, hdone, hrun⟩ := h
  refine hrun.ret.monoR fun st₁ ⟨h1, h2, h3, h4, h5⟩ ↦ ?_
  obtain ⟨hrt, -, -, -, -, -, -, hsJ, -, -, -, -, -, -, -, hHS⟩ := id hcall
  have hk : Kept st.data.dmem st₁.data.dmem := fun q hq ↦ by
    by_cases hs : scratchRet m0 S q
    · exact h3.2 q (DoneRun.stack_mapped hrun hs)
    · rw [h5 q hs]; exact hq
  have hout : ∀ q, ¬ scratchRet m0 S q → ¬ InBuilder np uptr N cut q → st₁.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq _ ↦ h5 q hq
  have hcf : CallF rt S sink J H j f xs m0 st₁.data.dmem := callF_own hL hJh hHr hcall hfresh hk hout
  obtain ⟨σ₁, hc1, -⟩ := id hcf
  obtain ⟨⟨-, hinv, hla, -, hgs, -⟩, -, -, -, -, -, -, -, -, hHl, -⟩ := hc1
  have hrep' := sinkRep_reads (fun q hq ↦ hJh q (.inl hq)) hHr hrep hk fun q hq ↦ h5 q fun hs ↦ by
    rcases hq with hq | ⟨bb, hbb, hin⟩
    · exact hsJ q hs hq
    · exact hHS bb hbb q hin hs
  exact ⟨⟨⟨⟨h1, h2, h3, h4, σ₁, ⟨hinv, hla, hgs⟩, hHl⟩, fun t' ht' ↦ hlater t' (by omega), hrep'⟩, hdone⟩, hcf, hk,
    fun q hq ↦ hout q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h)⟩

end

/-! ## The window's boundaries after the claim -/

/-- **What the sink's segments need of the window beyond `SinkWin.Ok`**: the program's placement and tables, the
callees' confined contracts with their stacks, the builder's levels, and the blocks' rows as the model's. Producers: the
tables and the levels from `CommitPre` (`Keep/Layout.lean`), the placement from the linked program, the contracts from
`LeafHash`, `HashMany` (owners of `Absorb/In.lean`'s callees), the shape and the rows from the site's `Ctx`. -/
structure SinkWin.Env [Host] (W : SinkWin) (sb : List UInt8) (ups : List (BitVec 64)) (kq Sl Sh Sm Sc S0 : Nat) :
    Prop where
  tabs : ∀ t ∈ absorbTabs sb, t ∈ W.tabs
  slot : sb.length = 8
  vtable : ∀ d, BytesAt d claimOnceSlot.1 sb → ClaimOnceVtableAt d
  align : ∀ t ∈ absorbTables, (Kraken.label! t.1).toBitVec.toNat % ProverAsm.Statement.tableAlign t.1 = 0
  len : ups.length = Nat.log2 W.N + 1
  uptr : ∀ j (hj : j < ups.length), W.uptr j = ups[j]
  nodes : 32 * ((2 * W.N) >>> W.cut - 1) < 2 ^ 63
  lh : W.cx.lh = W.lh
  leaf : LeafOk W.lh
  perm : W.cx.π = keccakF1600
  lanes : W.cx.sh.lanes = 4
  fit : W.first0 + W.wt ≤ W.cx.G0
  words : 0 < W.aT.numNtts
  words63 : 8 * (2 ^ W.cx.sh.b * W.aT.numNtts) < 2 ^ 63
  rows : ∀ i < W.wt, W.cx.rows (W.first0 + i) = rowsOf W.lh.rowBytes (W.blkR (W.row i))
  placed : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq
  leafSpec : W.rt.budget ≤ Sl ∧ LeafHash.LeafHashSpecIn Sl
  leafStack : leafHashStack Sl + Absorb.fsz ≤ W.S
  hashSpec : W.rt.budget ≤ Sh ∧ HashManySpecIn Sh
  hashStack : hashManyStack Sh + Absorb.fsz ≤ W.S
  memStack : W.rt.budget ≤ Sm ∧ Sm + Absorb.fsz ≤ W.S
  climbStack : Sc + Absorb.fsz ≤ W.S
  climbSpec : W.rt.budget ≤ S0 ∧ HashManySpecIn S0
  climbFits : Complete.fsz + hashManyStack S0 ≤ Sc

namespace SinkWin

section
variable [Host] (W : SinkWin)

/-- What the call of block `i` still reads at `DoneB`: the sets of every later boundary hold it. -/
def RdD (m0 : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m0 W.S q ∨ InRange W.p mbBytes q ∨
    (∃ j ≤ Nat.log2 W.N, InRange (W.units + BitVec.ofNat 64 (16 * j)) 16 q) ∨
    (∃ t ∈ W.tabs, InRange t.1 t.2.length q) ∨ InRange (gotAddr "memcpy") 8 q

/-- **The boundary `b ≥ 1` of the sink's call** for block `i` of claim `c`: `1` right after the claim; `2` to `65` right
after a `lock xadd`, which filled its unit or left it short, or returned; `66` returned. -/
def Case (c : Claim) (i : Nat) (m0 : MachineData) (b : Nat) (st : MachineState) (s : St) : Prop :=
  if b = 1 then ClaimB W.rt W.S W.sink W.J W.H W.job (W.row i) (W.blkR (W.row i)) W.Rep W.cx W.N W.cut W.lh c
    (W.first0 + i) m0 st s
  else (b < 66 ∧ (FillB W.rt W.S W.sink W.J W.H W.job (W.row i) (W.blkR (W.row i)) W.Rep W.N W.cut c (W.first0 + i)
      (b - 1) m0 st s ∨
    DoneB W.rt W.S W.sink W.J W.H W.job (W.row i) (W.blkR (W.row i)) W.Rep (W.RdD m0) (scratchRet m0 W.S) c
      (W.first0 + i) m0 st s)) ∨ RetDone W.rt W.H W.Rep W.first0 c i m0 st s

variable {W}

/-- `RdD` is within the reads of every boundary. -/
theorem rdD_rd {c : Claim} {i : Nat} {m0 : MachineData} {b : Nat} {s : St} {q : BitVec 64} (h : W.RdD m0 q) :
    W.Rd c i m0 b s q := by
  rcases h with h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨"memcpy", by simp, h⟩)))))

variable {sb : List UInt8} {ups : List (BitVec 64)} {kq Sl Sh Sm Sc S0 : Nat}

omit [Host] in
/-- The levels' slices, one after the other. -/
theorem units_slice {units q : BitVec 64} {n : Nat} (h : InRange units (16 * (n + 1)) q) :
    ∃ j ≤ n, InRange (units + BitVec.ofNat 64 (16 * j)) 16 q := by
  have hk : (q - units).toNat < 16 * (n + 1) := h
  refine ⟨(q - units).toNat / 16, by omega, ?_⟩
  have e : units + BitVec.ofNat 64 (16 * ((q - units).toNat / 16)) + BitVec.ofNat 64 ((q - units).toNat % 16) = q := by
    rw [add_ofNat_add, Nat.div_add_mod]
    exact (eq_add_of_inRange h).symm
  have hin := Runtime.inRange_add (a := units + BitVec.ofNat 64 (16 * ((q - units).toNat / 16))) (n := 16)
    (Nat.mod_lt (q - units).toNat (by decide))
  rwa [e] at hin

/-- What `absorb` and `complete` read of the builder, their tables and GOT slot are in `RdD`. -/
theorem Env.rdD (hE : W.Env sb ups kq Sl Sh Sm Sc S0) {m0 : MachineData} {q : BitVec 64}
    (h : scratchRet m0 W.S q ∨ InRange W.p 328 q ∨ InRange W.units (16 * ups.length) q ∨
      (∃ t ∈ ProverAsm.Statement.tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q) :
    W.RdD m0 q := by
  rcases h with h | h | h | ⟨t, ht, h⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · rw [hE.len] at h
    exact .inr (.inr (.inl (units_slice h)))
  · refine .inr (.inr (.inr (.inl ?_)))
    have ht' : t ∈ (absorbTabs sb).map fun t ↦ (t.1, t.2.length) := by
      rw [absorbTabs_regions hE.slot]; exact List.mem_append_left _ ht
    obtain ⟨t', h', rfl⟩ := List.mem_map.mp ht'
    exact ⟨t', hE.tabs t' h', h⟩
  · exact .inr (.inr (.inr (.inr h)))

omit [Host] in
/-- The place's nodes that its next segment writes or reads are the builder's nodes. -/
theorem held_nodes (m : MachineData) (hlanes : W.cx.sh.lanes = 4) {M : DataMem} {s : St} (hrep : W.Rep M s)
    {c : Claim} {t : Nat} {pc : AbsorbPc} (hpc : s.2 c t = some pc) (hg : AtGroup pc) :
    ∀ q, (heldWr W.np W.N W.cut (some pc) q → InNodes W.np W.N W.cut q) ∧
      (heldRd W.np W.N W.cut (some pc) q → InNodes W.np W.N W.cut q) := by
  obtain ⟨hI, d0, x, hR, -, -⟩ := hrep.1
  obtain ⟨B0, Cc, B, φ, hrun⟩ := hR.2.2.2.2.2
  have hNh : W.N = 2 ^ W.cx.sh.h := hR.1.numLeaves_eq.symm.trans hrun.inv.numLeaves
  have hcut : W.cut = W.cx.sh.c := hR.1.cut_eq.symm.trans hrun.inv.cut
  let C : Complete.Call := ⟨0, 0, m, { x.1 with numLeaves := W.N, cut := W.cut },
    W.np, 0, [], none, 0, 0, 0, fun _ ↦ True⟩
  have hnw : NoWrap C.np (32 * C.len) := hI.2.2.2.2.1 (W.np, 32 * nodesLen W.N W.cut) (by simp [merkleRegions])
  have hxt : x.2 t = pc := (hR.2.2.2.2.1.1 c t _ hpc).2.1
  obtain ⟨x', C', B', φ', hR', ht', -⟩ := run_toGroup hrun (t := t) (by rw [hxt]; exact hg)
  rw [hxt] at ht'
  obtain ⟨sg, g, hh, hp⟩ := place_of_run hR' hg ht'
  obtain ⟨hs, hgG, -⟩ := hR'.inv.rng sg g (by rw [hh]; exact GS.noConfusion)
  refine fun q ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨j, i, -, h1, h2⟩ := heldWr_node (c := C) hNh hcut hnw hlanes hs hgG hp h
    exact ⟨j, i, h1, h2⟩
  · obtain ⟨j, i, -, h1, h2⟩ := heldRd_node (c := C) hNh hcut hnw hlanes hs hgG hp h
    exact ⟨j, i, h1, h2⟩

/-- `Common` at a segment's end, from the call's precondition, the representation and the later tasks there. -/
theorem Common.next {c : Claim} {i : Nat} {m0 : MachineData} {st st' : MachineState} {s s' : St}
    (h : W.Common c i m0 st s)
    (hc : CallF W.rt W.S W.sink W.J W.H W.job (W.row i) (W.blkR (W.row i)) m0 st'.data.dmem)
    (hR : W.Rep st'.data.dmem s') (hl : ∀ t, W.first0 + i < t → s'.2 c t = none) : W.Common c i m0 st' s' :=
  ⟨h.1, h.2.1, h.2.2.1, hc, hR, hl⟩

/-- The boundary after an atomic access: `FillB` or `DoneB` at `b + 1`. -/
theorem at_fill {c : Claim} {i : Nat} {m0 : MachineData} {st st' : MachineState} {s s' : St} {b : Nat} (hb1 : 1 ≤ b)
    (hb : b + 1 < 66) (hC : W.Common c i m0 st s)
    (h : FillB W.rt W.S W.sink W.J W.H W.job (W.row i) (W.blkR (W.row i)) W.Rep W.N W.cut c (W.first0 + i) b m0 st' s' ∨
      DoneB W.rt W.S W.sink W.J W.H W.job (W.row i) (W.blkR (W.row i)) W.Rep (W.RdD m0) (scratchRet m0 W.S) c
        (W.first0 + i) m0 st' s') : W.At W.Case c i m0 (b + 1) st' s' := by
  refine ⟨?_, ?_⟩
  · rcases h with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;> exact hC.next h1 h2 h3
  · rw [ite_eq_right (by omega)]
    unfold Case
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    exact .inl ⟨hb, h⟩

/-- The boundary after the call's return, at any `b ≥ 2`. -/
theorem at_ret {c : Claim} {i : Nat} {m0 : MachineData} {st st' : MachineState} {s s' : St} {b : Nat} (hb : 1 ≤ b)
    (hC : W.Common c i m0 st s) (h : RetDone W.rt W.H W.Rep W.first0 c i m0 st' s')
    (hc : CallF W.rt W.S W.sink W.J W.H W.job (W.row i) (W.blkR (W.row i)) m0 st'.data.dmem) :
    W.At W.Case c i m0 (b + 1) st' s' := by
  refine ⟨hC.next hc h.1.2.2 fun t ht ↦ h.1.2.1 t (by omega), ?_⟩
  rw [ite_eq_right (by omega)]
  unfold Case
  rw [ite_eq_right (by omega)]
  exact .inr h

section
variable (h : W.Ok) (hE : W.Env sb ups kq Sl Sh Sm Sc S0)
include h hE

/-- A block of a claim is one of the tree's, its rows within the leaves. -/
theorem Env.block {c : Claim} {i : Nat} (hc : ClaimOf W.T W.wt c) (h2 : i < c.stop) :
    W.first0 + i < W.cx.G0 ∧ W.row i ≤ W.N ∧ W.row i = (W.first0 + i) * 2 ^ W.cx.sh.b := by
  have hG : W.first0 + i < W.cx.G0 := by
    have := hE.fit; have := hc.2.1; omega
  have hr : W.row i = (W.first0 + i) * 2 ^ W.cx.sh.b := by
    show W.aT.firstRow + i * 2 ^ W.cx.sh.b = _
    rw [h.first, ← Nat.add_mul]
  refine ⟨hG, ?_, hr⟩
  rw [hr, h.leaves, show 2 ^ W.cx.sh.h = W.cx.G0 * 2 ^ W.cx.sh.b by
    unfold Ctx.G0
    rw [← Nat.pow_add, Nat.sub_add_cancel W.cx.sh.b_le_h]]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt hG)

/-- **The segments after the claim** (`Segs.seg`). -/
theorem Env.seg {c : Claim} {i : Nat} {m0 : MachineData} {b : Nat} {st : MachineState} {s : St} (hb1 : 1 ≤ b)
    (hb : b < 66) (hA : W.At W.Case c i m0 b st s) :
    W.SegOk Host.exe W.Case c i m0 b st s fun st₂ ↦ Kept st.data.dmem st₂.data.dmem ∧
      SameOutside st.data.dmem st₂.data.dmem fun q ↦ scratchRet m0 W.S q ∨ InBuilder W.np W.uptr W.N W.cut q := by
  obtain ⟨hC, hB⟩ := hA
  rw [ite_eq_right (by omega)] at hB
  obtain ⟨⟨hcl, hi1, hi2⟩, hp, hstk, ⟨σc, hcall, -⟩, hRep, hlater⟩ := id hC
  obtain ⟨hG, hN, hrow⟩ := Env.block h hE hcl hi2
  have hlen : (W.blkR (W.row i)).length = 2 ^ W.cx.sh.b * W.aT.numNtts := by simp [blockRows]
  have hrdi : reg m0 .rdi = W.sink.data := hcall.2.1
  have henv : ∀ M s, W.Rep M s → word M (reg m0 .rdi) = W.p := fun M s hR ↦ by rw [hrdi]; exact h.env M s hR
  have hiw : i < W.wt := Nat.lt_of_lt_of_le hi2 hcl.2.1
  have ht : W.first0 + i ∈ Ctx.claimBlocks W.first0 c :=
    List.mem_map.mpr ⟨i, by rw [claimTasks, List.mem_range'_1]; omega, rfl⟩
  have hJh : ∀ q, Hdr W.p q ∨ InBuilder W.np W.uptr W.N W.cut q ∨ MerkleRead W.p W.units W.N W.tabs q → W.J q :=
    fun q hq ↦ hq.elim (h.hdr q) fun hq ↦ hq.elim h.builder (h.read q)
  have hJo : ∀ q, InRange W.p mbBytes q ∨ MerkleOwn W.p W.np W.units W.uptr W.N W.cut (absorbTabs sb) q → W.J q :=
    fun q hq ↦ h.own q (hq.imp_right (merkleOwn_tabs hE.tabs))
  have htabs : ∀ d, MerkleInv W.p W.np W.units W.uptr W.N W.cut W.lh W.tabs W.Arena W.Free d →
      MerkleInv W.p W.np W.units W.uptr W.N W.cut W.lh (absorbTabs sb) W.Arena W.Free d :=
    fun _ hd ↦ merkleInv_subset hE.tabs hd
  have hRd : ∀ q, scratchRet m0 W.S q ∨ InRange W.p 328 q ∨ InRange W.units (16 * ups.length) q ∨
      (∃ t ∈ ProverAsm.Statement.tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q →
      W.Rd c i m0 b s q ∧ W.RdD m0 q := fun q hq ↦ ⟨rdD_rd (hE.rdD hq), hE.rdD hq⟩
  have hWr : ∀ q, scratchRet m0 W.S q → W.Wr c i m0 b s q ∧ scratchRet m0 W.S q := fun q hq ↦ ⟨.inl hq, hq⟩
  have hret : RetDone W.rt W.H W.Rep W.first0 c i m0 st s →
      W.SegOk Host.exe W.Case c i m0 b st s fun st₂ ↦ Kept st.data.dmem st₂.data.dmem ∧
        SameOutside st.data.dmem st₂.data.dmem fun q ↦ scratchRet m0 W.S q ∨ InBuilder W.np W.uptr W.N W.cut q :=
    fun hr ↦ .done _ (.inr (.inr ⟨at_ret hb1 hC (hr.seg b) hC.2.2.2.1, fun _ hq ↦ hq, fun _ _ ↦ rfl⟩))
  unfold Case at hB
  by_cases hb2 : b = 1
  · subst hb2
    rw [ite_eq_left rfl] at hB
    have hpc := hB.2.2.2.1
    have hnode := held_nodes m0 hE.lanes hRep hpc trivial
    rw [← hrow] at hpc hnode
    refine (claimed_seg h.layout h.free hJh hJo (fun d ↦ mem_merkleHeap) W.heap_hdr htabs hE.slot hE.vtable hE.align
      hE.len hE.uptr hE.nodes hE.lh hE.leaf hE.perm hE.lanes h.place h.pos h.dvd hcl.2.1 ht hG hN
      (by rw [hlen]; exact Nat.mul_pos (Nat.two_pow_pos _) hE.words) (by rw [hlen]; exact hE.words63) hrow
      (hE.rows i hiw) hE.placed hE.leafSpec hE.leafStack hE.hashSpec hE.hashStack hE.memStack hE.climbStack
      hE.climbSpec hE.climbFits hp henv (Lw := merkleL W.p W.uptr W.N) (fun d j u hu ↦ unit_merkleL hu) hRd
      (fun q hq ↦ ?_) hWr (fun q hq ↦ ?_) (fun c' h1 h2 h3 q hq ↦ ?_) (fun c' h1 h2 h3 q hq ↦ ?_) hB).monoR
      fun st₁ hst ↦ ?_
    · rcases hq with hq | hq
      · exact .inr (.inr (.inr (.inr (.inr (.inl hq)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨"memset", by simp, hq⟩)))))
    · have hw : W.Wr c i m0 1 s q := .inr (.inr (by
        rw [hpc]; exact ⟨.inl hq, (hnode q).1 (.inl hq)⟩))
      exact ⟨.inl hw, hw⟩
    · rcases hq with hq | hq
      · exact .inl (.inr (.inr (by
          rw [hpc]; exact ⟨.inr ⟨c', h1, h2, h3, hq⟩, (hnode q).1 (.inr ⟨c', h1, h2, h3, hq⟩)⟩)))
      · exact .inr (.inl (by rw [hpc]; exact ⟨⟨c', h1, h2, h3, hq⟩, (hnode q).2 ⟨c', h1, h2, h3, hq⟩⟩))
    · exact .inr (.inr (by rw [hpc]; exact ⟨.inr ⟨c', h1, h2, h3, hq⟩, (hnode q).1 (.inr ⟨c', h1, h2, h3, hq⟩)⟩))
    · rcases hst with hst | ⟨h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact .inl hst
      · exact .inr (.inl ⟨by omega, h2, step1_mono h3 fun _ ⟨h1, h4⟩ ↦ ⟨at_fill (Nat.le_refl _) (by omega) hC h1, h4⟩⟩)
      · exact .inr (.inr ⟨at_ret (Nat.le_refl _) hC h1 h2, h3⟩)
  rw [ite_eq_right hb2] at hB
  rcases hB with ⟨-, hf | hd⟩ | hr
  · -- a round of the climb
    have hne : b ≠ 65 := by
      rintro rfl
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, g, -, -, -, -, -, -, -, -, -, -, hQ, -⟩ := hf.2.2.2
      obtain ⟨-, d0, x, hR, -, -⟩ := hRep.1
      obtain ⟨B0, Cc, B, φ, hrun⟩ := hR.2.2.2.2.2
      obtain ⟨sg, g', hh, hfu, -⟩ := run_held_of_node hrun (hR.2.2.2.2.1.1 c _ _ hQ).2.1
      have := (hrun.inv.rng sg g' (by rw [hh]; exact GS.noConfusion)).1.le
      omega
    have hsg : (blockSegs (W.step c (W.first0 + i))).getD b [] =
        [W.step c (W.first0 + i), W.step c (W.first0 + i)] := by
      rw [blockSegs_getD _ hb1 hb, ite_eq_right hb2, ite_eq_right hne]
    have hnx : W.next c i b s = runSteps ([W.step c (W.first0 + i), W.step c (W.first0 + i)].map (liftStep c)) s := by
      show runSteps (((blockSegs (W.step c (W.first0 + i))).getD b []).map (liftStep c)) s = _
      rw [hsg]
    unfold SegOk
    rw [hnx]
    have hnode := fun fuel L F n (hpc : s.2 c (W.first0 + i) = some (.node fuel L F n)) ↦
      held_nodes m0 hE.lanes hRep hpc trivial
    refine (fill_seg h.layout h.free hJh hJo (fun d ↦ mem_merkleHeap) W.heap_hdr htabs hE.slot hE.vtable hE.align
      hE.len hE.uptr hE.nodes hE.lh hE.leaf hE.perm hE.lanes h.place h.pos h.dvd hcl.2.1 ht hG hN
      (by rw [hlen]; exact Nat.mul_pos (Nat.two_pow_pos _) hE.words) (by rw [hlen]; exact hE.words63) hp henv
      (Lw := merkleL W.p W.uptr W.N) (fun d j u hu ↦ unit_merkleL hu) hRd hWr (b := b - 1) (by omega)
      (fun c' h1 h2 h3 fuel L F n q hpc hq ↦ ?_) (fun c' h1 h2 h3 fuel L F n q hpc hq ↦ ?_) hf).monoR fun st₁ hst ↦ ?_
    · rcases hq with hq | hq
      · exact .inl (.inr (.inr (by
          rw [hpc]; exact ⟨⟨c', h1, h2, h3, hq⟩, (hnode _ _ _ _ hpc q).1 ⟨c', h1, h2, h3, hq⟩⟩)))
      · exact .inr (.inl (by rw [hpc]; exact ⟨⟨c', h1, h2, h3, hq⟩, (hnode _ _ _ _ hpc q).2 ⟨c', h1, h2, h3, hq⟩⟩))
    · exact .inr (.inr (by rw [hpc]; exact ⟨⟨c', h1, h2, h3, hq⟩, (hnode _ _ _ _ hpc q).1 ⟨c', h1, h2, h3, hq⟩⟩))
    · rw [Nat.sub_add_cancel hb1] at hst
      rcases hst with hst | ⟨h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact .inl hst
      · exact .inr (.inl ⟨by omega, h2, step1_mono h3 fun _ ⟨h1, h4⟩ ↦ ⟨at_fill hb1 (by omega) hC h1, h4⟩⟩)
      · exact .inr (.inr ⟨at_ret hb1 hC h1 h2, h3⟩)
  · -- the return after an arrival short of its unit
    refine Eventually.of_imp (fun _ _ h' ↦ Absorb.segStepIn_mono (fun q hq ↦ rdD_rd hq) (fun q hq ↦ .inl hq) h')
      ((done_seg h.layout (fun q hq ↦ hJh q (hq.imp_right .inl)) W.heap_hdr hd).monoR fun st₁ ⟨h1, h2, h3⟩ ↦ ?_)
    exact .inr (.inr ⟨at_ret hb1 hC (h1.seg b) h2, h3⟩)
  · exact hret hr

omit hE in
/-- **Another claim's step keeps a boundary** (`Segs.stable`). -/
theorem Ok.stable {c : Claim} {i : Nat} {m0 : MachineData} {b : Nat} {st : MachineState} {s s' : St} {M' : DataMem}
    (hb1 : 1 ≤ b) (hA : W.At W.Case c i m0 b st s) (hC' : W.Common c i m0 ⟨{ st.data with dmem := M' }, st.pc⟩ s')
    (ho : OtherStep W.T W.wt (Ctx.mStepsL W.step W.first0) c s s') (hk : Kept st.data.dmem M')
    (hs : ∀ q, scratchRet m0 W.S q ∨ InRange (reg m0 .rdx) (8 * (W.blkR (W.row i)).length) q →
      M'.get? q = st.data.dmem.get? q) : W.Case c i m0 b ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  obtain ⟨hC, hB⟩ := hA
  rw [ite_eq_right (by omega)] at hB
  obtain ⟨-, hp, -, ⟨σc, hcall, hfr⟩, hRep, -⟩ := id hC
  obtain ⟨-, -, -, ⟨σ', hcall', hfr'⟩, hRep', hlater'⟩ := hC'
  have hloc := otherStep_loc ho
  have hstk : ∀ q, scratchRet m0 W.S q → M'.get? q = st.data.dmem.get? q := fun q hq ↦ hs q (.inl hq)
  have hrt := (⟨hcall.1.2.1, hcall.1.2.2.1, hcall.1.2.2.2.2.1⟩ : RtAt W.rt σc st.data.dmem)
  have hrt' := (⟨hcall'.1.2.1, hcall'.1.2.2.1, hcall'.1.2.2.2.2.1⟩ : RtAt W.rt σ' M')
  have hgot : ∀ q, InRange (gotAddr "memcpy") 8 q → M'.get? q = st.data.dmem.get? q :=
    fun q hq ↦ got_of_rtAt hrt hrt' hq
  have hbld : ∀ q, InRange (word m0.dmem (reg m0 .rdi)) 328 q → ¬ Absorb.OnceB (word m0.dmem (reg m0 .rdi)) q →
      M'.get? q = st.data.dmem.get? q := by
    rw [hp]
    intro q hq hO
    have hnw : NoWrap W.p mbBytes := hRep.1.1.2.2.2.2.1 (W.p, mbBytes) (by simp [merkleRegions])
    have hr := (inRange_iff hnw).mp hq
    have e : (q - W.p).toNat = q.toNat - W.p.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hr.1)
    rw [eq_add_of_inRange hq]
    refine hdr_otherStep h.layout h.place.2 h.hdr hRep hRep' ho hq fun hO' ↦ hO ?_
    simp only [mbFlagsPtr, mbOnce] at hO'
    unfold Absorb.OnceB
    omega
  have hret : RetDone W.rt W.H W.Rep W.first0 c i m0 st s →
      RetDone W.rt W.H W.Rep W.first0 c i m0 ⟨{ st.data with dmem := M' }, st.pc⟩ s' := fun hr ↦
    hr.stable (X := fun _ _ ↦ True) ho hRep' hk fun _ _ _ ↦ ⟨σ', hrt', hcall'.2.2.2.2.2.2.2.2.2.1, trivial⟩
  unfold Case at hB ⊢
  by_cases hb2 : b = 1
  · rw [ite_eq_left hb2] at hB ⊢
    exact ⟨⟨σ', hcall', hfr'⟩, hRep', hlater', by rw [hloc]; exact hB.2.2.2.1, hB.2.2.2.2.stable hk hstk hbld hgot⟩
  rw [ite_eq_right hb2] at hB ⊢
  refine hB.imp (fun ⟨h1, hB⟩ ↦ ⟨h1, hB.imp (fun hf ↦ ?_) fun hd ↦ ?_⟩) hret
  · exact ⟨⟨σ', hcall', hfr'⟩, hRep', hlater', by rw [hloc]; exact hf.2.2.2.stable hk hstk hbld hgot⟩
  · exact ⟨⟨σ', hcall', hfr'⟩, hRep', hlater', by rw [hloc]; exact hd.2.2.2.1, hd.2.2.2.2.stable hk hstk hbld hgot⟩

/-- **The sink's segments after the claim** (`SinkWin.Segs`), from the window's layout (`Ok`) and `Env`. -/
theorem Env.segs : W.Segs Host.exe W.Case where
  seg _ _ _ _ _ _ hb1 hb hA := Env.seg h hE hb1 hb hA
  stable _ _ _ _ _ _ _ _ hb1 _ hA hC' ho hk hs := Ok.stable h hb1 hA hC' ho hk hs
  done c i m0 st s hA := by
    have hB := hA.2
    rw [ite_eq_right (by decide)] at hB
    unfold Case at hB
    rw [ite_eq_right (by decide)] at hB
    exact hB.elim (fun h ↦ absurd h.1 (by decide)) fun h ↦ h.1.1
  excl c c' i i' m0 m0' b b' st st' s q hcc _ _ hA hA' hw hj hO := by
    obtain ⟨-, -, hstk, hc, hRep, -⟩ := hA.1
    obtain ⟨-, -, -, hc', -, -⟩ := hA'.1
    refine merkle_excl h.layout (fun q hq ↦ hq.elim (h.hdr q) fun hq ↦ hq.elim h.builder (h.read q)) hE.lanes hcc hc hc'
      hRep (fun q hq hh ↦ hstk q hq ?_) hw hj hO
    obtain ⟨-, d0, x, hR, -, -⟩ := hRep.1
    exact arena_of_flagsBlk hR (heapAt_merkleHeap.mp hh)

end

end

end SinkWin

end

#guard_axioms done_seg
#guard_axioms SinkWin.held_nodes
#guard_axioms SinkWin.Env.seg
#guard_axioms SinkWin.Ok.stable
#guard_axioms SinkWin.Env.segs

end ProverAsm.Commit.X64.Keep
