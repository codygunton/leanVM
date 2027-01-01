module

public import ProverX64V3Clmul.Pool.FinishCall.FinishFrees
public import ProverX64V3Clmul.Pool.FinishCall.Entry
public import ProverX64V3Clmul.DropGlue.OutLay
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverX64V3Clmul.Pool.FinishCall.FinishFrees
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The outputs' drops after `finish` (x86-64)

From `finish`'s end `L752` (`4679`) to `L755` (`4690`), `segments::run` drops the outputs: for each of the `L` outputs, 584 bytes
apart from `[R + 24]`, a call of its drop glue; the frame's word at `16` counts them down.

`OutsHeap` is what `finish`'s entry says of the outputs' own heap: the blocks `obl j` that output `j`'s drop frees. It is the
part of the cut `AtFin` of `segments::run` (branch union-2) that the drops need, an INPUT as `FinEntry` is.

- `LeftOff.drop_pre`: at any later point where output `j` is not dropped yet, its drop finds in memory what it would have found at
  `L567`: the passes write only counts (`OutsHeap.read_kept`), and the append and the drops before keep its blocks (`LeftOff`);
- `drop_step`: one call, with `RunVec2DropSpecH`;
- `outs_drop`: the loop.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)
open ProverX64V3Clmul.Shim.Drop (Within)
open ProverX64V3Clmul.DropGlue (GluePre GluePost)
open ProverX64V3Clmul.DropGlue.Obj (AgreeOn)
open ProverX64V3Clmul.DropGlue.RunVec2 (runVec2Free runVec2Reads RunVec2Ok RunVec2DropSpecH runVec2Lay)
open ProverX64V3Clmul.Trace (eq_apply ofNat_toNat')
open ProverX64V3Clmul.Trace.Append (Tbl InLive slot frame_load fb_add8 AppendCallSite inBlock_inRange not_own_of_live)
open ProverX64V3Clmul.Trace.Append.Body (XFrees Foreign bp_foreign)
open ProverX64V3Clmul.Pool.Fixups (reg_of_keepsAll wordAt_of_write)

@[expose] public section

/-- The drops' loop's jumps and cuts. -/
def dropJt : List (Nat × Nat) := [(4682, 4690), (4689, 4684)]

def dropCuts : List Nat := [4684, 4687, 4690]

/-- The frame (RSP at its offset 8). -/
def dropS : SState := init [2456] [(.rsp, .ptr 0 8)]

/-- More than one output left (the frame's word at `16`). -/
def cMore : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.load 0 24 8) (.lit 1)) (.lit 0))

/-- The outputs' drop glue. -/
abbrev outDropL : Label := ProverX64V3Clmul.Execute.ExecuteRunVec2.entryLabel

end

set_option Elab.async false

sym_walk wO0 := run code dropJt dropCuts 4679 dropS
sym_walk wO1 := run code dropJt dropCuts 4684 dropS
sym_walk wO2 := run code dropJt dropCuts 4687 dropS

@[expose] public section

theorem wO0_eq : run code dropJt dropCuts 4679 dropS = some
    [⟨[(cNone, true)], wO0.S0, .at 4690⟩, ⟨[(cNone, false)], wO0.S1, .at 4684⟩] := by
  rw [wO0]; rfl

theorem wO1_eq : run code dropJt dropCuts 4684 dropS = some [⟨[], wO1.S0, .call outDropL 4687⟩] := by
  rw [wO1]

theorem wO2_eq : run code dropJt dropCuts 4687 dropS = some
    [⟨[(cMore, true)], wO2.S0, .at 4684⟩, ⟨[(cMore, false)], wO2.S0, .at 4690⟩] := by
  rw [wO2]; rfl

theorem wO_S : (wO0.S1.reg .rsp = some (.ptr 0 8) ∧ wO0.S1.reg .rbx = some (.load 0 32 8) ∧ wO0.S1.mem = []) ∧
    (wO1.S0.reg .rsp = some (.ptr 0 0) ∧ wO1.S0.reg .rdi = some (.reg .rbx) ∧ wO1.S0.reg .rbx = some (.reg .rbx) ∧
      wO1.S0.mem = [⟨0, 0, 8, .retAddr⟩]) ∧
    (wO2.S0.reg .rsp = some (.ptr 0 8) ∧ wO2.S0.reg .rbx = some (.bin .add .W64 (.lit 584) (.reg .rbx)) ∧
      wO2.S0.mem = [⟨0, 24, 8, .bin .sub .W64 (.load 0 24 8) (.lit 1)⟩]) := by
  decide +kernel

namespace FinG

/-- **The outputs' own heap at `L567`**: output `j` owns the blocks `obl j`. INPUT facts of the cut `AtFin` (union-2), none stated
by a theorem of this base. The producer of each there:
- `pos`, `cap`: there are outputs, as many as their `Vec`'s capacity (the frame's word at `192`): `AtFin.model`;
- `bs`, `nodup`: the blocks `Bs` that the append's call keeps are chosen as the outputs' array and their blocks, each of them the
  function's (`ownLive`), all apart (`AtFin.disj`, `OutsHeld.apart`, `OutsHeld.fresh`);
- `chunk`: a chunk of an output's rows is a block of its own, of `2 ^ 14` rows: `HeapParts.rows` (`RowTableAt.caps`);
- `cntOff`: no output's counts are at a chunk of rows: `heapBlocks` lists them apart;
- `ok`, `free`: the drop's layout, and the blocks it frees, from the output's heap: `SegDrop.OutDrop` (`of_heap`, `outD_perm`), with
  `obl j` in the drop's order;
- `reads`: what the drop reads (the chunks' `Vec`s, the links' table) is in blocks that are neither a chunk of rows nor counts:
  `heapBlocks` lists them apart. -/
structure OutsHeap (F : FinG) (obl : Nat → List (BitVec 64 × Nat)) : Prop where
  pos : 0 < F.L
  cap : WordAt F.d (F.R + BitVec.ofNat 64 192) 8 F.L
  bs : F.A.Bs = (F.base, 584 * F.L) :: (List.range F.L).flatMap obl
  nodup : F.A.Bs.Nodup
  chunk : ∀ tb : Tbl, ∀ j < F.L, ∀ c < F.A.nc tb j, (F.A.src tb j c, tb.cb) ∈ obl j
  cntOff : F.P ≠ 0 → ∀ j < F.L, ∀ tb : Tbl, ∀ k < F.L, ∀ c < F.A.nc tb k, F.A.op j ≠ F.A.src tb k c
  ok : ∀ j < F.L, RunVec2Ok F.d (outA F.base j)
  free : ∀ j < F.L, (obl j).map (·.1) = runVec2Free F.d (outA F.base j)
  reads : ∀ j < F.L, ∀ r ∈ runVec2Reads F.d (outA F.base j), ∃ b ∈ obl j, Within r.1 r.2 b.1 b.2 ∧
    (∀ tb : Tbl, ∀ k < F.L, ∀ c < F.A.nc tb k, b.1 ≠ F.A.src tb k c) ∧ (F.P ≠ 0 → ∀ k < F.L, b.1 ≠ F.A.op k)

/-- The blocks freed after `j` drops, the last first. -/
def dropped (F : FinG) (obl : Nat → List (BitVec 64 × Nat)) (pp b : BitVec 64) : Nat → List (BitVec 64 × Nat)
  | 0 => F.freed pp b
  | j + 1 => obl j ++ dropped F obl pp b j

/-- The frame's word that counts the outputs. -/
abbrev cntW (F : FinG) : BitVec 64 → Prop := InRange (F.R + BitVec.ofNat 64 16) 8

/-- **Before output `j`'s drop** (`4684`), `j` dropped: RBX the output, the count `L - j`. -/
structure DropAt [Host] (F : FinG) (k : Nat) (rt : Runtime) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (σ' : RtState)
    (pp b : BitVec 64) (m : MachineData) (l : Nat → BitVec 64 × Nat) (obl : Nat → List (BitVec 64 × Nat)) (j : Nat)
    (st : MachineState) : Prop where
  at' : AtR k 4684 F.R st
  rbx : reg st.data .rbx = outA F.base j
  cnt : WordAt st.data.dmem (F.R + BitVec.ofNat 64 16) 8 (F.L - j)
  left : ∃ σ, F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b j) F.cntW σ l st.data.dmem

end FinG

end

public section

/-! ## A drop's effect -/

theorem mem_eraseAll_iff {b : BitVec 64 × Nat} : ∀ {ds l : List (BitVec 64 × Nat)}, l.Nodup →
    (b ∈ eraseAll ds l ↔ b ∈ l ∧ b ∉ ds)
  | [], l, _ => by simp [eraseAll]
  | x :: ds, l, h => by
    show b ∈ eraseAll ds (l.erase x) ↔ _
    rw [mem_eraseAll_iff (h.erase x), h.mem_erase_iff, List.mem_cons, not_or]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h1, h3⟩
    · rintro ⟨h2, h1, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem scr_callStk {m : MachineData} {R : BitVec 64} {S : Nat} (h : rspOf m = R - 8#64) (q : BitVec 64) :
    scratchRet m S q ↔ callStk R S q := by
  unfold scratchRet callStk
  rw [h, BitVec.sub_sub, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, Nat.add_comm 8 S]

/-- **A drop glue's postcondition as what a call that gives back blocks may change**, the frame at `R`. -/
theorem xfrees_of_glue [Kraken.Labels] {rt : Runtime} {S : Nat} {R : BitVec 64} {σ : RtState} {bl : List (BitVec 64 × Nat)}
    {m m' : MachineData} (hrsp : rspOf m = R - 8#64) (la : LiveApart σ m.dmem) (h : GluePost rt S σ bl m m') :
    ∃ σE, XFrees rt S R σ m.dmem σE m'.dmem bl ∧ m'.df = false ∧
      ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r := by
  obtain ⟨σE, ⟨⟨hr, hk⟩, hi, la', hs, ho, hg, ht⟩, hl, hd⟩ := h
  refine ⟨σE, ⟨hk, ⟨hi, la', hg⟩, fun q hq ↦ hs q fun h ↦ hq ?_, ho, fun b ↦ by
    rw [hl]; exact mem_eraseAll_iff (ProverX64V3Clmul.Trace.Append.Body.live_nodup la), ht⟩, hd, hr⟩
  rcases h with h | h | h | h
  · exact .inl h
  · refine .inr (.inl ((scr_callStk hrsp q).mp ?_))
    unfold scratch at h
    unfold scratchRet
    unfold InRange at *
    omega
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- The stack below the frame is none of the frame. -/
theorem callStk_frame {R q : BitVec 64} {S : Nat} (hlo : S + 8 ≤ R.toNat) (hhi : R.toNat + 2448 ≤ 2 ^ 64) (h1 : callStk R S q)
    (h2 : InRange R 2448 q) : False := by
  have e2 : (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := KeccakGkr.toNat_sub_of_le hlo
  have := q.isLt
  unfold callStk InRange at *
  rw [BitVec.toNat_sub, e2] at h1
  rw [BitVec.toNat_sub] at h2
  omega

namespace FinG

variable {F : FinG} {rt : Runtime} {σ1 σ2 σ' σ σE : RtState} {l1 l2 l : Nat → BitVec 64 × Nat}
  {m1 m2 d1 dS d dE : DataMem} {hh : VecHdr} {pp b : BitVec 64} {m : MachineData} {D : List (BitVec 64 × Nat)}
  {W : BitVec 64 → Prop} {sb : BitVec 64 → Prop} {rs : BitVec 64} {obl : Nat → List (BitVec 64 × Nat)} {S Sw Sd j : Nat}

/-! ## The outputs' blocks -/

theorem OutsHeap.base_mem (o : F.OutsHeap obl) : (F.base, 584 * F.L) ∈ F.A.Bs := by
  rw [o.bs]; exact List.mem_cons_self

theorem OutsHeap.obl_mem (o : F.OutsHeap obl) (hj : j < F.L) {b : BitVec 64 × Nat} (hb : b ∈ obl j) : b ∈ F.A.Bs := by
  rw [o.bs]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hb⟩)

theorem OutsHeap.base_ne (o : F.OutsHeap obl) (hj : j < F.L) : (F.base, 584 * F.L) ∉ obl j := fun h ↦ by
  have := o.nodup
  rw [o.bs, List.nodup_cons] at this
  exact this.1 (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, h⟩)

theorem OutsHeap.obl_nodup (o : F.OutsHeap obl) (hj : j < F.L) : (obl j).Nodup := by
  have := o.nodup
  rw [o.bs, List.nodup_cons] at this
  exact (List.nodup_flatMap.mp this.2).1 j (List.mem_range.mpr hj)

/-- Two outputs share no block. -/
theorem OutsHeap.obl_ne (o : F.OutsHeap obl) {i : Nat} (hi : i < F.L) (hj : j < F.L) (hne : i ≠ j) {b : BitVec 64 × Nat}
    (h1 : b ∈ obl i) (h2 : b ∈ obl j) : False := by
  have := o.nodup
  rw [o.bs, List.nodup_cons] at this
  have hp := (List.nodup_flatMap.mp this.2).2
  rcases pairwise_mem' hp (List.mem_range.mpr hi) (List.mem_range.mpr hj) hne with h | h
  · exact h h1 h2
  · exact h h2 h1

section
variable [Kraken.Labels]

/-- **A chunk's rows are in the chunk's own block.** -/
theorem OutsHeap.chunk_in (o : F.OutsHeap obl) (h : F.FinPre rt) {tb : Tbl} {k c : Nat} (hk : k < F.L) (hc : c < F.A.nc tb k)
    {q : BitVec 64} (hin : InRange (F.A.src tb k c) (tb.kind.size * F.A.cl tb k c) q) : InRange (F.A.src tb k c) tb.cb q := by
  have live : ∀ {b'}, b' ∈ F.A.Bs → b' ∈ F.σ.live := fun hb' ↦ h.blks.live _ (List.mem_append_right _ hb')
  obtain ⟨b', hb', hB⟩ := h.blks.srcB tb k hk c hc
  have hnw := (h.live.2.2 b' (live hb')).2.1
  -- The rows' block is the chunk's: both hold the first row's first byte.
  have hfst : InRange (F.A.src tb k c) (tb.kind.size * F.A.cl tb k c) (F.A.src tb k c) :=
    inRange_first (b := (F.A.src tb k c, tb.kind.size * F.A.cl tb k c)) (by
      show 0 < tb.kind.size * F.A.cl tb k c
      unfold InRange at hin
      omega)
  have hcb := live (o.obl_mem hk (o.chunk tb k hk c hc))
  have e1 : b' = (F.A.src tb k c, tb.cb) := live_eq h.live (live hb') hcb (inBlock_inRange hB hnw hfst)
    (inRange_first (h.live.2.2 _ hcb).2.2.2.2.1)
  have := inBlock_inRange hB hnw hin
  rwa [e1] at this

/-- **No pass writes what an output's drop reads.** -/
theorem OutsHeap.read_kept (o : F.OutsHeap obl) (e : F.FinEntry) (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs)
    (hj : j < F.L) {b : BitVec 64 × Nat} (hb : b ∈ obl j)
    (h1 : ∀ tb : Tbl, ∀ k < F.L, ∀ c < F.A.nc tb k, b.1 ≠ F.A.src tb k c) (h2 : F.P ≠ 0 → ∀ k < F.L, b.1 ≠ F.A.op k)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ F.PassW q := by
  have live : ∀ {b'}, b' ∈ F.A.Bs → b' ∈ F.σ.live := fun hb' ↦ h.blks.live _ (List.mem_append_right _ hb')
  have hbB := o.obl_mem hj hb
  have same : ∀ {b'}, b' ∈ F.σ.live → InRange b'.1 b'.2 q → b' = b := fun hl hin ↦ live_eq h.live hl (live hbB) hin hq
  rintro (⟨k, hk, hw⟩ | ⟨i, hi, n, -, hn, -, hw⟩)
  · obtain ⟨tb, c, hc', hin⟩ := seg_in h hx hk hw
    have := same (live (o.obl_mem hk (o.chunk tb k hk c hc'))) (o.chunk_in h hk hc' hin)
    exact h1 tb k hk c hc' (by rw [← this])
  · have hw' : InRange (countAddr F.tot F.seg i n) 4 q := hw
    have hP : F.P ≠ 0 := by omega
    have hnw := hc.totNw
    unfold countAddr at hw'
    split at hw'
    · obtain ⟨b', hl', hn', hB⟩ := e.tot hP
      have := same hl' (inBlock_inRange hB (h.live.2.2 b' hl').2.1
        (Trace.Append.Body.inRange_of_add hw' (N := 4 * F.P) (by omega) (by omega)))
      exact hn' (List.mem_append_right _ (this ▸ hbB))
    · have hn1 : n - 1 < F.L := by omega
      rw [hc.seg _ hn1] at hw'
      obtain ⟨N, hN, hle⟩ := e.cnts _ hn1 hP
      have h63 := (h.app_pos (List.mem_append_right _ hN)).2
      dsimp only at h63
      have := same (live hN) (Trace.Append.Body.inRange_of_add hw' (N := N) (by omega) (by omega))
      exact h2 hP _ hn1 (by rw [← this])

/-- **A byte of an output's block that no pass writes is `L567`'s**, until the block is freed. -/
theorem LeftOff.bs_same (hS : AppendCallSite rt S Sw Sd (F.callG m2 l2 σ' pp) m) (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m)
    (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) (e : F.FinEntry) {b : BitVec 64 × Nat} (hb : b ∈ F.A.Bs) (hD : b ∉ D) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) (hp : ¬ F.PassW q) : d.get? q = F.d.get? q :=
  ((w.foreign b (bp_foreign hS (mem_callBp hb)) hD).2 q hq).trans
    (H.firm0 ⟨e.blk_firm H.pre (List.mem_append_right _ hb) hq, hp⟩)

/-- **An output's drop finds what it would have found at `L567`**, until it runs. -/
theorem LeftOff.drop_pre (hS : AppendCallSite rt S Sw Sd (F.callG m2 l2 σ' pp) m) (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m)
    (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) (o : F.OutsHeap obl) (e : F.FinEntry) (hx : F.FixPre sb) (hc : F.CntPre rs)
    (hj : j < F.L) (hD0 : (F.base, 584 * F.L) ∉ D) (hD : ∀ b ∈ obl j, b ∉ D) :
    RunVec2Ok d (outA F.base j) ∧ (obl j).map (·.1) = runVec2Free d (outA F.base j) ∧
      ∀ r ∈ runVec2Reads d (outA F.base j), ∃ b ∈ obl j, Within r.1 r.2 b.1 b.2 := by
  have h := H.pre
  have hobj : AgreeOn F.d d (outA F.base j) 584 := fun i hi ↦ by
    have hq := h.out_in hj (o := 0) (i := i) (by omega)
    rw [BitVec.add_zero] at hq
    exact w.bs_same hS H e o.base_mem hD0 hq (h.out hq).2
  obtain ⟨c1, c2, c3⟩ := runVec2Lay.congr hobj fun r hr i hi ↦ by
    obtain ⟨b, hb, hin, n1, n2⟩ := o.reads j hj r hr
    have hnw := (h.live.2.2 b (h.blks.live b (List.mem_append_right _ (o.obl_mem hj hb)))).2.1
    have hq : InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i) := by
      unfold Within at hin
      unfold NoWrap at hnw
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    exact w.bs_same hS H e (o.obl_mem hj hb) (hD b hb) hq (o.read_kept e h hx hc hj hb n1 n2 hq)
  refine ⟨c3 (o.ok j hj), (o.free j hj).trans c1.symm, fun r hr ↦ ?_⟩
  rw [c2] at hr
  obtain ⟨b, hb, hin, -⟩ := o.reads j hj r hr
  exact ⟨b, hb, hin⟩

/-- A block that `finish` freed is none of the outputs'. -/
theorem Here.freed_bs (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (hF : F.FixOut rt σ1 l1 m1)
    (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) {b0 : BitVec 64 × Nat} (hb : b0 ∈ F.A.Bs) : b0 ∉ F.freed pp b := by
  unfold freed
  by_cases hL : F.L = 0
  · simp [hL]
  · rw [ite_eq_right hL]
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have := (hC.bufLive hL).2.1 0 (by omega)
      rw [BitVec.add_zero] at this
      exact (H.pre.app_blk (List.mem_append_right _ hb) (inRange_first (b := (b, 8 * F.L)) (by show 0 < 8 * F.L; omega))).1
        (hF.reach.rtMem this)
    · exact H.pp_ne hL (List.mem_append_right _ hb) (List.mem_singleton.mp hm)

theorem dropped_ne (o : F.OutsHeap obl) (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (hF : F.FixOut rt σ1 l1 m1)
    (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) : ∀ {j}, j ≤ F.L → (F.base, 584 * F.L) ∉ F.dropped obl pp b j ∧
      ∀ i, j ≤ i → i < F.L → ∀ b0 ∈ obl i, b0 ∉ F.dropped obl pp b j
  | 0, _ => ⟨H.freed_bs hF hC o.base_mem, fun _ _ hi _ hb ↦ H.freed_bs hF hC (o.obl_mem hi hb)⟩
  | j + 1, hj => by
    obtain ⟨h1, h2⟩ := dropped_ne o H hF hC (j := j) (by omega)
    refine ⟨fun h ↦ (List.mem_append.mp h).elim (o.base_ne (by omega)) h1, fun i hji hi b0 hb h ↦ ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact o.obl_ne hi (by omega) (by omega) hb h
    · exact h2 i (by omega) hi b0 hb h

end

/-! ## The code -/

section
variable [Host] {k : Nat}

/-- The walks' environment: the frame. -/
abbrev dropEnv (R : BitVec 64) (m : MachineData) (ret : BitVec 64) : Env := Env.ofMachine m [(R - 8#64, 2456)] (fun _ ↦ 0) ret

theorem dropEnv_wf {R : BitVec 64} {Sf : Nat} {m : MachineData} (h : FreeAt rt Sf R σ m.dmem) (ret : BitVec 64) :
    (dropEnv R m ret).WF := by
  have hlo := h.lo
  have hhi := h.hi
  have e8 : (R - 8#64).toNat = R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  exact Env.wf_of ⟨⟨fun i hi ↦ (h.ok _ (freeAt_frame hlo hhi (inRange_add (by decide) hi))).1,
    by show (R - 8#64).toNat + 2456 ≤ 2 ^ 64; omega⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem dropEnv_match {R : BitVec 64} {m : MachineData} (hr : reg m .rsp = R) (ret : BitVec 64) :
    Match (dropEnv R m ret) dropS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by show reg m .rsp = R - 8#64 + BitVec.ofInt 64 8; rw [hr, fb_add8], trivial⟩ trivial trivial
    trivial

/-- **One output's drop** (`4684` to `4687`): its blocks given back, the frame's words kept. -/
theorem drop_step (hp : Placed code k) (hd : RunVec2DropSpecH rt F.Sap) (hF : F.FixOut rt σ1 l1 m1)
    (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) (hS : AppendCallSite rt S Sw Sd (F.callG m2 l2 σ' pp) m)
    (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (o : F.OutsHeap obl) (e : F.FinEntry) (hx : F.FixPre sb) (hc : F.CntPre rs)
    (hj : j < F.L) {st : MachineState} (a : F.DropAt k rt l2 m2 σ' pp b m l obl j st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtR k 4687 F.R st' ∧ reg st'.data .rbx = outA F.base j ∧
      WordAt st'.data.dmem (F.R + BitVec.ofNat 64 16) 8 (F.L - j) ∧
      ∃ σ, F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b (j + 1)) F.cntW σ l st'.data.dmem) st := by
  obtain ⟨σ, w⟩ := a.left
  have h := H.pre
  have fr := w.freeAt H
  have hwf := dropEnv_wf fr (Host.addrOf (k + 4687)).toBitVec
  obtain ⟨-, ⟨s1, s2, s3, s4⟩, -⟩ := wO_S
  refine walk_then hp wO1_eq hwf.toWFRo (by walk_ret) a.at'.pc (dropEnv_match a.at'.rsp _) ⟨?_, trivial⟩
  rintro st1 ⟨hm1, -, hpc1⟩
  have hrsp1 : rspOf st1.data = F.R - 8#64 := (hm1.regs .rsp _ s1).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = outA F.base j := (hm1.regs .rdi _ s2).trans a.rbx
  have hrbx : reg st1.data .rbx = outA F.base j := (hm1.regs .rbx _ s3).trans a.rbx
  have hpush : SameOutside st.data.dmem st1.data.dmem (InRange (F.R - 8#64) 8) := Trace.Append.Body.xd_push hm1 hwf rfl s4
  have hlo := fr.lo
  have hhi := fr.hi
  have hslot : ∀ q, InRange (F.R - 8#64) 8 q → callStk F.R F.Sap q := fun q hq ↦ by
    have e1 : (F.R - 8#64).toNat = F.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    have e2 : (F.R - BitVec.ofNat 64 (F.Sap + 8)).toNat = F.R.toNat - (F.Sap + 8) := KeccakGkr.toNat_sub_of_le hlo
    have := q.isLt
    unfold callStk InRange at *
    rw [BitVec.toNat_sub, e1] at hq
    rw [BitVec.toNat_sub, e2]
    omega
  have w1 := w.write H (hm1.kept hwf) hpush fun q hq ↦ .inl (hslot q hq)
  have fr1 := w1.freeAt H
  have la1 : LiveApart σ st1.data.dmem := w1.rt.2.1
  obtain ⟨n0, n1⟩ := dropped_ne o H hF hC (Nat.le_of_lt hj)
  have nj : ∀ b0 ∈ obl j, b0 ∉ F.dropped obl pp b j := n1 j le_rfl hj
  have fo : ∀ {b0}, b0 ∈ F.A.Bs → Foreign (F.callG m2 l2 σ' pp) m b0 := fun hb ↦ bp_foreign hS (mem_callBp hb)
  obtain ⟨p1, p2, p3⟩ := w1.drop_pre hS H o e hx hc hj n0 nj
  have hB0 := (w1.foreign _ (fo o.base_mem) n0).1
  have hbl : ∀ b0 ∈ obl j, b0 ∈ σ.live := fun b0 hb ↦ (w1.foreign b0 (fo (o.obl_mem hj hb)) (nj b0 hb)).1
  have hin : ∀ i < 584, InRange F.base (584 * F.L) (outA F.base j + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := h.out_in hj (o := 0) (i := i) (by omega)
    rwa [BitVec.add_zero] at this
  have hself : ∀ {b0 : BitVec 64 × Nat}, b0 ∈ σ.live → ∀ i < b0.2, InRange b0.1 b0.2 (b0.1 + BitVec.ofNat 64 i) := fun hb i hi ↦
    inRange_add (by have := (la1.2.2 _ hb).2.2.2.1; omega) hi
  have hoff : ∀ {b0}, b0 ∈ σ.live → ∀ {q}, InRange b0.1 b0.2 q → ¬ scratchRet st1.data F.Sap q := fun hb q hq hs ↦
    (w1.stk q ((scr_callStk hrsp1 q).mp hs)).2.2 ⟨_, hb, hq⟩
  have hone : ∀ {P : BitVec 64 × Nat → Prop}, P (outA F.base j, 584) → ∀ q ∈ [(reg st1.data .rdi, 584)], P q :=
    fun h q hq ↦ by rw [List.mem_singleton.mp hq, hrdi]; exact h
  have hnw : NoWrap (outA F.base j) 584 := by
    have := h.steps.outNw
    have hle : 584 * j + 584 ≤ 584 * F.L := by omega
    unfold NoWrap outA
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have hglue : GluePre rt F.Sap σ [(reg st1.data .rdi, 584)] (runVec2Free st1.data.dmem (reg st1.data .rdi))
      (runVec2Reads st1.data.dmem (reg st1.data .rdi)) (obl j) st1.data := by
    refine ⟨(fr1.rsRt st1.data).rtPre fr1.rhyp hrsp1, .of_push fr1.al hrsp1 (hm1.df.trans a.at'.df), hone ⟨fun i hi ↦ live_mapped la1 hB0 (hin i hi), hnw,
      fun i hi ↦ ⟨not_own_of_live la1 hB0 (hin i hi), hoff hB0 (hin i hi)⟩⟩, hone fun s hs i hi hq ↦ ?_, by rw [hrdi]; exact p2,
      o.obl_nodup hj, fun b0 hb ↦ ⟨hbl b0 hb, (la1.2.2 b0 (hbl b0 hb)).2.2.2.2.1⟩,
      fun b0 hb i hi ↦ ⟨hone fun hq ↦ ?_, hoff (hbl b0 hb) (hself (hbl b0 hb) i hi)⟩, by rw [hrdi]; exact p3⟩
    · have := hin _ hq
      rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at this
      exact w1.rt.2.2.2.1 _ hB0 s hs i hi this
    · have := hin _ hq
      rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at this
      exact o.base_ne hj (live_eq la1 (hbl b0 hb) hB0 (hself (hbl b0 hb) i hi) this ▸ hb)
  refine call_leaf (env := dropEnv F.R st.data (Host.addrOf (k + 4687)).toBitVec) hpc1 (hd σ (obl j))
    ⟨by rw [hrdi]; exact p1, hglue⟩ fun st2 hpc2 hrsp2 ⟨hpost, _⟩ ↦ ?_
  obtain ⟨σE, x, hdf2, hregs⟩ := xfrees_of_glue hrsp1 la1 hpost
  refine .done _ ⟨⟨hpc2, ?_, hdf2⟩, (hregs .rbx rfl).trans hrbx, a.cnt.of_agree fun i hi ↦ ?_, σE,
    w1.frees H x (fun b0 hb ↦ fo (o.obl_mem hj hb)) nj fun b0 hb ↦ .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (o.obl_mem hj hb))))))⟩
  · show rspOf st2.data = F.R
    rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  · have hq : InRange F.R 2448 (F.R + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) := inRange_word (by decide) (by omega)
    obtain ⟨k1, k2, k3⟩ := w1.stkOk H (.inr hq)
    refine (x.keepAt k1 k2 (fun hs ↦ ?_) fun ⟨b0, hb, hin⟩ ↦ k3 ⟨b0, hbl b0 hb, hin⟩).trans (hpush _ fun hs ↦ ?_)
    · exact callStk_frame hlo hhi hs hq
    · exact callStk_frame hlo hhi (hslot _ hs) hq

/-- **The drops' loop**: from output `j`, `n` outputs left, to `L755` (`4690`). -/
theorem drops_loop (hp : Placed code k) (hd : RunVec2DropSpecH rt F.Sap) (hF : F.FixOut rt σ1 l1 m1)
    (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) (hS : AppendCallSite rt S Sw Sd (F.callG m2 l2 σ' pp) m)
    (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (o : F.OutsHeap obl) (e : F.FinEntry) (hx : F.FixPre sb) (hc : F.CntPre rs) :
    ∀ (n j : Nat), j + (n + 1) = F.L → ∀ st, F.DropAt k rt l2 m2 σ' pp b m l obl j st →
      Eventually (step1 Host.exe) (fun st' ↦ AtR k 4690 F.R st' ∧
        ∃ σ, F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σ l st'.data.dmem) st := by
  have hL55 := H.pre.stack.L55
  -- After a drop: the next output, the count one less, and the test.
  have next : ∀ {n j : Nat}, j + (n + 1) = F.L → ∀ {st}, AtR k 4687 F.R st → reg st.data .rbx = outA F.base j →
      WordAt st.data.dmem (F.R + BitVec.ofNat 64 16) 8 (F.L - j) →
      (∃ σ, F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b (j + 1)) F.cntW σ l st.data.dmem) →
      Eventually (step1 Host.exe) (fun st' ↦ (n ≠ 0 ∧ F.DropAt k rt l2 m2 σ' pp b m l obl (j + 1) st') ∨
        (n = 0 ∧ AtR k 4690 F.R st' ∧
          ∃ σ, F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b (j + 1)) F.cntW σ l st'.data.dmem)) st := by
    intro n j hn st at' rbx cnt ⟨σ, w⟩
    have fr := w.freeAt H
    have hwf := dropEnv_wf fr (Host.addrOf (k + 0)).toBitVec
    have hb0 : (dropEnv F.R st.data (Host.addrOf (k + 0)).toBitVec).regions[0]? = some (F.R - 8#64, 2456) := rfl
    obtain ⟨-, -, s1, s2, s3⟩ := wO_S
    have hv : (Sym.bin .sub .W64 (.load 0 24 8) (.lit 1)).eval (dropEnv F.R st.data (Host.addrOf (k + 0)).toBitVec) =
        BitVec.ofNat 64 n := by
      show BinOp.apply .sub .W64 ((dropEnv F.R st.data _).load 0 (16 + 8) 8) (BitVec.ofNat 64 1) = _
      rw [frame_load rfl rfl cnt, show F.L - j = n + 1 by omega, Trace.Append.Body.xsub_apply,
        Trace.Append.Body.xofNat_sub (by omega) (by omega), Nat.add_sub_cancel]
    have hcv : cMore.eval (dropEnv F.R st.data (Host.addrOf (k + 0)).toBitVec) = !decide (n = 0) := by
      show (!CmpOp.apply .eq .W64 ((Sym.bin .sub .W64 (.load 0 24 8) (.lit 1)).eval _) (BitVec.ofNat 64 0)) = _
      rw [hv, eq_apply (by omega) (by decide)]
    -- Both ways: the state after the block.
    have aft : ∀ {i : Nat} {st' : MachineState}, Match (dropEnv F.R st.data (Host.addrOf (k + 0)).toBitVec) wO2.S0 st'.data →
        st'.pc = Host.addrOf (k + i) → AtR k i F.R st' ∧ reg st'.data .rbx = outA F.base (j + 1) ∧
          WordAt st'.data.dmem (F.R + BitVec.ofNat 64 16) 8 (F.L - (j + 1)) ∧
          F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b (j + 1)) F.cntW σ l st'.data.dmem := fun {i st'} hm hpc ↦ by
      refine ⟨⟨hpc, (hm.regs .rsp _ s1).trans (fb_add8 F.R), hm.df.trans at'.df⟩, ?_, ?_, w.write (W1 := F.cntW) H (hm.kept hwf)
        (fun q hq ↦ hm.get?_mem0 hwf fun ⟨x, hx, b', sz, hb', e1, e2⟩ ↦ hq ?_)
        fun q hq ↦ .inr ⟨inRange_sub (m := 16) (n := 8) hq (by decide) (by decide), hq⟩⟩
      · refine (hm.regs .rbx _ s2).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 584) (reg st.data .rbx) = _
        rw [rbx, ProverX64V3Clmul.Trace.add_apply, outA, outA, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
        rfl
      · have := wordAt_of_write hm hb0 (off := 24) (n := 8) (by decide)
          (fun i hi ↦ by rw [s3]; interval_cases i <;> decide) hv (by omega) (by decide)
        rw [show F.L - (j + 1) = n by omega, ← fr_add]
        exact this
      · rw [s3, List.mem_singleton] at hx
        subst hx
        rw [hb0] at hb'
        cases hb'
        dsimp only at e1 e2
        have hlo := fr.lo
        have hhi := fr.hi
        have e8 : (F.R - 8#64).toNat = F.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
        have e16 : (F.R + BitVec.ofNat 64 16).toNat = F.R.toNat + 16 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
        show InRange (F.R + BitVec.ofNat 64 16) 8 q
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e16]; omega), e16]
        omega
    refine walk_then hp wO2_eq hwf.toWFRo ⟨trivial, trivial, trivial⟩ at'.pc (dropEnv_match at'.rsp _) ⟨?_, ?_, trivial⟩
    · rintro st' ⟨hm, ⟨hc1, -⟩, hpc⟩
      have hn0 : n ≠ 0 := by have := hcv.symm.trans hc1; simpa using this
      obtain ⟨a1, a2, a3, a4⟩ := aft hm hpc
      exact .done _ (.inl ⟨hn0, a1, a2, a3, σ, a4⟩)
    · rintro st' ⟨hm, ⟨hc1, -⟩, hpc⟩
      have hn0 : n = 0 := by have := hcv.symm.trans hc1; simpa using this
      obtain ⟨a1, -, -, a4⟩ := aft hm hpc
      exact .done _ (.inr ⟨hn0, a1, σ, a4⟩)
  intro n
  induction n with
  | zero =>
    intro j hj st a
    refine (drop_step hp hd hF hC hS H o e hx hc (by omega) a).bind fun st1 ⟨b1, b2, b3, b4⟩ ↦
      (next hj b1 b2 b3 b4).mono fun st2 h2 ↦ ?_
    rcases h2 with ⟨h0, -⟩ | ⟨-, h2⟩
    · exact absurd rfl h0
    · rw [← hj]; exact h2
  | succ n ih =>
    intro j hj st a
    refine (drop_step hp hd hF hC hS H o e hx hc (by omega) a).bind fun st1 ⟨b1, b2, b3, b4⟩ ↦
      (next hj b1 b2 b3 b4).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨-, h2⟩ | ⟨h0, -⟩
    · exact ih (j + 1) (by omega) st2 h2
    · exact absurd h0 (Nat.succ_ne_zero n)

/-- **The outputs' drops** (`4679` to `4690`): every output's blocks given back; the outputs' array is still the function's. The
premises are `finish`'s own, the drop glue's contract, and the two INPUT parts of the entry's cut (`FinEntry`, `OutsHeap`). -/
theorem outs_drop (hp : Placed code k) (hd : RunVec2DropSpecH rt F.Sap) (hF : F.FixOut rt σ1 l1 m1)
    (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) (hS : AppendCallSite rt S Sw Sd (F.callG m2 l2 σ' pp) m)
    (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (o : F.OutsHeap obl) (e : F.FinEntry) (hx : F.FixPre sb) (hc : F.CntPre rs)
    {st : MachineState} (a : AtR k 4679 F.R st)
    (w : F.LeftOff rt l2 m2 σ' pp m (F.freed pp b) (fun _ ↦ False) σ l st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtR k 4690 F.R st' ∧
      ∃ σ, F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σ l st'.data.dmem) st := by
  have h := H.pre
  have hnw := h.steps.outNw
  have hpos := o.pos
  have hwf := dropEnv_wf (w.freeAt H) (Host.addrOf (k + 0)).toBitVec
  have hbase := w.frameW H (o := 24) (by decide) (fun _ _ ↦ id) H.after.restPre.pf.wBase
  have hend := w.frameW H (o := 104) (by decide) (fun _ _ ↦ id) H.after.restPre.fix.wEnd
  have hcnt := w.frameW H (o := 16) (by decide) (fun _ _ ↦ id) H.after.restPre.pf.wL
  have eE : (outA F.base F.L).toNat = F.base.toNat + 584 * F.L := toNat_add_ofNat _ _ hnw
  obtain ⟨⟨s1, s2, s3⟩, -, -⟩ := wO_S
  have hcv : cNone.eval (dropEnv F.R st.data (Host.addrOf (k + 0)).toBitVec) = false := by
    show CmpOp.apply .eq .W64 ((dropEnv F.R st.data _).load 0 (24 + 8) 8) ((dropEnv F.R st.data _).load 0 (104 + 8) 8) = _
    rw [frame_load rfl rfl hbase, frame_load rfl rfl hend, eq_apply (BitVec.isLt _) (BitVec.isLt _)]
    refine decide_eq_false ?_
    show ¬ F.base.toNat = (outA F.base F.L).toNat
    rw [eE]
    omega
  refine walk_then hp wO0_eq hwf.toWFRo ⟨trivial, trivial, trivial⟩ a.pc (dropEnv_match a.rsp _) ⟨?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exact absurd (hcv.symm.trans hc1) (by decide)
  · rintro st' ⟨hm, -, hpc⟩
    have hd0 : st'.data.dmem = st.data.dmem := hm.dmem_eq hwf s3
    refine drops_loop hp hd hF hC hS H o e hx hc (F.L - 1) 0 (by omega) st'
      ⟨⟨hpc, (hm.regs .rsp _ s1).trans (fb_add8 F.R), hm.df.trans a.df⟩, ?_, by rw [hd0]; exact hcnt, σ, by
        rw [hd0]; exact w.mono fun _ h ↦ h.elim⟩
    refine (hm.regs .rbx _ s2).trans ?_
    show (dropEnv F.R st.data _).load 0 (24 + 8) 8 = _
    rw [frame_load rfl rfl hbase, ofNat_toNat', outA, Nat.mul_zero, BitVec.add_zero]

end

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.wO0_eq
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.wO1_eq
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.wO2_eq
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.wO_S
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.xfrees_of_glue
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.OutsHeap.read_kept
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.LeftOff.drop_pre
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.drop_step
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.outs_drop
