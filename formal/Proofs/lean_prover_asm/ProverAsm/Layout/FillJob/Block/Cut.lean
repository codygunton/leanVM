module

public import ProverAsm.Layout.FillJob.Block.Blk
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.Acc

/-!
# The fills' block closures: what every cut past the start gives

A cut of a piece of shape `sh` (`Shape.IsCut`: the shared regions `baseRs`, only the first writable, the dirty range
`dirtyAll`, `TABLES` the label region 5), with no heap part:

- `cut_in`: its regions are bytes a step of the block reads, the writable one bytes it writes (`Cut.In`);
- `stop_leaf`: a leaf at a stop call's cut reaches the stop (`StopAt`, from the call's own walk, `stopAt`);
`panic_leaf`: one at a panic's cut reaches a stop of the block, if the rows' instructions do not refute it;
- `reads_same`: the bytes the claims read are the start's;
- `com_leaf`, `buf_leaf`, `post_leaf`: at a leaf whose writes lie in the frame region (`Shape.frameOk`), the facts
  every cut carries, the buffer, and at the end `FillBlockPost`;
- `ctx_at`: the context (`FillCtxAt`) holds of the cut's memory.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows)

@[expose] public section

variable {sh : Shape}

theorem isCut_rs {c : Cut2} (hc : sh.IsCut c = true) {r : Nat} (hr : r < 6) : c.rs[r]? = (baseRs sh.fs sh.sz)[r]? := by
  simp only [Shape.IsCut, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1.2, List.getElem?_take_of_lt hr]

theorem isCut_dirty {c : Cut2} (hc : sh.IsCut c = true) : c.dirty = dirtyAll sh.fs := by
  simp only [Shape.IsCut, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.2

theorem isCut_born {c : Cut2} (hc : sh.IsCut c = true) : c.born = [] := by
  simp only [Shape.IsCut, onlyFrame, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.1.1.1

/-- **The only writable region of a cut is the frame region.** -/
theorem isCut_ro {c : Cut2} (hc : sh.IsCut c = true) {r : Nat} (hr : r < c.rs.length) (hro : r ∉ c.ro) : r = 0 := by
  simp only [Shape.IsCut, onlyFrame, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.contains_iff_mem] at hc
  exact (hc.1.1.1.2 r hr).resolve_right hro

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **Region 0 is the frame region**, from the callees' return slot. -/
theorem frame_region (hc : sh.IsCut c = true) (hA : At2 k m0 8 Out H c P g st) (d : MachineData) :
    (c.envAt k g d).regions[0]? = some (Fragment.fragBase m0, sh.fs) := by
  have h17 : g 17 = Fragment.fragBase m0 := by
    show g 17 = rspOf m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, isCut_rs hc (by decide), ← h17]
  rfl

/-- **A byte of the frame region's range** is a frame byte. -/
theorem inLim_frame (hc : sh.IsCut c = true) (hA : At2 k m0 8 Out H c P g st) {d : MachineData} {q : BitVec 64}
    (hq : InLim (c.envAt k g d) [(0, 0, sh.fs)] q) : Block.InFrameB m0 sh.frameSize q := by
  obtain ⟨⟨r, lo, hi⟩, hmem, b, sz, hb, h1, h2⟩ := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl, rfl⟩ := hmem
  rw [frame_region hc hA, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw : (Fragment.fragBase m0).toNat + sh.fs ≤ 2 ^ 64 :=
    hA.wf.noWrap 0 _ _ (frame_region hc hA st.data)
  show InRange (Fragment.fragBase m0) sh.fs q
  rw [inRange_iff hnw]
  exact ⟨by omega, h2⟩

/-- **The dirty ranges carried by an edge** between cuts of the shape whose ghosts keep the frame's base (17): the
source's and the leaf's ranges, each one of `dirtyAll`, are the target's. -/
theorem dirty_cov {c' : Cut2} (hc : sh.IsCut c = true) (hc' : sh.IsCut c' = true) {g' : Nat → BitVec 64}
    (h17 : g' 17 = g 17) {d d' : MachineData} {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, q ∈ dirtyAll sh.fs) (a : BitVec 64)
    (h : InLim (c.envAt k g d) (c.dirty ++ l) a ∨ H g a) (hH : ∀ a, ¬ H g a) :
    InLim (c'.envAt k g' d') c'.dirty a ∨ False := by
  refine .inl ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · rw [isCut_dirty hc] at hq
    rw [isCut_dirty hc']
    have hq' : q ∈ dirtyAll sh.fs := (List.mem_append.mp hq).elim id (hl q)
    refine ⟨q, hq', b, sz, ?_, h1, h2⟩
    have hr : q.1 = 0 := by
      simp only [dirtyAll, List.mem_singleton] at hq'
      rw [hq']
    have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
    show (c'.regions g')[q.1]? = some (b, sz)
    rw [hr] at hb' ⊢
    rw [Cut.regions_get, isCut_rs hc (by decide)] at hb'
    rw [Cut.regions_get, isCut_rs hc' (by decide)]
    simpa [baseRs, h17] using hb'
  · exact absurd h (hH a)

end

/-- **A frame byte is one a step of the block writes.** -/
theorem frame_wr [Host] {B : Blk} (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {p : BitVec 64}
    (h : InFrameB B.m0 sh.frameSize p) : B.Wr sh p :=
  (inFrameB_cases hS8 hpre.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1 h).imp_left scratchRet_of_scratch

section
variable [Host] {k : Nat} {B : Blk} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's regions are within what a step of the block reads**, the writable one within what it writes. -/
theorem cut_in (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st) : c.In (B.Rd sh) (B.Wr sh) g := by
  have hstk : ∀ p, InFrameB B.m0 sh.frameSize p → B.Wr sh p := fun _ h => frame_wr hpre hS8 h
  intro r b n hb i hi
  refine ⟨?_, fun hro => ?_⟩
  · rcases not_outB.mp (hA.outer r b n hb (by rw [isCut_born hc]; exact List.not_mem_nil) i hi) with h | h | h | h
    · exact .inr (hstk _ h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h.1))
  · obtain rfl := isCut_ro hc (regions_lt (B := c.toCut) hb) hro
    have h0 : (c.regions g)[0]? = some (Fragment.fragBase B.m0, sh.fs) := frame_region hc hA st.data
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hstk _ (inRange_off _ hi)

/-- **The bytes the claims read are the start's** at a cut with no heap part. -/
theorem reads_same (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {p : BitVec 64} (hp : FillReads sh.kind B.y B.a p) : st.data.dmem.get? p = B.m0.dmem.get? p := by
  refine hA.frame p fun h => ?_
  rcases h with h | h | h | h
  · rw [isCut_dirty hc] at h
    exact not_fillJ_of_frame hpre hS8 (inLim_frame hc hA h) (fillJ_of_reads hp)
  · exact h
  · exact not_outB_of_fillReads hp h
  · have := FillInv.isSome hpre.2.1 hp
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **The facts every cut carries, at the start.** -/
theorem com_start (hpre : B.Pre sh) : Com sh B B.m0 :=
  ⟨hpre.2.2.2.2.2.1, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **The facts every cut carries, after a leaf** whose writes lie in the frame region and miss the live slots. -/
theorem com_leaf (hpre : B.Pre sh) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    (hcom : Com sh B st.data) {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : sh.frameOk buf Sy = true) : Com sh B d := by
  simp only [Shape.frameOk, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨hww, hkeep⟩, -⟩ := hf
  obtain ⟨hdf, hrt, hk0⟩ := hcom
  have hso : SameOutside st.data.dmem d.dmem (InLim (c.envAt k g st.data) [(0, 0, sh.fs)]) :=
    hm.sameOutside_within hA.wf hww
  have hfr : (c.envAt k g st.data).regions[0]? = some (Fragment.fragBase B.m0, sh.fs) := frame_region hc hA _
  refine ⟨hm.df.trans hdf, fun p hp => (hso p fun h => hp (.inr (inLim_frame hc hA h))).trans (hrt p hp),
    fun o ho i hi => ?_⟩
  · have ho8 : o.1 + 8 + o.2 ≤ sh.fs := by have := sh.keep_le o ho; simp only [Shape.fs]; omega
    have hu := hkeep (o.1 + 8, o.2) (List.mem_map_of_mem ho)
    have hsame := ProverAsm.Bus.X64.LayoutTables.untouched_same hm hfr ho8 hu i hi
    have hstk : StackOk B.m0 B.S := hpre.2.2.2.2.1
    rw [Fragment.fragBase_add B.m0 (by omega), show o.1 + 8 - 8 = o.1 by omega, BitVec.add_assoc,
      ← BitVec.ofNat_add] at hsame
    exact hsame.trans (hk0 o ho i hi)

/-- **The buffer after a leaf** that leaves it alone. -/
theorem buf_leaf (hpre : B.Pre sh) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {buf : ProverAsm.Model.Witness.Tables.Buf sh.kind.nCommittedColumns}
    (hb : BufAt st.data.dmem (rspOf B.m0 + BitVec.ofNat 64 sh.bufOff) buf) {Sy : SState}
    {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) (hf : sh.frameOk true Sy = true) :
    BufAt d.dmem (rspOf B.m0 + BitVec.ofNat 64 sh.bufOff) buf := by
  simp only [Shape.frameOk, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hf
  have hu := hf.2
  have hstk : StackOk B.m0 B.S := hpre.2.2.2.2.1
  intro col hcol
  refine ksAt_agree (hb col hcol) fun i hi => ?_
  rw [Vector.length_toList] at hi
  have hbl := sh.buf_le
  have hi' : 256 * col + i < sh.bufSize := by
    simp only [Shape.bufSize, runRows] at hi hbl ⊢
    have : col + 1 ≤ sh.kind.nCommittedColumns := hcol
    omega
  have hsame := ProverAsm.Bus.X64.LayoutTables.untouched_same hm (frame_region hc hA st.data)
    (by simp only [Shape.fs, Shape.bufSize] at hbl ⊢; omega) hu (256 * col + i) hi'
  have e : Fragment.fragBase B.m0 + BitVec.ofNat 64 (sh.bufOff + 8) + BitVec.ofNat 64 (256 * col + i) =
      rspOf B.m0 + BitVec.ofNat 64 sh.bufOff + BitVec.ofNat 64 (8 * runRows * col) + BitVec.ofNat 64 i := by
    rw [Fragment.fragBase_add B.m0 (by omega)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show sh.bufOff + 8 - 8 + (256 * col + i) = sh.bufOff + 8 * runRows * col + i by
      simp only [runRows]; omega]
  rw [e] at hsame
  exact hsame

/-- **The end**: `FillBlockPost` at a leaf from a cut past the start whose writes lie in the frame region and miss
the live slots, RSP and the kept registers the start's, the buffer the block's. -/
theorem post_leaf (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    (hcom : Com sh B st.data) {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : sh.frameOk buf Sy = true) (hrsp : Sy.reg .rsp = some (.ptr 0 8))
    (hbuf : BufAt d.dmem (rspOf B.m0 + BitVec.ofNat 64 sh.bufOff) (blockOut sh.kind B.a B.t))
    (hregs : ∀ r ∈ sh.regs, reg d r = reg B.m0 r) :
    FillBlockPost B.S sh.frameSize sh.bufOff sh.keep sh.regs sh.kind B.a B.t B.m0 d := by
  obtain ⟨hdf, hrt, hkeep⟩ := com_leaf hpre hc hA hcom hm hf
  refine post_of hpre hS8 hrt (hA.kept.trans (hm.kept_ro hA.wf)) ?_ hdf hbuf hkeep hregs
  rw [show rspOf d = _ from hm.regs .rsp _ hrsp]
  show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [Env.base_eq (frame_region hc hA st.data)]
  exact BitVec.sub_add_cancel _ _

/-- **A cut's new regions of the job's bytes** (what the claims read, `TABLES`' buffers), from `p`: mapped, not
wrapping,
apart from the frame region, no outer memory. -/
theorem fresh_bytesN (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {Bc : Cut2} (hc' : sh.IsCut Bc = true) {g' : Nat → BitVec 64}
    {p : Nat} {d : MachineData} (hp : 0 < p) (h17 : g' 17 = Fragment.fragBase B.m0)
    (hrd : ∀ r, p ≤ r → ∀ b n, (Bc.regions g')[r]? = some (b, n) → 0 < n ∧ NoWrap b n ∧ Mapped d.dmem b n ∧
      ∀ i < n, FillReads sh.kind B.y B.a (b + BitVec.ofNat 64 i) ∨ InRegions B.tb (b + BitVec.ofNat 64 i)) :
    Fresh2 B.m0 d (B.Out sh) Bc g' p := by
  intro r hr b n hb
  have hro' : r ∈ Bc.ro := Classical.byContradiction fun h => by
    have := isCut_ro hc' (regions_lt (B := Bc.toCut) hb) h
    omega
  obtain ⟨hn, hnw, hmap, hF⟩ := hrd r hr b n hb
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ i hi => not_outB.mpr (.inr ((hF i hi).imp_right .inl)),
    fun h => absurd h (by rw [isCut_born hc']; exact List.not_mem_nil)⟩
  obtain rfl := isCut_ro hc' (regions_lt (B := Bc.toCut) hb2) (hro2.resolve_left (not_not.mpr hro'))
  rw [Cut.regions_get, isCut_rs hc' (by decide)] at hb2
  have hb2' : (some (g' 17, sh.fs) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
  rw [h17, Option.some.injEq, Prod.mk.injEq] at hb2'
  obtain ⟨rfl, rfl⟩ := hb2'
  exact (frame_apart_bytes hpre hS8 hn hnw fun i hi => (hF i hi).imp_left fillJ_of_reads).symm

/-- **A cut's new regions of bytes the claims read**, from `p` (`fresh_bytesN`). -/
theorem fresh_readsN (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {Bc : Cut2} (hc' : sh.IsCut Bc = true) {g' : Nat → BitVec 64}
    {p : Nat} {d : MachineData} (hk : Kept B.m0.dmem d.dmem) (hp : 0 < p)
    (h17 : g' 17 = Fragment.fragBase B.m0)
    (hrd : ∀ r, p ≤ r → ∀ b n, (Bc.regions g')[r]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
      ∀ i < n, InRegions (fillEnvRegions sh.kind B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
        B.a.reads (b + BitVec.ofNat 64 i)) :
    Fresh2 B.m0 d (B.Out sh) Bc g' p :=
  fresh_bytesN hpre hS8 hc' hp h17 fun r hr b n hb => by
    obtain ⟨hn, hnw, hR⟩ := hrd r hr b n hb
    have hF : ∀ i < n, FillReads sh.kind B.y B.a (b + BitVec.ofNat 64 i) := fun i hi =>
      (hR i hi).elim .inl fun h => .inr (.inl h)
    exact ⟨hn, hnw, fun i hi => hk _ (FillInv.isSome hpre.2.1 (hF i hi)), fun i hi => .inl (hF i hi)⟩

/-- **A cut's one new region of bytes the claims read**: mapped, not wrapping, apart from the frame region, no outer
memory. -/
theorem fresh_reads (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {Bc : Cut2} (hc' : sh.IsCut Bc = true) {g' : Nat → BitVec 64}
    {p : Nat} {d : MachineData} (hk : Kept B.m0.dmem d.dmem) (hp : 0 < p) (hlen : Bc.rs.length = p + 1)
    (h17 : g' 17 = Fragment.fragBase B.m0)
    (hrd : ∀ b n, (Bc.regions g')[p]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
      ∀ i < n, InRegions (fillEnvRegions sh.kind B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
        B.a.reads (b + BitVec.ofNat 64 i)) :
    Fresh2 B.m0 d (B.Out sh) Bc g' p :=
  fresh_readsN hpre hS8 hc' hk hp h17 fun r h1 b n hb => by
    have := regions_lt (B := Bc.toCut) hb
    rw [show r = p by omega] at hb
    exact hrd b n hb

/-- **Ghost 17 is the frame region's base.** -/
theorem base17 (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st) : g 17 = Fragment.fragBase B.m0 := by
  show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- **A read byte at a leaf** from a cut past the start, the leaf's writes in the frame region: the start's. -/
theorem leaf_reads (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : sh.frameOk buf Sy = true) {p : BitVec 64} (hp : B.a.reads p) :
    d.dmem.get? p = B.m0.dmem.get? p := by
  have hww : writesWithin Sy [(0, 0, sh.fs)] = true := by
    simp only [Shape.frameOk, Bool.and_eq_true] at hf
    exact hf.1.1
  refine (hm.sameOutside_within hA.wf hww p fun h => ?_).trans
    (reads_same hpre hS8 hc hA (fillReads_of_reads hp))
  exact not_fillJ_of_frame hpre hS8 (inLim_frame hc hA h) (fillJ_of_reads (fillReads_of_reads hp))

end

/-- **A `Vec`'s 24 bytes** in memory restricted to `R` are bytes of `R`. -/
theorem vecAt_restrict {d : DataMem} {R : BitVec 64 → Prop} {a p : BitVec 64} {n : Nat}
    (h : VecAt (restrictTo d R) a p n) {i : Nat} (hi : i < 24) : R (a + BitVec.ofNat 64 i) := by
  obtain ⟨cap, hc, hp, hl, -⟩ := h
  have hR : ∀ o, ∀ {v}, UsizeAt (restrictTo d R) (off a o) v → ∀ j < 8, R (a + BitVec.ofNat 64 (o + j)) :=
    fun o _ hu j hj => by
      have := (UsizeAt.of_restrictTo hu).2 j hj
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hz : off a 0 = a := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [← hz] at hc
  rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i) with h0 | ⟨h0, h1⟩ | h0
  · have := hR 0 hc i h0
    rwa [Nat.zero_add] at this
  · have := hR 8 hp (i - 8) (by omega)
    rwa [show 8 + (i - 8) = i by omega] at this
  · have := hR 16 hl (i - 16) (by omega)
    rwa [show 16 + (i - 16) = i by omega] at this

section
variable [Host] {k : Nat} {B : Blk} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A stop call's cut**, directive `d`: from a state there whose 8 bytes below RSP are data memory a step of the
block writes, the run is at a stop. -/
def StopAt (sh : Shape) (B : Blk) (k d : Nat) : Prop :=
  ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
    Mapped st.data.dmem (rspOf st.data - 8#64) 8 →
    (∀ i < 8, B.Wr sh (rspOf st.data - 8#64 + BitVec.ofNat 64 i)) → Eventually (B.tr sh) AtStop st

/-- **A stop call's cut from its own walk**, whose leaves call stop entries. -/
theorem stopAt {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {d d' : Nat} {lv : List Leaf}
    (hw : run code jt [] d stopS = some lv) (hl : ∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l d') :
    StopAt sh B k d := fun _ hpc h8 hmap hW =>
  (stop_callAcc hp hw hl hpc h8 hmap (fun i hi => .inr (hW i hi)) hW).thenR (B.lift sh) fun _ h => .done _ h

/-- **A leaf at a stop call's cut**, RSP 8 into the frame region: the run is at a stop. -/
theorem stop_leaf (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {S : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hs : StopAt sh B k d) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (B.tr sh) AtStop st' := by
  have hstk : StackOk B.m0 B.S := hpre.2.2.2.2.1
  have h0 := frame_region hc hA st.data
  have hr : rspOf st'.data = rspOf B.m0 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    exact BitVec.sub_add_cancel _ _
  have hf : ∀ i < 8, InFrameB B.m0 sh.frameSize (rspOf st'.data - 8#64 + BitVec.ofNat 64 i) := fun i hi => by
    rw [hr]
    exact inRange_off _ (by omega)
  refine hs st' hpc (by rw [hr]; have := hstk.1; omega) (fun i hi => ?_) fun i hi => frame_wr hpre hS8 (hf i hi)
  rw [hr]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ h0 i (by simp only [Shape.fs]; omega))

/-- **A leaf at a panic's cut**, its conditions refuted by the rows' instructions: the run is at one of the block's
stops. -/
theorem panic_leaf (hst : B.Stops) (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {S : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hs : StopAt sh B k d) (hpc : st'.pc = Host.addrOf (k + d))
    (hx : OpsFit B.a.trace B.a.prog → False) : Eventually (B.tr sh) B.Stp st' :=
  (stop_leaf hpre hS8 hc hA hm hrsp hs hpc).monoR (hst.ok.elim (fun h => (hx h).elim) id)

/-- **A `usize` of the restricted memory, at a cut**: in the cut's memory. -/
theorem usize_cut (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {a : BitVec 64} {v : Nat} (h : UsizeAt (restrictTo B.m0.dmem B.a.reads) a v) : UsizeAt st.data.dmem a v := by
  obtain ⟨hu, hR⟩ := UsizeAt.of_restrictTo h
  exact usizeAt_agree hu fun i hi => reads_same hpre hS8 hc hA (fillReads_of_reads (hR i hi))

/-- **Bytes of the restricted memory, at a cut**: in the cut's memory. -/
theorem bytesAt_cut (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {a : BitVec 64} {bs : List UInt8} (h : BytesAt (restrictTo B.m0.dmem B.a.reads) a bs) :
    BytesAt st.data.dmem a bs := by
  obtain ⟨hb, hR⟩ := BytesAt.of_restrictTo h
  exact bytesAt_agree hb fun i hi => reads_same hpre hS8 hc hA (fillReads_of_reads (hR i hi))

/-- **A word of the restricted memory, at a cut**: in the cut's memory. -/
theorem wordAt_cut (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {a : BitVec 64} {n v : Nat} (h : WordAt (restrictTo B.m0.dmem B.a.reads) a n v) : WordAt st.data.dmem a n v := by
  obtain ⟨hw, hR⟩ := WordAt.of_restrictTo h
  exact wordAt_agree hw fun i hi => reads_same hpre hS8 hc hA (fillReads_of_reads (hR i hi))

/-- **A `usize` of the restricted memory, at a leaf** from a cut, its writes in the frame region. -/
theorem usize_leaf' (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : sh.frameOk buf Sy = true) {a : BitVec 64} {v : Nat} (h : UsizeAt (restrictTo B.m0.dmem B.a.reads) a v) :
    UsizeAt d.dmem a v := by
  obtain ⟨hu, hR⟩ := UsizeAt.of_restrictTo h
  exact usizeAt_agree hu fun i hi => leaf_reads hpre hS8 hc hA hm hf (hR i hi)

/-- **The context at a leaf** from a cut, its writes in the frame region. -/
theorem ctx_leaf (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : sh.frameOk buf Sy = true) : FillCtxAt d.dmem B.y.ctx sh.kind B.a :=
  hpre.2.1.2.2.1 _ fun _ hp => leaf_reads hpre hS8 hc hA hm hf hp

/-- **A read byte from a cut to a leaf**, its writes in the frame region: unchanged. -/
theorem reads_move (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st)
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : sh.frameOk buf Sy = true) {p : BitVec 64} (hp : B.a.reads p) : d.dmem.get? p = st.data.dmem.get? p :=
  (leaf_reads hpre hS8 hc hA hm hf hp).trans
    (reads_same hpre hS8 hc hA (fillReads_of_reads hp)).symm

/-- **The context at a cut past the start** with no heap part. -/
theorem ctx_at (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st) :
    FillCtxAt st.data.dmem B.y.ctx sh.kind B.a :=
  hpre.2.1.2.2.1 _ fun _ hp => reads_same hpre hS8 hc hA (fillReads_of_reads hp)

end

end

end ProverAsm.Layout.FillJob.Block
