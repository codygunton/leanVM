module

public import ProverX64V3Clmul.Pool.FinishCall.Steps
import ProverAsm.Heavy

/-!
# `finish`'s parts in `segments::run` (x86-64)

After the steps loop (`L739`, `4613`), `finish` allocates the parts, `24 L` bytes
(`__rust_alloc(24 L, 8)`), and fills them, two outputs at a time (`L744`) and the last one alone
(`L746`), to `RowSet::append`'s call (`L747`, `4663`). Entry `i` is output `i`'s `RowSet`'s address
(`out_i + 48`) and its count slice's address and length (output `i`'s words at `32` and `40`):
`PartsOk`.

`SMem.rtPost`: the loop's memory (`SMem`) survives a call into the runtime that writes only the
runtime's memory, its stack and the unmapped (`RtPost` with nothing given). `PMem` is the loop's
memory with the parts: a live block, `Born`, not the runtime's and apart from `steps`' block.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (reg_of_keepsAll load_eval wordAt_of_write)

@[expose] public section

/-- **The parts at `pp`**, their first `c` entries: entry `i` holds output `i`'s `RowSet`'s address
and its words at `32` and `40` in `dS`. -/
def PartsOk (d dS : DataMem) (pp base : BitVec 64) (c : Nat) : Prop :=
  ∀ i < c, WordAt d (pp + BitVec.ofNat 64 (24 * i)) 8 (outA base i + 48#64).toNat ∧
    WordAt d (pp + BitVec.ofNat 64 (24 * i + 8)) 8 (wordOf dS (outA base i + 32#64) 8) ∧
    WordAt d (pp + BitVec.ofNat 64 (24 * i + 16)) 8 (wordOf dS (outA base i + 40#64) 8)

/-- The steps loop's end: `steps`' length and bytes. -/
abbrev SCtx.lenE (C : SCtx) : Nat := C.len0 + lanesLen C.nl C.L
abbrev SCtx.BE (C : SCtx) : List UInt8 := C.B0 ++ lanesBytes C.d0 C.ln C.nl C.L

section
variable [Kraken.Labels]

/-- What the parts take besides the loop's: the frame's words `L` (at `16`), the outputs' base (at
`24`) and the pair mask `-2` (at `984`); `L` below `2^55`; the allocation's stack within `S`. -/
structure PFix (C : SCtx) (Sa : Nat) : Prop where
  wL : WordAt C.d0 (C.R + 16#64) 8 C.L
  wBase : WordAt C.d0 (C.R + 24#64) 8 C.base.toNat
  wMask : WordAt C.d0 (C.R + 984#64) 8 (2 ^ 64 - 2)
  L55 : C.L < 2 ^ 55
  sa : Sa ≤ C.S

/-- **The loop's memory with the parts** at `pp`, their first `c` entries filled. -/
structure PMem (rt : Runtime) (C : SCtx) (σ : RtState) (hh : VecHdr) (pp : BitVec 64) (c : Nat)
    (d : DataMem) : Prop where
  sm : SMem rt C C.lenE C.BE σ hh d
  live : (pp, 24 * C.L) ∈ σ.live
  nw : NoWrap pp (24 * C.L)
  born : ∀ i < 24 * C.L, C.Born (pp + BitVec.ofNat 64 i)
  own : ∀ i < 24 * C.L, ¬ σ.own (pp + BitVec.ofNat 64 i)
  notSteps : ∀ i < 24 * C.L, ¬ InRegions (hh.block 200) (pp + BitVec.ofNat 64 i)
  ok : PartsOk d C.d0 pp C.base c

end

section
variable [Host]

/-- **At `RowSet::append`'s call site** (`L747`, `4663`) with `L ≥ 1`: RSP the frame, RBX the parts,
the direction flag clear, the parts filled. -/
def PartsDone (k : Nat) (rt : Runtime) (C : SCtx) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4663) ∧ reg st.data .rsp = C.R ∧ st.data.df = false ∧
    ∃ σ hh pp, reg st.data .rbx = pp ∧ PMem rt C σ hh pp C.L st.data.dmem

end

end

public section

/-! ## Calls into the runtime from the loop's memory -/

theorem wordAt_one_of {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    WordAt d a 1 (v % 256) := by
  refine wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_
  obtain rfl : i = 0 := by omega
  rw [h.byte (by decide : 0 < 8)]
  congr 1
  apply UInt8.toNat.inj
  simp

section
variable [Kraken.Labels] {rt : Runtime} {C : SCtx}

omit [Kraken.Labels] in
theorem SCtx.born_of_unmapped {C : SCtx} {d : DataMem} (hk : Kept C.d0 d) {q : BitVec 64}
    (h : (d.get? q).isNone) : C.Born q := by
  refine .inr (.inl ?_)
  cases e : C.d0.get? q with
  | none => rfl
  | some _ =>
    have := hk q (by rw [e]; rfl)
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this
    exact absurd this (by simp)

/-- **The runtime's precondition at a call from the frame** (RSP the return slot), from the loop's
memory, the walk having written only the return slot. -/
theorem SMem.callPre (h : SFix rt C) {len : Nat} {B : List UInt8} {σ : RtState} {hh : VecHdr}
    {d : DataMem} (hs : SMem rt C len B σ hh d) {m1 : MachineData} (hrsp1 : rspOf m1 = C.R - 8#64)
    (hk : Kept d m1.dmem) (hso : SameOutside d m1.dmem (InRange (C.R - 8#64) 8)) {Sx : Nat}
    (hsx : Sx ≤ C.S) : RtPre rt Sx σ m1 := by
  have hF := h.frame
  have hfb := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  have hretStk : ∀ q, InRange (C.R - 8#64) 8 q → stk C.R C.S q := fun q hq ↦
    wakeSt_stk hF le_rfl (wakeSt_of_ret hF le_rfl hq)
  have hscr : ∀ q, scratchRet m1 Sx q → stk C.R C.S q := fun q hq ↦ by
    unfold scratchRet at hq; rw [hrsp1] at hq
    exact wakeSt_stk hF le_rfl (wakeSt_mono hF hsx hq)
  refine ⟨⟨by rw [hrsp1, hfb]; omega, by rw [hrsp1, hfb]; omega, fun i hi ↦ ?_⟩,
    rt.inv_frame σ _ _ hs.rt.1 fun q ho ↦ hso q fun hw ↦ h.lowOk q (hretStk q hw) (hs.own q ho),
    LiveApart.of_kept hs.rt.2.1 hk, fun q hq ho ↦ h.lowOk q (hscr q hq) (hs.own q ho),
    GotSlots.of_sameOutside hs.rt.2.2 hso fun l hl i hi hq ↦ h.got l hl i hi (hretStk _ hq),
    fun l hl i hi hq ↦ h.got l hl i hi (hscr _ hq)⟩
  rw [hrsp1]
  have hq : stk C.R C.S (C.R - 8#64 - BitVec.ofNat 64 Sx + BitVec.ofNat 64 i) :=
    wakeSt_stk hF hsx (inRange_add (by omega) hi)
  exact hk _ (hs.kept _ (h.stkM _ hq))

/-- **The loop's memory after a call into the runtime** that gives it nothing (`RtPost` with `G`
false) and keeps the live blocks live, the walk to the call having written only the return slot. -/
theorem SMem.rtPost (h : SFix rt C) {len : Nat} {B : List UInt8} {σ σ' : RtState} {hh : VecHdr}
    {d : DataMem} (hs : SMem rt C len B σ hh d) {m1 m2 : MachineData} (hrsp1 : rspOf m1 = C.R - 8#64)
    (hk : Kept d m1.dmem) (hso : SameOutside d m1.dmem (InRange (C.R - 8#64) 8)) {Sx : Nat}
    (hsx : Sx ≤ C.S) (hp : RtPost rt Sx σ σ' (fun _ ↦ False) m1 m2)
    (hlive : ∀ b ∈ σ.live, b ∈ σ'.live) : SMem rt C len B σ' hh m2.dmem := by
  have hF := h.frame
  obtain ⟨hsv, hinv, hla, hso2, hown, hgs⟩ := hp
  have hk2 : Kept d m2.dmem := fun q hq ↦ hsv.2 q (hk q hq)
  have hretChg : ∀ q, InRange (C.R - 8#64) 8 q → C.Chg q := fun q hq ↦
    .inr (.inr (wakeSt_of_ret hF le_rfl hq))
  have hunm : ∀ q, (m1.dmem.get? q).isNone → C.Born q := fun q hq ↦
    C.born_of_unmapped (fun q' hq' ↦ hk q' (hs.kept q' hq')) hq
  -- A byte neither `Born` nor the stack's is as before.
  have hsame : ∀ q, ¬ C.Born q → ¬ wakeSt C.R C.S q → m2.dmem.get? q = d.get? q := by
    intro q hb hns
    rw [hso2 q ?_, hso q fun hw ↦ hns (wakeSt_of_ret hF le_rfl hw)]
    rintro (ho | hsc | hf | hu)
    · exact hb (hs.own q ho)
    · unfold scratch at hsc; rw [hrsp1] at hsc
      exact hns (wakeSt_mono hF hsx (wakeSt_of_scratch hsc))
    · exact hf
    · exact hb (hunm q hu)
  -- A byte of `steps`' block: mapped and not the runtime's, so as before.
  have hblkSame : ∀ q, InRegions (hh.block 200) q → m2.dmem.get? q = d.get? q := by
    intro q hq
    obtain ⟨b, hb, hin⟩ := hq
    have hbl := hs.blk b hb
    have hno : ¬ σ.own q := by
      have := hs.rt.2.1.1 b hbl.1 _ hin
      rwa [ProverX64V3Clmul.Runtime.addr_of_sub'] at this
    have hm : (d.get? q).isSome := by
      have := hbl.2.1 _ hin
      rwa [ProverX64V3Clmul.Runtime.addr_of_sub'] at this
    have hns : ¬ stk C.R C.S q := fun hstk ↦ h.lowOk q hstk (hs.born q ⟨b, hb, hin⟩)
    rw [hso2 q ?_, hso q fun hw ↦ hns (wakeSt_stk hF le_rfl (wakeSt_of_ret hF le_rfl hw))]
    rintro (ho | hsc | hf | hu)
    · exact hno ho
    · unfold scratch at hsc; rw [hrsp1] at hsc
      exact hns (wakeSt_stk hF le_rfl (wakeSt_mono hF hsx (wakeSt_of_scratch hsc)))
    · exact hf
    · have := hk q hm
      rw [Option.isNone_iff_eq_none] at hu
      rw [hu] at this
      exact absurd this (by simp)
  have hhdr : ∀ i < 24, m2.dmem.get? (C.sv + BitVec.ofNat 64 i) = d.get? (C.sv + BitVec.ofNat 64 i) :=
    fun i hi ↦ hsame _ (h.svOff _ (inRange_add (by decide) hi)).1
      fun hw ↦ (h.svOff _ (inRange_add (by decide) hi)).2 (wakeSt_stk hF le_rfl hw)
  have hsvW : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (C.sv + BitVec.ofNat 64 o) 8 v →
      WordAt m2.dmem (C.sv + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]; exact hhdr _ (by omega)
  refine ⟨⟨hinv, hla, hgs⟩, fun q ho ↦ ?_, fun b hb hn ↦ hlive b (hs.live b hb hn),
    ⟨?_, ?_, ?_, hs.hdr.2.2.2⟩,
    fun b hb ↦ ⟨hlive b (hs.blk b hb).1, fun i hi ↦ hk2 _ ((hs.blk b hb).2.1 i hi), (hs.blk b hb).2.2⟩,
    hs.cap63, hs.born, fun i hi ↦ ?_, hs.blen, fun q hq ↦ hk2 q (hs.kept q hq), fun q hq ↦ ?_⟩
  · rcases hown q ho with ho | hu | hf
    · exact hs.own q ho
    · exact hunm q hu
    · exact hf.elim
  · have := hsvW (o := 0) (by decide) (by rw [BitVec.add_zero]; exact hs.hdr.1)
    rwa [BitVec.add_zero] at this
  · exact hsvW (o := 8) (by decide) hs.hdr.2.1
  · exact hsvW (o := 16) (by decide) hs.hdr.2.2.1
  · rw [hblkSame _ (hs.inBlock hi)]; exact hs.bytes i hi
  · rw [hsame q (fun hb ↦ hq (.inl hb)) fun hw ↦ hq (.inr (.inr hw))]
    exact hs.same q hq

end


/-! ## Writing the parts -/

section
variable [Kraken.Labels] {rt : Runtime} {C : SCtx}

omit [Kraken.Labels] in
theorem parts_in {pp : BitVec 64} {L : Nat} {q : BitVec 64}
    (hq : InRange pp (24 * L) q) : ∃ i < 24 * L, q = pp + BitVec.ofNat 64 i :=
  ⟨(q - pp).toNat, hq, (ProverX64V3Clmul.Runtime.addr_of_sub' pp q).symm⟩

/-- **The parts' memory after writes in the parts only**. -/
theorem PMem.write (h : SFix rt C) {σ : RtState} {hh : VecHdr} {pp : BitVec 64} {c c' : Nat}
    {d d' : DataMem} (hm : PMem rt C σ hh pp c d) (hk : Kept d d')
    (hso : SameOutside d d' (InRange pp (24 * C.L))) (hok : PartsOk d' C.d0 pp C.base c') :
    PMem rt C σ hh pp c' d' := by
  have hs := hm.sm
  have hF := h.frame
  have hin : ∀ q, InRange pp (24 * C.L) q → C.Born q ∧ ¬ σ.own q ∧ ¬ InRegions (hh.block 200) q := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := parts_in hq
    exact ⟨hm.born i hi, hm.own i hi, hm.notSteps i hi⟩
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange pp (24 * C.L) (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi hq ↦ hs.rt.2.2.2.1 _ hm.live l hl i hi hq
  refine ⟨⟨RtAt.of_same hs.rt hk hso (fun q hq ↦ (hin q hq).2.1) hgot, hs.own, hs.live,
      ⟨hs.hdr.1.of_agree fun i hi ↦ hso _ fun hq ↦ (h.svOff _ (inRange_add (by decide) (by omega))).1
          (hin _ hq).1,
        hs.hdr.2.1.of_agree fun i hi ↦ hso _ fun hq ↦ (h.svOff _ (by
          rw [add_ofNat_add_ofNat]; exact inRange_add (by decide) (by omega))).1 (hin _ hq).1,
        hs.hdr.2.2.1.of_agree fun i hi ↦ hso _ fun hq ↦ (h.svOff _ (by
          rw [add_ofNat_add_ofNat]; exact inRange_add (by decide) (by omega))).1 (hin _ hq).1,
        hs.hdr.2.2.2⟩,
      fun b hb ↦ ⟨(hs.blk b hb).1, fun i hi ↦ hk _ ((hs.blk b hb).2.1 i hi), (hs.blk b hb).2.2⟩,
      hs.cap63, hs.born, fun i hi ↦ ?_, hs.blen, fun q hq ↦ hk q (hs.kept q hq),
      fun q hq ↦ (hso q fun hp ↦ hq (.inl (hin q hp).1)).trans (hs.same q hq)⟩,
    hm.live, hm.nw, hm.born, hm.own, hm.notSteps, hok⟩
  rw [hso _ fun hp ↦ (hin _ hp).2.2 (hs.inBlock hi)]
  exact hs.bytes i hi

/-- An output's word in the loop's memory is its word at the start. -/
theorem SMem.outWord (h : SFix rt C) {len : Nat} {B : List UInt8} {σ : RtState} {hh : VecHdr}
    {d : DataMem} (hs : SMem rt C len B σ hh d) {j o : Nat} (hj : j < C.L) (ho : o + 8 ≤ 584) :
    wordOf d (outA C.base j + BitVec.ofNat 64 o) 8 = wordOf C.d0 (outA C.base j + BitVec.ofNat 64 o) 8 :=
  wordOf_congr fun i hi ↦ hs.same _ (h.outOff _ (by
    rw [outA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact inRange_add h.o64 (by omega))).1

end

/-! ## The fill's walks -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- Entry `i`'s bytes are outside entries `[j, j + n)` for `i` outside them. -/
theorem entry_out {pp : BitVec 64} {L i j n t : Nat} (hnw : NoWrap pp (24 * L)) (hjn : j + n ≤ L)
    (hn : 0 < n) (hiL : i < L) (hij : i < j ∨ j + n ≤ i) (ht : t < 24) :
    ¬ InRange (pp + BitVec.ofNat 64 (24 * j)) (24 * n) (pp + BitVec.ofNat 64 (24 * i + t)) := by
  unfold NoWrap at hnw
  have e1 : (pp + BitVec.ofNat 64 (24 * j)).toNat = pp.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A walk whose writes all lie in region `r` changes memory only there. -/
theorem same_of_writes {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WFRo)
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    (hw : ∀ w ∈ S.mem, w.r = r ∧ w.off + w.n ≤ n) : SameOutside env.mem0 m.dmem (InRange b n) :=
  fun q hq ↦ hm.get?_mem0_ro hwf fun ⟨w, hwm, b', sz, hb', h1, h2⟩ ↦ by
    obtain ⟨hr, hle⟩ := hw w hwm
    rw [hr, hb] at hb'
    cases hb'
    have hnw := hwf.noWrap r b n hb
    exact hq ((ProverX64V3Clmul.Runtime.inRange_iff hnw).mpr ⟨by omega, by omega⟩)

variable {rt : Runtime} {C : SCtx}

/-- The fill's walks' environment: the frame, `n1` bytes of the parts from entry `e`, `n2` bytes
of the outputs from output `o`'s word at `32` (read-only). -/
abbrev fillEnv (C : SCtx) (pp : BitVec 64) (e n1 o n2 : Nat) (m : MachineData) : Env :=
  renv C.R m [(pp + BitVec.ofNat 64 (24 * e), n1), (outA C.base o + 32#64, n2)] [2]

theorem fill_wf (h : SFix rt C) {σ : RtState} {hh : VecHdr} {pp : BitVec 64} {c : Nat} {m : MachineData}
    (hm : PMem rt C σ hh pp c m.dmem) {e n1 o n2 : Nat} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (he : 24 * e + n1 ≤ 24 * C.L) (ho : 584 * o + 32 + n2 ≤ 584 * C.L) :
    (fillEnv C pp e n1 o n2 m).WFRo := by
  have hF := h.frame
  have hs := hm.sm
  have hpnw := hm.nw
  unfold NoWrap at hpnw
  have honw := h.outNw
  have ho64 := h.o64
  have hpT : (pp + BitVec.ofNat 64 (24 * e)).toNat = pp.toNat + 24 * e := toNat_add_ofNat _ _ (by omega)
  have hoT : (outA C.base o + 32#64).toNat = C.base.toNat + (584 * o + 32) := by
    rw [outA, BitVec.add_assoc, show BitVec.ofNat 64 (584 * o) + 32#64 = BitVec.ofNat 64 (584 * o + 32) by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add],
      toNat_add_ofNat _ _ (by omega)]
  have hpIn : ∀ i < n1, InRange pp (24 * C.L) (pp + BitVec.ofNat 64 (24 * e) + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [add_ofNat_add_ofNat]; exact inRange_add (by omega) (by omega)
  have hoIn : ∀ i < n2, InRange C.base (584 * C.L) (outA C.base o + 32#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      rw [outA, BitVec.add_assoc, BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact inRange_add ho64 (by omega)
  have hpB : ∀ i < n1, C.Born (pp + BitVec.ofNat 64 (24 * e) + BitVec.ofNat 64 i) := fun i hi ↦ by
    obtain ⟨j, hj, e'⟩ := parts_in (hpIn i hi)
    rw [e']; exact hm.born j hj
  have hpM : Mapped m.dmem (pp + BitVec.ofNat 64 (24 * e)) n1 := fun i hi ↦ by
    have := (hs.rt.2.1.2.2 _ hm.live).1 (24 * e + i) (by omega)
    rwa [← add_ofNat_add_ofNat] at this
  have hoM : Mapped m.dmem (outA C.base o + 32#64) n2 := fun i hi ↦ by
    have := hs.kept _ (h.outM (584 * o + 32 + i) (by omega))
    rwa [outA, BitVec.add_assoc, BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ hs.kept _ (h.stkM _ (hF.frame_stk hi)), hF.noWrap⟩,
    ⟨hpM, by unfold NoWrap; rw [hpT]; omega⟩, ⟨hoM, by unfold NoWrap; rw [hoT]; omega⟩, trivial⟩ ?_
  have a01 : Apart (C.R - 8#64) 2456 (pp + BitVec.ofNat 64 (24 * e)) n1 :=
    hF.apart hn1 fun i hi hstk ↦ h.lowOk _ hstk (hpB i hi)
  have a02 : Apart (C.R - 8#64) 2456 (outA C.base o + 32#64) n2 :=
    hF.apart hn2 fun i hi ↦ (h.outOff _ (hoIn i hi)).2
  have a12 : Apart (pp + BitVec.ofNat 64 (24 * e)) n1 (outA C.base o + 32#64) n2 :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange hn1 hn2 fun i hi hin ↦ by
      have e' := ProverX64V3Clmul.Runtime.addr_of_sub' (pp + BitVec.ofNat 64 (24 * e))
        (outA C.base o + 32#64 + BitVec.ofNat 64 i)
      have hb := hpB _ hin
      rw [e'] at hb
      exact (h.outOff _ (hoIn i hi)).1 (.inl hb)
  intro r r' b b' n n' hr hne h1 h2
  have hr2 : r ≠ 2 := fun e ↦ hr (by simp [e])
  have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
    rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | (cases h1; cases h2)
  · exact a01
  · exact a02
  · exact ProverX64V3Clmul.Trace.apart_symm a01
  · exact a12

end

/-! ## The last entry -/

section
variable [Host] {k : Nat} {rt : Runtime} {C : SCtx}

open ProverX64V3Clmul.Trace (add_apply mul_apply add_ofNat_apply ofNat_toNat' add_ofInt_zero)

omit [Host] in
/-- An entry's word, kept by a write of other entries. -/
theorem entry_keep {pp : BitVec 64} {L i j n o v : Nat} (hnw : NoWrap pp (24 * L)) (hjn : j + n ≤ L)
    (hn : 0 < n) (hiL : i < L) (hij : i < j ∨ j + n ≤ i) (ho : o + 8 ≤ 24) {d d' : DataMem}
    (hso : SameOutside d d' (InRange (pp + BitVec.ofNat 64 (24 * j)) (24 * n)))
    (hw : WordAt d (pp + BitVec.ofNat 64 (24 * i + o)) 8 v) :
    WordAt d' (pp + BitVec.ofNat 64 (24 * i + o)) 8 v :=
  hw.of_agree fun t ht ↦ by
    rw [add_ofNat_add_ofNat, Nat.add_assoc]
    exact hso _ (entry_out hnw hjn hn hiL hij (by omega))

omit [Host] in
theorem PartsOk.keep {d d' dS : DataMem} {pp base : BitVec 64} {L c j n : Nat} (hnw : NoWrap pp (24 * L))
    (hjn : j + n ≤ L) (hn : 0 < n) (hc : c ≤ j)
    (hso : SameOutside d d' (InRange (pp + BitVec.ofNat 64 (24 * j)) (24 * n)))
    (h : PartsOk d dS pp base c) : PartsOk d' dS pp base c := fun i hi ↦ by
  obtain ⟨h0, h8, h16⟩ := h i hi
  refine ⟨?_, entry_keep hnw hjn hn (by omega) (.inl (by omega)) (by decide) hso h8,
    entry_keep hnw hjn hn (by omega) (.inl (by omega)) (by decide) hso h16⟩
  have := entry_keep (i := i) (o := 0) hnw hjn hn (by omega) (.inl (by omega)) (by decide) hso
    (by rw [Nat.add_zero]; exact h0)
  rwa [Nat.add_zero] at this

/-- **The last entry** (`L746`, `4654`): entry `j` from output `j`, to `RowSet::append`'s call site
(`4663`). -/
theorem parts_last (hp : Placed code k) (h : SFix rt C) {Sa : Nat} (pf : PFix C Sa) {j : Nat}
    (hj : j < C.L) {σ : RtState} {hh : VecHdr} {pp : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 4654)) (hrsp : reg st.data .rsp = C.R) (hdf : st.data.df = false)
    (hrax : reg st.data .rax = BitVec.ofNat 64 j) (hrbx : reg st.data .rbx = pp)
    (hm : PMem rt C σ hh pp j st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 4663) ∧
      reg st'.data .rsp = C.R ∧ st'.data.df = false ∧ reg st'.data .rbx = pp ∧
      PMem rt C σ hh pp (j + 1) st'.data.dmem) st := by
  have hs := hm.sm
  have hL := pf.L55
  have hpnw := hm.nw
  have hwf := fill_wf h hm (e := j) (n1 := 24) (o := j) (n2 := 16) (by decide) (by decide) (by omega) (by omega)
  set env := fillEnv C pp j 24 j 16 st.data
  have hbase : (Sym.load 0 32 8).eval env = C.base := by
    rw [renv_word (o := 24) (hs.frame h (by decide) (by decide) pf.wBase), ofNat_toNat']
  have hm0 : Match env tailTS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show BinOp.apply .add .W64 (reg st.data .rbx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (reg st.data .rax) (BinOp.apply .mul .W64 (reg st.data .rax) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
        pp + BitVec.ofNat 64 (24 * j) + BitVec.ofInt 64 0
      rw [hrbx, hrax, mul_apply, add_ofNat_apply, mul_apply, add_apply, add_ofInt_zero]
      congr 2
      ring
    · show BinOp.apply .add .W64 ((Sym.load 0 32 8).eval env) (BinOp.apply .mul .W64 (reg st.data .rax)
        (BitVec.ofNat 64 584)) = outA C.base j + 32#64 + BitVec.ofInt 64 (-32)
      rw [hbase, hrax, mul_apply, add_apply, Nat.mul_comm, BitVec.add_assoc,
        show (32#64 : BitVec 64) + BitVec.ofInt 64 (-32) = 0#64 by decide, BitVec.add_zero]
  obtain ⟨hsp, hmem, hk⟩ := tT_S
  refine walk_then hp tT_eq hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro st2 ⟨hm2, -, hpc2⟩
  have hb1 : env.regions[1]? = some (pp + BitVec.ofNat 64 (24 * j), 24) := rfl
  have hso := same_of_writes hm2 hwf hb1 (by rw [hmem]; decide)
  have hso' : SameOutside st.data.dmem st2.data.dmem (InRange pp (24 * C.L)) := fun q hq ↦
    hso q fun hin ↦ hq (inRange_sub hin (by omega) (by omega))
  have hb2 : env.base 2 = outA C.base j + 32#64 := rfl
  have hw32 : (Sym.load 2 0 8).eval env = BitVec.ofNat 64 (wordOf C.d0 (outA C.base j + 32#64) 8) := by
    show env.load 2 0 8 = _
    rw [ProverX64V3Clmul.Pool.Fixups.load_eq_wordOfN, hb2, BitVec.add_zero]
    exact congrArg _ (hs.outWord h hj (o := 32) (by decide))
  have hw40 : (Sym.load 2 8 8).eval env = BitVec.ofNat 64 (wordOf C.d0 (outA C.base j + 40#64) 8) := by
    show env.load 2 8 8 = _
    rw [ProverX64V3Clmul.Pool.Fixups.load_eq_wordOfN, hb2, BitVec.add_assoc,
      show (32#64 : BitVec 64) + BitVec.ofNat 64 8 = 40#64 from rfl]
    exact congrArg _ (hs.outWord h hj (o := 40) (by decide))
  have hwlt : ∀ a : BitVec 64, wordOf C.d0 a 8 < 256 ^ 8 := fun a ↦ GPowers.wordOf_lt C.d0 a 8
  have e0 : WordAt st2.data.dmem (pp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 0) 8
      (outA C.base j + 48#64).toNat := by
    refine wordAt_of_write hm2 hb1 (off := 0) (n := 8)
      (v := .bin .add .W64 (.lit 48) (.bin .add .W64 (.load 0 32 8) (.bin .mul .W64 (.reg .rax) (.lit 584))))
      (by decide)
      (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) ?_ (BitVec.isLt _) (by decide)
    show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (BinOp.apply .add .W64 ((Sym.load 0 32 8).eval env)
      (BinOp.apply .mul .W64 (reg st.data .rax) (BitVec.ofNat 64 584))) = _
    rw [hbase, hrax, mul_apply, add_apply, add_apply, ofNat_toNat', outA, Nat.mul_comm, BitVec.add_comm]
  have e8 : WordAt st2.data.dmem (pp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 8) 8
      (wordOf C.d0 (outA C.base j + 32#64) 8) :=
    wordAt_of_write hm2 hb1 (off := 8) (n := 8) (v := .load 2 0 8) (by decide)
      (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) hw32 (hwlt _) (by decide)
  have e16 : WordAt st2.data.dmem (pp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16) 8
      (wordOf C.d0 (outA C.base j + 40#64) 8) :=
    wordAt_of_write hm2 hb1 (off := 16) (n := 8) (v := .load 2 8 8) (by decide)
      (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) hw40 (hwlt _) (by decide)
  rw [add_ofNat_add_ofNat] at e0 e8 e16
  rw [Nat.add_zero] at e0
  have hok : PartsOk st2.data.dmem C.d0 pp C.base (j + 1) := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (hm.ok.keep (n := 1) hpnw (by omega) (by decide) le_rfl
        (by rw [Nat.mul_one]; exact hso)) i hi
    · exact ⟨e0, e8, e16⟩
  refine .done _ ⟨hpc2, (hm2.regs .rsp _ hsp).trans ((renv_rsp hrsp).symm.trans hrsp), hm2.df.trans hdf,
    (reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hk (by simp)).trans hrbx,
    hm.write h (hm2.kept_ro hwf) hso' hok⟩

end

/-! ## The pairs -/

theorem outA_add (b : BitVec 64) (j o : Nat) : outA b j + BitVec.ofNat 64 o = b + BitVec.ofNat 64 (584 * j + o) :=
  add_ofNat_add_ofNat _ _ _

theorem even_apply : ∀ x < 256, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 x)
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (x % 2 = 0) := by
  heavy_decide

section
variable [Host] {k : Nat} {rt : Runtime} {C : SCtx}

open ProverX64V3Clmul.Trace (add_apply mul_apply add_ofNat_apply ofNat_toNat' add_ofInt_zero)

/-- **At the pairs' loop's head** (`L744`, `4639`) for pair `i`. -/
def PairsAt (k : Nat) (rt : Runtime) (C : SCtx) (σ : RtState) (hh : VecHdr) (pp : BitVec 64) (i : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4639) ∧ reg st.data .rsp = C.R ∧ st.data.df = false ∧
    reg st.data .rax = BitVec.ofNat 64 (2 * i) ∧ reg st.data .rbx = pp ∧
    reg st.data .rcx = BitVec.ofNat 64 (2 * (C.L / 2)) ∧
    reg st.data .rdx = pp + BitVec.ofNat 64 (24 * (2 * i)) + 40#64 ∧
    reg st.data .rsi = outA C.base (2 * i) + 32#64 + 600#64 ∧ PMem rt C σ hh pp (2 * i) st.data.dmem

/-- What the fill leaves at `RowSet::append`'s call site. -/
def FillEnd (k : Nat) (rt : Runtime) (C : SCtx) (σ : RtState) (hh : VecHdr) (pp : BitVec 64)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4663) ∧ reg st.data .rsp = C.R ∧ st.data.df = false ∧
    reg st.data .rbx = pp ∧ PMem rt C σ hh pp C.L st.data.dmem

/-- **The pairs' loop** (`L744`): from pair `i`, every entry filled, the last alone for an odd
count (`parts_last`). -/
theorem parts_pairs (hp : Placed code k) (h : SFix rt C) {Sa : Nat} (pf : PFix C Sa) {σ : RtState}
    {hh : VecHdr} {pp : BitVec 64} :
    ∀ n i (st : MachineState), i + n = C.L / 2 → 0 < n → PairsAt k rt C σ hh pp i st →
      Eventually (step1 Host.exe) (FillEnd k rt C σ hh pp) st
  | 0, _, _, _, h0, _ => absurd h0 (Nat.lt_irrefl 0)
  | n + 1, i, st, hin, _, ⟨hpc, hrsp, hdf, hrax, hrbx, hrcx, hrdx, hrsi, hm⟩ => by
    have hs := hm.sm
    have hL := pf.L55
    have hpnw := hm.nw
    have hiL : 2 * i + 2 ≤ C.L := by omega
    have hwf := fill_wf h hm (e := 2 * i) (n1 := 48) (o := 2 * i) (n2 := 600) (by decide) (by decide)
      (by omega) (by omega)
    set env := fillEnv C pp (2 * i) 48 (2 * i) 600 st.data
    have hm0 : Match env tailPS st.data :=
      match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, hrdx, hrsi, trivial⟩ trivial trivial trivial
    obtain ⟨hsp, hax, hdx, hsi, hmem, hk⟩ := tP_S tP.S0 (by simp)
    obtain ⟨hsp', hax', hdx', hsi', hmem', hk'⟩ := tP_S tP.S1 (by simp)
    have hb1 : env.regions[1]? = some (pp + BitVec.ofNat 64 (24 * (2 * i)), 48) := rfl
    have hb2 : env.base 2 = outA C.base (2 * i) + 32#64 := rfl
    have hwlt : ∀ a : BitVec 64, wordOf C.d0 a 8 < 256 ^ 8 := fun a ↦ GPowers.wordOf_lt C.d0 a 8
    have hout : ∀ (o : Nat), o + 8 ≤ 552 ∨ 584 ≤ o ∧ o + 8 ≤ 600 → (Sym.load 2 o 8).eval env =
        BitVec.ofNat 64 (wordOf C.d0 (outA C.base (2 * i) + BitVec.ofNat 64 (32 + o)) 8) := by
      intro o ho
      show env.load 2 o 8 = _
      rw [ProverX64V3Clmul.Pool.Fixups.load_eq_wordOfN, hb2, add_ofNat_add_ofNat]
      rcases ho with ho' | ho'
      · exact congrArg _ (hs.outWord h (j := 2 * i) (o := 32 + o) (by omega) (by omega))
      · have e : outA C.base (2 * i) + BitVec.ofNat 64 (32 + o) =
            outA C.base (2 * i + 1) + BitVec.ofNat 64 (32 + o - 584) := by
          rw [outA_add, outA_add]; exact congrArg (C.base + BitVec.ofNat 64 ·) (by omega)
        rw [e]
        exact congrArg _ (hs.outWord h (j := 2 * i + 1) (o := 32 + o - 584) (by omega) (by omega))
    -- The writes.
    have post : ∀ {S' : SState} {m : MachineData}, Match env S' m →
        S'.mem = [⟨1, 40, 8, .load 2 592 8⟩, ⟨1, 32, 8, .load 2 584 8⟩, ⟨1, 24, 8, .ptr 2 600⟩,
          ⟨1, 16, 8, .load 2 8 8⟩, ⟨1, 8, 8, .load 2 0 8⟩, ⟨1, 0, 8, .ptr 2 16⟩] →
        PMem rt C σ hh pp (2 * i + 2) m.dmem := by
      intro S' m hm2 hmem2
      have hso := same_of_writes hm2 hwf hb1 (by rw [hmem2]; decide)
      have hso' : SameOutside st.data.dmem m.dmem (InRange pp (24 * C.L)) := fun q hq ↦
        hso q fun hin ↦ hq (inRange_sub hin (by omega) (by omega))
      have wr : ∀ (off : Nat) (v : Sym) (x : Nat), off + 8 ≤ 48 →
          (∀ t < 8, findWrite 1 (off + t) S'.mem = some (v, t)) → v.eval env = BitVec.ofNat 64 x →
          x < 256 ^ 8 → WordAt m.dmem (pp + BitVec.ofNat 64 (24 * (2 * i) + off)) 8 x := by
        intro off v x ho hw hv hx
        have := wordAt_of_write hm2 hb1 (off := off) (n := 8) (v := v) ho hw hv hx (by decide)
        rwa [add_ofNat_add_ofNat] at this
      have ptrv : ∀ o : Nat, (Sym.ptr 2 (o : Int)).eval env = outA C.base (2 * i) + BitVec.ofNat 64 (32 + o) := by
        intro o
        show outA C.base (2 * i) + 32#64 + BitVec.ofInt 64 (o : Int) = _
        rw [BitVec.ofInt_natCast, add_ofNat_add_ofNat]
      have e48 : outA C.base (2 * i) + BitVec.ofNat 64 (32 + 600) = outA C.base (2 * i + 1) + 48#64 := by
        rw [outA_add, outA_add]; exact congrArg (C.base + BitVec.ofNat 64 ·) (by omega)
      have w0 := wr 0 (.ptr 2 16) (outA C.base (2 * i) + 48#64).toNat (by decide)
        (fun t ht ↦ by rw [hmem2]; interval_cases t <;> decide)
        (by rw [ofNat_toNat']; exact (ptrv 16).trans rfl) (BitVec.isLt _)
      have w8 := wr 8 (.load 2 0 8) _ (by decide) (fun t ht ↦ by rw [hmem2]; interval_cases t <;> decide)
        (hout 0 (.inl (by decide))) (hwlt _)
      have w16 := wr 16 (.load 2 8 8) _ (by decide) (fun t ht ↦ by rw [hmem2]; interval_cases t <;> decide)
        (hout 8 (.inl (by decide))) (hwlt _)
      have w24 := wr 24 (.ptr 2 600) (outA C.base (2 * i + 1) + 48#64).toNat (by decide)
        (fun t ht ↦ by rw [hmem2]; interval_cases t <;> decide)
        (by rw [ofNat_toNat', ← e48]; exact ptrv 600) (BitVec.isLt _)
      have w32 := wr 32 (.load 2 584 8) _ (by decide) (fun t ht ↦ by rw [hmem2]; interval_cases t <;> decide)
        (hout 584 (.inr (by decide))) (hwlt _)
      have w40 := wr 40 (.load 2 592 8) _ (by decide) (fun t ht ↦ by rw [hmem2]; interval_cases t <;> decide)
        (hout 592 (.inr (by decide))) (hwlt _)
      have eo : ∀ c, c = 0 ∨ c = 8 → outA C.base (2 * i) + BitVec.ofNat 64 (32 + (584 + c)) =
          outA C.base (2 * i + 1) + BitVec.ofNat 64 (32 + c) := by
        intro c _
        rw [outA_add, outA_add]; exact congrArg (C.base + BitVec.ofNat 64 ·) (by omega)
      have hok : PartsOk m.dmem C.d0 pp C.base (2 * i + 2) := by
        intro j hj
        rcases (show j < 2 * i ∨ j = 2 * i ∨ j = 2 * i + 1 by omega) with hj | rfl | rfl
        · exact (hm.ok.keep (n := 2) hpnw (by omega) (by decide) le_rfl
            (by rw [show 24 * 2 = 48 from rfl]; exact hso)) j hj
        · refine ⟨by simpa using w0, ?_, ?_⟩
          · simpa using w8
          · simpa using w16
        · refine ⟨?_, ?_, ?_⟩
          · rw [show 24 * (2 * i + 1) = 24 * (2 * i) + 24 by ring]; exact w24
          · rw [show 24 * (2 * i + 1) + 8 = 24 * (2 * i) + 32 by ring]
            have := w32; rw [eo 0 (.inl rfl)] at this; simpa using this
          · rw [show 24 * (2 * i + 1) + 16 = 24 * (2 * i) + 40 by ring]
            have := w40; rw [show 592 = 584 + 8 from rfl, eo 8 (.inr rfl)] at this; simpa using this
      exact hm.write h (hm2.kept_ro hwf) hso' hok
    have hL2 : 2 * (C.L / 2) < 2 ^ 64 := by omega
    have c_pairs : cPairs.eval env = decide (2 * i + 2 ≠ 2 * (C.L / 2)) := by
      show (!(CmpOp.apply .eq .W64 (reg st.data .rcx) (BinOp.apply .add .W64 (BitVec.ofNat 64 2)
        (reg st.data .rax)))) = _
      rw [hrcx, hrax, add_ofNat_apply, ProverX64V3Clmul.Trace.eq_apply hL2 (by omega)]
      by_cases he : 2 * (C.L / 2) = 2 + 2 * i <;> simp [he] <;> omega
    have hL1 : WordAt st.data.dmem (C.R + BitVec.ofNat 64 16) 1 (C.L % 256) :=
      wordAt_one_of (hs.frame h (by decide) (by decide) pf.wL)
    have c_even : cEven.eval env = decide (C.L % 2 = 0) := by
      show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 ((Sym.load 0 (16 + 8) 1).eval env) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0) = _
      rw [renv_word hL1, even_apply _ (Nat.mod_lt _ (by decide))]
      simp only [decide_eq_decide]
      omega
    have hregs : ∀ {S' : SState} {m : MachineData}, Match env S' m → keepsAll S' [.rbx, .rcx] = true →
        reg m .rbx = pp ∧ reg m .rcx = BitVec.ofNat 64 (2 * (C.L / 2)) := fun hm2 hk2 ↦
      ⟨(reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hk2 (by simp)).trans hrbx,
        (reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hk2 (by simp)).trans hrcx⟩
    have hraxN : ∀ {S' : SState} {m : MachineData}, Match env S' m →
        S'.reg .rax = some (.bin .add .W64 (.lit 2) (.reg .rax)) → reg m .rax = BitVec.ofNat 64 (2 * (i + 1)) :=
      fun hm2 hx ↦ by
        refine (hm2.regs .rax _ hx).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 2) (reg st.data .rax) = _
        rw [hrax, add_ofNat_apply]; congr 1; ring
    refine walk_then hp tP_eq hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
    · -- Another pair.
      rintro st2 ⟨hm2, ⟨hc, -⟩, hpc2⟩
      rw [c_pairs] at hc
      have hne := of_decide_eq_true hc
      obtain ⟨g1, g2⟩ := hregs hm2 hk
      refine parts_pairs hp h pf n (i + 1) st2 (by omega) (by omega) ⟨hpc2,
        (hm2.regs .rsp _ hsp).trans ((renv_rsp hrsp).symm.trans hrsp), hm2.df.trans hdf, hraxN hm2 hax,
        g1, g2, ?_, ?_, by rw [show 2 * (i + 1) = 2 * i + 2 by ring]; exact post hm2 hmem⟩
      · refine (hm2.regs .rdx _ hdx).trans ?_
        show pp + BitVec.ofNat 64 (24 * (2 * i)) + BitVec.ofInt 64 ((88 : Nat) : Int) = _
        rw [BitVec.ofInt_natCast, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
        congr 2
      · refine (hm2.regs .rsi _ hsi).trans ?_
        show outA C.base (2 * i) + 32#64 + BitVec.ofInt 64 ((1768 : Nat) : Int) = _
        rw [BitVec.ofInt_natCast]
        simp only [outA, add_ofNat_add_ofNat]
        exact congrArg (C.base + BitVec.ofNat 64 ·) (by omega)
    · -- The last pair, an even count.
      rintro st2 ⟨hm2, ⟨hc1, hc2, -⟩, hpc2⟩
      rw [c_even] at hc1
      rw [c_pairs] at hc2
      have heq : 2 * i + 2 = 2 * (C.L / 2) := by simpa using hc2
      have hev := of_decide_eq_true hc1
      have hLe : 2 * i + 2 = C.L := by omega
      obtain ⟨g1, -⟩ := hregs hm2 hk'
      exact .done _ ⟨hpc2, (hm2.regs .rsp _ hsp').trans ((renv_rsp hrsp).symm.trans hrsp), hm2.df.trans hdf,
        g1, by rw [← hLe]; exact post hm2 hmem'⟩
    · -- The last pair, an odd count: the last entry.
      rintro st2 ⟨hm2, ⟨hc1, hc2, -⟩, hpc2⟩
      rw [c_even] at hc1
      rw [c_pairs] at hc2
      have heq : 2 * i + 2 = 2 * (C.L / 2) := by simpa using hc2
      have hod : ¬ C.L % 2 = 0 := of_decide_eq_false hc1
      have hLe : 2 * i + 3 = C.L := by omega
      obtain ⟨g1, -⟩ := hregs hm2 hk'
      refine (parts_last hp h pf (j := 2 * i + 2) (by omega) hpc2
        ((hm2.regs .rsp _ hsp').trans ((renv_rsp hrsp).symm.trans hrsp)) (hm2.df.trans hdf)
        ((hraxN hm2 hax').trans (congrArg _ (by ring))) g1 (post hm2 hmem')).mono
        fun st3 ⟨g1, g2, g3, g4, g5⟩ ↦ ⟨g1, g2, g3, g4, by rw [← hLe]; exact g5⟩

end

end

end ProverX64V3Clmul.Pool.FinishCall
