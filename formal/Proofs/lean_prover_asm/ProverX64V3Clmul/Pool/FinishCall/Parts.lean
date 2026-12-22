module

public import ProverX64V3Clmul.Pool.FinishCall.Steps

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

end

end ProverX64V3Clmul.Pool.FinishCall
