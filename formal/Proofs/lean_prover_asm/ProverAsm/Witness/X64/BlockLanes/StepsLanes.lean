module

public import ProverAsm.Witness.X64.BlockLanes.StepsSlice
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: its calls of the `lanes` closure

- `Ok.lanesLeaf`: at a call of the closure for segment `mm` from a cut, the leaf having written only
  the frame's region: `BlLanesPre`, and the function's facts at the leaf;
- `Ok.lanesRet`: after it, what the closure did (`CallEff`) and segment `mm` committed too;
- `c372_step`: the first call, segment `0`.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)
open ProverAsm.Witness.X64.Tramp.Round (not_inRange_apart)
open ProverAsm.Witness.X64.Lanes (TablesIn InTables tableAddr)
open ProverAsm.Witness.X64.BlockLanes (blDst BlDsts dstBytes BlLanesPre BlLanesPost BlLanesSpec
  blLanesLabel blTables)
open ProverAsm.Model.KeccakGkr.Witness (states)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The bytes of segments `0` to `mm`. -/
theorem dstBytes_eq {mm : Nat} : dstBytes mm = 102400 * (mm + 1) := by
  unfold dstBytes; omega

/-- The closure's constants: among the function's, aligned as the closure asks. -/
theorem blTables_tabs : ∀ t ∈ blTables, (t.1, t.2.1) ∈ ProverAsm.Statement.Build.X64.blockLanesTables ∧
    t.2.2 ∣ ProverAsm.Statement.tableAlign t.1 := by decide

section
variable [Host] {k : Nat} {x : Ctx}

omit [Host] in
/-- The segments fit the buffer. -/
theorem seg_le {mm : Nat} (hmm : mm < x.q) : 102400 * (mm + 1) ≤ 8 * x.len := by
  unfold Ctx.len
  have := Nat.mul_le_mul_left 102400 (show mm + 1 ≤ x.q by omega)
  omega

omit [Host] in
/-- The segments up to `mm < 24 / depth`, in words. -/
theorem seg_len {mm : Nat} (hmm : mm < x.q) : 512 * (25 * (mm + 1)) ≤ x.len := by
  have := seg_le (x := x) hmm
  have e : 8 * (512 * (25 * (mm + 1))) = 102400 * (mm + 1) := by omega
  omega

omit [Host] in
/-- A byte of segment `mm < 24 / depth`: a byte of the buffer. -/
theorem seg_in {buf : BitVec 64} {mm l w z i : Nat} (hmm : mm < x.q) (hl : l < 25) (hw : w < 8)
    (hz : z < 64) (hi : i < 8) :
    ∃ o < 8 * x.len, blDst buf mm l w z + BitVec.ofNat 64 i = buf + BitVec.ofNat 64 o := by
  obtain ⟨o, e, -, ho⟩ := seg_off buf hl hw hz hi
  exact ⟨o, Nat.lt_of_lt_of_le ho (seg_le hmm), e⟩

omit [Host] in
/-- A byte of segment `mm < 24 / depth`'s runs: a byte of the buffer. -/
theorem dsts_in {buf : BitVec 64} {mm : Nat} (hmm : mm < x.q) {p : BitVec 64}
    (h : BlDsts buf mm p) : ∃ o < 8 * x.len, p = buf + BitVec.ofNat 64 o := by
  obtain ⟨o, e, -, ho⟩ := dsts_off h
  exact ⟨o, Nat.lt_of_lt_of_le ho (seg_le hmm), e⟩

omit [Host] in
/-- The buffer's length in words, below `2 ^ 64`. -/
theorem len_lt : x.len < 2 ^ 64 := by
  have := q_le x
  unfold Ctx.len
  omega

variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState} {S : SState}

/-- **The slot's rounds survive a walk** that writes only the frame's region. -/
theorem Ok.slotLeaf (hx : Ok x) (hrs : A.rs = rs) (h21 : g 21 = x.fr - 8#64) {d d' : DataMem}
    {dm : MachineData} (hW : SameOutside d d' (InLim (A.envAt k g dm) [(6, 0, 1256)])) {R : Nat}
    (hR : R ≤ 25) (h : SlotDone x R d) : SlotDone x R d' :=
  h.keep hW (fun _ hp hw ↦ (hx.slotOff hp).1 (hx.limFrame hrs h21 hw)) hR

/-- **The slot's rounds survive a call of the `lanes` closure**, which writes the buffer and its stack. -/
theorem Ok.slotLanes (hx : Ok x) (hr : rspOf st1.data = x.fr - 8#64) {mm : Nat} (hmm : mm < x.q)
    (hrt : Live x g st1.data.dmem) {d' : DataMem}
    (hW : SameOutside st1.data.dmem d' (fun a ↦ BlDsts (g 22) mm a ∨ scratch st1.data x.S' a))
    {R : Nat} (hR : R ≤ 25) (h : SlotDone x R st1.data.dmem) : SlotDone x R d' :=
  h.keep hW (fun p hp hw ↦ by
    have ho := hx.slotOff hp
    rcases hw with hw | hw
    · obtain ⟨o, ho', rfl⟩ := dsts_in (x := x) hmm hw
      rcases (hx.liveByte hrt buf_mem ho').1 with h' | h'
      · exact ho.2.1.1 h'
      · exact ho.2.1.2.1 h'
    · exact ho.1 (hx.calleeRet hr (by simp only [scratch, scratchRet, InRange] at hw ⊢; omega))) hR

/-- **At a call of the `lanes` closure** for segment `mm < 24 / depth` from a cut, the leaf at
`st1` having written only the frame's region: RSP the frame less `8`, `BlLanesPre`, and the
function's facts at the leaf. -/
theorem Ok.lanesLeaf (hx : Ok x) (hA : At2 k x.m0 48 x.Out (Hs x) A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs)
    (hd : DirtyOk A) (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hlim : writesWithin S [(6, 0, 1256)] = true) (hrsp : S.reg .rsp = some (.ptr 6 0))
    (hrdi : S.reg .rdi = some (.var 22)) (hrsi : S.reg .rsi = some (.var 27))
    (hrcx : S.reg .rcx = some (.var 23)) (h27 : g 27 = BitVec.ofNat 64 x.len)
    {mm : Nat} (hmm : mm < x.q) (hrdx : (reg st1.data .rdx).toNat = mm)
    (hrt : Live x g st.data.dmem) (hstu : StU g (x.depth * mm) st.data.dmem)
    (hseg : SegDone x (g 22) mm st.data.dmem) (hdf : st.data.df = false) :
    rspOf st1.data = x.fr - 8#64 ∧ KeptOff x.σ0.own x.m0.dmem st1.data.dmem ∧
      BlLanesPre x.S' (g 22) (g 23) x.len mm st1.data ∧ Live x g st1.data.dmem ∧
      StU g (x.depth * mm) st1.data.dmem ∧ SegDone x (g 22) mm st1.data.dmem ∧
      st1.data.df = false := by
  have h21 := hB.2.2.2.2.2.2
  have hW := hm.sameOutside_within hA.wf hlim
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem :=
    (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call hrs hm hrsp).trans h21
  have hrt1 := rtNow_leaf hx hrs h21 hA hm hW hrt
  have notL : ∀ {b : BitVec 64 × Nat},
      b ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] → ∀ {o}, o < b.2 →
      ¬ InLim (A.envAt k g st.data) [(6, 0, 1256)] (b.1 + BitVec.ofNat 64 o) :=
    fun hb _ ho ↦ hx.blockNotLeaf hrs h21 hrt hb (Tramp.Run.inRange_add ho)
  have keepBuf : ∀ {b : BitVec 64 × Nat},
      b ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] → b.2 = stateBytes →
      ∀ {f}, BufIs st.data.dmem b.1 12800 f → BufIs st1.data.dmem b.1 12800 f :=
    fun hb h2 _ h j hj ↦ (h j hj).of_sameOutside hW fun i hi _ ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact notL hb (by rw [h2]; unfold stateBytes; omega)
  have hseg1 : SegDone x (g 22) mm st1.data.dmem := hseg.keep hW
    fun mm' hmm' l hl w hw z hz i hi ↦ by
      obtain ⟨o, ho, e⟩ := seg_in (x := x) (buf := g 22) (by omega : mm' < x.q) hl hw hz hi
      rw [e]; exact notL buf_mem ho
  obtain ⟨hstM, hstW, -, -, hbM, hbW, -, -, hsb⟩ := Ok.liveFacts hx hrt1
  obtain ⟨σ, hrtσ, -, hlive, hown, hborn, -⟩ := id hrt1
  have hsl := seg_le (x := x) hmm
  -- the buffer's bytes: none of the state's, the tables' or the stack's
  have bufB : ∀ o < 8 * x.len, ¬ InRange (g 23) 102400 (g 22 + BitVec.ofNat 64 o) ∧
      ¬ InTables blTables (g 22 + BitVec.ofNat 64 o) ∧
      ¬ scratchRet x.m0 x.S (g 22 + BitVec.ofNat 64 o) := fun o ho ↦ by
    have hb := hx.liveByte hrt1 buf_mem ho
    refine ⟨not_inRange_apart hsb hstW hbW ho, fun ⟨t, ht, hin⟩ ↦ ?_, hb.2⟩
    obtain ⟨j, hj, e⟩ := Tramp.eq_add_of_inRange hin
    have ht' := (blTables_tabs t ht).1
    have hb' := hx.tabByte (t := (t.1, t.2.1))
      (List.mem_append_left _ (List.mem_append_left _ ht')) hj
    simp only [tableAddr] at e
    rw [e] at hb
    rcases hb.1 with h | h
    · exact hb'.2.1 h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hb'; exact absurd hb'.1 (by simp)
  -- the tables at the leaf
  have htab : TablesIn st1.data.dmem blTables := fun t ht ↦ by
    obtain ⟨ht', hdv⟩ := blTables_tabs t ht
    have hmem : (t.1, t.2.1) ∈ tabs := List.mem_append_left _ (List.mem_append_left _ ht')
    obtain ⟨hby, hnw, hal, -⟩ := hx.tableOff hA hrs hd hB hmem (W := fun _ ↦ False)
      (fun _ h ↦ h.elim)
    refine ⟨fun i hi ↦ ?_, hnw, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdv
      (Nat.dvd_of_mod_eq_zero hal))⟩
    rw [show tableAddr t = (Kraken.label! t.1).toBitVec from rfl, hW _ fun h ↦
      (hx.tabByte hmem hi).2.2 (hx.limFrame hrs h21 h)]
    exact hby i hi
  have hstack : ∀ p, scratchRet st1.data x.S' p → scratchRet x.m0 x.S p := fun p h ↦
    hx.calleeRet hr h
  refine ⟨hr, hk1, ⟨(hm.regs .rdi _ hrdi), ?_, hrdx, hm.regs .rcx _ hrcx, ?_, hstM, hstW,
      fun i hi ↦ hbM i (by rw [dstBytes_eq] at hi; omega),
      by rw [dstBytes_eq]; exact Nat.le_trans (Nat.add_le_add_left hsl _) hbW,
      htab, fun p hp ↦ ?_, fun p hp ↦ ?_, (hx.rtPre hr hk1 hrtσ hown).1, ?_, hm.df.trans hdf⟩,
    hrt1, ⟨keepBuf st_mem rfl hstu.1, keepBuf u_mem rfl hstu.2⟩, hseg1, hm.df.trans hdf⟩
  · show (reg st1.data .rsi).toNat = _
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show (g 27).toNat = _
    rw [h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt len_lt]
  · exact seg_len hmm
  · obtain ⟨o, ho, rfl⟩ := dsts_in (x := x) hmm hp
    have := bufB o (by omega)
    exact ⟨this.1, this.2.1, fun h ↦ this.2.2 (hstack _ h)⟩
  · have hs := hstack p hp
    refine ⟨fun hin ↦ ?_, fun ⟨t, ht, hin⟩ ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hin
      exact (hx.liveByte hrt1 st_mem hj).2 hs
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hin
      have ht' := (blTables_tabs t ht).1
      exact (hx.tabByte (t := (t.1, t.2.1))
        (List.mem_append_left _ (List.mem_append_left _ ht')) hj).2.2 hs
  · rw [hr]
    have hfr := hx.fr_toNat
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- **After a call of the `lanes` closure** for segment `mm`: what it did (`CallEff`), and the
function's facts, segment `mm` committed too. -/
theorem Ok.lanesRet (hx : Ok x) (hA : At2 k x.m0 48 x.Out (Hs x) A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs)
    (hborn : A.born = []) (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hr : rspOf st1.data = x.fr - 8#64) {mm : Nat} (hmm : mm < x.q)
    (hrt : Live x g st1.data.dmem) (hstu : StU g (x.depth * mm) st1.data.dmem)
    (hseg : SegDone x (g 22) mm st1.data.dmem) {st2 : MachineState}
    (hpost : BlLanesPost x.S' (g 22) (g 23) mm st1.data st2.data)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p []
        (fun a ↦ BlDsts (g 22) mm a ∨ scratch st1.data x.S' a) st1.data st2.data (rtRel x.σ0.own) ∧
      Live x g st2.data.dmem ∧ StU g (x.depth * mm) st2.data.dmem ∧
      SegDone x (g 22) (mm + 1) st2.data.dmem ∧ st2.data.df = false := by
  obtain ⟨hwords, hso, hsv, hdf⟩ := hpost
  obtain ⟨hstM, hstW, huM, huW, hbM, hbW, hsu, hub, hsb⟩ := Ok.liveFacts hx hrt
  have hsl := seg_le (x := x) hmm
  have hscr : ∀ a, scratch st1.data x.S' a → scratchRet x.m0 x.S a := fun a h ↦
    hx.calleeRet hr (by simp only [scratch, scratchRet, InRange] at h ⊢; omega)
  have dstB : ∀ a, BlDsts (g 22) mm a → ∃ o < 8 * x.len, a = g 22 + BitVec.ofNat 64 o :=
    fun a h ↦ dsts_in (x := x) hmm h
  -- a block's byte other than the buffer's is not written
  have notW : ∀ {b : BitVec 64 × Nat}, b ∈ [(g 24, stateBytes), (g 23, stateBytes)] →
      ∀ {o}, o < stateBytes → ¬ (BlDsts (g 22) mm (b.1 + BitVec.ofNat 64 o) ∨
        scratch st1.data x.S' (b.1 + BitVec.ofNat 64 o)) := by
    intro b hb o ho h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · rcases h with h | h
      · obtain ⟨o', ho', e⟩ := dstB _ h
        have e' : g 24 + BitVec.ofNat 64 o = g 22 + BitVec.ofNat 64 o' := e
        exact not_inRange_apart hub huW hbW ho' (e' ▸ Tramp.Run.inRange_add ho)
      · exact (hx.liveByte hrt u_mem ho).2 (hscr _ h)
    · rcases h with h | h
      · obtain ⟨o', ho', e⟩ := dstB _ h
        have e' : g 23 + BitVec.ofNat 64 o = g 22 + BitVec.ofNat 64 o' := e
        exact not_inRange_apart hsb hstW hbW ho' (e' ▸ Tramp.Run.inRange_add ho)
      · exact (hx.liveByte hrt st_mem ho).2 (hscr _ h)
  have keepBuf : ∀ {b : BitVec 64 × Nat}, b ∈ [(g 24, stateBytes), (g 23, stateBytes)] →
      ∀ {f}, BufIs st1.data.dmem b.1 12800 f → BufIs st2.data.dmem b.1 12800 f :=
    fun hb _ h j hj ↦ (h j hj).of_sameOutside hso fun i hi _ ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact notW hb (by unfold stateBytes; omega)
  refine ⟨hx.callEff hA hrs hborn hB hm hr hso hsv.1 (fun p _ ↦ hsv.2 p) fun a h ↦ ?_,
    hrt.keepBs hsv.2 hso fun a h ↦ ?_,
    ⟨keepBuf (b := (g 23, stateBytes)) (by simp) hstu.1,
      keepBuf (b := (g 24, stateBytes)) (by simp) hstu.2⟩, fun mm' hmm' ↦ ?_, hdf⟩
  · rcases h with h | h
    · obtain ⟨o, ho, rfl⟩ := dstB a h
      rcases (hx.liveByte hrt buf_mem ho).1 with h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
    · exact .inr (.inr (.inr h))
  · rcases h with h | h
    · obtain ⟨o, ho, rfl⟩ := dstB a h
      exact .inr ⟨(g 22, 8 * x.len), by simp, Tramp.Run.inRange_add ho⟩
    · exact .inl (hx.stackOff (hscr a h))
  · rcases Nat.lt_or_ge mm' mm with hlt | hge
    · intro l hl w hw z hz
      refine (hseg mm' hlt l hl w hw z hz).of_sameOutside hso fun i hi _ h ↦ ?_
      rcases h with h | h
      · exact dsts_miss hbW hsl hlt hl hw hz hi h
      · obtain ⟨o, ho, e⟩ := seg_in (x := x) (buf := g 22) (by omega : mm' < x.q) hl hw hz hi
        rw [e] at h
        exact (hx.liveByte hrt buf_mem ho).2 (hscr _ h)
    · obtain rfl : mm' = mm := by omega
      exact segDone_of_post hstu.1 hwords

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
