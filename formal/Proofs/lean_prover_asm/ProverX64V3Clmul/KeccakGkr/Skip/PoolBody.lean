module

public import ProverX64V3Clmul.KeccakGkr.Skip.Pool
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Run
public import ProverX64V3Clmul.KeccakGkr.Skip.Effect
import ProverAsm.Heavy

/-!
# A claim of the skip phase on a full slot (x86-64)

- `layerHasW_conf`: `Witness::layer`'s contract in any run that reads the witness's bytes.
- `pool_body`: from `b43`, where the worker's slot holds the state `mst`, to the closure's return, where it holds the state after the claim's tasks: `claim_run`, with the slot's
  facts as `SlotHolds`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Placed
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

variable [Host] {C : Conf} {k kL : Nat}

/-- **`Witness::layer` returns each block that the witness has**, in any run that reads the witness's bytes and writes the call's stack. -/
theorem layerHasW_conf (hp : Placed WitnessLayer.code kL) {S : Nat} (hS : 16 ≤ S) (w : BitVec 64) (V : WitLayer.WitV) :
    LayerHasW C S w (WitLayer.WitAt w V) (WitLayer.WitFp w V) (WitLayer.HasBlock V) (WitLayer.blocksOf V) :=
  fun _ ⟨hst, hrdi, hhas, hW, hap, hdf⟩ hC hCw ↦ WitLayer.layer_hasR hp hS ⟨C.lift, hCw, hC⟩ hst hrdi hhas hW hap hdf

omit [Host] in
/-- A full slot's capacity word is no niche. -/
theorem SlotHolds.full [Kraken.Labels] {E : SkipEnv} {w : Nat} {mst : SkipBlock × (ℕ → ℕ → BitVec 64)} {d : DataMem} (h : SlotHolds E w mst d) : SlotFull d E w := by
  have h1 : WordAt d (slotAddr E w + 8#64) 8 (65#64 : BitVec 64).toNat := h.words 1 (by decide)
  unfold SlotFull wordAt
  rw [h1.2]
  decide

/-- **The claim on a full slot**, from `b43` to the return. -/
theorem pool_body (hp : Placed code k) (hpL : Placed WitnessLayer.code kL) {rt rt' : Runtime} {S S' : Nat} {E : SkipEnv} {M : SkipModel} {V : WitLayer.WitV}
    {e : DataMem} (h : SkipIn rt S S' E M V e) (hms : MemsetC C rt' S') {m : MachineData} {c : Claim} (hst : StackOk m S) (hal : (rspOf m).toNat % 16 = 8)
    (hcl : ClaimOf M.T M.tasks c) (hsJ : ∀ p, scratchRet m S p → ¬ SlotJ E.noCell M (WitLayer.WitFp E.wit V) (fun _ ↦ False) c.worker p)
    {σ1 σ : RtState} {d1 : DataMem} (h0 : RtPre rt' (S - 56) σ1 (belowPushes m d1)) {W : BitVec 64 → Prop} {st : MachineState}
    (hf : Frame rt' σ1 σ W (fun _ ↦ False) (belowPushes m d1) st.data)
    (hpc : st.pc = Host.addrOf (k + b43Offset)) (hrsp : rspOf st.data = frm m)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 c.start) (hr12 : reg st.data .r12 = slotAddr E c.worker)
    (hr13 : reg st.data .r13 = E.fold) (hrbp : reg st.data .rbp = rspOf m - 8#64)
    (hdf : st.data.df = false) (hstop : WordAt st.data.dmem (frm m + 248#64) 8 c.stop) (hsv : Saves m st.data.dmem)
    (hstk : ∀ p, scratchRet m S p → ¬ σ.own p ∧ (st.data.dmem.get? p).isSome)
    (hret : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i))
    (hag : ∀ p, SkipR E M V p → st.data.dmem.get? p = e.get? p)
    {mst : SkipBlock × (ℕ → ℕ → BitVec 64)} (hH : SlotHolds E c.worker mst st.data.dmem) (hslM : Mapped st.data.dmem (slotAddr E c.worker) 32)
    (hblk : ∀ b ∈ (slotPlace st.data.dmem E c.worker).blocks, ∀ p, InRange b.1 b.2 p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧
      ¬ SlotJ E.noCell M (WitLayer.WitFp E.wit V) (fun _ ↦ False) c.worker p ∧ GotApart p 1 ∧ (st.data.dmem.get? p).isSome)
    (hjo : ∀ p, SlotJ E.noCell M (WitLayer.WitFp E.wit V) (fun _ ↦ False) c.worker p → ¬ σ.own p)
    (hCs : ∀ p, scratchRet m S p → C.Rd p ∧ C.Wr p)
    (hCb : ∀ b ∈ (slotPlace st.data.dmem E c.worker).blocks, ∀ p, InRange b.1 b.2 p → C.Rd p ∧ C.Wr p)
    (hCJ : ∀ p, SlotJ E.noCell M (WitLayer.WitFp E.wit V) (fun _ ↦ False) c.worker p → C.Rd p) (hCG : ∀ p, InRange (gotAddr "memset") 8 p → C.Rd p) :
    Eventually C.tr (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧
      st'.data.df = false ∧ SlotHolds E c.worker (M.claim mst c) st'.data.dmem ∧
      (slotPlace st'.data.dmem E c.worker).blocks = (slotPlace st.data.dmem E c.worker).blocks) st := by
  set pl := slotPlace st.data.dmem E c.worker with hpl
  have hS := h.room
  have hS' : 33968 + S' ≤ S := hS
  have hword : ∀ t (ht : t < 4), WordAt st.data.dmem (slotAddr E c.worker + BitVec.ofNat 64 (8 * t)) 8 ([pl.box, 65#64, pl.buf, 65#64].getD t 0).toNat := hH.words
  have hR : SlotReady σ m S E.noCell M (WitLayer.WitFp E.wit V) (fun _ ↦ False) c.worker pl st.data.dmem :=
    { noWrap := hH.noWrap
      apart := hH.apart
      boxAl := hH.align
      blk := hblk
      jOwn := hjo
      s0 := by
        have := hword 0 (by decide)
        rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
      s16 := hword 2 (by decide)
      s24 := hword 3 (by decide)
      slotM := hslM
      hdr := fun c hc ↦ (hH.hdr c hc).2 }
  refine (claim_run hp hms hS (h.blocks ▸ layerHasW_conf hpL h.call E.wit V) h.has (WitLayer.witFrame E.wit V) (Stage.stageSpecW hp) hst hal hcl (h.inv.noCell h.empty) hsJ h0 hf
    hpc hrsp hrdi hr12 hr13 hrbp hdf hstop hsv hstk hret hag hR hH.weights hH.tot hCs hCb hCJ hCG).monoR fun st' ⟨q1, q2, q3, q4, hF, q5⟩ ↦ ?_
  obtain ⟨hbW, hbb, hwb⟩ := Place.apart_of hH.apart
  have hboxN : NoWrap pl.box 30112 := hH.noWrap _ (mem_blocks_box pl)
  have hbufN : NoWrap pl.buf 3640 := hH.noWrap _ (mem_blocks_buf pl)
  have hsc : ∀ {p}, scratchRet (belowPushes m d1) (S - 56) p → scratchRet m S p := fun hs ↦
    scratchRet_of_scratch (scratch_of_belowPushes (by omega) hst.1 hs)
  have hbox : ∀ {p}, InRange pl.box 30016 p → InRange pl.box 30112 p := fun h ↦ by unfold InRange at h ⊢; omega
  -- The bytes that the claim keeps: the slot, and its blocks but for the box's sums and the totals.
  have keep : ∀ b ∈ pl.blocks, ∀ p, InRange b.1 b.2 p → ¬ InRange pl.box 30016 p → ¬ InRange pl.buf 3640 p → st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun b hb p hp h1 h2 ↦ by
      obtain ⟨ho, hs, -, -, hm⟩ := hblk b hb p hp
      refine hF.get_eq ho ?_ id hm
      rintro (h | h | h)
      exacts [hs (hsc h), h1 h, h2 h]
  have keepL : ∀ q, InRange (slotAddr E c.worker) 32 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    refine hF.get_eq (hjo q (.inr hq)) ?_ id (hslM.isSome_of_inRange hq)
    rintro (h | h | h)
    exacts [hsJ q (hsc h) (.inr hq), (hblk _ (mem_blocks_box pl) q (hbox h)).2.2.1 (.inr hq), (hblk _ (mem_blocks_buf pl) q h).2.2.1 (.inr hq)]
  have keepH : ∀ q, InRange (pl.box + 30016#64) 96 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    keep _ (mem_blocks_box pl) q (boxHdr_in hq) (fun h ↦ by unfold InRange at hq h; bv_omega) (not_inRange_of_apart' hboxN hbufN hbb (boxHdr_in hq))
  have keepW : ∀ c < 3, ∀ q, InRange (pl.wb c) 12800 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun c hc q hq ↦
    have hwN := hH.noWrap _ (mem_blocks_wb pl hc)
    keep _ (mem_blocks_wb pl hc) q hq (fun h ↦ not_inRange_of_apart' hwN hboxN (apart_symm (hbW c hc)) hq (hbox h)) (not_inRange_of_apart' hwN hbufN (hwb c hc) hq)
  obtain ⟨e1, e2⟩ := slotBox_eq keepL
  obtain ⟨e3, e4⟩ := slotBlocks_eq keepL keepH
  have hh : ∀ c < 3, ∀ t < 3, ∀ {v}, WordAt st.data.dmem (hdrAddr pl.box c t) 8 v → WordAt st'.data.dmem (hdrAddr pl.box c t) 8 v := fun c hc t ht _ h ↦
    h.of_agree fun i hi ↦ keepH _ (hdr_in hc ht hi)
  refine ⟨q1, q2, q3, q4, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, e4⟩
  · rw [e1, e2]
    exact fun t ht ↦ (hword t ht).of_agree fun i hi ↦ keepL _ (inRange_off (by omega) (by decide))
  · rw [e1]
    exact fun c hc ↦ ⟨hh c hc 0 (by decide) (hH.hdr c hc).1, by rw [e3 c hc]; exact hh c hc 1 (by decide) (hH.hdr c hc).2.1, hh c hc 2 (by decide) (hH.hdr c hc).2.2⟩
  · intro c' hc j hj
    rw [e3 c' hc, SkipModel.claim, foldl_skipTask_weights]
    exact (hH.weights c' hc j hj).of_agree fun i hi ↦ keepW c' hc _ (inRange_off (by omega) (by decide))
  · rw [e2]; exact q5
  · rw [e4]; exact hH.apart
  · rw [e4]; exact hH.noWrap
  · rw [e1]; exact hH.align
  · rw [e4]; exact hH.got

end

end ProverX64V3Clmul.KeccakGkr.Skip
