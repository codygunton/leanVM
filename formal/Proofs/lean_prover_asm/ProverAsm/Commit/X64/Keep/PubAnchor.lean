module

public import ProverAsm.Commit.X64.Keep.PubClaim
import ProverAsm.Heavy

/-!
# Boundary `2` gives `absorb`'s facts after the claim

`SinkAt2` says what holds of a sink call right after its claim's `xchgb` while other claims write memory. The next
segment starts from `absorb`'s own facts at its cut `cXs` (`Absorb.PXs`). They compare memory with the memory at
`absorb`'s entry: the nodes and the counters are the same, and the flags are the entry's with the block's added.

- `sinkAt2_absorbT`: `SinkAt2` and `SinkSees` give those facts. The entry's memory is the memory now with the block's
  flag set back to clear (`clearFlag`). The two differ in the flag's byte alone, and that byte is no node and no
  counter. The entry is the tail call's from the sink's closure (`Sink.Tail`), on the builder's address.
- `sinkAt2_absorb`: the same without the last sentence.

Not here: the segment itself.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF OutF)

@[expose] public section

/-- `cXs` reads no memory. -/
theorem cXs_memFree : MemFree Absorb.cXs := by decide +kernel

/-- `cXs`'s words: the frame's (region `0`) and `memcpy`'s GOT slot (region `2`). -/
theorem cXs_words : ∀ w ∈ Absorb.cXs.words,
    (w.r = 0 ∧ w.off + w.n ≤ Absorb.fsz + 8) ∨ (w.r = 2 ∧ w.off + w.n ≤ 8) := by
  decide +kernel

/-- The regions of `cXs`, from the machine's entry facts there. -/
theorem cXs_regions [Host] {ka : Nat} {m1 : MachineData} {s : MachineState} {Out : BitVec 64 → Prop}
    {Hc : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 ka m1 Absorb.fsz Out Hc Absorb.cXs P g s rel) :
    Absorb.cXs.regions g =
      [(rspOf m1 - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8), (reg m1 .rdi, 328), (gotAddr "memcpy", 8)] := by
  have h18 : g 18 = gotAddr "memcpy" := by
    rw [← Env.base_eq (show (Absorb.cXs.envAt ka g s.data).regions[2]? = some (g 18, 8) from rfl)]
    exact hA.m.labels _ 2 rfl
  have h17 : g 17 = rspOf m1 - BitVec.ofNat 64 Absorb.fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  show [(g 17, Absorb.fsz + 8), (g 5, 328), (g 18, (8 : Nat))] = _
  rw [h17, h18, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]

/-- The flags that the builder holds in the memory `d`, once allocated: their pointer and their count. -/
abbrev flagsHeld (m0 : MachineData) (d : DataMem) : Option (BitVec 64 × Nat) :=
  some (flagsPtr (frameAt m0 1344) d, flagsLen (frameAt m0 1344) d)

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **`absorb`'s facts at `cXs` from boundary `2`.** The call is at `SinkAt2` in the state `st`, and `σ₀` is a runtime
state that the pool's machine can be in (`SinkSees`). `D₁` is the memory of `st` with the flag of the block, task `t`,
cleared. Then
`D₁` represents a configuration `x` with the block at its first step. `absorb`'s precondition holds of `D₁` for the
builder of `x` and the flags in `D₁`. From an entry in `D₁` the machine is at `cXs` in `st` with `absorb`'s facts there
(`PXs`), and the old flag was clear. These are the premises of `Absorb.cXs_clear`. The entry `m1` has the memory `D₁`,
the call's stack and rows, and the builder's address. -/
theorem sinkAt2_absorbT {ka : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h2 : SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m st s) {σ₀ : RtState}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {t : Nat} {D₁ : DataMem}
    (htk : t = callRow cx m0 msg pin w i / 2 ^ cx.sh.b) (hD1 : D₁ = clearFlag (frameAt m0 1344) st.data.dmem t) :
    ∃ d0 x m1 g, RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        d0 (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (D₁, canonLs x.2) x ∧ AtStart (x.2 t) ∧
      AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁)
        (flagsDone (frameAt m0 1344) D₁) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m1 ∧
      AtF ka m1 Absorb.fsz σ₀ Ss (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁)) Absorb.cXs
        (Absorb.PXs rt Ss σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁)) (Xn m1 x.1 pin.np pin.up pin.ups)
          x.1 (flagsHeld m0 D₁) (flagsDone (frameAt m0 1344) D₁) (callRow cx m0 msg pin w i)
          (callRows cx m0 msg pin w i)) g st (rtRel σ₀.own) ∧
      flagsDone (frameAt m0 1344) D₁ (g 27).toNat = false ∧
      Sink.Tail { m with dmem := D₁ } m1 ∧ reg m1 .rdi = frameAt m0 1344 := by
  have hL := layout_of_pin h hS hps
  obtain ⟨s₁, h0, rfl⟩ := h2.claimed
  have hrep := h2.rep
  rw [← htk] at hrep
  rw [← htk, ← hD1] at h0
  obtain ⟨d1, y, hRy, hy⟩ := h0.start h hS hps
  rw [← htk] at hy
  have ht : t < cx.G0 := lt_of_atStartP hRy hy
  -- the memory now and the one with the flag cleared
  have hgD := samePRep_flags hL hrep h2.once
  have hlt : t < flagsLen (frameAt m0 1344) st.data.dmem := by rw [hgD.2]; exact ht
  have hAD : keepArena σ0 T sc lanes m0 pin (flagsPtr (frameAt m0 1344) st.data.dmem + BitVec.ofNat 64 t) :=
    hgD.1.2 t hlt
  have hsD : SameOutside st.data.dmem D₁ (InRange (flagsPtr (frameAt m0 1344) st.data.dmem + BitVec.ofNat 64 t) 1) := by
    rw [hD1]; exact clearFlag_out st.data.dmem t
  have hmc : (D₁.get? (flagsPtr (frameAt m0 1344) st.data.dmem + BitVec.ofNat 64 t)).isSome := by
    rw [hD1, clearFlag_get]; simp
  have hmD := samePRep_mapped hL hrep h2.once ht
  have hkp : Kept D₁ st.data.dmem := fun q hq ↦ by
    by_cases h1 : InRange (flagsPtr (frameAt m0 1344) st.data.dmem + BitVec.ofNat 64 t) 1 q
    · rw [eq_of_sub_lt_one h1]; exact hmD
    · rwa [hsD q h1] at hq
  obtain ⟨hod, hpc, hlc⟩ := flag_words hL hAD hsD
  have hoc : OnceDone (frameAt m0 1344) D₁ := hod.mpr h2.once
  have hh := flag_hdr hL hAD hsD
  have hHD : readHeap lanes m0 pin D₁ = readHeap lanes m0 pin st.data.dmem := readHeap_flag hL hAD hsD
  have hbD : (flagsPtr (frameAt m0 1344) st.data.dmem, flagsLen (frameAt m0 1344) st.data.dmem) ∈
      readHeap lanes m0 pin st.data.dmem := readHeap_sub (lanes := lanes) (pin := pin) _ _ (mem_merkleHeap h2.once)
  have hiD : InRange (flagsPtr (frameAt m0 1344) st.data.dmem) (flagsLen (frameAt m0 1344) st.data.dmem)
      (flagsPtr (frameAt m0 1344) st.data.dmem + BitVec.ofNat 64 t) := ProverAsm.Runtime.inRange_add hlt
  have hoffD : ¬ scratchRet m Ss (flagsPtr (frameAt m0 1344) st.data.dmem + BitVec.ofNat 64 t) := fun hq ↦ by
    obtain ⟨σ₂, hc, -⟩ := id h0.call
    rw [← hHD] at hbD
    exact sinkCallAt_off hc hbD hiD (Or.inl hq)
  -- the block's flag is set: the claim holds the task
  have hone : st.data.dmem.get? (flagsPtr (frameAt m0 1344) st.data.dmem + BitVec.ofNat 64 t) = some 1 := by
    have ho1 : OnceDone (frameAt m0 1344) s₁.1 := (samePRep_once (J := readJ m0 lanes pin) readJ_header h0.rep).mp hoc
    have hloc : (claimStep cx σ0 T sc lanes m0 pin a c t s₁).2 c t =
        some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) :=
      (congrFun (congrFun (congrArg Prod.snd (claim_eq hL hRy ho1 hy c fun _ ↦ a)) c) t).trans (by simp)
    obtain ⟨⟨-, d3, z, hRz, -⟩, -⟩ := id hrep
    obtain ⟨-, hzt, hn⟩ := (repP_run hRz).1.1 c t _ hloc
    have hns : ¬ AtStart (z.2 t) := fun h' ↦ hn (hzt ▸ h')
    refine (samePRep_flag (J := readJ m0 lanes pin) hL readJ_header hrep h2.once hlt hRz).trans ?_
    simp [OutFlags, hns]
  -- the call's precondition in `D₁`, from the runtime state `σ₀`
  have hsees1 : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m D₁ := by
    obtain ⟨hR0, hl0, hf0, hn0⟩ := hsees
    refine ⟨rtAt_flag hR0 (hl0 _ hbD) hiD hsD hmc, by rw [hHD]; exact hl0, rtFresh_flag hf0 hsD hmc,
      fun q hq ↦ hn0 q (hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ ?_)⟩
    unfold JobByte at hq ⊢
    rwa [hHD] at hq
  obtain ⟨σ, hpre0⟩ := h0.callPre h hS hps hfa
  have hpre1 := sinkCallPre_sees hpre0 (sinkSees_data (m' := { m with dmem := D₁ }) rfl hsees1)
  have hpre := sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hpre1
  have hI := claimImage_of_readP h hRI hpre (live_of_sees hsees1)
  obtain ⟨d0, x, hR, hst, hA⟩ := apreW_of_sinkCallP h hS hps hcx hpre hI
  rw [← htk] at hst
  have hword : word D₁ (reg m .rdi) = frameAt m0 1344 := by
    rw [show reg m .rdi = frameAt m0 296 from hpre.2.1]; exact hI.env
  obtain ⟨-, -, -, -, -, hInv, -⟩ := id hpre
  -- the call's registers and stack, in the memory `dc`
  obtain ⟨d, dc, σ₁, b, fp, done, ⟨hbl, hbc, hbn⟩, hw, ⟨m1, ht1, g, hX⟩, hrcx, hag⟩ := h2.back
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail ht1).trans rfl
  have hp1 : reg m1 .rdi = frameAt m0 1344 := ht1.2.2.1.trans hw
  have hT : Sink.Tail { m with dmem := D₁ } { m1 with dmem := D₁ } :=
    ⟨rfl, ht1.2.1, hp1.trans hword.symm, ht1.2.2.2⟩
  have hA1 : AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁)
      (flagsDone (frameAt m0 1344) D₁) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)
      { m1 with dmem := D₁ } := by
    have h1 : AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) D₁)
        (flagsDone (frameAt m0 1344) D₁) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)
        { m1 with dmem := D₁ } := hA _ hT
    rwa [flagsOf_done hoc] at h1
  -- CL is clear, so the old flag was
  obtain ⟨hlow, h27, hPS⟩ := hX.p
  have hlow0 : low .W8 (g 48) = low .W8 (BitVec.ofNat 64 0) := by
    rw [← show st.data.regs.get64 .rcx = g 48 from hX.m.regs .rcx (.var 48) rfl]; exact hrcx
  have hdn : done (g 27).toNat = false := by
    cases hd : done (g 27).toNat with
    | false => rfl
    | true =>
      rw [hlow0, hd] at hlow
      exact absurd hlow (by decide)
  obtain ⟨-, -, hdf, hsh, hbk, ⟨σ₂, _, hσ, -⟩, -⟩ := hPS (by rw [← h27]; exact hdn)
  obtain ⟨hxl, hxc, hxn⟩ := repP_shape hR
  have hsh' : Absorb.Shape x.1 (callRows cx m0 msg pin w i) g := by
    unfold Absorb.Shape at hsh ⊢; rwa [hxl, hxc, ← hbl, ← hbc]
  have hbk' : Absorb.Block x.1 (callRow cx m0 msg pin w i) g := by
    unfold Absorb.Block at hbk ⊢; rwa [hxn, ← hbn]
  -- the ghosts' block is the call's
  obtain ⟨hxs, -⟩ := id h0.pre
  obtain ⟨hr0, hlen⟩ := rowBlock_readP h hcx hR hxs
  have h25 : (g 25).toNat = cx.sh.b := blockLog_of hsh' hbk' hr0 hlen
  have hsr : callRow cx m0 msg pin w i >>> (g 25).toNat = t := by
    rw [h25, Nat.shiftRight_eq_div_pow, htk]
  have h24 : (g 24).toNat = cx.G0 := by
    rw [hbk'.2.2.2.2, h25, hxn, Nat.shiftRight_eq_div_pow, ← G0_mul cx, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hdt : flagsDone (frameAt m0 1344) D₁ t = false := done_of_startP h hS hps hR hst
  have hd27 : flagsDone (frameAt m0 1344) D₁ (g 27).toNat = false := by rw [h27, hsr]; exact hdt
  -- the regions and words of `cXs` in the memory now
  have hreg := cXs_regions hX
  have hfrm : ∀ j < Absorb.fsz + 8, st.data.dmem.get? (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 j) =
      dc.get? (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 j) :=
    fun j hj ↦ hag _ (by rw [hrsp]; exact scratchRet_frame hSs hj)
  have hgot : ∀ j < 8, st.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 j) =
      dc.get? (gotAddr "memcpy" + BitVec.ofNat 64 j) := by
    have h1 := (hsees.1.2.2.1 "memcpy" (by decide)).1
    have h3 := (hσ.2.2.1.1 "memcpy" (by decide)).1
    exact fun j hj ↦ (ProverAsm.Runtime.WordAt.byte h1 hj).trans (ProverAsm.Runtime.WordAt.byte h3 hj).symm
  have hhdr : ∀ j < 328, (st.data.dmem.get? (reg m1 .rdi + BitVec.ofNat 64 j)).isSome := fun j hj ↦ by
    rw [hp1, ← hh j hj]
    exact (readHeap_composes (msg := msg) h hS hps hfa).mapped _ _ hInv (readJ_header j hj)
  have hret : word st.data.dmem (rspOf m1) = g 16 := by
    have e1 := (cXs_ret hX).1
    rw [hrsp] at e1 ⊢
    exact (word_same fun _ hj ↦ hag _ (scratchRet_ret (ProverAsm.Runtime.inRange_add hj))).trans e1
  have hret1 : word D₁ (rspOf m1) = g 16 := by
    refine (word_same fun j hj ↦ hsD _ fun h' ↦ hoffD ?_).trans hret
    rw [← eq_of_sub_lt_one h', hrsp]
    exact scratchRet_ret (ProverAsm.Runtime.inRange_add hj)
  have hXf : ∀ j < flagsLen (frameAt m0 1344) D₁, Xa { m1 with dmem := D₁ } x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁)
      (off (flagsPtr (frameAt m0 1344) D₁) j) :=
    fun j hj ↦ ⟨(flagsPtr (frameAt m0 1344) D₁, flagsLen (frameAt m0 1344) D₁),
      by simp [flagsHeld, builderRegions], ProverAsm.Runtime.inRange_add hj⟩
  have hoA : off (flagsPtr (frameAt m0 1344) D₁) t = flagsPtr (frameAt m0 1344) st.data.dmem + BitVec.ofNat 64 t := by
    unfold off; rw [hpc]
  have hlt1 : t < flagsLen (frameAt m0 1344) D₁ := by rw [hlc]; exact hlt
  -- `absorb`'s facts, with the entry's memory `D₁`
  have hP : Absorb.PXs rt Ss σ₀ { m1 with dmem := D₁ }
      (Xa { m1 with dmem := D₁ } x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁))
      (Xn { m1 with dmem := D₁ } x.1 pin.np pin.up pin.ups) x.1 (flagsHeld m0 D₁) (flagsDone (frameAt m0 1344) D₁)
      (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) g st.data := by
    refine ⟨hlow0.trans (Absorb.low_flag hd27).symm, h27, fun _ ↦ ⟨by rw [hsr]; exact hdt, fun f hf ↦ ?_, hdf, hsh',
      hbk', ?_, fun q hq _ ↦ ?_⟩⟩
    · rw [← Option.some.inj hf, h24]
      exact hlc.trans hgD.2
    · -- the flags in the memory now: those of `D₁` with the block's set
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlast⟩ := Absorb.apre_b hA1
      obtain ⟨w0, u288, u296, hmapf⟩ := hlast
      obtain ⟨hoff, hown⟩ := Absorb.aRs_off hA1 (r := (flagsPtr (frameAt m0 1344) D₁, flagsLen (frameAt m0 1344) D₁))
        (by simp [flagsHeld, Absorb.aRs, builderRegions])
      have hol1 : OnceLockAt D₁ (off (reg m1 .rdi) 288) (flagsHeld m0 D₁) := by
        refine ⟨?_, u288, ?_, hmapf⟩
        · show WordAt _ (reg m1 .rdi + BitVec.ofNat 64 288 + BitVec.ofNat 64 16) 4 0
          rw [BitVec.add_assoc]; exact w0
        · show UsizeAt _ (reg m1 .rdi + BitVec.ofNat 64 288 + BitVec.ofNat 64 8) (flagsLen (frameAt m0 1344) D₁)
          rw [BitVec.add_assoc]; exact u296
      have hol : OnceLockAt st.data.dmem (off (reg m1 .rdi) 288) (flagsHeld m0 D₁) := by
        refine Absorb.onceLockAt_of_agree hol1 (fun j hj ↦ ?_) hkp
        have e : off (reg m1 .rdi) 288 + BitVec.ofNat 64 j = frameAt m0 1344 + BitVec.ofNat 64 (288 + j) := by
          unfold off; rw [hp1, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [e]
        exact (hh (288 + j) (by unfold mbBytes; omega)).symm
      refine ⟨σ₀, (flagsPtr (frameAt m0 1344) D₁, flagsLen (frameAt m0 1344) D₁),
        ⟨hsees.1.1, hsees.1.2.1, hsees.1.2.2, fun _ ho ↦ Or.inl ho⟩, ⟨fun _ hb ↦ hb, rfl, rfl⟩, hol, hoff.1,
        fun j hj ↦ ⟨Or.inr (Or.inr (hXf j hj)), hown j hj, Absorb.xa_off hA1 (hXf j hj), ?_⟩,
        (fun hf ↦ absurd hf (Option.some_ne_none _)), fun f hf ↦ Option.some.inj hf⟩
      show st.data.dmem.get? (off (flagsPtr (frameAt m0 1344) D₁) j) =
        some (if (flagsDone (frameAt m0 1344) D₁ j || j == callRow cx m0 msg pin w i >>> (g 25).toNat) then 1 else 0)
      rw [hsr]
      by_cases e : j = t
      · rw [e, hoA, hone]; simp
      · obtain ⟨-, _, -, -, hv, -⟩ := Absorb.apre_flags hA1
        have hv1 : D₁.get? (off (flagsPtr (frameAt m0 1344) D₁) j) =
            some (if flagsDone (frameAt m0 1344) D₁ j then 1 else 0) := hv j hj
        have h62 := G0_le cx
        have hj' : j < cx.G0 := Nat.lt_of_lt_of_eq hj (hlc.trans hgD.2)
        have hne : ¬ InRange (flagsPtr (frameAt m0 1344) st.data.dmem + BitVec.ofNat 64 t) 1
            (off (flagsPtr (frameAt m0 1344) D₁) j) := fun h' ↦ by
          unfold off at h'
          rw [hpc] at h'
          exact e ((off_off_sub (flagsPtr (frameAt m0 1344) st.data.dmem) (g := j) (t := t) (by omega)
            (by omega)).mp h')
        rw [← hsD _ hne, hv1]
        simp [e]
    · -- the flag's byte is no node and no counter
      refine (hsD q fun h' ↦ ?_).symm
      have hq' : Xn { m1 with dmem := D₁ } x.1 pin.np pin.up pin.ups (off (flagsPtr (frameAt m0 1344) D₁) t) := by
        rw [hoA, ← eq_of_sub_lt_one h']; exact hq
      exact Absorb.xn_not_fp hA1 rfl hlt1 hq'
  -- the cut in the memory now, its entry in that memory
  have hB := At2.reanchor hX cXs_memFree (d' := st.data.dmem) (H' := fun _ _ ↦ False)
    (Out' := OutF σ₀ Ss Absorb.fsz { m1 with dmem := D₁ }
      (Xa { m1 with dmem := D₁ } x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁)))
    (P' := Absorb.PXs rt Ss σ₀ { m1 with dmem := D₁ }
      (Xa { m1 with dmem := D₁ } x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁))
      (Xn { m1 with dmem := D₁ } x.1 pin.np pin.up pin.ups) x.1 (flagsHeld m0 D₁) (flagsDone (frameAt m0 1344) D₁)
      (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i))
    (fun r b n hb j hj ↦ by
      have hmap := hX.wf.mapped r b n hb j hj
      rw [hreg] at hb
      match r, hb with
      | 0, hb => cases hb; rw [hfrm j hj]; exact hmap
      | 1, hb => cases hb; exact hhdr j hj
      | 2, hb => cases hb; rw [hgot j hj]; exact hmap
      | _ + 3, hb => simp at hb)
    (fun v hv j hj ↦ by
      have hE : (Absorb.cXs.envAt ka g { st.data with dmem := dc }).regions = Absorb.cXs.regions g := rfl
      rcases cXs_words v hv with ⟨hr, hn⟩ | ⟨hr, hn⟩
      · rw [hr, Env.base_eq (b := rspOf m1 - BitVec.ofNat 64 Absorb.fsz) (n := Absorb.fsz + 8)
          (by rw [hE, hreg]; rfl)]
        exact hfrm _ (by omega)
      · rw [hr, Env.base_eq (b := gotAddr "memcpy") (n := 8) (by rw [hE, hreg]; rfl)]
        exact hgot _ (by omega))
    hret
    (fun r b n hb _ j hj ↦ by
      rw [hreg] at hb
      exact (Finish.RegOk.facts (Absorb.apre_rt hA1) hSs (fun _ ↦ Absorb.xa_off hA1)
        (Absorb.aregs_ok hA1 (List.mem_of_getElem? hb)) hj).2)
    (fun r hr ↦ by cases hr) hP
  -- the entry's memory is `D₁`: it differs in the flag's byte, which is `absorb`'s to write
  refine ⟨d0, x, { m1 with dmem := D₁ }, g, hR, hst, hA1, ⟨hB.pc, ⟨hB.fixed.regs, hret1.symm, hB.fixed.base⟩, hB.wf,
    hB.m, Kept.toRel hkp, fun q hq ↦ (hsD q fun h' ↦ hq ?_).symm, hB.outer, (fun r hr ↦ by cases hr), hB.p⟩, hd27,
    hT, hp1⟩
  refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ?_))))
  rw [eq_of_sub_lt_one h', ← hoA]
  exact hXf t hlt1

/-- **`absorb`'s facts at `cXs` from boundary `2`**: `sinkAt2_absorbT`, with nothing said of the entry `m1`. -/
theorem sinkAt2_absorb {ka : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h2 : SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m st s) {σ₀ : RtState}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {t : Nat} {D₁ : DataMem}
    (htk : t = callRow cx m0 msg pin w i / 2 ^ cx.sh.b) (hD1 : D₁ = clearFlag (frameAt m0 1344) st.data.dmem t) :
    ∃ d0 x m1 g, RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        d0 (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (D₁, canonLs x.2) x ∧ AtStart (x.2 t) ∧
      AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁)
        (flagsDone (frameAt m0 1344) D₁) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m1 ∧
      AtF ka m1 Absorb.fsz σ₀ Ss (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁)) Absorb.cXs
        (Absorb.PXs rt Ss σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D₁)) (Xn m1 x.1 pin.np pin.up pin.ups)
          x.1 (flagsHeld m0 D₁) (flagsDone (frameAt m0 1344) D₁) (callRow cx m0 msg pin w i)
          (callRows cx m0 msg pin w i)) g st (rtRel σ₀.own) ∧
      flagsDone (frameAt m0 1344) D₁ (g 27).toNat = false :=
  let ⟨d0, x, m1, g, hR, hst, hA, hX, hd, _⟩ := sinkAt2_absorbT h hS hRI hps hcx hfa hSs h2 hsees htk hD1
  ⟨d0, x, m1, g, hR, hst, hA, hX, hd⟩

end

end

#guard_axioms cXs_memFree
#guard_axioms cXs_words
#guard_axioms cXs_regions
#guard_axioms sinkAt2_absorbT
#guard_axioms sinkAt2_absorb

end ProverAsm.Commit.X64.Keep
