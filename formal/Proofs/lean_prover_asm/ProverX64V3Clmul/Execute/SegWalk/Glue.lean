module

public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.SegWalk.Swap
public import ProverX64V3Clmul.Hints.Hole
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# A hint handler's steps on the segment's machine (x86-64)

- `Frame.of_safe`: the handler's own writes, none of the runtime's memory or a GOT slot, keep the
  runtime's state;
- `SegStep.of_writes`: such writes, to data memory, are a step of the machine, to a machine they
  hold;
  `SegStep.of_writes_hdrs`, in new tables of the same blocks;
- `SegStep.mono`: a step's writes grow;
- `SegOn.call`: at a call from the handler, RSP `R - 8`, its frame written, the callee's
  `SegCallPre` with `S` of the handler's `S + 8` bytes of stack;
- `SegOn.of_frame`: after the handler's writes to its frame, still on the segment.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame toNat_sub_of_le)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

public section

/-- A byte not mapped after a call was the runtime's, given to the call, or not mapped before. -/
theorem src_of_none {own G : BitVec 64 → Prop} {d d' : DataMem} (hk : KeptOff (fun p ↦ own p ∨ G p) d d') {p : BitVec 64} (h : (d'.get? p).isNone) :
    own p ∨ (d.get? p).isNone ∨ G p := by
  by_cases h1 : own p
  · exact .inl h1
  by_cases h2 : G p
  · exact .inr (.inr h2)
  refine .inr (.inl ?_)
  by_contra hn
  exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (hk p (fun h ↦ h.elim h1 h2) (Option.ne_none_iff_isSome.1 fun h0 ↦ hn (by rw [h0]; rfl))) h

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {W W' : BitVec 64 → Prop} {m m' : MachineData}

omit [Kraken.Labels] in
theorem tableNew_self (tb : Option GPowHdr) : tableNew tb tb = [] := by cases tb <;> rfl

/-- **The machine's regions are data memory.** -/
theorem SegHeld.regions_mapped {d : DataMem} (H : SegHeld σ d sa h s pg pgt ga n gh tb) :
    ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Mapped d r.1 r.2 := by
  intro r hr
  by_cases hf : r ∈ (sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n
  · exact H.mapped r hf
  · have : r ∈ h.blocks ∨ r ∈ gh.blocks s.mem.g := by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append] at hr hf
      tauto
    rcases this with hb | hb
    · exact (H.live r hb).2.1
    · exact (H.gLive r hb).2.1

/-- **A byte of the machine's regions is data memory.** -/
theorem SegHeld.isSome_of_regions {d : DataMem} (H : SegHeld σ d sa h s pg pgt ga n gh tb) {p : BitVec 64}
    (hp : InRegions (segRegions sa ga pgt n pg h gh s.mem.g) p) : (d.get? p).isSome := by
  obtain ⟨r, hr, hin⟩ := hp
  exact mapped_byte (H.regions_mapped r hr) hin

/-- **Writes outside the runtime's memory and its GOT slots** keep the runtime's state. -/
theorem Frame.of_safe (hinv : rt.Inv σ m.dmem) (hla : LiveApart σ m.dmem) (hgs : GotSlots σ m.dmem)
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W) (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σ W (fun _ ↦ False) m m' :=
  ⟨fun p _ ↦ hk p, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
    fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun _ hp ↦ .inl hp,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hw hgot, rfl, rfl⟩

/-- **The machine's own writes are a step, in new tables**: memory changed only in `X`, inside
what a call on the segment writes and `W`, data memory (so the hole is left alone), none of it the
runtime's or a GOT slot, to a machine `s'` it holds in the tables `h'` of the same blocks, whose
static groups are old ones. -/
theorem SegStep.of_writes_hdrs {X : BitVec 64 → Prop} {h' : SegHdrs} (hinv : rt.Inv σ m.dmem)
    (hla : LiveApart σ m.dmem) (hgs : GotSlots σ m.dmem) (hl : BlocksLive σ m.dmem h.blocks)
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem X)
    (hX : ∀ p, X p → SegW sa h s.seg pg n p ∨ W p) (hown : ∀ p, X p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ X (gotAddr l + BitVec.ofNat 64 i))
    (hb : h'.blocks = h.blocks) (he : ∀ c ∈ emptyCtrls h', c ∈ emptyCtrls h)
    (hh : SegHeld σ m'.dmem sa h' s' pg pgt ga n gh tb) (hg : s'.mem.g = s.mem.g)
    (hXm : ∀ p, X p → (m.dmem.get? p).isSome) :
    SegStep rt S σ sa h s pg pgt ga n gh tb W σ h' s' tb m m' where
  frame := (Frame.of_safe hinv hla hgs hk hw hown hgot).mono
    (fun p hp ↦ (hX p hp).elim .inl fun h ↦ .inr (.inr h)) fun _ h ↦ h.elim
  held := hh
  g := hg
  table := fun _ ↦ rfl
  live b := by
    rw [tableNew_self, List.append_nil, hb]
    by_cases hb : b ∈ h.blocks
    · exact ⟨fun _ ↦ .inr hb, fun _ ↦ (hl b hb).1⟩
    · exact ⟨fun h' ↦ .inl ⟨h', hb⟩, fun h' ↦ h'.elim (·.1) (absurd · hb)⟩
  handed b hb' := .inl (hb ▸ hb')
  tableHanded b hb := by rw [tableNew_self] at hb; cases hb
  empty := he
  hole := HoleKept.of_sameOutside hw hXm

/-- **The machine's own writes are a step**: memory changed only in `X`, inside what a call on the
segment writes and `W`, data memory, none of it the runtime's or a GOT slot, to a machine `s'` it
holds. -/
theorem SegStep.of_writes {X : BitVec 64 → Prop} (hinv : rt.Inv σ m.dmem) (hla : LiveApart σ m.dmem)
    (hgs : GotSlots σ m.dmem) (hl : BlocksLive σ m.dmem h.blocks) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem X) (hX : ∀ p, X p → SegW sa h s.seg pg n p ∨ W p)
    (hown : ∀ p, X p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ X (gotAddr l + BitVec.ofNat 64 i))
    (hh : SegHeld σ m'.dmem sa h s' pg pgt ga n gh tb) (hg : s'.mem.g = s.mem.g)
    (hXm : ∀ p, X p → (m.dmem.get? p).isSome) :
    SegStep rt S σ sa h s pg pgt ga n gh tb W σ h s' tb m m' :=
  SegStep.of_writes_hdrs hinv hla hgs hl hk hw hX hown hgot rfl (fun _ hc ↦ hc) hh hg hXm

variable {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}

/-- **A step's writes grow.** -/
theorem SegStep.mono (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m')
    (hW : ∀ p, W p → W' p) : SegStep rt S σ sa h s pg pgt ga n gh tb W' σ' h' s' tb' m m' :=
  { hs with
    frame := hs.frame.mono (fun p hp ↦ hp.elim .inl fun h ↦ h.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ hW p))
      fun _ h ↦ h }

/-- **A step to memory that reads the same**: a step to `m1` is one to `m2`, whose bytes are
`m1`'s. -/
theorem SegStep.of_same {m1 : MachineData} (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m1)
    {m2 : MachineData} (he : ∀ p, m2.dmem.get? p = m1.dmem.get? p) :
    SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m2 := by
  obtain ⟨⟨hk, hinv, hla, hso, hown, hgs⟩, hheld, hg, hts, hlv, hhd, hth, hem, hhk⟩ := hs
  have hk12 : Kept m1.dmem m2.dmem := fun p hp ↦ by rw [he]; exact hp
  have hhand : ∀ {b : Region}, Handed S σ σ' (InRegions h.blocks) m m1 b.1 b.2 →
      Handed S σ σ' (InRegions h.blocks) m m2 b.1 b.2 :=
    fun hd ↦ ⟨fun i hi ↦ by rw [he]; exact hd.1 i hi, hd.2⟩
  exact ⟨⟨fun p hp hm ↦ hk12 p (hk p hp hm), rt.inv_frame σ' _ _ hinv fun p _ ↦ he p,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk12, fun p hp ↦ (he p).trans (hso p hp), hown,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside (W := fun _ ↦ False) hgs.1 (fun p _ ↦ he p)
      (fun _ _ _ _ h ↦ h), hgs.2⟩,
    hheld.agree hk12 fun p _ ↦ he p, hg, hts, hlv, fun b hb ↦ (hhd b hb).imp_right hhand,
    fun b hb ↦ hhand (hth b hb), hem, fun p hp hn ↦ by rw [he]; exact hhk p hp hn⟩

/-- **`bounded_dlog`'s table under a runtime that keeps the live blocks** and owns none of
`TABLE`'s bytes it did not. -/
theorem DlogTableAt.of_rt {σ' : RtState} {d : DataMem} (ht : DlogTableAt σ d tb)
    (hlive : ∀ b ∈ σ.live, b ∈ σ'.live)
    (hown : ∀ p, InRange (addrOf tableLabel) tableBytes p → σ'.own p → σ.own p) :
    DlogTableAt σ' d tb := by
  have hno : NotOwned σ' [(addrOf tableLabel, tableBytes)] := fun p ⟨r, hr, hin⟩ ho ↦ by
    rw [List.mem_singleton.1 hr] at hin
    exact ht.2.2.1 p ⟨_, List.mem_singleton_self _, hin⟩ (hown p hin ho)
  cases tb with
  | none => exact ⟨ht.1, ht.2.1, hno, ht.2.2.2.1, ht.2.2.2.2⟩
  | some x =>
    obtain ⟨hm, hnw, -, hgot, hw, hg, hw2, hbl, hdj, hco⟩ := ht
    exact ⟨hm, hnw, hno, hgot, hw, hg, hw2,
      fun b hb ↦ ⟨hlive _ (hbl b hb).1, (hbl b hb).2⟩, hdj, hco⟩

/-- **The machine under a runtime that keeps the live blocks** and owns no byte of the machine's
footprint it did not own (a call into the runtime given only memory apart from it). -/
theorem SegHeld.of_rt {σ' : RtState} {d : DataMem} (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hlive : ∀ b ∈ σ.live, b ∈ σ'.live)
    (hown : ∀ p, Foot sa h s pg pgt ga n gh tb p → σ'.own p → σ.own p) :
    SegHeld σ' d sa h s pg pgt ga n gh tb :=
  { H with
    live := fun b hb ↦ ⟨hlive _ (H.live b hb).1, (H.live b hb).2⟩
    gLive := fun b hb ↦ ⟨hlive _ (H.gLive b hb).1, (H.gLive b hb).2⟩
    table := DlogTableAt.of_rt H.table hlive fun p hp ↦ hown p (.inr (.inl (.inl hp)))
    notOwned := fun p hp ho ↦ H.notOwned p hp (hown p (.inl hp) ho)
    empty := fun c hc ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := H.empty c hc
      refine ⟨h1, h2, fun p ⟨r, hr, hin⟩ ho ↦ ?_, h4⟩
      rw [List.mem_singleton.1 hr] at hin
      exact h3 p ⟨_, List.mem_singleton_self _, hin⟩ (hown p (.inr (.inr ⟨c, hc, hin⟩)) ho) }

/-- **What the machine reads is apart from the frame**: `SegHeld`'s footprint and the frame
(`FrameOk`) share no byte. -/
theorem foot_not_frame {d d0 : DataMem} {R : BitVec 64} (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hF : FrameOk σ d0 R sa h s pg pgt ga n gh tb) {p : BitVec 64}
    (hp : Foot sa h s pg pgt ga n gh tb p) (hq : InRange (frameReg R).1 (frameReg R).2 p) : False := by
  have hnwF : NoWrap (frameReg R).1 (frameReg R).2 := hF.noWrap
  rcases hp with ⟨r, hr, hin⟩ | (hin | ⟨x, hx, b, hb, hin⟩) | ⟨e, he, hin⟩
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF (H.disj.1 r hr) (hF.seg r hr) hq hin
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF H.table.2.1
      (hF.table _ List.mem_cons_self).1 hq hin
  · have ht := H.table
    rw [hx] at ht
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF
      (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb))
      ((hF.table _ List.mem_cons_self).2 x hx b hb) hq hin
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF (H.empty e he).1 (hF.empty e he) hq hin

/-- **The module's constants are apart from the frame.** -/
theorem const_not_frame {d0 : DataMem} {R : BitVec 64} {m : MachineData} {T : Nat}
    (hc : HintsConsts σ m T) (hF : FrameOk σ d0 R sa h s pg pgt ga n gh tb) {p : BitVec 64}
    (hp : ConstByte p) (hq : InRange (frameReg R).1 (frameReg R).2 p) : False := by
  have hnwF : NoWrap (frameReg R).1 (frameReg R).2 := hF.noWrap
  rcases hp with ⟨l, hl, hin⟩ | hin | hin
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF (hc.1 l hl).2.2.1
      (hF.lookups l hl _ List.mem_cons_self).symm hq hin
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hc.2.2.1
      hF.frob.symm hq hin
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hc.2.1.2.1.2.1
      hF.errno.symm hq hin

omit [Kraken.Labels] in
/-- **A callee's window inside the handler's**: the `S` bytes below `R - 8` and the return slot are
in the `S + 8` bytes below `R` and the 8 above. -/
theorem apart_window {a r : BitVec 64} {k S : Nat}
    (h : Apart a k (r - BitVec.ofNat 64 (S + 8)) (S + 8 + 8)) :
    Apart a k (r - 8#64 - BitVec.ofNat 64 S) (S + 8) := by
  have e : r - 8#64 - BitVec.ofNat 64 S = r - BitVec.ofNat 64 (S + 8) := by
    rw [BitVec.sub_sub, Nat.add_comm, BitVec.ofNat_add]
  rw [e]
  unfold Apart at *
  omega

/-- **A call from the handler**: RSP `R - 8`, `R` 16-aligned, memory changed only in the frame
(`FrameOk`) since the handler's entry `m0`, the direction flag clear: the callee's `SegCallPre`
with `S` bytes of stack. -/
theorem SegOn.call {m0 m1 : MachineData} {R : BitVec 64}
    (H : SegOn rt (S + 8) σ sa h s pg pgt ga n gh tb m0)
    (hF : FrameOk σ m0.dmem R sa h s pg pgt ga n gh tb) (hR : rspOf m0 = R) (hal : R.toNat % 16 = 0)
    (hr : rspOf m1 = R - 8#64) (hdf : m1.df = false) (hk : Kept m0.dmem m1.dmem)
    (hw : SameOutside m0.dmem m1.dmem (InRange (frameReg R).1 (frameReg R).2)) :
    SegCallPre rt S σ sa h s pg pgt ga n gh tb m1 := by
  have hT := H.rt.1.1
  have htop := H.rt.1.2.1
  rw [hR] at hT htop
  have hnwF : NoWrap (frameReg R).1 (frameReg R).2 := hF.noWrap
  -- A byte apart from the frame is the entry's.
  have hag : ∀ {a : BitVec 64} {k : Nat}, NoWrap a k → Apart (frameReg R).1 (frameReg R).2 a k →
      ∀ p, InRange a k p → m1.dmem.get? p = m0.dmem.get? p := fun hnw hap p hp ↦
    hw p fun hq ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnw hap hq hp
  have hfr : Frame rt σ σ (InRange (frameReg R).1 (frameReg R).2) (fun _ ↦ False) m0 m1 :=
    Frame.of_safe H.rt.2.1 H.rt.2.2.1 H.rt.2.2.2.2.1 hk hw
      (fun p hp ho ↦ hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩ ho)
      fun l hl i hi hp ↦ hF.got l hl i hi hp
  have hrt : RtPre rt S σ m1 :=
    ProverX64V3Clmul.KeccakGkr.RtPre.at_frame H.rt hfr (fun _ h ↦ h.elim) (by rw [hr, hR])
  have h1 : (rspOf m1).toNat = R.toNat - 8 := by rw [hr, toNat_sub_of_le (by omega)]
  have hwin : ∀ {a : BitVec 64} {k : Nat}, Apart a k (rspOf m0 - BitVec.ofNat 64 (S + 8)) (S + 8 + 8) →
      Apart a k (rspOf m1 - BitVec.ofNat 64 S) (S + 8) := fun hap ↦ by
    rw [hr]; rw [hR] at hap; exact apart_window hap
  have hag0 : ∀ p, ¬ InRange (frameReg R).1 (frameReg R).2 p → m1.dmem.get? p = m0.dmem.get? p :=
    fun p hp ↦ hw p hp
  have hvt := H.vtable.1
  have hvnw : NoWrap (addrOf vtableLabel + 32#64) 8 := hvt.2
  refine ⟨⟨hrt, .of_push hal hr hdf, H.held.agree hk fun p hp ↦ hag0 p (foot_not_frame H.held hF hp),
    H.consts.of_agree (fun p hp ↦ hag0 p (const_not_frame H.consts hF hp)) (by rw [hR]; omega)
      (by omega) (by rw [hR]; omega) (by rw [hR]; omega),
    ⟨⟨hvt.1.of_agree fun i hi ↦ hag0 _ fun hq ↦ ?_, hvnw⟩, ?_⟩, H.constsOff,
    ⟨hwin H.tableOff.1, fun hb e b hbb ↦ hwin (H.tableOff.2 hb e b hbb)⟩,
    fun r hr ↦ hwin (H.stack r hr), fun e he ↦ hwin (H.emptyStack e he), ?_, ?_, ?_, H.poolsOff⟩,
    by omega⟩
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hvnw hF.vtable.symm hq
      (ProverX64V3Clmul.Hints.inRange_off0 hi)
  · exact H.vtable.2.of_stack (by rw [hR]; omega) (by omega) (by rw [hR]; omega) (by rw [hR]; omega)
  · -- The pools: read-only data apart from the frame, so their bytes are the entry's.
    have hbytes : ∀ {a : BitVec 64} {k : Nat} {bs : List UInt8}, (a, k) ∈ poolRegions →
        NoWrap a k → bs.length = k → BytesAt m0.dmem a bs → BytesAt m1.dmem a bs :=
      fun hmem hnw hl hb i hi ↦ by
        rw [hag0 _ fun hq ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnw
          (hF.pools _ (List.mem_append_left _ hmem)).symm hq
          (ProverX64V3Clmul.Hints.inRange_off0 (hl ▸ hi))]
        exact hb i hi
    have hca : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m0 (S + 8) a k → ConstArea σ m1 S a k :=
      fun h ↦ h.of_stack (by rw [hR]; omega) (by omega) (by rw [hR]; omega) (by rw [hR]; omega)
    obtain ⟨hl, hu, hua, hur⟩ := H.pools
    refine ⟨fun l hlm ↦ ?_, hbytes (by simp [poolRegions]) hua.1 (by simp) hu, hca hua, hur⟩
    obtain ⟨hb, hal16, hcl, hrl⟩ := hl l hlm
    refine ⟨hbytes ?_ hcl.1 (by simp [poolBytes]) hb, hal16, hca hcl, hrl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlm
    rcases hlm with rfl | rfl <;> simp [poolRegions]
  · -- The cache insert's pools, likewise.
    obtain ⟨hpa, hdj, hca⟩ := H.cachePools
    refine ⟨fun p hp ↦ ⟨fun i hi ↦ ?_, (hpa p hp).2⟩, hdj, fun r hr ↦
      ⟨(hca r hr).1.of_stack (by rw [hR]; omega) (by omega) (by rw [hR]; omega) (by rw [hR]; omega),
        (hca r hr).2⟩⟩
    have hr : ((Kraken.label! p.1).toBitVec, p.2.length) ∈
        HashTable.poolRegions SegWalk.cachePools := List.mem_map.2 ⟨p, hp, rfl⟩
    rw [hag0 ((Kraken.label! p.1).toBitVec + BitVec.ofNat 64 i) fun hq ↦
      ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF (hca _ hr).1.1
        (hF.pools _ (List.mem_append_right _ hr)).symm hq
        (ProverX64V3Clmul.Hints.inRange_off0 (n := p.2.length) hi)]
    exact (hpa p hp).1 i hi
  · -- `walk::<Segment>`'s own constants, likewise.
    obtain ⟨hpa, hca⟩ := H.segConsts
    refine ⟨fun p hp ↦ ⟨fun i hi ↦ ?_, (hpa p hp).2⟩, fun r hr ↦
      ⟨(hca r hr).1.of_stack (by rw [hR]; omega) (by omega) (by rw [hR]; omega) (by rw [hR]; omega),
        (hca r hr).2⟩⟩
    have hr : ((Kraken.label! p.1).toBitVec, p.2.length) ∈
        HashTable.poolRegions SegWalk.segConsts := List.mem_map.2 ⟨p, hp, rfl⟩
    rw [hag0 ((Kraken.label! p.1).toBitVec + BitVec.ofNat 64 i) fun hq ↦
      ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF (hca _ hr).1.1
        (hF.segConsts _ hr).symm hq
        (ProverX64V3Clmul.Hints.inRange_off0 (n := p.2.length) hi)]
    exact (hpa p hp).1 i hi

/-- **The handler's own writes to its frame**: memory changed only in the frame (`FrameOk`), RSP
and the direction flag as at `m0`: the machine is still on its segment. -/
theorem SegOn.of_frame {m0 m1 : MachineData} {R : BitVec 64}
    (H : SegOn rt S σ sa h s pg pgt ga n gh tb m0)
    (hF : FrameOk σ m0.dmem R sa h s pg pgt ga n gh tb)
    (hr : rspOf m1 = rspOf m0) (hdf : m1.df = false) (hk : Kept m0.dmem m1.dmem)
    (hw : SameOutside m0.dmem m1.dmem (InRange (frameReg R).1 (frameReg R).2)) :
    SegOn rt S σ sa h s pg pgt ga n gh tb m1 := by
  have hT := H.rt.1.1
  have hnwF : NoWrap (frameReg R).1 (frameReg R).2 := hF.noWrap
  -- A byte apart from the frame is the entry's.
  have hag : ∀ {a : BitVec 64} {k : Nat}, NoWrap a k → Apart (frameReg R).1 (frameReg R).2 a k →
      ∀ p, InRange a k p → m1.dmem.get? p = m0.dmem.get? p := fun hnw hap p hp ↦
    hw p fun hq ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnw hap hq hp
  have hfr : Frame rt σ σ (InRange (frameReg R).1 (frameReg R).2) (fun _ ↦ False) m0 m1 :=
    Frame.of_safe H.rt.2.1 H.rt.2.2.1 H.rt.2.2.2.2.1 hk hw
      (fun p hp ho ↦ hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩ ho)
      fun l hl i hi hp ↦ hF.got l hl i hi hp
  have hrt : RtPre rt S σ m1 :=
    ProverX64V3Clmul.KeccakGkr.RtPre.at_frame (j := 0) H.rt hfr (fun _ h ↦ h.elim)
      (by rw [hr]; exact (BitVec.sub_zero _).symm)
  have h1 : (rspOf m1).toNat = (rspOf m0).toNat := by rw [hr]
  have hwin : ∀ {a : BitVec 64} {k : Nat}, Apart a k (rspOf m0 - BitVec.ofNat 64 S) (S + 8) →
      Apart a k (rspOf m1 - BitVec.ofNat 64 S) (S + 8) := fun hap ↦ by rw [hr]; exact hap
  have hag0 : ∀ p, ¬ InRange (frameReg R).1 (frameReg R).2 p → m1.dmem.get? p = m0.dmem.get? p :=
    fun p hp ↦ hw p hp
  have hvt := H.vtable.1
  have hvnw : NoWrap (addrOf vtableLabel + 32#64) 8 := hvt.2
  refine ⟨hrt, (by call_rule hdf), H.held.agree hk fun p hp ↦ hag0 p (foot_not_frame H.held hF hp),
    H.consts.of_agree (fun p hp ↦ hag0 p (const_not_frame H.consts hF hp)) hT
      (by omega) (by omega) (by omega),
    ⟨⟨hvt.1.of_agree fun i hi ↦ hag0 _ fun hq ↦ ?_, hvnw⟩, ?_⟩, H.constsOff,
    ⟨hwin H.tableOff.1, fun hb e b hbb ↦ hwin (H.tableOff.2 hb e b hbb)⟩,
    fun r hr ↦ hwin (H.stack r hr), fun e he ↦ hwin (H.emptyStack e he), ?_, ?_, ?_, H.poolsOff⟩
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hvnw hF.vtable.symm hq
      (ProverX64V3Clmul.Hints.inRange_off0 hi)
  · exact H.vtable.2.of_stack hT (by omega) (by omega) (by omega)
  · -- The pools: read-only data apart from the frame, so their bytes are the entry's.
    have hbytes : ∀ {a : BitVec 64} {k : Nat} {bs : List UInt8}, (a, k) ∈ poolRegions →
        NoWrap a k → bs.length = k → BytesAt m0.dmem a bs → BytesAt m1.dmem a bs :=
      fun hmem hnw hl hb i hi ↦ by
        rw [hag0 _ fun hq ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnw
          (hF.pools _ (List.mem_append_left _ hmem)).symm hq
          (ProverX64V3Clmul.Hints.inRange_off0 (hl ▸ hi))]
        exact hb i hi
    have hca : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m0 S a k → ConstArea σ m1 S a k :=
      fun h ↦ h.of_stack hT (by omega) (by omega) (by omega)
    obtain ⟨hl, hu, hua, hur⟩ := H.pools
    refine ⟨fun l hlm ↦ ?_, hbytes (by simp [poolRegions]) hua.1 (by simp) hu, hca hua, hur⟩
    obtain ⟨hb, hal16, hcl, hrl⟩ := hl l hlm
    refine ⟨hbytes ?_ hcl.1 (by simp [poolBytes]) hb, hal16, hca hcl, hrl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlm
    rcases hlm with rfl | rfl <;> simp [poolRegions]
  · -- The cache insert's pools, likewise.
    obtain ⟨hpa, hdj, hca⟩ := H.cachePools
    refine ⟨fun p hp ↦ ⟨fun i hi ↦ ?_, (hpa p hp).2⟩, hdj, fun r hr ↦
      ⟨(hca r hr).1.of_stack hT (by omega) (by omega) (by omega),
        (hca r hr).2⟩⟩
    have hr : ((Kraken.label! p.1).toBitVec, p.2.length) ∈
        HashTable.poolRegions SegWalk.cachePools := List.mem_map.2 ⟨p, hp, rfl⟩
    rw [hag0 ((Kraken.label! p.1).toBitVec + BitVec.ofNat 64 i) fun hq ↦
      ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF (hca _ hr).1.1
        (hF.pools _ (List.mem_append_right _ hr)).symm hq
        (ProverX64V3Clmul.Hints.inRange_off0 (n := p.2.length) hi)]
    exact (hpa p hp).1 i hi

  · -- `walk::<Segment>`'s own constants, likewise.
    obtain ⟨hpa, hca⟩ := H.segConsts
    refine ⟨fun p hp ↦ ⟨fun i hi ↦ ?_, (hpa p hp).2⟩, fun r hr ↦
      ⟨(hca r hr).1.of_stack hT (by omega) (by omega) (by omega), (hca r hr).2⟩⟩
    have hr : ((Kraken.label! p.1).toBitVec, p.2.length) ∈
        HashTable.poolRegions SegWalk.segConsts := List.mem_map.2 ⟨p, hp, rfl⟩
    rw [hag0 ((Kraken.label! p.1).toBitVec + BitVec.ofNat 64 i) fun hq ↦
      ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF (hca _ hr).1.1
        (hF.segConsts _ hr).symm hq
        (ProverX64V3Clmul.Hints.inRange_off0 (n := p.2.length) hi)]
    exact (hpa p hp).1 i hi
end

end ProverX64V3Clmul.Execute.SegWalk
