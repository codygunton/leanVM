module

public import ProverAsm.Commit.X64.Keep.FirstCall
import ProverAsm.Heavy

/-!
# The job's bytes apart at `transform`'s first call

`first_readJ_off`: at `transform`'s entry for the first window (`FirstCall`), every byte of the Merkle sink's job with
the read bytes (`readJ`) is off the runtime's state (`OffRt`: its memory, its GOT slots, the workers' scratches), off
`transform`'s stack and off the window's buffer; and the read bytes are none the claims write.

The builder's bytes come from Keep's `J` at the call (`first_state`, by `jFrame`). The read bytes come from the start
(`read_start`): the environment word is a frame slot, `CommitPre` places the round constants, and `ReadStart` the
others. `ReadStart` does not say that its bytes are apart from the runtime's GOT slots: `ReadGot` asks this, of
addresses only.

- `2 ≤ T`: `CommitPre` places the GOT slot of `__errno_location` (`errno_start`). `ReadStart.many` and `ReadGot.many`
  ask nothing of it.
- `T = 1`: `CommitPre` does not speak of it. `ReadStart.one` and `ReadGot.one` name what is asked. The pool's threads
  then write no memory (`PoolMem`, `LateMem`), so that part of `OffStart` holds.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-! ## The premises, by the number of threads -/

section
variable [Kraken.Labels] {S : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {m0 : MachineData}

/-- **What `CommitPre` does not say of the read bytes and the runtime's GOT slots** (`GotApart`: those of
`runtimeSyms`): `absorb`'s tables but the round constants and the `call_mut` slot are apart from them, and, with fewer
than two threads, so is the GOT slot of `__errno_location`, which `runtimeSyms` does not list. It speaks of addresses
only. -/
structure ReadGot (T : Nat) : Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel → GotApart (Kraken.label! t.1).toBitVec t.2.length
  slot : GotApart claimOnceSlot.1 8
  errno : T < 2 → GotApart (gotAddr "__errno_location") 8

/-- The tables' and the `call_mut` slot's part of `ReadStart`. -/
def TabStart (S : Nat) (σ0 : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m0 : MachineData) : Prop :=
  (∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel → ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length
    q →
    (m0.dmem.get? q).isSome ∧ OffStart S σ0 T pool wp sc m0 q) ∧
  ∀ q, InRange claimOnceSlot.1 8 q → OffStart S σ0 T pool wp sc m0 q

/-- The tables' and the `call_mut` slot's part of `ReadGot`. -/
def TabGot : Prop :=
  (∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel → GotApart (Kraken.label! t.1).toBitVec t.2.length) ∧
    GotApart claimOnceSlot.1 8

/-- **From two threads on** `ReadStart` asks nothing of the GOT slot of `__errno_location`. -/
theorem ReadStart.many (hT : 2 ≤ T) (h : TabStart S σ0 T pool wp sc m0) : ReadStart S σ0 T pool wp sc m0 :=
  ⟨h.1, h.2, fun h1 => absurd hT (Nat.not_le.mpr h1)⟩

theorem ReadGot.many (hT : 2 ≤ T) (h : TabGot) : ReadGot T :=
  ⟨h.1, h.2, fun h1 => absurd hT (Nat.not_le.mpr h1)⟩

/-- **With one thread** `ReadStart` asks that this slot is data memory, off the stack, the runtime, the one scratch and
the frame. No thread of the pool writes memory then. -/
theorem ReadStart.one (h : TabStart S σ0 1 pool wp sc m0)
    (he : ∀ q, InRange (gotAddr "__errno_location") 8 q → (m0.dmem.get? q).isSome ∧ ¬ scratch m0 S q ∧ ¬ σ0.own q ∧
      ¬ InRegions (sc.regions 1) q ∧ ¬ Fragment.InFrag m0 2888 q) : ReadStart S σ0 1 pool wp sc m0 :=
  ⟨h.1, h.2, fun _ q hq => let ⟨h1, h2, h3, h4, h5⟩ := he q hq
    ⟨h1, h2, h3, h4, fun hp => absurd (hp.elim (·.1) (·.1)) (by decide), h5⟩⟩

theorem ReadGot.one (h : TabGot) (he : GotApart (gotAddr "__errno_location") 8) : ReadGot 1 :=
  ⟨h.1, h.2, fun _ => he⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-! ## The read bytes at the start -/

/-- **Where each read byte is at the start**: protected (`Prot`), off the stack below RSP and apart from the runtime's
GOT slots. -/
theorem read_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) {q : BitVec 64} (hq : q ∈ readAddrs m0) :
    Prot σ0 T sc m0 q ∧ ¬ scratch m0 S q ∧ GotApart q 1 := by
  have hF := h.2.2.1
  have hsub := Fragment.sub_toNat h.2.2.2.1.1.1
  have hl := (rspOf m0).isLt
  have hS0 := h.2.2.2.1.1.1
  have one : ∀ {a : BitVec 64} {n : Nat} {q : BitVec 64}, GotApart a n → InRange a n q → GotApart q 1 :=
    fun hg hin => GotApart.sub hg fun x hx => by rw [eq_of_inRange_one hx]; exact hin
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi := List.mem_range.mp hi
  have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := Runtime.inRange_add hi
  obtain ⟨-, -, -, -, -, -, -, -, hvt0, hrc, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := id h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    by_cases hl' : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl'
      have hi8 : i < 192 := rcBytes_length ▸ hi
      have hm : Mapped m0.dmem ProverAsm.Statement.TranscriptTier.rcAddr 192 := rcBytes_length ▸ mapped_of_bytes hrc
      have hrs : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ rsK m0 msg :=
        List.mem_append_right _ List.mem_cons_self
      have hin : InRange ProverAsm.Statement.TranscriptTier.rcAddr 192
          (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) := Runtime.inRange_add hi8
      obtain ⟨⟨hnw, hap⟩, -, hgot⟩ := hreg _ hrs
      refine ⟨prot_rs h hrs hm hin, fun hs => ?_, one hgot hin⟩
      have hs : InRange (rspOf m0 - BitVec.ofNat 64 S) S
        (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) := hs
      have hnw : NoWrap ProverAsm.Statement.TranscriptTier.rcAddr 192 := hnw
      have hap : Apart ProverAsm.Statement.TranscriptTier.rcAddr 192 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := hap
      rw [inRange_iff (by rw [hsub]; omega)] at hs
      rw [inRange_iff hnw] at hin
      unfold Apart at hap
      omega
    · obtain ⟨hm, ho⟩ := hR.tab t ht hl' _ hin
      exact ⟨⟨ho.2.1, hm, ho.2.2.1⟩, ho.1, one (hG.tab t ht hl') hin⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have ho := hR.slot _ hin
      exact ⟨⟨ho.2.1, hvt0.1.1 i hi, ho.2.2.1⟩, ho.1, one hG.slot hin⟩
    · -- the environment word: a frame slot, above the stack
      have hfr := hF.inFrag_slot (o := 296) (n := 8) (by decide) hin
      refine ⟨prot_frame h hS hfr, fun hs => ?_, one hF.gotApart hfr⟩
      have hs : InRange (rspOf m0 - BitVec.ofNat 64 S) S (frameAt m0 296 + BitVec.ofNat 64 i) := hs
      have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
      have e : (frameAt m0 296).toNat = (rspOf m0).toNat + 296 := toNat_add_ofNat _ _ (by omega)
      have hin : InRange (frameAt m0 296) 8 (frameAt m0 296 + BitVec.ofNat 64 i) := hin
      rw [inRange_iff (by rw [hsub]; omega), hsub] at hs
      rw [inRange_iff (by rw [e]; omega), e] at hin
      omega
    · by_cases hT : 2 ≤ T
      · obtain ⟨hm, hs, ho, hg, hsc, -⟩ := errno_start h hT hin
        exact ⟨⟨ho, hm, hsc⟩, fun hx => hs (inRange_mono hx (Nat.le_add_right _ _)), hg⟩
      · obtain ⟨hm, ho⟩ := hR.errno (by omega) _ hin
        exact ⟨⟨ho.2.1, hm, ho.2.2.1⟩, ho.1, one (hG.errno (by omega)) hin⟩

/-! ## The state at the call -/

/-- **Keep's `J` and the runtime at `transform`'s first call**, from the loop's head across the walk: the runtime from
the start a call that dispatches, the window's buffer and the table's handed out along the fragment, and `J` with no
window done (`jFrame`). -/
theorem first_state (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {s : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) :
    ∃ σ lines buf b ev tb, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data ∧
      FreshK σ0 σ m0 (buf, 8 * winWords m0 b) s.data ∧
      (∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r s.data) ∧
      JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin (otherBlocks m0 (buf, 8 * winWords m0 b) ev
        tb) 0 σ
        lines s.data := by
  obtain ⟨⟨σp, dp, hps⟩, -, -, -, g, st, hA, -, hm⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, σ, lines, ev, tb, hrt, hnl, hfb, -, -, h0J, hJ⟩ := hA.p
  have hF := h.2.2.1
  have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs st.data
  obtain ⟨-, -, hwr⟩ := wL_ok
  have hk := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hwr
  have hW : ∀ a, InLim (cL.envAt k g st.data) limL a → SlotW m0 a := fun a ha =>
    slotW_of_inLim hF.1 hF.2.1 h0 (by decide) ha
  rw [h0J] at hJ
  exact ⟨σ, lines, g 42, (g 38).toNat, ev, tb, dispatchRt_walk h hS hrt hk hs1 hW, hfb.keep hfb.1 hk,
    fun r hr hn => (hnl.2 r hr hn).1.keep (hnl.2 r hr hn).1.1 hk,
    jFrame (keepModel_frame hps) _ _ _ _ _ _ hJ hk (hs1.mono fun a ha => ⟨prot_frame h hS (slotW_frag h (hW a ha)),
      (lim_frame h h0 (o := 1344) (n := 328) (by decide) (by decide) ha).2⟩)⟩

/-! ## The job's bytes -/

/-- A byte of the job with the read bytes is a builder's byte (`keepJ`) or a read byte. -/
theorem readJ_cases {q : BitVec 64} (hq : readJ m0 lanes pin q) : keepJ m0 lanes pin q ∨ q ∈ readAddrs m0 := by
  rcases hq with (h | h | h | h | ⟨t, ht, h⟩) | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr (.inl h)))
  · exact .inl (.inl (.inr (.inr (.inl h))))
  · exact .inl (.inl (.inr (.inr (.inr (.inl h)))))
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp ht
    rw [eq_of_inRange_one h]
    exact .inr (List.mem_dedup.mp hq')
  · exact .inl (.inr h)

/-- **The job's bytes at `transform`'s first call**, the runtime at the `σ` and the scratches' `lines` that Keep's `J`
carries, for `Sr + 8 ≤ S` bytes of `transform`'s stack: each is off the runtime's state (`OffRt`), off that stack and
its return address, and off the window's buffer. The read bytes are none the claims write (`HdrW`, `InBuilder`). -/
theorem first_readJ_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) {s : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) :
    (∃ σ lines, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data ∧ ∀ q, readJ m0 lanes pin q →
      OffRt σ T sc.tbs sc.off lines q ∧ ¬ scratchRet s.data Sr q ∧ ¬ InRange pin.buf (8 * winWords m0 pin.b) q) ∧
    ∀ q ∈ readAddrs m0, ¬ HdrW (frameAt m0 1344) q ∧
      ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q := by
  have hS : 8 ≤ S := by omega
  refine ⟨?_, fun q hq => (inv_read (first_inv h hS hR hs 0) hq).2.1⟩
  obtain ⟨σ, lines, buf, b, ev, tb, hrt, hfb, hft, hJ⟩ := first_state h hS hs
  obtain ⟨⟨σp, dp, hps⟩, -, hrsp, -⟩ := hs
  obtain ⟨hos, hnwo, ⟨hla, -⟩, st, fp, done, -, -, hO, ⟨x, hRep, hI, rfl, -⟩, -⟩ := hJ
  have hups := ups_of_pin hps
  have hbuf : (buf, 8 * winWords m0 b) = (pin.buf, 8 * winWords m0 pin.b) := (List.cons.inj hos).1
  -- a byte off the window's region of the call is off the buffer
  have win : ∀ q, ¬ InRegions (callRegions m0 msg buf (8 * winWords m0 b) ev tb ++
      { sc with lines := lines }.regions T) q → ¬ InRange pin.buf (8 * winWords m0 pin.b) q := fun q hq hin =>
    hq ⟨(buf, 8 * winWords m0 b), List.mem_append_left _ (by simp [callRegions]), by rw [hbuf]; exact hin⟩
  refine ⟨σ, lines, hrt, fun q hq => ?_⟩
  rcases readJ_cases hq with hq | hq
  · -- the builder's bytes, from `J`
    have slot : InRange (frameAt m0 1344) mbBytes q → OffRt σ T sc.tbs sc.off lines q ∧ ¬ scratchRet s.data Sr q ∧
        ¬ InRange pin.buf (8 * winWords m0 pin.b) q := fun hin =>
      let ⟨h1, h2, h3, _⟩ := slot_byte h hSr hrt hrsp hfb hft hin
      ⟨h2, h1, win q h3⟩
    rcases hq with hq | hq
    · rcases merkleOwn_common hI ⟨_, rfl⟩ hRep.1.numLeaves_eq hRep.1.cut_eq hups.1 hups.2 hq with hin | ⟨r, hr, hin⟩
      · exact slot hin
      · obtain ⟨hrl, -, hrm, hoff, hap⟩ := hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr)
          (pos_of_inRange hin)
        obtain ⟨h1, h2, h3, -⟩ := blk_byte h hSr hrt hrsp hla hnwo hrl hrm hoff hap hin
        exact ⟨h2, h1, win q h3⟩
    · exact slot (hdrW_slot hq)
  · -- the read bytes, from the start
    obtain ⟨hP, hns, hg⟩ := read_start h hS hR hG hq
    refine ⟨offRt_of (hP.not_own hrt) hg (hP.not_scratch hrt), fun hx => hns ?_, fun hin => ?_⟩
    · have hS0 := h.2.2.2.1.1.1
      have hl := (rspOf m0).isLt
      have hsub := Fragment.sub_toNat hS0
      have hb := Fragment.fragBase_toNat (m := m0) (by omega)
      have hsub' : (rspOf s.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
        rw [hrsp, Fragment.sub_toNat (by rw [hb]; omega), hb]
      unfold scratchRet at hx
      unfold scratch
      rw [inRange_iff (by rw [hsub']; omega), hsub'] at hx
      rw [inRange_iff (by rw [hsub]; omega), hsub]
      omega
    · rw [← (Prod.mk.inj hbuf).1, ← (Prod.mk.inj hbuf).2] at hin
      exact hP.not_fresh hfb hin

/-- **From `commit_keeping`'s start to `transform`'s first call with the job's bytes apart**: a stop, or `transform`'s
entry for the first window where the invariant of the job with the read bytes holds and `first_readJ_off`'s separations
do. -/
theorem first_transform_off (hp : NativeRustcX64.Placed code k)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot
      T)
    (hcx : KeepCtx cx T lanes m0 msg) {Sn Sd Sa : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes)
    (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd) (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S) :
    Eventually (step1 Host.exe) (fun s => (∃ pin, FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s ∧
        (∀ a, (readJob cx σ0 T sc lanes m0 msg pin a).Inv s.data.dmem) ∧
        ∃ σ lines, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data ∧ ∀ q, readJ m0 lanes pin q →
          OffRt σ T sc.tbs sc.off lines q ∧ ¬ scratchRet s.data Sr q ∧
            ¬ InRange pin.buf (8 * winWords m0 pin.b) q) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ :=
  (first_transform_inv hp h hR hcx hSn hnew hSd hstd hSa hmal).mono fun _ =>
    Or.imp_left fun ⟨pin, hs, hI⟩ => ⟨pin, hs, hI, (first_readJ_off h hSr hR hG hs).1⟩

end

end

#guard_axioms read_start
#guard_axioms first_state
#guard_axioms first_readJ_off
#guard_axioms first_transform_off

end ProverAsm.Commit.X64.Keep
