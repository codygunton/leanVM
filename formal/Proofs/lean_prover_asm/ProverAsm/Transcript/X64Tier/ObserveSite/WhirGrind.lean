module

public import ProverAsm.Transcript.X64Tier.ObserveSite.GrindPre
public import ProverAsm.Transcript.X64Tier.ObserveSite.WhirGrindCuts
public import ProverAsm.Transcript.X64Tier.ObserveSite.WhirSpec
public import ProverAsm.Runtime.X64.ReserveStop.Handoff
public import ProverAsm.Runtime.X64.ReserveStop.Caller
import ProverAsm.Heavy

/-!
# `add_scalar` and `grind` in `whir::recursive_prover_with_prepared_basis` (3193 to 3210)

`grind_step`: from the state that the inlined `add_scalar` leaves (`SitePost`, 3208), the call of `grind` (3209) meets
`GrindPre` and returns at 3210 as `GrindPost`, or stops in the allocator.

**`site_grind_spec`**: the whole piece, from 3193. The body owes `SitePre` and `GrindReady`, both at 3193.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Whir.AddScalarSite
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Contract.GrindSite
open ProverAsm.Statement.Commit.X64 (frameAt Scratches)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)
open ProverAsm.Runtime.X64.ReserveStop

public section

theorem whir_limG : LimOk whirSite limG := by
  unfold LimOk
  decide

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem saved_keep : ∀ q ∈ savedG, q.1 ∈ whirSite.keep := by simp [savedG, whirSite]

theorem saved_ghost {env : Env} {m : MachineData} {x : E} {ps : BitVec 64}
    (hv : ∀ j, (Sym.var j).eval env = ghosts m x ps j) : ∀ q ∈ savedG, q.2.eval env = reg m q.1 := by
  intro q hq
  simp only [savedG, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hv _

/-- **The state at 3210**: some state `d` at the call of `grind` met `GrindPre` with the scalar observed and appended,
the runtime at `σ'` and the proof's header `pv`, and `grind` returned from it as `GrindPost`. `d` is the state after
`add_scalar` but for the return slot. -/
def GrindBack (rt : Runtime) (S S' : Nat) (tb cell : BitVec 64) (σ : RtState) (T : Nat) (p wp : BitVec 64)
    (sc : Scratches) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (x : E)
    (ps : BitVec 64) (m m' : MachineData) : Prop :=
  ∃ (m1 d : MachineData) (σ' : RtState) (pv : VecHdr),
    SitePost whirSite rt S σ sponge proof openings h x ps m m1 σ' pv ∧
    (∀ i < 8, m1.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i)) ∧
    (∀ r ∈ whirSite.keep, reg d r = reg m r) ∧
    SameOutside m1.dmem d.dmem (InRange (Fragment.fragBase m) 8) ∧ Kept m1.dmem d.dmem ∧
    reg d .rdi = ps ∧ rspOf d = Fragment.fragBase m ∧
    GrindPre rt S' tb cell σ' T p wp sc (observed sponge x) (proof ++ x.toBytes) openings { h with proof := pv } d ∧
    rspOf m' = rspOf m ∧
    GrindPost rt S' tb cell σ' T p wp sc (observed sponge x) (proof ++ x.toBytes) openings { h with proof := pv } d m'

end

section
variable [Host]

open ProverAsm.Runtime.X64.ReserveStop
open ProverAsm.Statement.RawVec (ReservePreFor)
open ProverAsm.Transcript.X64Tier

/-- The state at 3210: `GrindBack`. -/
@[expose] def GrindFin (k : Nat) (rt : Runtime) (S S' : Nat) (tb cell : BitVec 64) (σ : RtState) (T : Nat) (p wp : BitVec 64)
    (sc : Scratches) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (x : E)
    (ps : BitVec 64) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 3210) ∧ GrindBack rt S S' tb cell σ T p wp sc sponge proof openings h x ps m st.data

end

section
variable [Host] {k : Nat} {rt : Runtime} {S S' : Nat} {tb cell : BitVec 64} {off : Nat} {σ : RtState} {T : Nat}
  {p wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {openings : List (List UInt8)}
  {h : PsHeap} {x : E} {ps : BitVec 64} {m : MachineData}

/-- **`grind` at its call**, its contract with the stops told apart (`CalleeStop`): the run reaches 3210 with `GrindBack`,
or the entry of `grind`'s reserve (`AR`) with the arms of `reserve_stop`, the block arm ending at 3210 with `GrindBack`. -/
theorem grind_step {kr kf kg : Nat} {AR : MachineState → Prop}
    (hAR : ∀ s : MachineState, s.pc = Host.addrOf kr → retOf s.data = Host.addrOf (kg + 499) →
      reg s.data .rdx = 24#64 → AR s) (hp : Placed code k)
    (hG : ∀ σ T p wp (sc : Scratches) sponge proof openings h, sc.tbs 0 = tb → sc.off = off →
      CalleeStop (GrindPre rt S' tb cell σ T p wp sc sponge proof openings h)
        (GrindPost rt S' tb cell σ T p wp sc sponge proof openings h) kr kf (kg + 499) (fun _ => False)
        (Kraken.Labels.label! grindSym))
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hS : 8 ≤ S) (hSS : S ≤ grindStack S' + 8) (h1 : SitePre rt S σ sponge proof openings h x ps m)
    (hg : GrindReady rt S' tb cell σ T p wp sc sponge proof openings h ps whirSite.frame m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3208)) {σ' : RtState} {pv : VecHdr}
    (hq : SitePost whirSite rt S σ sponge proof openings h x ps m st.data σ' pv)
    (h2 : ∀ i < 8, st.data.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i)) :
    Eventually (step1 Host.exe) (HandoffN kr kf AR
      (GrindFin k rt S S' tb cell σ T p wp sc sponge proof openings h x ps m) 1) st := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  have hF : whirSite.frame = 7832 := rfl
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  obtain ⟨⟨mc, hmem, hrspc, hrdic, hpre⟩, hfr⟩ := hg
  have hold : ∀ b ∈ h.proof.block 1, b ∈ h.blocks := fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)
  -- the frame, with the return slot, stays data memory
  have hsome : ∀ i < 7840, (st.data.dmem.get? (Fragment.fragBase m + BitVec.ofNat 64 i)).isSome := fun i hi => by
    refine hq.kept _ ?_ (h1.frame_some hS i (by omega))
    have hN : (Fragment.fragBase m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 8 + i := by
      rw [toNat_add_ofNat _ _ (by omega), hfb]
    have hin : InRange (rspOf m - BitVec.ofNat 64 S) (S + whirSite.frame) (Fragment.fragBase m + BitVec.ofNat 64 i) :=
      h1.stk.mpr (by omega)
    rintro (ho | ⟨b, hb, hb'⟩)
    · by_cases h8 : 8 ≤ i
      · refine h1.own _ ⟨(rspOf m, whirSite.frame), by simp, ?_⟩ ho
        show InRange (rspOf m) whirSite.frame _
        rw [inRange_iff n2]
        omega
      · refine h1.rtPre.2.2.2.1 _ ?_ ho
        unfold scratchRet
        rw [inRange_iff (by rw [n3]; omega), n3]
        omega
    · exact apart_not (a4 b (hold b hb)) w1 (w5 b (hold b hb)) hin hb'
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m x ps := ⟨_, rfl⟩
  have hreg : (cG.envAt k g st.data).regions = [(Fragment.fragBase m, 7840)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cG.envAt k g st.data) = ghosts m x ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cG.envAt k g st.data).regions[0]? = some (Fragment.fragBase m, 7840) := by rw [hreg]; rfl
  have hb0 : (cG.envAt k g st.data).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hwfE : (cG.envAt k g st.data).WFRo := by
    refine ⟨fun r b m' hr' => ?_, fun r b m' hr' => ?_, fun r r' b b' m' m'' _ hne hr' hr'' => ?_⟩ <;>
      rw [hreg] at hr'
    · match r, hr' with
      | 0, hr' => cases hr'; omega
    · match r, hr' with
      | 0, hr' => cases hr'; exact fun i hi => hsome i hi
    · rw [hreg] at hr''
      match r, r', hr', hr'' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hmatch : Match (cG.envAt k g st.data) cG.S st.data := by
    refine Cut2.match_of (fun q hq' => ?_) (fun w hw' i hi => ?_) (fun q hq => by simp [cG] at hq)
      (fun q hq => by simp [cG] at hq) (fun q hq => by simp [cG] at hq) (fun q hq => by simp [cG] at hq)
    · rcases List.mem_cons.mp hq' with rfl | hq'
      swap
      · exact (hq.regs _ (saved_keep q hq')).trans ((saved_ghost hv q hq').symm)
      show rspOf st.data = (cG.envAt k g st.data).base 0 + BitVec.ofInt 64 8
      rw [hb0, hq.rsp]
      exact (BitVec.sub_add_cancel _ _).symm
    · obtain rfl := List.mem_singleton.mp hw'
      have hi : i < 8 := hi
      have hN := h1.slotN (o := 7824 + i) (by omega)
      have hin : InRange (rspOf m - BitVec.ofNat 64 S) (S + whirSite.frame) (frameAt m (7824 + i)) :=
        h1.stk.mpr (by omega)
      have hf : InRange (rspOf m) whirSite.frame (frameAt m (7824 + i)) := by
        rw [inRange_iff n2]
        omega
      have hsame := hq.same (frameAt m (7824 + i)) (by
        rintro (ha | ha | ha | ⟨w, hw, ha⟩ | ha | ⟨b, hb, ha⟩)
        · exact h1.own _ ⟨(rspOf m, whirSite.frame), by simp, hf⟩ ha
        · have := h1.frame (7824 + i) (by omega)
          exact not_none_of_some this ha
        · unfold scratch at ha
          rw [inRange_iff (by rw [n3]; omega), n3] at ha
          omega
        · have hw1 := (by decide : ∀ w ∈ whirSite.writes, w.1 + w.2 ≤ whirSite.psSlot) w hw
          have hP : whirSite.psSlot = 7824 := rfl
          have hwN := h1.slotN (o := w.1) (by omega)
          rw [inRange_iff (by rw [hwN]; omega), hwN] at ha
          omega
        · exact apart_not a3 w1 w4 hin ha
        · exact apart_not (a4 b (hold b hb)) w1 (w5 b (hold b hb)) hin ha)
      show st.data.dmem.get? ((cG.envAt k g st.data).base 0 + BitVec.ofNat 64 (7832 + i)) = _
      rw [hb0, Init.frag_at m (by omega), show 7832 + i - 8 = 7824 + i by omega, hsame]
      have h3 := slot_byte h1.argPs hi
      rw [show whirSite.psSlot = 7824 from rfl, Init.frag_at m (by omega),
        show 7824 + 8 + i - 8 = 7824 + i by omega] at h3
      exact h3.trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm)
  refine walk_then hp wG hwfE ⟨rfl, trivial⟩ hpc hmatch ⟨fun st1 ⟨hm, hsv, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4⟩ := wG_ok
  have hwalk : SameOutside st.data.dmem st1.data.dmem (InRange (Fragment.fragBase m) 8) :=
    (hm.sameOutside_within hwfE l1).mono fun a ⟨q, hq, b, sz, hb, h3, h4⟩ => by
      obtain rfl := List.mem_singleton.mp hq
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      simp only at h3 h4
      rw [inRange_iff (by omega)]
      omega
  have hkept : Kept st.data.dmem st1.data.dmem := hm.kept_ro hwfE
  have hrdi1 : reg st1.data .rdi = ps := (hm.regs _ _ l2).trans (hv 19)
  have hrsp1 : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ l3).trans ?_
    show (cG.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  -- the return slot
  have hslot : ∀ a, InRange (Fragment.fragBase m) 8 a → (rspOf m).toNat ≤ a.toNat + S ∧ a.toNat < (rspOf m).toNat :=
    fun a ha => by
      rw [inRange_iff (by omega)] at ha
      omega
  have hslotO : ∀ a, InRange (Fragment.fragBase m) 8 a → ¬ σ'.own a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8,
      gotAddr l + BitVec.ofNat 64 i ≠ a) ∧ InRange (rspOf m - BitVec.ofNat 64 S) (S + whirSite.frame) a := by
    intro a ha
    have hN := hslot a ha
    have hin : InRange (rspOf m - BitVec.ofNat 64 S) (S + whirSite.frame) a := h1.stk.mpr (by omega)
    have hs : scratchRet m S a := by
      unfold scratchRet
      rw [inRange_iff (by rw [n3]; omega), n3]
      omega
    refine ⟨fun ho => ?_, fun l hl i hi he => h1.rtPre.2.2.2.2.2 l hl i hi (he ▸ hs), hin⟩
    rcases hq.own a ho with ho | ho | ⟨b, hb, hb'⟩
    · exact h1.rtPre.2.2.2.1 a hs ho
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
      exact not_none_of_some (h1.frame_some hS i (by omega)) ho
    · exact apart_not (a4 b (hold b hb)) w1 (w5 b (hold b hb)) hin hb'
  -- the return slot is in no block of the `ProverState`
  have hslotB : ∀ a, InRange (Fragment.fragBase m) 8 a →
      ¬ InRegions ({ h with proof := pv } : PsHeap).blocks a := fun a ha ⟨b, hb, hb'⟩ => by
    have hin := (hslotO a ha).2.2
    have hin' : b ∈ h.blocks → False := fun hb => apart_not (a4 b hb) w1 (w5 b hb) hin hb'
    simp only [PsHeap.blocks, List.mem_append] at hb hin'
    rcases hb with (hb | hb) | hb
    · rcases hq.block with he | he
      · exact hin' (.inl (.inl (he ▸ hb)))
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hb'
        have hN := hslot _ ha
        rcases he b hb i hi with ho | ho | ⟨b', hb1, hb2⟩
        · refine h1.rtPre.2.2.2.1 _ ?_ ho
          unfold scratchRet
          rw [inRange_iff (by rw [n3]; omega), n3]
          omega
        · obtain ⟨j, hj, he'⟩ := ProverAsm.Commit.X64.InRange.exists ha
          rw [he'] at ho
          exact not_none_of_some (h1.frame_some hS j (by omega)) ho
        · exact apart_not (a4 b' (hold b' hb1)) w1 (w5 b' (hold b' hb1)) hin hb2
    · exact hin' (.inl (.inr hb))
    · exact hin' (.inr hb)
  have hpsS : ProverStateAt σ' st1.data.dmem ps (observed sponge x) (proof ++ x.toBytes) openings
      { h with proof := pv } :=
    ProverStateAt.keep_rt hq.psAt hwalk (fun a ha => ⟨apart_not a3 w1 w4 (hslotO a ha).2.2, hslotB a ha⟩)
      (blocks_live hq.psAt)
  have hstep : TrStep rt (fun a => scratch m S a ∨ (∃ w ∈ whirSite.writes, InRange (frameAt m w.1) w.2 a) ∨
      InRange (Fragment.fragBase m) 8 a) ps h σ m.dmem σ' pv st1.data.dmem :=
    ⟨rt.inv_frame σ' _ _ hq.inv fun a ha => hwalk a fun hc => (hslotO a hc).1 ha,
      LibcWitness.LiveApart.kept hq.liveApart hkept,
      LibcWitness.GotSlots.frame hq.got fun l hl i hi => hwalk _ fun hc => (hslotO _ hc).2.1 l hl i hi rfl,
      hq.threads, hq.own, hq.live, hq.block, fun a h2 h3 => hkept a (hq.kept a h2 h3),
      (hq.same.trans hwalk).mono fun a ha => by
        rcases ha with (ha | ha | ha | ha | ha | ha) | ha
        · exact .inl ha
        · exact .inr (.inl ha)
        · exact .inr (.inr (.inl (.inl ha)))
        · exact .inr (.inr (.inl (.inr (.inl ha))))
        · exact .inr (.inr (.inr (.inl ha)))
        · exact .inr (.inr (.inr (.inr ha)))
        · exact .inr (.inr (.inl (.inr (.inr ha))))⟩
  have hstk := hpre.1.2.2.1.1
  have hcN : (rspOf mc).toNat = (rspOf m).toNat - 8 := by rw [hrspc]; exact hfb
  have hpre2 : GrindPre rt S' tb cell σ' T p wp sc (observed sponge x) (proof ++ x.toBytes) openings
      { h with proof := pv } st1.data := by
    refine grindPre_step (F := InRange (rspOf m) whirSite.frame) htb hpre (by rw [hrdic, hmem]; exact hstep)
      (fun a ha => ?_) (by rw [hmem]; exact hfr) (by rw [hrdic]; exact hpsS)
      ((AddRoot.observed_ground _ _).trans h1.ground) (hm.df.trans hq.df) (hrsp1.trans hrspc.symm)
      (hrdi1.trans hrdic.symm)
    have hin : (rspOf m).toNat ≤ a.toNat + S → a.toNat < (rspOf m).toNat → scratchRet mc (grindStack S') a :=
      fun h3 h4 => by
        have h5 := hstk.1
        have h6 := Fragment.sub_toNat h5
        unfold scratchRet
        rw [inRange_iff (by rw [h6]; omega), h6]
        omega
    rcases ha with ha | ⟨w, hw, ha⟩ | ha
    · unfold scratch at ha
      rw [inRange_iff (by rw [n3]; omega), n3] at ha
      exact .inl (hin (by omega) (by omega))
    · have hw1 := (by decide : ∀ w ∈ whirSite.writes, w.1 + w.2 ≤ whirSite.psSlot) w hw
      have hP : whirSite.psSlot = 7824 := rfl
      have hwN := h1.slotN (o := w.1) (by omega)
      rw [inRange_iff (by rw [hwN]; omega), hwN] at ha
      refine .inr ?_
      rw [inRange_iff n2]
      omega
    · exact .inl (hin (hslot a ha).1 (hslot a ha).2)
  have kF : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 3210) → rspOf st2.data = rspOf st1.data + 8#64 →
      GrindPost rt S' tb cell σ' T p wp sc (observed sponge x) (proof ++ x.toBytes) openings
        { h with proof := pv } st1.data st2.data →
      GrindFin k rt S S' tb cell σ T p wp sc sponge proof openings h x ps m st2 := by
    intro st2 hpc2 hsp2 hq2
    refine ⟨hpc2, st.data, st1.data, σ', pv, hq, h2, ?_, hwalk, hkept, hrdi1, hrsp1, hpre2, ?_, hq2⟩
    · intro r hr
      obtain ⟨v, hrv⟩ : ∃ v, (r, v) ∈ savedG := by
        have : ∀ r ∈ whirSite.keep, ∃ q ∈ savedG, q.1 = r := by simp [savedG, whirSite]
        obtain ⟨q, hq, rfl⟩ := this r hr
        exact ⟨q.2, hq⟩
      exact (hm.regs _ _ (l4 _ hrv)).trans (saved_ghost hv _ hrv)
    · rw [hsp2, hrsp1]
      exact BitVec.sub_add_cancel _ _
  refine call_leafW (Stp := fun m' st' => ReserveAtK kr kf (kg + 499)
      (RetOf (GrindPost rt S' tb cell σ' T p wp sc (observed sponge x) (proof ++ x.toBytes) openings
        { h with proof := pv }) m') st') hpc1
    (fun m' hm' => ?_) hpre2
    (fun st2 hpc2 hsp2 hq2 => .done _ (HandoffN.of_q (kF st2 hpc2 hsp2 hq2) 1))
    (fun st2 hs => .done _ (ReserveAtK.toHandoff hAR hs
      (fun r hr => .done _ (kF r (hr.1.trans hpc1.2) hr.2.1 hr.2.2))))
  exact (hG σ' T p wp sc (observed sponge x) (proof ++ x.toBytes) openings { h with proof := pv } htb hoff m'
    hm').mono fun _ hh => hh.elim Or.inl fun hh => hh.elim Or.inr False.elim

/-- **The inlined `add_scalar` and `grind`**, from 3193 to 3210, each stop on the path of its reserve call: the run
reaches 3210 with `GrindBack`, or the entry of `send`'s reserve (`AR`, return address `ks + 28`) or of `grind`'s (return
address `kg + 499`), with the arms of `reserve_stop`, the block arm going on in the same way through the call still to
come (`HandoffN … 2`). What the body owes at 3193 is `SitePre` and `GrindReady`. -/
theorem site_stop {ks kg kr kf : Nat} {AR : MachineState → Prop}
    (hARs : ∀ s : MachineState, s.pc = Host.addrOf kr → retOf s.data = Host.addrOf (ks + 28) →
      reg s.data .rdx = 24#64 → AR s)
    (hARg : ∀ s : MachineState, s.pc = Host.addrOf kr → retOf s.data = Host.addrOf (kg + 499) →
      reg s.data .rdx = 24#64 → AR s) (hp : Placed code k)
    (hO : ObserveSpec)
    (hSe : ∀ σ sponge proof openings h bs, CalleeStop (SendPre rt (S - 8) σ sponge proof openings h bs)
      (SendPost rt (S - 8) σ sponge proof openings h bs) kr kf (ks + 28) (fun _ => False)
      (Kraken.Labels.label! sendLabel))
    (hG : ∀ σ T p wp (sc : Scratches) sponge proof openings h, sc.tbs 0 = tb → sc.off = off →
      CalleeStop (GrindPre rt S' tb cell σ T p wp sc sponge proof openings h)
        (GrindPost rt S' tb cell σ T p wp sc sponge proof openings h) kr kf (kg + 499) (fun _ => False)
        (Kraken.Labels.label! grindSym))
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (hSo : observeStack + 16 ≤ S) (hSS : S ≤ grindStack S' + 8)
    (h1 : SitePre rt S σ sponge proof openings h x ps m)
    (hg : GrindReady rt S' tb cell σ T p wp sc sponge proof openings h ps whirSite.frame m) :
    Eventually (step1 Host.exe) (HandoffN kr kf AR
      (GrindFin k rt S S' tb cell σ T p wp sc sponge proof openings h x ps m) 2)
      ⟨m, Host.addrOf (k + 3193)⟩ :=
  (site_spec hp hO hSe hSo h1).bind fun st h2 => by
    rcases h2 with ⟨hpc, ⟨σ', pv, hq⟩, h3⟩ | hs
    · exact (grind_step hARg hp hG htb hoff (by omega) hSS h1 hg hpc hq h3).mono fun _ h => HandoffN.succ _ _ h
    · refine .done _ (ReserveAtK.toHandoff hARs hs (fun r hr => ?_))
      obtain ⟨hpc, ⟨σ', pv, hq⟩, h3⟩ := hr
      exact grind_step hARg hp hG htb hoff (by omega) hSS h1 hg hpc hq h3

/-- **`site_stop` at the target's reserve-entry predicate**: `AtWhirReserve kr ks ka kg true` (the reserve called from
`send`, return address `ks + 28`, or from `grind`, `kg + 499`). -/
theorem site_stop_at {ks ka kg kr kf : Nat} (hp : Placed code k) (hO : ObserveSpec)
    (hSe : ∀ σ sponge proof openings h bs, CalleeStop (SendPre rt (S - 8) σ sponge proof openings h bs)
      (SendPost rt (S - 8) σ sponge proof openings h bs) kr kf (ks + 28) (fun _ => False)
      (Kraken.Labels.label! sendLabel))
    (hG : ∀ σ T p wp (sc : Scratches) sponge proof openings h, sc.tbs 0 = tb → sc.off = off →
      CalleeStop (GrindPre rt S' tb cell σ T p wp sc sponge proof openings h)
        (GrindPost rt S' tb cell σ T p wp sc sponge proof openings h) kr kf (kg + 499) (fun _ => False)
        (Kraken.Labels.label! grindSym))
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (hSo : observeStack + 16 ≤ S) (hSS : S ≤ grindStack S' + 8)
    (h1 : SitePre rt S σ sponge proof openings h x ps m)
    (hg : GrindReady rt S' tb cell σ T p wp sc sponge proof openings h ps whirSite.frame m) :
    Eventually (step1 Host.exe) (HandoffN kr kf (AtWhirReserve kr ks ka kg true)
      (GrindFin k rt S S' tb cell σ T p wp sc sponge proof openings h x ps m) 2)
      ⟨m, Host.addrOf (k + 3193)⟩ :=
  site_stop (fun _ a b c => ⟨a, c, .inr b⟩) (fun _ a b c => ⟨a, c, .inl b⟩) hp hO hSe hG htb hoff hSo hSS h1 hg


/-! ## The line's forms, the stops as `AtStop` -/

/-- **`grind` at its call.** -/
theorem grind_step_atStop (hp : Placed code k) (hG : GrindSpec rt S' tb cell off) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hS : 8 ≤ S) (hSS : S ≤ grindStack S' + 8) (h1 : SitePre rt S σ sponge proof openings h x ps m)
    (hg : GrindReady rt S' tb cell σ T p wp sc sponge proof openings h ps whirSite.frame m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3208)) {σ' : RtState} {pv : VecHdr}
    (hq : SitePost whirSite rt S σ sponge proof openings h x ps m st.data σ' pv)
    (h2 : ∀ i < 8, st.data.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3210) ∧
      GrindBack rt S S' tb cell σ T p wp sc sponge proof openings h x ps m st.data) ∨ AtStop st) st := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  have hF : whirSite.frame = 7832 := rfl
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  obtain ⟨⟨mc, hmem, hrspc, hrdic, hpre⟩, hfr⟩ := hg
  have hold : ∀ b ∈ h.proof.block 1, b ∈ h.blocks := fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)
  -- the frame, with the return slot, stays data memory
  have hsome : ∀ i < 7840, (st.data.dmem.get? (Fragment.fragBase m + BitVec.ofNat 64 i)).isSome := fun i hi => by
    refine hq.kept _ ?_ (h1.frame_some hS i (by omega))
    have hN : (Fragment.fragBase m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 8 + i := by
      rw [toNat_add_ofNat _ _ (by omega), hfb]
    have hin : InRange (rspOf m - BitVec.ofNat 64 S) (S + whirSite.frame) (Fragment.fragBase m + BitVec.ofNat 64 i) :=
      h1.stk.mpr (by omega)
    rintro (ho | ⟨b, hb, hb'⟩)
    · by_cases h8 : 8 ≤ i
      · refine h1.own _ ⟨(rspOf m, whirSite.frame), by simp, ?_⟩ ho
        show InRange (rspOf m) whirSite.frame _
        rw [inRange_iff n2]
        omega
      · refine h1.rtPre.2.2.2.1 _ ?_ ho
        unfold scratchRet
        rw [inRange_iff (by rw [n3]; omega), n3]
        omega
    · exact apart_not (a4 b (hold b hb)) w1 (w5 b (hold b hb)) hin hb'
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m x ps := ⟨_, rfl⟩
  have hreg : (cG.envAt k g st.data).regions = [(Fragment.fragBase m, 7840)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cG.envAt k g st.data) = ghosts m x ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cG.envAt k g st.data).regions[0]? = some (Fragment.fragBase m, 7840) := by rw [hreg]; rfl
  have hb0 : (cG.envAt k g st.data).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hwfE : (cG.envAt k g st.data).WFRo := by
    refine ⟨fun r b m' hr' => ?_, fun r b m' hr' => ?_, fun r r' b b' m' m'' _ hne hr' hr'' => ?_⟩ <;>
      rw [hreg] at hr'
    · match r, hr' with
      | 0, hr' => cases hr'; omega
    · match r, hr' with
      | 0, hr' => cases hr'; exact fun i hi => hsome i hi
    · rw [hreg] at hr''
      match r, r', hr', hr'' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hmatch : Match (cG.envAt k g st.data) cG.S st.data := by
    refine Cut2.match_of (fun q hq' => ?_) (fun w hw' i hi => ?_) (fun q hq => by simp [cG] at hq)
      (fun q hq => by simp [cG] at hq) (fun q hq => by simp [cG] at hq) (fun q hq => by simp [cG] at hq)
    · rcases List.mem_cons.mp hq' with rfl | hq'
      swap
      · exact (hq.regs _ (saved_keep q hq')).trans ((saved_ghost hv q hq').symm)
      show rspOf st.data = (cG.envAt k g st.data).base 0 + BitVec.ofInt 64 8
      rw [hb0, hq.rsp]
      exact (BitVec.sub_add_cancel _ _).symm
    · obtain rfl := List.mem_singleton.mp hw'
      have hi : i < 8 := hi
      have hN := h1.slotN (o := 7824 + i) (by omega)
      have hin : InRange (rspOf m - BitVec.ofNat 64 S) (S + whirSite.frame) (frameAt m (7824 + i)) :=
        h1.stk.mpr (by omega)
      have hf : InRange (rspOf m) whirSite.frame (frameAt m (7824 + i)) := by
        rw [inRange_iff n2]
        omega
      have hsame := hq.same (frameAt m (7824 + i)) (by
        rintro (ha | ha | ha | ⟨w, hw, ha⟩ | ha | ⟨b, hb, ha⟩)
        · exact h1.own _ ⟨(rspOf m, whirSite.frame), by simp, hf⟩ ha
        · have := h1.frame (7824 + i) (by omega)
          exact not_none_of_some this ha
        · unfold scratch at ha
          rw [inRange_iff (by rw [n3]; omega), n3] at ha
          omega
        · have hw1 := (by decide : ∀ w ∈ whirSite.writes, w.1 + w.2 ≤ whirSite.psSlot) w hw
          have hP : whirSite.psSlot = 7824 := rfl
          have hwN := h1.slotN (o := w.1) (by omega)
          rw [inRange_iff (by rw [hwN]; omega), hwN] at ha
          omega
        · exact apart_not a3 w1 w4 hin ha
        · exact apart_not (a4 b (hold b hb)) w1 (w5 b (hold b hb)) hin ha)
      show st.data.dmem.get? ((cG.envAt k g st.data).base 0 + BitVec.ofNat 64 (7832 + i)) = _
      rw [hb0, Init.frag_at m (by omega), show 7832 + i - 8 = 7824 + i by omega, hsame]
      have h3 := slot_byte h1.argPs hi
      rw [show whirSite.psSlot = 7824 from rfl, Init.frag_at m (by omega),
        show 7824 + 8 + i - 8 = 7824 + i by omega] at h3
      exact h3.trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm)
  refine walk_then hp wG hwfE ⟨rfl, trivial⟩ hpc hmatch ⟨fun st1 ⟨hm, hsv, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4⟩ := wG_ok
  have hwalk : SameOutside st.data.dmem st1.data.dmem (InRange (Fragment.fragBase m) 8) :=
    (hm.sameOutside_within hwfE l1).mono fun a ⟨q, hq, b, sz, hb, h3, h4⟩ => by
      obtain rfl := List.mem_singleton.mp hq
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      simp only at h3 h4
      rw [inRange_iff (by omega)]
      omega
  have hkept : Kept st.data.dmem st1.data.dmem := hm.kept_ro hwfE
  have hrdi1 : reg st1.data .rdi = ps := (hm.regs _ _ l2).trans (hv 19)
  have hrsp1 : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ l3).trans ?_
    show (cG.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  -- the return slot
  have hslot : ∀ a, InRange (Fragment.fragBase m) 8 a → (rspOf m).toNat ≤ a.toNat + S ∧ a.toNat < (rspOf m).toNat :=
    fun a ha => by
      rw [inRange_iff (by omega)] at ha
      omega
  have hslotO : ∀ a, InRange (Fragment.fragBase m) 8 a → ¬ σ'.own a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8,
      gotAddr l + BitVec.ofNat 64 i ≠ a) ∧ InRange (rspOf m - BitVec.ofNat 64 S) (S + whirSite.frame) a := by
    intro a ha
    have hN := hslot a ha
    have hin : InRange (rspOf m - BitVec.ofNat 64 S) (S + whirSite.frame) a := h1.stk.mpr (by omega)
    have hs : scratchRet m S a := by
      unfold scratchRet
      rw [inRange_iff (by rw [n3]; omega), n3]
      omega
    refine ⟨fun ho => ?_, fun l hl i hi he => h1.rtPre.2.2.2.2.2 l hl i hi (he ▸ hs), hin⟩
    rcases hq.own a ho with ho | ho | ⟨b, hb, hb'⟩
    · exact h1.rtPre.2.2.2.1 a hs ho
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
      exact not_none_of_some (h1.frame_some hS i (by omega)) ho
    · exact apart_not (a4 b (hold b hb)) w1 (w5 b (hold b hb)) hin hb'
  -- the return slot is in no block of the `ProverState`
  have hslotB : ∀ a, InRange (Fragment.fragBase m) 8 a →
      ¬ InRegions ({ h with proof := pv } : PsHeap).blocks a := fun a ha ⟨b, hb, hb'⟩ => by
    have hin := (hslotO a ha).2.2
    have hin' : b ∈ h.blocks → False := fun hb => apart_not (a4 b hb) w1 (w5 b hb) hin hb'
    simp only [PsHeap.blocks, List.mem_append] at hb hin'
    rcases hb with (hb | hb) | hb
    · rcases hq.block with he | he
      · exact hin' (.inl (.inl (he ▸ hb)))
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hb'
        have hN := hslot _ ha
        rcases he b hb i hi with ho | ho | ⟨b', hb1, hb2⟩
        · refine h1.rtPre.2.2.2.1 _ ?_ ho
          unfold scratchRet
          rw [inRange_iff (by rw [n3]; omega), n3]
          omega
        · obtain ⟨j, hj, he'⟩ := ProverAsm.Commit.X64.InRange.exists ha
          rw [he'] at ho
          exact not_none_of_some (h1.frame_some hS j (by omega)) ho
        · exact apart_not (a4 b' (hold b' hb1)) w1 (w5 b' (hold b' hb1)) hin hb2
    · exact hin' (.inl (.inr hb))
    · exact hin' (.inr hb)
  have hpsS : ProverStateAt σ' st1.data.dmem ps (observed sponge x) (proof ++ x.toBytes) openings
      { h with proof := pv } :=
    ProverStateAt.keep_rt hq.psAt hwalk (fun a ha => ⟨apart_not a3 w1 w4 (hslotO a ha).2.2, hslotB a ha⟩)
      (blocks_live hq.psAt)
  have hstep : TrStep rt (fun a => scratch m S a ∨ (∃ w ∈ whirSite.writes, InRange (frameAt m w.1) w.2 a) ∨
      InRange (Fragment.fragBase m) 8 a) ps h σ m.dmem σ' pv st1.data.dmem :=
    ⟨rt.inv_frame σ' _ _ hq.inv fun a ha => hwalk a fun hc => (hslotO a hc).1 ha,
      LibcWitness.LiveApart.kept hq.liveApart hkept,
      LibcWitness.GotSlots.frame hq.got fun l hl i hi => hwalk _ fun hc => (hslotO _ hc).2.1 l hl i hi rfl,
      hq.threads, hq.own, hq.live, hq.block, fun a h2 h3 => hkept a (hq.kept a h2 h3),
      (hq.same.trans hwalk).mono fun a ha => by
        rcases ha with (ha | ha | ha | ha | ha | ha) | ha
        · exact .inl ha
        · exact .inr (.inl ha)
        · exact .inr (.inr (.inl (.inl ha)))
        · exact .inr (.inr (.inl (.inr (.inl ha))))
        · exact .inr (.inr (.inr (.inl ha)))
        · exact .inr (.inr (.inr (.inr ha)))
        · exact .inr (.inr (.inl (.inr (.inr ha))))⟩
  have hstk := hpre.1.2.2.1.1
  have hcN : (rspOf mc).toNat = (rspOf m).toNat - 8 := by rw [hrspc]; exact hfb
  have hpre2 : GrindPre rt S' tb cell σ' T p wp sc (observed sponge x) (proof ++ x.toBytes) openings
      { h with proof := pv } st1.data := by
    refine grindPre_step (F := InRange (rspOf m) whirSite.frame) htb hpre (by rw [hrdic, hmem]; exact hstep)
      (fun a ha => ?_) (by rw [hmem]; exact hfr) (by rw [hrdic]; exact hpsS)
      ((AddRoot.observed_ground _ _).trans h1.ground) (hm.df.trans hq.df) (hrsp1.trans hrspc.symm)
      (hrdi1.trans hrdic.symm)
    have hin : (rspOf m).toNat ≤ a.toNat + S → a.toNat < (rspOf m).toNat → scratchRet mc (grindStack S') a :=
      fun h3 h4 => by
        have h5 := hstk.1
        have h6 := Fragment.sub_toNat h5
        unfold scratchRet
        rw [inRange_iff (by rw [h6]; omega), h6]
        omega
    rcases ha with ha | ⟨w, hw, ha⟩ | ha
    · unfold scratch at ha
      rw [inRange_iff (by rw [n3]; omega), n3] at ha
      exact .inl (hin (by omega) (by omega))
    · have hw1 := (by decide : ∀ w ∈ whirSite.writes, w.1 + w.2 ≤ whirSite.psSlot) w hw
      have hP : whirSite.psSlot = 7824 := rfl
      have hwN := h1.slotN (o := w.1) (by omega)
      rw [inRange_iff (by rw [hwN]; omega), hwN] at ha
      refine .inr ?_
      rw [inRange_iff n2]
      omega
    · exact .inl (hin (hslot a ha).1 (hslot a ha).2)
  refine call_leafS hpc1 (hG σ' T p wp sc _ _ openings _ htb hoff) hpre2
    (fun st2 hpc2 hsp2 hq2 => .done _ (.inl ⟨hpc2, st.data, st1.data, σ', pv, hq, h2, ?_, hwalk, hkept, hrdi1,
      hrsp1, hpre2, ?_, hq2⟩)) fun st2 hs => .done _ (.inr hs)
  · intro r hr
    obtain ⟨v, hrv⟩ : ∃ v, (r, v) ∈ savedG := by
      have : ∀ r ∈ whirSite.keep, ∃ q ∈ savedG, q.1 = r := by simp [savedG, whirSite]
      obtain ⟨q, hq, rfl⟩ := this r hr
      exact ⟨q.2, hq⟩
    exact (hm.regs _ _ (l4 _ hrv)).trans (saved_ghost hv _ hrv)
  rw [hsp2, hrsp1]
  exact BitVec.sub_add_cancel _ _


/-- **The inlined `add_scalar` and `grind`**, from 3193 to 3210, or a stop in the allocator, given the contracts of
`observe`, `send` and `grind`. What the body owes at 3193 is `SitePre` and `GrindReady`. -/
theorem site_grind_spec (hp : Placed code k) (hO : ObserveSpec) (hSe : SendSpec rt (S - 8))
    (hG : GrindSpec rt S' tb cell off) (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (hSo : observeStack + 16 ≤ S)
    (hSS : S ≤ grindStack S' + 8) (h1 : SitePre rt S σ sponge proof openings h x ps m)
    (hg : GrindReady rt S' tb cell σ T p wp sc sponge proof openings h ps whirSite.frame m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3210) ∧
      GrindBack rt S S' tb cell σ T p wp sc sponge proof openings h x ps m st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 3193)⟩ :=
  (site_spec_atStop hp hO hSe hSo h1).bind fun st h2 => by
    rcases h2 with ⟨hpc, ⟨σ', pv, hq⟩, h3⟩ | h2
    · exact grind_step_atStop hp hG htb hoff (by omega) hSS h1 hg hpc hq h3
    · exact .done _ (.inr h2)


#guard_axioms site_grind_spec

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir
