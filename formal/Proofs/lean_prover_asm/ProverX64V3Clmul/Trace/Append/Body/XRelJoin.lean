module

public import ProverX64V3Clmul.Trace.Append.Body.XDispatch
public import ProverX64V3Clmul.Trace.Append.Body.XRelSel

/-!
# The `XOR` table's dispatch and release, from its opening to `.LBB507_95` (x86-64)

`xor_release`: from the opening `o` (`AtXOpen`), for the caller's lock state (`XHead`, `XOpenSt`: one witness, passed to the
dispatch and to the release), the dispatch under the pool's contract (`xor_opening`, `ClaimRunIn.dispatch`) reaches the wait's `out`;
there the release (`xrel_post`) ends at `.LBB507_95` with its writes (`XRelW`). The release's tests take their values at `out` from
`DrainEnd` (`xpost_vals`, through `xpost_same`): the dispatch's `DrainEnd` of the view is what makes every side exit's test fail.
`XOut` at `out` is proved: RSP, R13, RBP, DF from the wait (`xor_wait_out`) and the view; the three read zones mapped at `out`
(`xpost_mapped`); their bounds and apartness from the entry (the `Pool` off the frame and off `GLOBAL_PANIC_COUNT`); the guard's word
from the window (`XWin.guard`), unchanged by the wait.

Nothing is said after `.LBB507_95`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- Two ranges with no common byte, neither wrapping, are `Apart`. -/
theorem apart_of_disj {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + n' ≤ 2 ^ 64)
    (h : ∀ q, InRange a n q → ¬ InRange b n' q) : Apart a n b n' := by
  unfold Apart
  by_contra hc
  have hm : max a.toNat b.toNat < 2 ^ 64 := by omega
  have h1 : InRange a n (BitVec.ofNat 64 (max a.toNat b.toNat)) := by
    rw [Open.inRange_iff ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]; omega
  have h2 : InRange b n' (BitVec.ofNat 64 (max a.toNat b.toNat)) := by
    rw [Open.inRange_iff hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]; omega
  exact h _ h1 h2

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `XOR` table's dispatch and release from its opening `o`, with the dispatch's end kept**, for the caller's lock state: a
state at `.LBB507_95` with the release's writes (`XRelW`) from a state `st` at the wait's `out` (`XOut`), and the pool contract's
`DrainEnd` of the view to `st`'s memory (the one the release starts from), the workers' array as `Woken` says from the view to
`st`, and `Pool::entry` closed at `st` (`Waited`, from the same dispatch). -/
theorem xor_release' {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ".LRowSetAppend_95" ∧
      ∃ st, XOut K0 C.p C.F st ∧ XRelW C.p C.F st.data.dmem st'.data ∧
        ProverAsm.Runtime.Woken C.T C.wp σ'.thr (xview K0 C Sd o.data).dmem st.data.dmem ∧
        (∃ j, Waited C.p j st.data.dmem) ∧ ∃ σ'' l', DrainEnd Sd C.T (xorJob C) 0
          (appendEff .drow cp (C.bytes .xor) (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n)
          (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines (xview K0 C Sd o.data)
          { xview K0 C Sd o.data with dmem := st.data.dmem } σ'' l') o := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hnw' : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes (h.pool hT).pool).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  obtain ⟨w, -⟩ := AtXOpen.winW (Sw := Sw) h ho r x
  have hv := AtXOpen.viewEntry (Sw := Sw) h ho
  have hvals := AtXDrainEntry.vals h hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hrsp, hrdi, hr13, hrbp, -, -⟩ := hv
  have hsm : SameOutside (xmW C o.data).dmem (xview K0 C Sd o.data).dmem (InRange (C.F - 8#64) 8) := fun q hq ↦ by
    rw [xview_mem (C := C) (Sd := Sd) K0 o.data]; exact Open.put_off hq
  obtain ⟨O, J1, J2⟩ := xor_opening h hcode hbud ho r x
  have hc := XHead.confinedR hP r
  have hA := O.dispatchAt h hT
  have hsp : rspOf (xview K0 C Sd o.data) + 8#64 = C.F := by rw [hrsp, BitVec.sub_add_cancel]
  have eS : (slot C.F 24).toNat = C.F.toNat + 24 := by
    have := hF.hi
    unfold slot
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.F.toNat + 24 < 2 ^ 64 by omega)]
  have eP : (C.p + BitVec.ofNat 64 536).toNat = C.p.toNat + 536 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 536 < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.p.toNat + 536 < 2 ^ 64 by omega)]
  have inPool : ∀ q, InRange (C.p + BitVec.ofNat 64 536) 32 q → InRange C.p ProverAsm.Runtime.poolBytes q := fun q hq ↦ by
    rw [Open.inRange_iff (by rw [eP]; omega), eP] at hq
    rw [Open.inRange_iff (by unfold ProverAsm.Runtime.poolBytes; omega)]
    unfold ProverAsm.Runtime.poolBytes
    omega
  have hgnw : (addrOf globalPanicCountLabel).toNat + 8 ≤ 2 ^ 64 := h.pub.panicNw
  -- The release from `out`, with `p` the view's RDI.
  have e : C.p = reg (xview K0 C Sd o.data) .rdi := hrdi.symm
  refine Eventually.bind (ClaimRunIn.dispatch hd hA
    (Drow.trampoline_in hpT rt h56 (xLayout C hv dp cp) (Parts.tpos_consecutive (C.Q .xor) (C.start .xor)) (Tbl.vt .xor) C.cell)
    hc (XHead.hap hP r C.T) J1 J2) fun st hst ↦ ?_
  rcases hst with hst | ⟨hpc, hI, hWt, hE, hwk⟩
  · exact hst.elim
  obtain ⟨hrsp', hr13', hrbp', hdf', h24⟩ := xor_wait_out hcode hI hpc
  rw [e] at hA J1 hI hvals
  rw [← e] at hWt
  obtain ⟨hmF, hmP, hmG⟩ := xpost_mapped (k := K0) hA hc J1 hI hE
  rw [hsp] at hmF
  rw [← e] at hmP
  have hout : XOut K0 C.p C.F st := {
    pc := by rw [hpc, Nat.add_assoc, xrel_out]
    rsp := by show rspOf st.data = C.F; rw [hrsp', hsp]
    r13 := hr13'.trans hr13
    rbp := hrbp'.trans hrbp
    df := hdf'
    frameM := hmF
    frameNw := by show (slot C.F 24).toNat + 8 ≤ 2 ^ 64; rw [eS]; have := hF.hi; omega
    gpcM := hmG
    gpcNw := h.pub.panicNw
    poolM := hmP
    poolNw := by show (C.p + BitVec.ofNat 64 536).toNat + 32 ≤ 2 ^ 64; rw [eP]; omega
    apF := apart_of_disj (by decide) (by decide) (by rw [eP]; omega) (by rw [eS]; have := hF.hi; omega) fun q hq hs ↦
      poolLow _ (inPool q hq) (slot_range_low hF (by omega) hs)
    apG := apart_of_disj (by decide) (by decide) (by rw [eP]; omega) hgnw fun q hq hg ↦
      (h.pool hT).not_statics ⟨hT, .inl (inPool q hq)⟩ (.inr (.inr hg))
    guard := w.guard.of_agree fun i hi ↦ by
      have hq : InRange (slot C.F 24) 8 (slot C.F 24 + BitVec.ofNat 64 i) := inRange_ofLt hi
      refine (h24 _ (by rw [hsp]; exact hq)).trans (hsm _ fun hr ↦ ?_)
      have := hF.lo
      have := hF.hi
      unfold InRange at hr hq
      unfold slot at hq
      bv_omega }
  rw [e] at hout
  refine (xrel_post hcode hA hc J1 (st := st) hE.choose_spec.choose_spec hvals hout).mono fun st' h' ↦
    ⟨h'.1, st, ?_, ?_, hwk, hWt, hE⟩
  · rw [← e] at hout; exact hout
  · rw [e]; exact h'.2


/-- **The `XOR` table's dispatch and release from its opening `o`**, for the caller's lock state: a state at `.LBB507_95` with the
release's writes (`XRelW`) from a state at the wait's `out` (`XOut`). -/
theorem xor_release {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ".LRowSetAppend_95" ∧
      ∃ st, XOut K0 C.p C.F st ∧ XRelW C.p C.F st.data.dmem st'.data) o :=
  (xor_release' hd h hcode hpT h56 hbud ho r x).mono fun _ ⟨hpc, st, ho', hw, _, _⟩ ↦ ⟨hpc, st, ho', hw⟩

end

end

#guard_axioms apart_of_disj
#guard_axioms xor_release'
#guard_axioms xor_release

end ProverX64V3Clmul.Trace.Append.Body
