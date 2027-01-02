module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHead
public import ProverX64V3Clmul.KeccakGkr.Value.SiteProve

/-!
# `AtInstance::value`'s dispatch in `Witness::prove`: the pool's path (x86-64)

- `value_byte`: a byte of the job at the head (`JobByte`);
- `value_atOpen`: the site at the store that opens the dispatch (`Value.SiteProve.AtOpen`);
- `ValueEnd`: the dispatch's end as both its paths leave it, the accumulators' values combining to `accM`;
- `value_pool`: from `POOL`'s test to the dispatch's end.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- The run's blocks at the head: the accumulators' and the `AtInstance`'s with the seams'. -/
def valBl [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) : List Region := (g 131, 128 * c.X.T) :: blk1239 c g

/-- The two words that only the inline path writes: the accumulator's value's address (code `24`) and a constant's (code `72`). -/
def InlW [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  InRange (c.base + BitVec.ofNat 64 40) 8 q ∨ InRange (c.base + BitVec.ofNat 64 88) 8 q

/-- **The value dispatch's end** from the head `st0` (the run there with the lines `lines`, the runtime `σc`): memory changed only where a dispatch
writes, in the accumulators, where a late worker may write and in the runtime's memory; `TOPOLOGY`'s count in its slot; the accumulators' values
combining to `accM`. -/
structure ValueEnd [Host] (k : Nat) (c : Call) (g : Nat → BitVec 64) (st0 : MachineState) (lines : Nat → BitVec 64 × Nat) (σc : RtState)
    (lines' : Nat → BitVec 64 × Nat) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1529)
  rsp : rspOf st.data = c.base + 16#64
  kept : KeptOff (RtMem σc c.X.T lines st0.data.dmem) st0.data.dmem st.data.dmem
  same : SameOutside st0.data.dmem st.data.dmem fun q ↦ DispW kitK3 c st0.data q ∨ InRange (g 131) (128 * c.X.T) q ∨
    (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines st0.data.dmem q ∨ InlW c q
  slot : WordAt st.data.dmem (c.base + BitVec.ofNat 64 72) 8 (g 128).toNat
  away : Away k c c1406 (P1394 c) g st0 (fun q ↦ False ∨ InRange c.base 2008 q) lines' (valBl c g) σ' st.data
  acc : combine uxor uzero c.X.T (decT (g 131) c.X.T st.data.dmem) = accM c

end

public section

/-- The site's slots are in the frame. -/
theorem slotsIn3 : SlotsIn kitK3 := fun s hs ↦ by
  have e : s = (32, 8, .lock) ∨ s = (72, 8, .kept .rbx) := by simpa [kitK3] using hs
  rcases e with rfl | rfl <;> decide

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {σc : RtState}

/-- The site's vtable. -/
theorem valueVt_kit (he : Entry c) : ProveVt c.Rd c.m0.dmem kitK3.vt kitK3.tramp := he.vtV

/-- **A byte that the job reads**, at the head. -/
theorem value_rdByte (he : Entry c) (hI : WorkerIdx c) {d : MachineData} (hB : PBuf c g d) (hr : RunAt c lines (valBl c g) (sp1 c) σc d) {q : BitVec 64}
    (hq : VRd (valE c g) (valM c) q) : JobByte kitK3 c lines σc d q := by
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  rcases value_src he hB hq with ⟨h1, h2⟩ | ⟨b, hb, hin⟩ | h
  · refine jobByte_frame he hr (by omega) (by omega) fun s hs ↦ ?_
    have e : s = (32, 8, .lock) ∨ s = (72, 8, .kept .rbx) := by simpa [kitK3] using hs
    have hv : ∀ o < 2008, (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := fun o ho ↦ toNat_add_ofNat _ _ (by omega)
    rcases e with rfl | rfl
    · change ¬ InRange (c.base + BitVec.ofNat 64 32) 8 _
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hv _ (by decide)]; omega), hv _ (by decide)]
      omega
    · change ¬ InRange (c.base + BitVec.ofNat 64 72) 8 _
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hv _ (by decide)]; omega), hv _ (by decide)]
      omega
  · exact jobByte_block he slotsIn3 hr (List.mem_cons_of_mem _ hb) hin
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    exact jobByte_ro he slotsIn3 hr (hI.ro j hj).1 (hI.ro j hj).2 (hI.map j hj)

/-- **Every byte of the job** at the head. -/
theorem value_byte (he : Entry c) (hI : WorkerIdx c) {d : MachineData} (hB : PBuf c g d) (hr : RunAt c lines (valBl c g) (sp1 c) σc d) {q : BitVec 64}
    (hq : VJ (valE c g) (valM c) q) : JobByte kitK3 c lines σc d q :=
  hq.elim (value_rdByte he hI hB hr) fun h ↦ jobByte_block he slotsIn3 hr (b := (g 131, 128 * c.X.T)) List.mem_cons_self h

/-- **The head** (`c1406`) as the kit's, with `n / 512` tasks. -/
theorem valueHeadK {st0 : MachineState} (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c1406 (P1394 c) g st0 (rtRel (RelC c)))
    (hr : RunAt c lines (valBl c g) (sp1 c) σc st0.data) :
    AtHead kitK3 k c c1406 (P1394 c) g st0 (fun _ ↦ False) lines (valBl c g) σc (tasksM c) st0 := by
  have hb0 : (c1406.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 hA rfl
  have hB := hA.p.1
  have hsp : rspOf st0.data = c.base + 16#64 := (hA.m.regs .rsp (.ptr 0 16) rfl).trans (by
    show (c1406.envAt k g st0.data).base 0 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq hb0]; rfl)
  have h14 : reg st0.data .r14 = g 112 := hA.m.regs .r14 (.var 112) rfl
  have hn := At2.wordAt0 hA hb0 (o := 144) (v := .var 123) (by decide)
  refine ⟨hA.pc, hsp, h14.trans hB.tls.1, ?_, tasksM_lt he, Away.of_at2 hA hr hB.k.df, fun r hr' ↦ absurd hr' List.not_mem_nil, .inr ?_⟩
  · show (DispSite.headEnv c st0.data).load 0 144 8 = _
    rw [ProverX64V3Clmul.Trace.eval_load (v := (g 123).toNat) hn, toNat_ofNat_eq]
    exact hB.tasks
  · have h48 := At2.wordAt0 hA hb0 (o := 48) (v := .var 112) (by decide)
    rw [show (Sym.var 112).eval (c1406.envAt k g st0.data) = c.X.it from hB.tls.1] at h48
    exact h48

/-- The job is the kit's. -/
theorem value_job : vJob (valE c g) (valM c) = kitK3.kit.job c (tasksM c) := rfl

/-- The sequential view of `drain`'s call in the site. -/
abbrev valueView (k : Nat) (c : Call) (σc : RtState) (Sd : Nat) (o : MachineData) : MachineData :=
  Value.SiteProve.view k Sd c.X.T c.X.p c.X.wp (c.base + 16#64) σc.thr o

/-- **The pool's facts at the opening** of the dispatch. -/
theorem value_openFacts (he : Entry c) {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1406 (P1394 c) g st0 (rtRel (RelC c)))
    (hr : RunAt c lines (valBl c g) (sp1 c) σc st0.data) (hT : 2 ≤ c.X.T) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) {o : MachineState}
    (hcore : ProverX64V3Clmul.DispKit.AtCore kitK3.kit k c .r15 1449 (tasksM c) st0.data o) :
    ProverX64V3Clmul.DispKit.OpenFacts kitK3.kit c σc lines (tasksM c) Sd st0.data o.data (valueView k c σc Sd o.data) := by
  have hh := valueHeadK he hA hr
  have hk := hh.kit he (valueVt_kit he)
  have HP := openPre_of (K := kitK3) he hr hT (valueVt_kit he) hh.rsp
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  let KO := Value.SiteProve.openCtx Sd c.X.T c.X.p c.X.wp (c.base + 16#64) σc.thr o.data
  have hvr := Open.viewRegs_get (K := KO) (fin := Value.SiteProve.openFin) o.data.regs
  have hF8 : c.base + 16#64 - 8#64 = c.base + 8#64 := by bv_omega
  generalize hmv : valueView k c σc Sd o.data = m
  have hrsp : rspOf m = c.base + 8#64 := by rw [← hmv]; exact hvr.2.1.trans hF8
  have hrdi : reg m .rdi = c.X.p := by rw [← hmv]; exact hvr.1
  have hdfm : m.df = false := by
    rw [← hmv]; exact (Open.view_df (K := KO) (fin := Value.SiteProve.openFin) (ret := Host.addrOf (k + 1462)) (d := o.data)).trans hcore.df
  have hkm : Kept o.data.dmem m.dmem := by rw [← hmv]; exact fun q hq ↦ Open.view_kept hq
  have hsm : SameOutside o.data.dmem m.dmem fun q ↦ InRange c.base 16 q ∨ InRange c.X.p 8 q ∨ InRange (c.X.p + BitVec.ofNat 64 256) 8 q := by
    rw [← hmv]
    refine fun q hq ↦ Open.viewMem_off fun hs ↦ ?_
    rcases hs with ⟨_, ho, -⟩ | hs | hs | hs
    · exact absurd ho List.not_mem_nil
    · exact hq (.inr (.inr hs))
    · exact hq (.inr (.inl hs))
    · have hs : InRange (c.base + 16#64 - 8#64) 8 q := hs
      rw [hF8] at hs
      refine hq (.inl ?_)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ 8 (by omega)]; omega), toNat_add_ofNat _ 8 (by omega)] at hs
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega
  exact ProverX64V3Clmul.DispKit.openFacts hk.inv HP hh.rsp hT kitK3_slots kitK3_data hSd hcore.mem hrsp hrdi hdfm hkm hsm

/-- The accumulators' bytes, by worker. -/
theorem slot_in {d : MachineData} (hB : PBuf c g d) {w : Nat} (hw : w < c.X.T) {q : BitVec 64} (hq : SlotByte (slotA (g 131) w) q) :
    InRange (g 131) (128 * c.X.T) q := slotByte_inRange hB.nw hw hq

open Value.SiteProve (AtOpen) in
/-- **The site at the opening** (`AtOpen`). -/
theorem value_atOpen (he : Entry c) (hI : WorkerIdx c) {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1406 (P1394 c) g st0 (rtRel (RelC c)))
    (hr : RunAt c lines (valBl c g) (sp1 c) σc st0.data) (hT : 2 ≤ c.X.T) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hS : c.rt.budget + 80 ≤ Sd)
    {o : MachineState} (hcore : ProverX64V3Clmul.DispKit.AtCore kitK3.kit k c .r15 1449 (tasksM c) st0.data o)
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) :
    AtOpen k c.rt Sd c.X.T c.X.tbs c.X.off c.X.cell σc lines c.X.p c.X.wp (c.base + 16#64) (valE c g) (valM c) o := by
  have hB := hA.p.1
  have hdisp := hr.disp
  have PP := hdisp.pool hT
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hlt := nM_lt he
  have hF16 : (c.base + 16#64).toNat = c.base.toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have hh := valueHeadK he hA hr
  have hk := hh.kit he (valueVt_kit he)
  have HP := openPre_of (K := kitK3) he hr hT (valueVt_kit he) hh.rsp
  have OF := value_openFacts he hA hr hT hSd hcore
  have hjm : ∀ {q}, VJ (valE c g) (valM c) q → (valueView k c σc Sd o.data).dmem.get? q = st0.data.dmem.get? q := fun hq ↦
    pub_job hk.inv OF.memV.keep (l := "malloc") (by simp [runtimeSyms]) (.inl (value_byte he hI hB hr hq))
  have hT60 : c.X.T < 2 ^ 60 := by have := hB.T57; omega
  exact {
    pc := hcore.pc
    rsp := hcore.rsp
    pool := hcore.pool
    df := hcore.df
    room := by rw [hF16]; omega
    budget := by omega
    shut := hshut
    rtO := OF.rtO
    live := OF.live
    array := OF.array
    poolN := ⟨(ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2, (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2, PP.workers⟩
    exited := OF.memO.exited
    cellEq := hdisp.cellE
    cells := hdisp.cellsGot
    tasks := by
      refine ⟨Nat.zero_le _, ?_⟩
      show tasksM c + max c.X.T (tasksM c / 4) < 2 ^ 64
      rw [tasksM_eq he]
      have : nM c / 512 ≤ nM c := Nat.div_le_self _ _
      omega
    pre := by have := OF.pre; rwa [show (c : ProverX64V3Clmul.DispKit.DispCtx).X.w0 = 0 from hdisp.w0E] at this
    rtAt := OF.rtV
    tls := OF.tls
    loc := OF.loc
    there := OF.there
    stk := OF.stk
    top := OF.top
    bar := fun slot hsl stk mem ↦ OF.bar slot hsl AtStop stk mem
    workers := rfl
    inv := (value_inv he hI hA).of_rd (fun q hq ↦ hjm (.inl hq)) fun i hi ↦ by
      rw [hjm (.inr (inRange_of_lt _ hi))]
      exact (value_byte he hI hB hr (.inr (inRange_of_lt _ hi))).map
    bytes := fun slot hsl stk mem ↦ {
      mapped := fun q hq ↦ by
        show ((valueView k c σc Sd o.data).dmem.get? q).isSome
        rw [hjm hq]; exact (value_byte he hI hB hr hq).map
      off := fun q hq ↦ (value_byte he hI hB hr hq).off he hr hT hSd HP OF slot stk mem
      reads := fun _ q _ hq ↦ .inl (.inl hq)
      writes := fun cl q _ hq ↦ ⟨.inr (slot_in hB hq.1 hq.2),
        JobByte.fixed he slotsIn3 hr hT (valueVt_kit he) OF (b := (g 131, 128 * c.X.T)) List.mem_cons_self (slot_in hB hq.1 hq.2) hsl stk mem⟩ } }

/-- **The accumulators after the dispatch**: their bytes are what the claims leave, so their values combine to the seam's. -/
theorem value_acc (he : Entry c) {d : MachineData} (hB : PBuf c g d) {m d2 : DataMem} {cs : List Claim} (hcs : Tiles c.X.T 0 (tasksM c) cs)
    (h0 : ∀ q, InRange (g 131) (128 * c.X.T) q → m.get? q = d.dmem.get? q) (hT0 : Tags0 d.dmem (g 131) c.X.T)
    (h2 : ∀ q, InRange (g 131) (128 * c.X.T) q → d2.get? q = (runClaims (vEffJ (valE c g) (valM c)) cs m).get? q) :
    combine uxor uzero c.X.T (decT (g 131) c.X.T d2) = accM c := by
  have hnw := hB.nw
  have hin : ∀ {w i : Nat}, w < c.X.T → i < 128 → InRange (g 131) (128 * c.X.T) (slotA (g 131) w + BitVec.ofNat 64 i) := fun hw hi ↦ by
    unfold slotA
    rw [add_add_ofNat]
    exact inRange_of_lt _ (by omega)
  have htag : ∀ w < c.X.T, WordAt m (slotA (g 131) w) 8 0 := fun w hw ↦ (hT0 w hw).of_agree fun i hi ↦ h0 _ (hin hw (by omega))
  have e : decT (g 131) c.X.T d2 = decT (g 131) c.X.T (runClaims (vEffJ (valE c g) (valM c)) cs m) := by
    funext w
    unfold decT
    split
    · exact slotDec_congr fun i hi ↦ h2 _ (hin ‹_› (by omega))
    · rfl
  rw [e]
  refine (combine_runClaims hnw (valM c).tv hcs (.refl _) (fun w hw ↦ (htag w hw).2) fun w hw ↦ (htag w hw).1).trans ?_
  exact valM_acc he

open Value.SiteProve (AtOpen) in
/-- **The dispatch on the pool's path**: from `POOL`'s test to the dispatch's end. -/
theorem value_pool (hp : Placed WitnessProve.code k) (he : Entry c) (hI : WorkerIdx c) {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1406 (P1394 c) g st0 (rtRel (RelC c)))
    (hr : RunAt c lines (valBl c g) (sp1 c) σc st0.data) (hT : 2 ≤ c.X.T) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hS : c.rt.budget + 80 ≤ Sd)
    {kT : Nat} (hpT : Placed OpenAtInstanceClosure1.code kT) (hd : DrainSpecMachine c.rt Sd c.X.cell c.X.off) {st1 : MachineState}
    (h : ProverX64V3Clmul.DispKit.AtPool kitH3 k c (tasksM c) st0.data st1) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ lines' σ', ValueEnd k c g st0 lines σc lines' σ' st) st1 := by
  have hB := hA.p.1
  have hh := valueHeadK he hA hr
  have hk := hh.kit he (valueVt_kit he)
  have HP := openPre_of (K := kitK3) he hr hT (valueVt_kit he) hh.rsp
  have hdisp := hr.disp
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  refine Eventually.bind (ProverX64V3Clmul.DispKit.open_step (H := kitH3) hp hk open3 open3_ok kitK3_n kitK3_slots h) fun o ⟨hcore, hshut⟩ ↦ ?_
  have OF := value_openFacts he hA hr hT hSd hcore
  have AO := value_atOpen he hI hA hr hT hSd hS hcore hshut
  have hbyte := fun {q} (hq : VJ (valE c g) (valM c) q) ↦ value_byte he hI hB hr hq
  have hcell : ∀ i < 8, ¬ VJ (valE c g) (valM c) (c.X.cell + BitVec.ofNat 64 i) := fun i hi hin ↦
    (hbyte hin).shared (.inr (.inl (.inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)))))
  have hids : ∀ w < c.X.T, NoWrap (c.X.tbs w + addrOf workerIdDtpoffLabel) 8 := fun w hw ↦ by
    rcases Nat.eq_zero_or_pos w with rfl | h0
    · rw [← hdisp.cellE]
      exact HP.E.ready.1.2.2.2.2.2.1
    · exact (HP.E.shared.2.2.2.2.2 hT).2.1.2 w h0 hw
  refine Eventually.bind (AO.value hp hpT hd hS hcell hids) fun st2 ⟨p1, p2, p3, p4, p5, p6, p7⟩ ↦ ?_
  obtain ⟨σ', lines', hend⟩ := p6
  have hend : DrainEnd Sd c.X.T (kitK3.kit.job c (tasksM c)) 0 (vEffJ (valE c g) (valM c)) (LateFree σc c.X.wp c.X.T c.X.tbs) c.rt σc c.X.tbs c.X.off lines
    (valueView k c σc Sd o.data) { valueView k c σc Sd o.data with dmem := st2.data.dmem } σ' lines' := hend
  have hBf : ∀ q, InRange (g 131) (128 * c.X.T) q → ∃ b ∈ valBl c g, InRange b.1 b.2 q := fun q hq ↦ ⟨(g 131, 128 * c.X.T), List.mem_cons_self, hq⟩
  have heff : ∀ cl d, SameOutside d (vEffJ (valE c g) (valM c) cl d) (InRange (g 131) (128 * c.X.T)) := fun cl d q hq ↦
    vEff_writes (valE c g) (valM c) cl d q fun h ↦ hq (slot_in hB h.1 h.2)
  -- A byte that is none of what the pool and the runtime write is as the claims leave it.
  have hwait : ∃ cs, Tiles c.X.T 0 (tasksM c) cs ∧ ∀ q, ¬ scratch (valueView k c σc Sd o.data) (Sd + drainFrame) q → ¬ InRange c.X.p poolBytes q →
      ¬ LateFree σc c.X.wp c.X.T c.X.tbs q → ¬ RtMem σc c.X.T lines (valueView k c σc Sd o.data).dmem q →
      st2.data.dmem.get? q = (runClaims (vEffJ (valE c g) (valM c)) cs (valueView k c σc Sd o.data).dmem).get? q := by
    obtain ⟨cs, hcs, hso⟩ := hend.run
    have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes (hdisp.pool hT).pool).2
    have hpb : ∀ {q : BitVec 64} {x : Nat}, x + 8 ≤ 640 → InRange (c.X.p + BitVec.ofNat 64 x) 8 q → InRange c.X.p poolBytes q := fun {q x} hx h ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
      rw [add_add_ofNat]
      exact inRange_of_lt _ (by unfold poolBytes; omega)
    refine ⟨cs, hcs, fun q e1 e2 e3 e4 ↦ hso q fun hc ↦ ?_⟩
    rcases hc with hc | (hc | hc | hc) | hc | hc
    · exact e1 hc
    · rw [OF.rdi] at hc; exact e2 (hpb (x := poolCounter) (by decide) hc)
    · rw [OF.rdi] at hc; exact e2 (hpb (by decide) hc)
    · rw [OF.rdi] at hc; exact e2 (hpb (by decide) hc)
    · exact e3 hc
    · exact e4 hc.1
  obtain ⟨cs, hcs, hw2⟩ := hwait
  refine (ProverX64V3Clmul.DispKit.after_wait hp hk HP hT kitK3_slots (kr := []) (lockO := 32) kitK3_it rfl rfl (fun _ ↦ by decide) release3 release3_ok hSd
    (bf_kit he hh hBf) heff OF hend p5 p7 p1 p2 p3 p4 (fun x v hx ↦ by simp [ProverX64V3Clmul.DispKit.knDrain] at hx)).mono fun st' E ↦ ⟨lines', σ', ?_⟩
  -- A mapped byte off the runtime's memory at the head is off it at the call.
  have hrt2 : ∀ {q}, ¬ RtMem σc c.X.T lines st0.data.dmem q → (st0.data.dmem.get? q).isSome → ¬ RtMem σc c.X.T lines (valueView k c σc Sd o.data).dmem q := by
    rintro q h1 h2 (h | h | h)
    · exact h1 (.inl h)
    · exact not_isNone_of_isSome (OF.memV.keep.kept q h2) h
    · exact h1 (.inr (.inr h))
  refine ⟨E.pc, E.rsp, E.kept, fun q hq ↦ E.same q fun hx ↦ hq ?_, ?_, ?_, ?_⟩
  · rcases hx with hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl ⟨hT, hx⟩))
    · exact .inr (.inr (.inr (.inl hx)))
  · -- the slot of `TOPOLOGY`'s count
    have h72 : WordAt (valueView k c σc Sd o.data).dmem (c.base + BitVec.ofNat 64 72) 8 (reg st0.data .rbx).toNat :=
      OF.memV.keep.slots (72, 8, .kept .rbx) (by simp [kitK3])
    rw [show reg st0.data .rbx = g 128 from hA.m.regs .rbx (.var 128) rfl] at h72
    refine h72.of_agree fun i hi ↦ ?_
    rw [add_add_ofNat]
    have hst := he.frame_stack (i := 72 + i) (by omega)
    have hv : (c.base + BitVec.ofNat 64 (72 + i)).toNat = c.base.toNat + (72 + i) := toNat_add_ofNat _ _ (by omega)
    have hS := hr.stackX _ (.inl hst)
    have ho : ¬ σc.own _ := KeccakGkr.Frame.not_own he.rt hr.frame (fun _ hp ↦ (he.oldLine_off hp).1) hst
    have hm := hr.stackMapped he hst
    have hpool : ¬ InRange c.X.p poolBytes (c.base + BitVec.ofNat 64 (72 + i)) := fun h ↦ hS (.inl (.inl ⟨hT, .inl ⟨hT, .inl h⟩⟩))
    have hoff := off_disp (K := { kitK3 with slots := [], hslots := [] }) hr hS ho hm (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv]; omega)
      (fun s hs ↦ absurd hs List.not_mem_nil) (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv]; omega)
    have hnb : ¬ InRange (g 131) (128 * c.X.T) (c.base + BitVec.ofNat 64 (72 + i)) := fun h ↦ he.block_not_stack hr List.mem_cons_self h hst
    refine (E.join _ (fun h ↦ hS (.inr (.inl (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))))) hpool).trans ?_
    refine (hw2 _ (fun h ↦ ?_) hpool (fun h ↦ hoff (.inr (.inl ⟨hT, h⟩))) (hrt2 (fun h ↦ hoff (.inr (.inr h))) hm)).trans
      (ProverX64V3Clmul.Runtime.runClaims_get?_of (W := fun _ ↦ InRange (g 131) (128 * c.X.T)) heff (fun _ ↦ hnb) cs _)
    have h8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
    have e1 : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat = c.base.toNat + 8 - (Sd + drainFrame) := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
    unfold scratch at h
    rw [OF.rsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, hv] at h
    omega
  · exact Away.opened (K := kitK3) he hh.away hT (valueVt_kit he) hh.rsp kitK3_slots hB.run.2.1 hBf hend.step.2.2.2.1 E (newLive_kept OF.memV.keep.kept hend.step.2.2.2.2.2.1)
  · refine value_acc (m := (valueView k c σc Sd o.data).dmem) he hB hcs (fun q hq ↦ ?_) hA.p.2 fun q hq ↦ ?_
    · exact pub_job hk.inv OF.memV.keep (l := "malloc") (by simp [runtimeSyms]) (.inl (hbyte (.inr hq)))
    · have hb := hbyte (.inr hq)
      have hpool : ¬ InRange c.X.p poolBytes q := fun h ↦ hb.shared (.inl (.inl ⟨hT, .inl ⟨hT, .inl h⟩⟩))
      refine (E.join _ (fun h ↦ hb.shared (.inr (.inl (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))))) hpool).trans ?_
      exact hw2 q (hb.off he hr hT hSd HP OF (fun _ ↦ False) (fun _ ↦ 0) st0.data.dmem).1 hpool (fun h ↦ hb.disp (.inr (.inl ⟨hT, h⟩)))
        (hrt2 (fun h ↦ hb.disp (.inr (.inr h))) hb.map)

end

#guard_axioms value_atOpen
#guard_axioms value_pool

end ProverX64V3Clmul.KeccakGkr.Prove
