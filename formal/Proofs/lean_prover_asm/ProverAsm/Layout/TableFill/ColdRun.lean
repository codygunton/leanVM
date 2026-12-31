module

public import ProverAsm.Layout.TableFill.ColdEntry
public import ProverAsm.Layout.TableFill.Run
public import ProverAsm.Runtime.X64.DispSite.ColdSite
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Heavy

/-!
# `Table::fill` in a process with no pool, from `__tls_get_addr`'s return to its return

One proof for the six fills, as `Run` for a pool that is ready. A fill with two tasks or more, and two threads detected
or more, sets the
pool up at its test of `POOL` and goes on at the directive after the test. From there on it is the run of a process with
a pool, on the entry `Call.warm`. Any other fill runs all tasks itself and sets nothing up.

- `SetupWalk`: the checks on the test, the setup's call and the jump back, by the kernel for each fill's code;
- `PoolMade`: the setup, between the state at its call and the state at its return;
- `ColdPost`: the fill's postcondition;
- `cold_test`: from the test to the directive after it; `cold_run`: the whole run.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.Runtime
    ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Layout.FnSite (SiteC FnC FrW inRange_split)
open ProverAsm.Model.Witness.Tables (runRows)
open ProverX64V3Clmul.DispKit (initOk jmpOk onceS callS NamedCall)
open ProverAsm.Runtime.X64.DispSite (PoolUpAt keptRegs cold_site_call ColdEnd SetupNamed SetupRun)

@[expose] public section

/-- The function with its site from the directive `s'`. -/
def _root_.ProverAsm.Layout.FnSite.FnC.from (C : FnC) (s' : Nat) : FnC := { C with start := s' }

/-- The walk from the test of `POOL` to the setup's call, which returns to `back`. -/
def testOk (C : FnC) (cuts : List Nat) (back : Nat) : Bool :=
  match run C.code C.jt cuts C.start (onceS (C.fsz + 16)) with
  | some lv => initOk poolInitLabel keptRegs back lv
  | none => false

/-- The walk from the setup's return at `back` to `s'`. -/
def backOk (C : FnC) (back s' : Nat) : Bool :=
  match run C.code C.jt [s'] back (callS (C.fsz + 16)) with
  | some lv => jmpOk s' keptRegs lv
  | none => false

/-- **The checks on a fill's code where it sets the pool up**: the setup's call returns to `back` and the fill goes on
at `s'`. -/
structure SetupWalk (C : FnC) (cuts : List Nat) (back s' : Nat) : Prop where
  test : testOk C cuts back = true
  back : backOk C back s' = true
  pub : (C.from s').pubOk = true
  regs : (C.nR :: C.hR :: C.envR.toList).all (fun r ↦ keptRegs.any fun x ↦ decide (x = r)) = true

/-- The memory of `m` with the thread's `IN_TASK` clear, as at a fill's entry. -/
def Call.offTask [Kraken.Labels] (c : Call) (m : MachineData) : MachineData := { m with dmem := m.dmem.insert c.it 0 }

/-- **The setup of the pool in the fill's run**, with `n` threads: called at `m` with the runtime at `σ1`, returned at
`me` with the runtime at
`σ'`, the pool at `p` and the workers' array at `wp`. `Pl` is what the setup's contract says of the pool's place. -/
structure PoolMade [Kraken.Labels] (c : Call) (n Si : Nat)
    (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (σ1 σ' : RtState) (p wp : BitVec 64)
    (m me : MachineData) : Prop where
  two : 2 ≤ n
  now : Now c σ1 c.sc.lines m.dmem
  sub : ∀ q, scratchRet m Si q → scratchRet c.m0 c.S q
  cold : ColdAt proveImage c.rt σ1 c.tb c.sc.off (c.sc.lines 0) m
  stack : SetupStack proveImage Si σ1 c.tb (c.sc.lines 0) m
  up : SetUp proveImage c.rt Si σ1 σ' c.tb c.sc.off (c.sc.lines 0) n p wp m me
  place : Pl σ' (c.sc.lines 0) n p wp me.dmem
  entry : Entry (c.warm n σ' p wp (c.offTask me))
  ret : retOf (c.warm n σ' p wp (c.offTask me)).m0 = retOf c.m0

/-- **A fill's postcondition in a process with no pool**, `n` threads detected. Either there is still no pool, which is
so only with one thread or
with a table of at most `runRows` rows; or the fill set the pool up, and the postcondition holds from the setup on, on
the pool that it made. -/
def ColdPost [Kraken.Labels] (c : Call) (n Si : Nat)
    (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (m' : MachineData) : Prop :=
  ((n < 2 ∨ c.a.height ≤ runRows) ∧ FillPost c m') ∨
    ∃ σ1 σ' p wp m me, PoolMade c n Si Pl σ1 σ' p wp m me ∧ FillPost (c.warm n σ' p wp (c.offTask me)) m'

/-- **`ColdPost` with the setup's call named**: no call of the setup is named in the fill, or the pool is the one of the call `t`, its return `b` and its data `r`. -/
def ColdPostBy [Kraken.Labels] (c : Call) (n Si : Nat) (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (o : Option (MachineState × MachineState × SetupRun)) (m' : MachineData) : Prop :=
  (o = none ∧ (n < 2 ∨ c.a.height ≤ runRows) ∧ FillPost c m') ∨
    ∃ t b r me, o = some (t, b, r) ∧ me.dmem = b.data.dmem ∧ PoolMade c n Si Pl r.σ r.σ' r.p r.wp t.data me ∧ FillPost (c.warm n r.σ' r.p r.wp (c.offTask me)) m'

/-- The part of the setup's placement that a fill uses: what a dispatch and the pool's threads use is in no scratch. -/
def PlaceOk [Kraken.Labels] (tb : BitVec 64) (off : Nat)
    (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) : Prop :=
  ∀ σ' line T p wp d, Pl σ' line T p wp d → ∀ q, PoolBytes σ' T p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls d q →
    ¬ InRegions ((setUpScratches σ' off line).regions T) q

end

public section

theorem ColdPostBy.post [Kraken.Labels] {c : Call} {n Si : Nat} {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} {o : Option (MachineState × MachineState × SetupRun)} {m' : MachineData}
    (h : ColdPostBy c n Si Pl o m') : ColdPost c n Si Pl m' := h.imp (·.2) fun ⟨_, _, _, _, _, _, h⟩ ↦ ⟨_, _, _, _, _, _, h⟩

theorem insert_get {d : DataMem} {a : BitVec 64} {v : UInt8} : (d.insert a v).get? a = some v ∧
    ∀ q, q ≠ a → (d.insert a v).get? q = d.get? q := by
  refine ⟨by rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]; simp, fun q hq ↦ ?_⟩
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.get?_eq_getElem?]
  simp [Ne.symm hq]

/-- What a dispatch and the pool's threads use depends on the workers' array only. -/
theorem poolBytes_congr [Kraken.Labels] {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {tbs : Nat → BitVec 64}
    {d d' : DataMem}
    (h : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) {q : BitVec 64} (hq : PoolBytes σ T p wp cell tbs
    d' q) :
    PoolBytes σ T p wp cell tbs d q := by
  rcases hq with (hq | hq) | (⟨i, hi, ⟨h2, h0, ho, hq⟩ | hq⟩ | hq)
  · exact .inl (.inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of (fun _ ↦ h) q).mp hq))
  · exact .inl (.inr hq)
  · exact .inr (.inl ⟨i, hi, .inl ⟨h2, h0, ProverX64V3Clmul.Runtime.once_congr hi (fun q hq ↦ (h q hq).symm) ho, by
      rwa [ProverX64V3Clmul.Runtime.threadOf_congr hi h] at hq⟩⟩)
  · exact .inr (.inl ⟨i, hi, .inr hq⟩)
  · exact .inr (.inr hq)

section
variable [Kraken.Labels] {c : Call}

/-- At the entry itself. -/
theorem Now.refl (he : Entry c) : Now c c.σ c.sc.lines c.m0.dmem where
  rt := ⟨he.rtPre.2.1, he.rtPre.2.2.1, he.rtPre.2.2.2.2.1⟩
  ready := he.ready
  live _ := Iff.rfl
  lines _ _ := rfl
  since _ := .refl
  own _ h := .inl h
  threads := ⟨rfl, rfl⟩
  hole _ _ h := h
  kept _ _ h := h
  out _ _ := rfl

end

section
variable [Host] {C : FnC} {c : Call} (he : Entry c) {n : Nat} (K : ColdFill c n) {Sd : Nat} (hN : Fits C c Sd) {k : Nat}
    (hC : C.Ok)
  (hp : Placed C.code k) {cuts : List Nat} {back s' : Nat} (hW : SetupWalk C cuts back s') {Si : Nat}
  {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} {Gs : MachineState → Prop}
  (hup : PoolUpAt c.rt Si c.tb c.sc.off Pl Gs)
  (hPl : PlaceOk c.tb c.sc.off Pl) (hSi : C.fsz + Si ≤ c.S) (h8 : 8 ≤ Si)
include he K hN hC hp hW hup hPl hSi h8

/-- **From the test of `POOL`, not set up, to the directive after it, with the setup's call and return named**, and the pool that this call made. -/
theorem cold_test_call {F : BitVec 64} (hF : F = rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) {y : FillEnv} {σc : RtState}
    {st : MachineState}
    (A : AtTest C c F y σc st) (hpc : st.pc = Host.addrOf (k + C.start)) (hn : 2 ≤ n) :
    SetupNamed c.rt Si c.tb c.sc.off n Pl Gs (fun o e ↦ ∃ (t b : MachineState) (σ' : RtState) (p wp : BitVec 64), o = some (t, b, ⟨σc, c.sc.lines 0, σ', p, wp⟩) ∧ e.pc = Host.addrOf (k + s') ∧
      ∃ me : MachineData, me.dmem = b.data.dmem ∧ PoolMade c n Si Pl σc σ' p wp t.data me ∧ AtTest (C.from s') (c.warm n σ' p wp (c.offTask me)) F y σ' e) st := by
  have h56 := hC.size
  have N := A.now
  have H := frameAt he hN (by omega)
  have eF := frame_at he hN (by omega)
  rw [← hF] at H eF
  have hlow := H.low
  have hrsp0 := he.rtPre.1.1
  have hrsp1 := he.rtPre.1.2.1
  have hT := K.one he
  have hcold := N.cold he K
  have e8 : (F - 8#64).toNat = F.toNat - 8 := ProverAsm.Runtime.Fragment.sub_toNat (n := 8) (by omega)
  have e16 : (F - 16#64).toNat = F.toNat - 16 := ProverAsm.Runtime.Fragment.sub_toNat (n := 16) (by omega)
  have hnw : NoWrap (F - 16#64) (C.fsz + 16) := by
    unfold NoWrap
    have := H.top
    omega
  have frm : ∀ {q}, InRange (F - 16#64) (C.fsz + 16) q → scratchRet c.m0 c.S q := fun {q} hq ↦ by
    rw [Sym.inRange_iff hnw, e16] at hq
    exact H.stk_iff.2 (by omega)
  have callStk : ∀ {m : MachineData}, rspOf m = F - 8#64 → ∀ {q}, scratchRet m Si q →
      F.toNat - 8 - Si ≤ q.toNat ∧ q.toNat < F.toNat := fun {m} hm {q} hq ↦ by
    unfold scratchRet at hq
    have e : (rspOf m - BitVec.ofNat 64 Si).toNat = F.toNat - 8 - Si := by
      rw [ProverAsm.Runtime.Fragment.sub_toNat (by rw [hm, e8]; omega), hm, e8]
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hq
    omega
  have callSub : ∀ {m : MachineData}, rspOf m = F - 8#64 → ∀ q, scratchRet m Si q → scratchRet c.m0 c.S q :=
      fun hm q hq ↦ by
    have := callStk hm hq
    exact H.stk_iff.2 (by omega)
  have hgb : gPowBlocks st.data.dmem = gPowBlocks c.m0.dmem := (N.tables he).2.2
  have htop : TopologyAt n st.data.dmem := by
    have h := N.ready.topo
    rw [K.cold] at h
    exact h
  have hstat : (∀ i < topoBytes, ¬ scratchRet c.m0 c.S (addrOf topologyLabel + BitVec.ofNat 64 i)) ∧
      ∀ i < 12, ¬ scratchRet c.m0 c.S (addrOf poolLabel + BitVec.ofNat 64 i) :=
    ⟨fun i hi ↦ (he.pool_byte (.inl (.inr (.inl (inRange_ofLt hi))))).1,
      fun i hi ↦ (he.pool_byte (.inl (.inr (.inr (.inl (inRange_ofLt hi)))))).1⟩
  have hw1 := hW.test
  have hw2 := hW.back
  unfold testOk at hw1
  unfold backOk at hw2
  split at hw1
  swap
  · cases hw1
  rename_i lv hrun1
  split at hw2
  swap
  · cases hw2
  rename_i lv' hrun2
  refine (cold_site_call hp hrun1 hw1 hrun2 hw2 hup hn K.lt K.link hpc A.rsp A.df hcold htop
    (fun i hi ↦ (N.stack he (frm (inRange_ofLt hi))).1) hnw (fun q hq ↦ (N.stack he (frm hq)).2.1)
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by decide) fun i hi h ↦ hstat.2 i hi (frm h)) (by omega) h8
    (fun m hm hd hk ↦ ?_) (fun b hb ↦ ?_) fun q hq hb ↦ ?_).map (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ h ↦ h)
    fun s b r hback ↦ ⟨r, hback, fun e ⟨_, _, σ', p, wp, ho, hpc2, hmem, E⟩ ↦ ?_⟩
  · -- the stack of the setup's call
    refine ⟨⟨by rw [hm, e8]; omega, by rw [hm, e8]; omega, fun i hi ↦ ?_⟩, fun q hq ↦ ?_, fun l hl i hi hq ↦ ?_, hd, ?_⟩
    · exact hk _ (N.stack he (callSub hm _ (inRange_ofLt hi))).1
    · have hq := callSub hm q hq
      obtain ⟨a1, a2⟩ := N.stack he hq
      exact ⟨a2.1, K.stack q hq, fun hx ↦ a2.2.2 0 (by omega) (.inr (by rw [N.lines 0 (by omega)]; exact hx))⟩
    · exact he.rtPre.2.2.2.2.2 l hl i hi (callSub hm _ hq)
    · rw [hm, e8]
      have := H.align
      omega
  · rw [hgb] at hb
    exact (N.live b).2 (gPowBlocks_live he.gTables.2 b hb)
  · rw [hgb] at hb
    exact (he.src q (.inr (.inr (.inr (.inl hb))))).1.off.2.2 0 (by omega) (.inr hq)
  cases ho
  refine ⟨s, b, σ', p, wp, rfl, hpc2, e.data, hmem, ?_⟩
  generalize s.data = m at E ⊢
  obtain ⟨iq, iq'⟩ := insert_get (d := e.data.dmem) (a := c.it) (v := 0)
  obtain ⟨im, im'⟩ := insert_get (d := m.dmem) (a := c.it) (v := 0)
  have hitw : ∀ q, InRange c.it 1 q → InRegions c.ws q := fun q h ↦
      ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
  have hself : InRange c.it 1 c.it := by unfold InRange; rw [BitVec.sub_self]; decide
  have hslot : ∀ q, InRange (F - 16#64) 16 q → scratch c.m0 c.S q := fun q hq ↦ by
    rw [Sym.inRange_iff (by unfold NoWrap at hnw; omega), e16] at hq
    unfold scratch
    rw [Sym.inRange_iff (by rw [ProverAsm.Runtime.Fragment.sub_toNat hrsp0]; omega),
        ProverAsm.Runtime.Fragment.sub_toNat hrsp0]
    omega
  have Nm : Now c σc c.sc.lines m.dmem := N.write he E.callKept E.callSame fun q hq ↦ .inl (hslot q hq)
  have itm : (m.dmem.get? c.it).isSome := Nm.mapped (he.wsUse _ (hitw _ hself)).1
  have Nm0 : Now c σc c.sc.lines (c.offTask m).dmem := Nm.write he (W := InRange c.it 1) (fun q hq ↦ by
      by_cases h : q = c.it
      · subst h; show ((m.dmem.insert c.it 0).get? c.it).isSome; rw [im]; rfl
      · show ((m.dmem.insert c.it 0).get? q).isSome; rw [im' q h]; exact hq)
    (fun q hq ↦ im' q fun h ↦ hq (h ▸ hself)) fun q hq ↦ .inr (hitw q hq)
  have su0 : SetUp proveImage c.rt Si σc σ' c.tb c.sc.off (c.sc.lines 0) n p wp (c.offTask m) (c.offTask e.data) :=
    E.up.reset E.cold K.link setup_sub_prove hn im' iq' (by
        show ((m.dmem.insert c.it 0).get? c.it).isSome; rw [im]; rfl)
      (iq.trans im.symm) rfl E.up.saved
  have hit := E.up.clear hn (E.cold.clear_inTask K.link setup_sub_prove)
  have he' : Entry (c.warm n σ' p wp (c.offTask e.data)) := he.warm K Nm0 (callSub E.callRsp) su0 hn (by
      refine wordAt_zero_iff.mpr fun i hi ↦ ?_
      obtain rfl : i = 0 := by omega
      rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _]
      exact iq) fun q hq ↦ hPl _ _ _ _ _ _ E.place q (poolBytes_congr (fun q hq ↦ iq' q fun h ↦
        hit.1 (.inl ⟨hn, .inr (.inl (by rw [← show q = c.tb + addrOf inTaskDtpoffLabel from h]; exact hq))⟩)) hq)
  -- the fill's own bytes across the setup
  have same : ∀ {q}, Clear σc c.tb c.sc.off (c.sc.lines 0) m q → (∀ o ∈ poolObjs, ¬ InRange (o.at c.tb).1 (o.at c.tb).2
      q) →
      ¬ (F.toNat - 8 - Si ≤ q.toNat ∧ q.toNat < F.toNat) → e.data.dmem.get? q = st.data.dmem.get? q :=
          fun {q} h1 h2 h3 ↦
    (E.up.kept.same q h1.mapped h1.own (fun hx ↦ h3 (callStk E.callRsp hx)) h2).trans (E.callSame q fun hx ↦ h3 (by
      rw [Sym.inRange_iff (by unfold NoWrap at hnw; omega), e16] at hx
      omega))
  have offStk : ∀ {q}, ¬ scratchRet c.m0 c.S q → ¬ (F.toNat - 8 - Si ≤ q.toNat ∧ q.toNat < F.toNat) := fun h hx ↦
      h (H.stk_iff.2 (by omega))
  have sfr : ∀ q, InRange F C.fsz q → e.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨h1, h2⟩ := K.clear_stack he Nm (H.frame_stk hq)
    exact same h1 h2 (by have := H.frame_iff.1 hq; omega)
  have sws : ∀ q, InRegions c.ws q → e.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    same (K.clear he Nm (he.wsUse q hq).1 (K.ws_objs hq)) (K.ws_objs hq) (offStk (he.wsUse q hq).1.stack)
  have ssr : ∀ q, c.Src q → e.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    same (K.clear he Nm (he.src q hq).1 (K.reads q hq)) (K.reads q hq) (offStk (he.src q hq).1.stack)
  have hret : retOf (c.warm n σ' p wp (c.offTask e.data)).m0 = retOf c.m0 := by
    have e1 : F + BitVec.ofNat 64 (C.fsz - 8) = rspOf c.m0 := BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat _ _ (by omega), eF]
      omega)
    have hrs : ∀ i < 8, InRange F C.fsz (rspOf c.m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [← e1, add_ofNat_add]
      exact inRange_ofLt (by omega)
    have hw0 : WordAt st.data.dmem (rspOf c.m0) 8 (wordOf st.data.dmem (rspOf c.m0) 8) :=
      ⟨fun i hi ↦ (N.stack he (H.frame_stk (hrs i hi))).1, rfl⟩
    rw [← A.saved.ret, e1]
    refine ProverAsm.Runtime.LibcWitness.retOf_word ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ _) (by decide))]
    refine hw0.of_agree fun i hi ↦ (iq' _ fun h ↦ ?_).trans (sfr _ (hrs i hi))
    exact (he.wsUse _ (hitw _ (h ▸ hself))).1.stack (H.frame_stk (hrs i hi))
  refine ⟨⟨hn, Nm, callSub E.callRsp, E.cold, E.stack, E.up, E.place, he', hret⟩, ?_⟩
  have rg := E.regs
  have hr : ∀ r ∈ C.nR :: C.hR :: C.envR.toList, r ∈ keptRegs := fun r h ↦ by
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 hW.regs r h)
    exact of_decide_eq_true e ▸ hx
  exact {
    rsp := E.rsp
    rbp := (rg .rbp (by simp [keptRegs])).trans A.rbp
    df := E.df
    tasks := (rg _ (hr _ List.mem_cons_self)).trans A.tasks
    height := (rg _ (hr _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans A.height
    envR := fun r hr' ↦ (rg r (hr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr')))).trans (A.envR r hr')
    lt := A.lt
    now := (Now.refl he').write he' (W := InRange c.it 1) (fun q hq ↦ by
        by_cases h : q = c.it
        · rw [h]; exact E.up.kept.kept _ itm (K.clear he Nm (he.wsUse _ (hitw _ hself)).1
            (K.ws_objs (hitw _ hself))).own
        · rw [← iq' q h]; exact hq)
      (fun q hq ↦ (iq' q fun h ↦ hq (h ▸ hself)).symm) fun q hq ↦ .inr (hitw q hq)
    env := by
      refine ⟨fillEnvAt_agree A.env.env he.winLen fun q hq ↦ ?_, A.env.data, A.env.ctx, A.env.frame, A.env.noWrap⟩
      by_cases hc : InRange y.ctx 96 q
      · rw [A.env.ctx] at hc
        obtain ⟨j, hj, rfl⟩ := inRange_split hc
        exact ssr _ (.inl (he.ctxReads j hj))
      · exact sfr q (A.env.frame q hq hc).1
    filled := usizeAt_agree A.filled fun i hi ↦ sws _ ⟨_, List.mem_append_right _ List.mem_cons_self, inRange_ofLt hi⟩
    saved := by
      have h := A.saved.agree h56 (fun q hq ↦ (N.stack he (H.frame_stk hq)).1) fun i _ h2 ↦ sfr _ (inRange_ofLt h2)
      exact ⟨h.regs, h.ret.trans hret.symm⟩ }

/-- **From the test of `POOL`, not set up, to the directive after it**, with the pool that the setup made; or to a stop
of the setup. -/
theorem cold_test {F : BitVec 64} (hF : F = rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) {y : FillEnv} {σc : RtState}
    {st : MachineState}
    (A : AtTest C c F y σc st) (hpc : st.pc = Host.addrOf (k + C.start)) (hn : 2 ≤ n) :
    Eventually (step1 Host.exe) (fun e ↦ Gs e ∨ (e.pc = Host.addrOf (k + s') ∧ ∃ σ' p wp m me, PoolMade c n Si Pl
        σc σ' p wp m me ∧
      AtTest (C.from s') (c.warm n σ' p wp (c.offTask me)) F y σ' e)) st :=
  (cold_test_call he K hN hC hp hW hup hPl hSi h8 hF A hpc hn).eventually (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ ↦ .inl)
    fun _ _ _ _ _ ⟨_, _, σ', p, wp, _, h1, me, _, h2⟩ ↦ .inr ⟨h1, σ', p, wp, _, me, h2⟩

/-- **The whole run in a process with no pool, with the setup's call and return named**, from `__tls_get_addr`'s return. -/
theorem cold_run_call {rt : Runtime} {F : BitVec 64} (hF : F = rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) {y : FillEnv} {σc : RtState}
    {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp) (hso : StopsOk Stp) (hbud : c.rt.budget ≤ Sd +
    drainFrame)
    (hmem : MemSpecs rt c.rt.budget) (hD : FillClaimAt c.rt Sd c.kind Stp) (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off)
    {st : MachineState}
    (A : AtHead C k c F y σc st) :
    SetupNamed c.rt Si c.tb c.sc.off n Pl Gs (fun o st ↦ (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ ColdPostBy c n Si Pl o st.data) ∨ Stp st) st := by
  refine NamedCall.pre (fn_head he hN hC hp hF A) fun s1 ⟨T1, hpc⟩ ↦ ?_
  have hth : threadsOf c.cold c.T = n := by rw [K.cold]; rfl
  rw [hth, Nat.mod_eq_of_lt K.lt] at hpc
  rcases hpc with ⟨hpc, hn⟩ | ⟨hpc, hfew⟩
  swap
  · refine .none ((lone_run he hN hC hp hF hst hmem hD T1 hpc).bind fun s2 h2 ↦ ?_)
    rcases h2 with h2 | h2
    · exact .done _ (.inr h2)
    · subst hF
      exact (fin_run he hN hC hp h2).mono fun _ h ↦ .inl ⟨h.1, h.2.1, .inl ⟨rfl, hfew, h.2.2⟩⟩
  refine (cold_test_call he K hN hC hp hW hup hPl hSi h8 hF T1 hpc hn).bind (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h)
    fun oc s2 ⟨t, b, σ', p, wp, ho, hpc2, me, hme, hM, T2⟩ ↦ ?_
  cases ho
  have he' := hM.entry
  have hN' : Fits C (c.warm n σ' p wp (c.offTask me)) Sd := ⟨hN.align, hN.room, hN.vt, hN.tramp, hN.slots⟩
  have hN2 : Fits (C.from s') (c.warm n σ' p wp (c.offTask me)) Sd := ⟨hN.align, hN.room, hN.vt, hN.tramp, hN.slots⟩
  have h0 := hC.site
  have hs : (C.from s').toSiteC.Ok := ⟨hW.pub, h0.opn, h0.fixed, h0.fin, h0.kn, h0.chk, h0.wait, h0.last, h0.rel,
      h0.cert, h0.slots, h0.frW, h0.relW,
    h0.env, h0.waits, h0.lslot⟩
  refine (pool_run he' hN2 hp hF hC.size hs hC.rbp rfl hst hso hbud (hD.dispatch hdr) T2 hpc2 hn).bind fun s3 h3 ↦ ?_
  rcases h3 with h3 | h3
  · exact .done _ (.inr h3)
  subst hF
  have h4 : AtFin C k (c.warm n σ' p wp (c.offTask me)) (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) s3 :=
    ⟨h3.pc, h3.rsp, h3.rbp, h3.df, h3.now, h3.filled, ⟨h3.saved.regs, h3.saved.ret⟩, h3.cols⟩
  exact (fin_run he' hN' hC hp h4).mono fun _ h ↦ .inl ⟨h.1.trans hM.ret, h.2.1, .inr ⟨t, b, _, me, rfl, hme, hM, h.2.2⟩⟩

/-- **The whole run in a process with no pool**, from `__tls_get_addr`'s return. -/
theorem cold_run {rt : Runtime} {F : BitVec 64} (hF : F = rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) {y : FillEnv} {σc : RtState}
    {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp) (hso : StopsOk Stp) (hbud : c.rt.budget ≤ Sd +
    drainFrame)
    (hmem : MemSpecs rt c.rt.budget) (hD : FillClaimAt c.rt Sd c.kind Stp) (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off)
    {st : MachineState}
    (A : AtHead C k c F y σc st) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ ColdPost c n Si Pl
        st.data) ∨
      Stp st ∨ Gs st) st :=
  (cold_run_call he K hN hC hp hW hup hPl hSi h8 hF hst hso hbud hmem hD hdr A).eventually (fun _ h ↦ h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.post⟩) .inl) (fun _ h ↦ .inr (.inr h))
    fun _ _ _ _ _ h ↦ h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.post⟩) .inl

end

#guard_axioms cold_test_call
#guard_axioms cold_run_call
#guard_axioms cold_test
#guard_axioms cold_run
#guard_axioms ColdPostBy.post

end

end ProverAsm.Layout.TableFill
