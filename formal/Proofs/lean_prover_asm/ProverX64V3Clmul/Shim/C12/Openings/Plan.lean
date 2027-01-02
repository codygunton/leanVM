import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.WaitFacts
import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.DispatchAbort
import ProverX64V3Clmul.Shim.C12.JoinedReleaseTarget
import ProverX64V3Clmul.Runtime.Threads.Pool.SiteKit
import ProverAsm.Contract.Prove.InTaskOff
import ProverAsm.Heavy

/-!
# C12.13 at `Plan::new`'s dispatch in `execute_once`

`lock_released`: from the dispatch's lock (`AtLock`, directive 262) the run is at the store that opens the dispatch, where every premise
of `Deployment.C12.Target.joinedDispatchRelease` holds, the claims' safety among them (`plan_safe`); so its end holds there (`Released`): the
wait, the release and the pool ready again, or a stop of a claim. The opening is also in the pool's form (`SiteAtOpen`). The result that it names is a task's slot: the number of the
streams' ids in the task's part, and its flag.

`to_plan_released`: the same from the head of the dispatch (directive 244), with the setups done, two threads or more and two tasks or
more; the claims' only stop is a refused allocation.
-/

namespace Deployment.C12.Openings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite (Pt AtCall at_open at_call callView openCtx openStates PrivW FrW waitCtx JobEnd ReadOnly static_byte apart_of frW_frame)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady InRegions)
open ProverAsm.Model.Execute (RHint numberTask)
open ProverX64V3Clmul.DispKit (DispSite DispCode DispCtx DispPool unEnv)
open ProverX64V3Clmul.Runtime (AllocAbort JoinAt)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoVt)

/-- **The end of `joinedDispatchRelease`** from the opening `o`: a stop of a claim; or the end of the wait with the lock held and the result
`expected` at `out`, then the release, the pool ready again, and the result safe from late workers. -/
def Released [Host] {code : List Directive} {K : DispSite} (D : DispCode code K) (k : Nat) (c : DispCtx) (σ : RtState)
    (Stp : MachineState → Prop) (out : BitVec 64) (expected : List UInt8) (o : MachineState) : Prop :=
  let p := c.X.p
  let wp := c.X.wp
  let T := c.X.T
  let lock := p + BitVec.ofNat 64 poolDispatchLock
  let result := fun (s : RtState) (d : DataMem) ↦
    BytesAt d out expected ∧ ∀ q, InRange out expected.length q → ¬ s.own q ∧ ¬ LateFree s wp T c.X.tbs q
  Eventually (step1 Host.exe) (fun u ↦ Stp u ∨ u.pc = Host.addrOf (k + D.un) ∧
    WordAt u.data.dmem lock 4 1 ∧ WordAt u.data.dmem c.X.it 1 1 ∧
    ∃ j < entryClosed, Waited p j u.data.dmem ∧ ∃ σ' ls, result σ' u.data.dmem ∧
      Eventually (step1 Host.exe) (fun st ↦
        st.pc = Host.addrOf (k + K.done) ∧ rspOf st.data = c.base + 16#64 ∧ st.data.df = false ∧ Waited p j st.data.dmem ∧
        WordAt st.data.dmem c.X.it 1 0 ∧ WordAt st.data.dmem lock 4 0 ∧
        WordAt st.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 4 0 ∧
        WordAt st.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0 ∧
        SameThreads σ σ' ∧ RtAt c.rt σ' st.data.dmem ∧
        PoolReady σ' T p wp c.X.cell ⟨c.X.tbs, c.X.off, ls⟩ st.data.dmem ∧ result σ' st.data.dmem ∧
        (∀ σ'' d'', Late c.rt T wp c.X.tbs σ' st.data.dmem σ'' d'' → BytesAt d'' out expected)) u) o

/-- The nine bytes of a task's slot from its offset 40: the number of the streams' ids, and the flag. -/
def partBytes (part : List (String × Nat) × List Nat × Bool) : List UInt8 :=
  (List.range 8).map (fun i ↦ UInt8.ofNat (part.2.1.length / 256 ^ i)) ++ [UInt8.ofNat part.2.2.toNat]

theorem partBytes_at {N : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {h : PartHdr} {part : List (String × Nat) × List Nat × Bool}
    (hp : PartIn N d a h part) : BytesAt d (a + 40#64) (partBytes part) := by
  obtain ⟨-, -, -, ⟨-, -, h3, -⟩, -, -, h7⟩ := hp.1
  have e1 : a + 24#64 + 16#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [e1] at h3
  intro i hi
  have hl : (partBytes part).length = 9 := by simp [partBytes]
  by_cases h8 : i < 8
  · rw [h3.byte h8]
    simp [partBytes, h8]
  · obtain rfl : i = 8 := by omega
    have h := h7.byte (i := 0) (by decide)
    rw [BitVec.add_zero] at h
    rw [show a + 40#64 + BitVec.ofNat 64 8 = a + 48#64 by rw [BitVec.add_assoc]; rfl, h]
    simp [partBytes]

theorem plan_plain : site.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

section
variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat} {tb cell : BitVec 64} {off T : Nat}
  {σs : RtState} {ms : MachineData} {r r1 : RtState} {H H1 M Hq : BitVec 64 → Prop} {g : Nat → BitVec 64} {st s : MachineState} {d1 : MachineData} {t : Option GPowHdr}
  {p wp : BitVec 64} {sc : Scratches} {bl : List Region} {hp : Nat → BitVec 64}

/-- The kit's context at the dispatch: the pool, the thread's block, the scratches. -/
abbrev planCtx (rt : Runtime) (c : Call) (T : Nat) (p wp cell : BitVec 64) (sc : Scratches) : DispCtx :=
  eoCtx rt c ⟨T, p, wp, sc.tbs 0 + addrOf inTaskDtpoffLabel, cell, 0, sc.tbs, sc.off⟩

/-- `IN_TASK` is off the runtime at the lock: none of its memory, in no GOT slot, in no worker's scratch. -/
theorem it_off (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r1 H1 d1.dmem) (A : AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t s) :
    OffRt r1 T sc.tbs sc.off sc.lines (tb + addrOf inTaskDtpoffLabel) := by
  obtain ⟨-, i2, i3⟩ := it_img R
  have hT := A.T2
  refine ⟨i2, i3, fun i hi hx ↦ hx.elim (fun hx ↦ ?_) fun hx ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [A.names.1, A.names.2.1, scratchCell_obj R.img.loader.scratch] at hx
      exact obj_disjoint R.img.link (setupObj_in R.img.sub scratch_obj) (setupObj_in R.img.sub inTask_obj) (by decide +kernel) hx
        (ProverAsm.Runtime.inRange_self Nat.one_pos)
    · exact (A.names.2.2.2.1 hT).cells i h0 hi _ hx (.inr (.inr (.inl (by rw [A.names.1]))))
  · exact stat_off_live R A.voc (.inr (.inr (.inr (.inl (ProverAsm.Runtime.inRange_self Nat.one_pos))))) _ (line_live A.names hi hx) hx

set_option maxHeartbeats 1600000 in
/-- **From the lock to the opening of `Plan::new`'s dispatch, where C12.13's premises hold**: so the wait and the release follow
(`Released`), with the result of task `i`, or a stop of a claim. -/
theorem lock_released (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (E : Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T)
    (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data) (hH : EoHints c nc hs ctrl N hp) (hG : EoGot c nc hs hp) (hro : EoPlanRo c)
    (hvt : EoVt c) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hbud : rt.budget ≤ Sd + drainFrame) {stop : MachineState → Prop} (hst : StopsOk stop)
    (hd : DrainSpecMachine rt Sd cell off) (hcl : ∀ tb', ClosFns rt Sd tb' stop) (A : AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t s)
    {i : Nat} (hi : i < (eoPlan c g hs.length).tasks) :
    Eventually (step1 Host.exe) (fun o ↦ ProverAsm.Runtime.X64.DispSite.AtOpen site k rt r1 T p wp cell sc (entAt c s.data.dmem) [] (siteF c) sc.lines r1 s.data o ∧
      ProverAsm.Threads.Pool.SiteAtOpen site.row k rt Sd T cell p (siteF c) (planJob (eoPlan c g hs.length)) (fun d ↦ ∀ q, planJ s.data.dmem (eoPlan c g hs.length) (eoLists nc hs) hp q → d.get? q = s.data.dmem.get? q) o
        (site.row.view k Sd T p wp (siteF c) r1.thr o.data) ∧
      Released eoD k (planCtx rt c T p wp cell sc) r1 stop ((eoPlan c g hs.length).slot i + 40#64)
        (partBytes (numberTask (taskHints (eoLists nc hs) i))) o) s := by
  have R1 := E.real
  have hS8 : 8 ≤ c.S := by omega
  have hT := A.T2
  have P := lock_pt (rt := rt) he A.st R1 A.voc A.mem A.names hT (Sd := Sd) (by omega) fun q hq hx ↦ area_heapish he hvt.2 hq (E.heap hHq hrt hk (.inl hx))
  have L := lock_plan he he2 hA R E hHq hrt hk hH hG hro hvt (Sd := Sd) (by omega) A
  have hready := (lock_ready A.st R1 A.voc A.mem A.names hT).1
  have hd' : DrainSpecMachine rt Sd cell sc.off := by rw [A.names.2.1]; exact hd
  have hit := it_off R1 A
  have hits : ¬ OnStk c (tb + addrOf inTaskDtpoffLabel) := it_offstk R1
  have JT := L.jobTo hd' (stop := stop) fun _ ↦ hcl _
  have hW : ∀ q, (eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks q → ¬ scratchRet (entAt c s.data.dmem) (c.S + frameSize) q ∧
      ¬ PoolBytes r1 T p wp cell sc.tbs s.data.dmem q := fun q hq ↦ ⟨(L.wr q hq).2.1, (L.wr q hq).1.pool⟩
  have hstat : ¬ DispatchStatics cell (tb + addrOf inTaskDtpoffLabel) := by
    rw [A.voc.cellEq]
    exact R1.img.link.inTask_statics proveImage_statics
  have hitp : ¬ InRange p poolBytes (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ (hready.1.2.1 hT).itApart (by rw [A.names.1]; exact ⟨hT, .inl hx⟩)
  have hitl : ¬ LateFree r1 wp T sc.tbs (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ by
    rcases (late_pool P hx).2.2 with hx | hx
    · exact (hready.1.2.1 hT).itApart (by rw [A.names.1]; exact ⟨hT, .inr (.inl hx)⟩)
    · exact (hready.2.2.2.1 hT).1 (by rw [A.names.1]; exact hx)
  -- a slot's byte is not `IN_TASK`
  have slotIt : ∀ q, (eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks q → q ≠ tb + addrOf inTaskDtpoffLabel := fun q hq ↦ by
    have hin := slot_in hq
    obtain ⟨a1, a2, a3, a4, -⟩ := block_free he hHq hrt (mem_chBlk (pos_of_in hin)) hin
    rintro rfl
    exact (quiet_byte R E A.st a1 a2 a3 a4).2.2.2 ((A.mem _).2 (.inl (obj_held A.voc R1.img.loader.scratch inTask_obj (ProverAsm.Runtime.inRange_self Nat.one_pos))))
  obtain ⟨n1, n2, n3⟩ := siteF_nums he
  have hF : frameSize = 2896 := rfl
  have hfr := kit_frame (rt := rt) (X := ⟨T, p, wp, sc.tbs 0 + addrOf inTaskDtpoffLabel, cell, 0, sc.tbs, sc.off⟩) he hS8
  have hfrS : ∀ q, InRange (c.fr.base - 8#64) 2912 q → OnStk c q := fun q hq ↦
    (kit_stk (rt := rt) (X := ⟨T, p, wp, sc.tbs 0 + addrOf inTaskDtpoffLabel, cell, 0, sc.tbs, sc.off⟩) he hS8).1 (hfr.frame_stk hq)
  have hn2 : 2 ≤ (eoPlan c g hs.length).tasks := A.n2
  refine (at_open site_ok hp' P A.pc A.st.rsp A.st.df).mono fun o O ↦ ?_
  have AC := at_call site_ok P O JT.toJobSt
  refine ⟨O, ProverAsm.Runtime.X64.DispSite.siteAtOpen plan_plain P O AC hbud fun _ h ↦ h, ?_⟩
  have DA := AC.dispatchAt site_ok hp' P O hbud hst
  obtain ⟨μ, hopen⟩ := DA.opened
  obtain ⟨hpR, -, -, -⟩ := AC.keeps site_ok
  have hsafe := plan_safe L (fun _ ↦ hcl _) DA AC.jview AC.map fun stk mem ↦
    ⟨fun q hq ↦ by rw [AC.jview q hq]; exact (JT.byte q hq).mapped, AC.bytes (fun q _ hx ↦ noPriv hx) stop stk mem, JT.reads, fun c' q hc hq ↦
      ⟨(JT.writes c' q hc hq).1, AC.free (fun q hq ↦ (AC.own q (.inl hq)).1) stop stk mem q (JT.writes c' q hc hq).1 (JT.writes c' q hc hq).2⟩⟩
  have hsaved : ∀ st, openStates site k p wp (siteF c) T Sd r1.thr o.data st → st.pc = Kraken.label! drainLabel →
      rspOf st.data = rspOf (callView site k p wp (siteF c) T Sd r1.thr o.data) → reg st.data .rdi = p →
      ∀ g, calleeSaved g = true → st.data.regs.get64 g = (callView site k p wp (siteF c) T Sd r1.thr o.data).regs.get64 g :=
    Open.saved_of (K := (openCtx site p wp (siteF c) T Sd r1.thr o.data).seen site.fins (Host.addrOf (k + site.ret)) o.data)
      (by show (reg (callView site k p wp (siteF c) T Sd r1.thr o.data) .rdi).toNat % 128 = 0; rw [AC.rdim]; exact AC.align) AC.rdim AC.rspm
  generalize callView site k p wp (siteF c) T Sd r1.thr o.data = m at AC DA hopen hpR hsafe hsaved
  have hjob : eoK.job (planCtx rt c T p wp cell sc) (eoPlan c g hs.length).tasks = planJob (eoPlan c g hs.length) := by
    have e : c.fr.base - 8#64 + BitVec.ofNat 64 608 = (eoPlan c g hs.length).env := by
      rw [L.env]
      show _ = c.fr.base + 8#64 + 592#64
      bv_omega
    show (⟨c.fr.base - 8#64 + BitVec.ofNat 64 608, _, _, _⟩ : Job) = _
    rw [e]
    rfl
  -- a byte of the stack from the frame up, in the view
  have up : ∀ q, OnStk c q → (siteF c).toNat ≤ q.toNat → m.dmem.get? q = o.data.dmem.get? q := fun q hq hle ↦ AC.view q fun h ↦ by
    have np : ¬ InRange p poolBytes q := fun hx ↦ (P.pool_byte P.since (P.pool_in hx)).1 hq
    have h8 : (siteF c - 8#64).toNat = (siteF c).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
    rcases h with h | h | h | h
    · rw [Sym.inRange_iff (by rw [h8]; omega), h8] at h
      omega
    · exact np (Nat.lt_of_lt_of_le h (by decide))
    · exact np (BarFix.sub h (by decide) (by decide))
    · exact noPriv h
  have hitv : m.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 1 := by
    refine (AC.view _ fun h ↦ ?_).trans ((O.keep _ hitp fun h ↦ hits (P.frame (frW_frame site_ok h)).1).trans A.st.it)
    rcases h with h | h | h | h
    · refine hits ((onStk_iff he).2 ?_)
      have h8 : (siteF c - 8#64).toNat = (siteF c).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
      rw [Sym.inRange_iff (by rw [h8]; omega), h8] at h
      omega
    · exact hitp (Nat.lt_of_lt_of_le h (by decide))
    · exact hitp (BarFix.sub h (by decide) (by decide))
    · exact noPriv h
  have hpnw : p.toNat + 640 ≤ 2 ^ 64 := AC.poolN.1
  -- the `Pool`'s words from the lock up
  have pw : ∀ {a n v : Nat}, 392 ≤ a → a + n ≤ 640 → WordAt o.data.dmem (p + BitVec.ofNat 64 a) n v → WordAt m.dmem (p + BitVec.ofNat 64 a) n v :=
    fun {a n v} h1 h2 hw ↦ hw.of_agree fun j hj ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hin : InRange p poolBytes (p + BitVec.ofNat 64 (a + j)) := ProverAsm.Runtime.inRange_add (show a + j < 640 by omega)
      have e : (p + BitVec.ofNat 64 (a + j)).toNat = p.toNat + (a + j) := toNat_add_ofNat _ _ (by omega)
      refine AC.view _ fun h ↦ ?_
      rcases h with h | h | h | h
      · refine (P.pool_byte P.since (P.pool_in hin)).1 ((onStk_iff he).2 ?_)
        have h8 : (siteF c - 8#64).toNat = (siteF c).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
        rw [Sym.inRange_iff (by rw [h8]; omega), h8] at h
        omega
      · rw [Sym.inRange_iff (by omega), e] at h; omega
      · rw [Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), e] at h; omega
      · exact noPriv h
  have gnp : ∀ q, InRange (addrOf globalPanicCountLabel) 8 q → ¬ InRange p poolBytes q := fun q h1 h2 ↦
    P.ro_pool (.inr (.inr (.inr h1))) ⟨hT, .inl h2⟩
  have hjoin : JoinAt p m.dmem :=
    { entry := AC.entry
      exited := AC.exited
      lock := pw (by decide) (by decide) O.pub.lock
      poison := pw (by decide) (by decide) O.poison
      panicLock := pw (by decide) (by decide) O.mutex
      payload := pw (by decide) (by decide) O.payload
      mapped := fun j hj ↦ (firm_byte P O AC (.inl (P.pool_in (ProverAsm.Runtime.inRange_add hj)))).1
      nw := hpnw
      noPanic := WordAt.of_agree (d := s.data.dmem) hready.1.2.2.2.2.2.2.2.2 fun j hj ↦
        have hq := ProverAsm.Runtime.inRange_add (a := addrOf globalPanicCountLabel) hj
        view_same P O AC (static_byte (.inr hq)) (gnp _ hq)
      panicNw := P.gpc }
  have itg : ¬ InRange (addrOf globalPanicCountLabel) 8 (tb + addrOf inTaskDtpoffLabel) := fun h ↦
    obj_disjoint R1.img.link (setupObj_in R1.img.sub panic_obj) (setupObj_in R1.img.sub inTask_obj) nofun h (ProverAsm.Runtime.inRange_self Nat.one_pos)
  have hwf : (unEnv eoK (planCtx rt c T p wp cell sc) p m).WFRo := by
    have e1 : ∀ q, InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q → q = tb + addrOf inTaskDtpoffLabel := fun q h ↦ by
      rw [A.names.1] at h
      exact BarFix.one h
    have a01 : Apart (c.fr.base - 8#64) 2912 (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 :=
      apart_of (by decide) (by decide) fun q h1 h2 ↦ hits (e1 q h2 ▸ hfrS q h1)
    have a02 : Apart (c.fr.base - 8#64) 2912 p 640 := apart_of (by decide) (by decide) fun q h1 h2 ↦
      (P.pool_byte P.since (P.pool_in h2)).1 (hfrS q h1)
    have a03 : Apart (c.fr.base - 8#64) 2912 (addrOf globalPanicCountLabel) 8 := apart_of (by decide) (by decide) fun q h1 h2 ↦
      (P.pool_byte P.since (static_byte (.inr h2))).1 (hfrS q h1)
    have a12 : Apart (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 p 640 := apart_of (by decide) (by decide) fun q h1 h2 ↦ hitp (e1 q h1 ▸ h2)
    have a13 : Apart (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 (addrOf globalPanicCountLabel) 8 := apart_of (by decide) (by decide) fun q h1 h2 ↦ itg (e1 q h1 ▸ h2)
    have a23 : Apart p 640 (addrOf globalPanicCountLabel) 8 := apart_of (by decide) (by decide) fun q h1 h2 ↦ gnp q h2 h1
    refine Env.wf_of_ro (env := unEnv eoK (planCtx rt c T p wp cell sc) p m)
      ⟨⟨fun j hj ↦ (firm_byte P O AC (.inr (hfrS _ (ProverAsm.Runtime.inRange_add hj)))).1, hfr.frame_nw⟩,
        ⟨fun j hj ↦ by
          obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
          show (m.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel + 0#64)).isSome = true
          rw [BitVec.add_zero, A.names.1, hitv]; rfl, BitVec.isLt _⟩,
        ⟨hjoin.mapped, hpnw⟩, ⟨hjoin.noPanic.1, P.gpc⟩, trivial⟩ ?_
    intro r0 r0' b b' n0 n0' hr hne h1 h2
    have hr4 : r0 < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r0' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr3 : r0 ≠ 3 := fun e ↦ hr (by rw [e]; exact List.mem_singleton_self 3)
    rcases (show r0 = 0 ∨ r0 = 1 ∨ r0 = 2 by omega) with rfl | rfl | rfl <;> cases h1 <;>
      rcases (show r0' = 0 ∨ r0' = 1 ∨ r0' = 2 ∨ r0' = 3 by omega) with rfl | rfl | rfl | rfl <;> cases h2 <;>
      first
        | exact absurd rfl hne
        | exact a01
        | exact a02
        | exact a03
        | exact a12
        | exact a13
        | exact a23
        | exact ProverX64V3Clmul.Trace.apart_symm a01
        | exact ProverX64V3Clmul.Trace.apart_symm a02
        | exact ProverX64V3Clmul.Trace.apart_symm a12
  have fw : ∀ {a v : Nat}, a + 8 ≤ 40 → WordAt o.data.dmem (siteF c + BitVec.ofNat 64 a) 8 v → WordAt m.dmem (siteF c + BitVec.ofNat 64 a) 8 v :=
    fun {a v} ha hw ↦ hw.of_agree fun j hj ↦ by
      have e : (siteF c + BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat = (siteF c).toNat + (a + j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      exact up _ ((onStk_iff he).2 (by rw [e]; omega)) (by rw [e]; omega)
  have hit1 : WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 1 := wordAt_of_digits (by decide) fun j hj ↦ by
    rw [show j = 0 by omega, BitVec.add_zero, A.names.1]
    exact hitv
  have hitW : WordAt m.dmem (c.fr.base - 8#64 + BitVec.ofNat 64 24) 8 (sc.tbs 0 + addrOf inTaskDtpoffLabel).toNat := by
    rw [A.names.1]
    have h := A.st.slot
    rw [show c.fr.base + BitVec.ofNat 64 16 = siteF c + BitVec.ofNat 64 8 by show _ = c.fr.base + 8#64 + _; bv_omega] at h
    rw [show c.fr.base - 8#64 + BitVec.ofNat 64 24 = siteF c + BitVec.ofNat 64 8 by show _ = c.fr.base + 8#64 + _; bv_omega]
    refine fw (by decide) (h.of_agree fun j hj ↦ ?_)
    have e : (siteF c + BitVec.ofNat 64 8 + BitVec.ofNat 64 j).toNat = (siteF c).toNat + (8 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    refine O.keep _ (fun hx ↦ (P.pool_byte P.since (P.pool_in hx)).1 ((onStk_iff he).2 (by rw [e]; omega))) fun ⟨w, hw, hx⟩ ↦ ?_
    have hb : 16 ≤ w.1 ∧ w.1 + w.2 ≤ 40 := (show ∀ w ∈ site.frW, 16 ≤ w.1 ∧ w.1 + w.2 ≤ 40 by decide) w hw
    have e2 : (siteF c + BitVec.ofNat 64 w.1).toNat = (siteF c).toNat + w.1 := toNat_add_ofNat _ _ (by omega)
    rw [Sym.inRange_iff (by rw [e2]; omega), e2, e] at hx
    omega
  have hlockW : WordAt m.dmem (c.fr.base - 8#64 + BitVec.ofNat 64 40) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat := by
    rw [show c.fr.base - 8#64 + BitVec.ofNat 64 40 = siteF c + BitVec.ofNat 64 24 by show _ = c.fr.base + 8#64 + _; bv_omega]
    exact fw (by decide) (O.pub.guard 24 (by simp [site]))
  -- the result's bytes are a slot's
  have outS : ∀ q, InRange ((eoPlan c g hs.length).slot i + 40#64) (partBytes (numberTask (taskHints (eoLists nc hs) i))).length q →
      (eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks q := fun q hq ↦ by
    have hl : (partBytes (numberTask (taskHints (eoLists nc hs) i))).length = 9 := by simp [partBytes]
    rw [hl] at hq
    exact plan_slot_in L.mem.slotsNW i hi q (BarFix.sub (k := 40) hq (by decide) (by decide))
  have e1 : eoD.un = 320 := rfl
  have e2 : eoK.back = 300 := rfl
  have hall := List.all_eq_true.mp Window.wait_regs
  have hrel := Deployment.C12.Target.joinedDispatchRelease_holds eoD k (eoPlan c g hs.length).tasks Sd (planCtx rt c T p wp cell sc) r1 sc.lines s.data.dmem m o [] []
    (PrivW site (siteF c)) (openStates site k p wp (siteF c) T Sd r1.thr o.data) μ (orCause allocN stop) ((eoPlan c g hs.length).slot i + 40#64)
    (partBytes (numberTask (taskHints (eoLists nc hs) i)))
  refine Eventually.mono (hrel (by rw [← A.names.1] at hstat; exact hstat) hp' (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hn2 hSd hfr rfl hd' hready (by rw [hjob]; exact AC.pre) AC.rdim AC.cellEq AC.rtAt AC.tls AC.loc
    (by rw [hjob]; exact AC.there) (by rw [hjob]; exact AC.room) hjoin hwf hit1 ?itW ?lkW
    (fun q hq ↦ ⟨by show q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel; rw [A.names.1]; exact slotIt q (outS q hq), fun hx ↦ (hW q (outS q hq)).2 (P.pool_in hx)⟩) hopen ?ok AC.ret hsaved ?kn ?chk
    ?le ?last ?regs (orCause_ok allocN_ok hst) fun short stk mem hP ↦ ?safe) fun u h ↦ h.imp_left fun h ↦ h.stop allocN_here ((hcl 0#64).1 u)
  case kn => exact fun r v (h : List.lookup r ([] : List (Reg64 × Nat)) = some v) ↦ absurd (h.symm.trans List.lookup_nil) nofun
  case chk =>
    rw [e1, e2]
    exact Window.wait_check
  case le =>
    rw [e1, e2]
    exact fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1
  case itW => exact fun _ ↦ hitW
  case lkW => exact fun _ ↦ hlockW
  case last =>
    rw [e1, e2]
    exact Window.wait_last
  case ok =>
    exact ⟨hpR, nofun, by show p.toNat + (poolExited + 8) ≤ 2 ^ 64; unfold poolExited; omega, fun _ h ↦ absurd h List.not_mem_nil,
      fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  case regs =>
    rw [e1, e2]
    intro a ha t d hs'
    have h := (Bool.and_eq_true_iff.mp (hall (20, a) ha)).2
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact absurd rfl (of_decide_eq_true h)
    have hreg := fun y hy ↦ hs'.regs y (Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy)))
    have h1 : d.regs.get64 .rsp = Quiet.Ctx.ini ⟨p, m, .r15, []⟩ .rsp + BitVec.ofNat 64 0 := hreg (.rsp, .ini .rsp 0) (by simp [Window.waitRegs])
    have h2 : d.regs.get64 .r15 = Quiet.Ctx.ini ⟨p, m, .r15, []⟩ .r15 + BitVec.ofNat 64 0 := hreg (.r15, .ini .r15 0) (by simp [Window.waitRegs])
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h1
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right nofun] at h2
    refine ⟨?_, h2.trans hpR, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
    refine h1.trans ?_
    show rspOf m + 8#64 = c.fr.base - 8#64 + 16#64
    rw [AC.rspm, BitVec.sub_add_cancel, kit_rsp]
  case safe =>
    obtain ⟨X, Inv, fp, h⟩ := hsafe short stk mem hP
    rw [hjob]
    refine ⟨DA.slots stk mem, X, Inv, fp, @Safe.post_mono (Host.because short) _ _ _ _ _ _ h fun γ M1 h1 j hj d hd σ' d' hl ↦ ?_⟩
    obtain ⟨⟨l', J⟩, hw, hid⟩ := h1 j hj d hd σ' d' hl
    have stp := J.step
    have hlf : ∀ q, LateFree σ' wp T sc.tbs q → LateFree r1 wp T sc.tbs q := fun q h ↦ h.imp_left (lateMem_same stp.2.2.2.2.2.2)
    have offU : ∀ q, q = sc.tbs 0 + addrOf inTaskDtpoffLabel ∨ InRange p poolBytes q → (m.dmem.get? q).isSome ∧ OffRt r1 T sc.tbs sc.off sc.lines q := fun q hq ↦ by
      rcases hq with rfl | hq
      · rw [A.names.1]; exact ⟨by rw [hitv]; rfl, hit⟩
      · exact firm_byte P O AC (.inl (P.pool_in hq))
    have keepS : ∀ q, OnStk c q → (siteF c).toNat ≤ q.toNat → d'.get? q = m.dmem.get? q := fun q hq hle ↦
      end_keep P O AC hW J (.inr ⟨hq, hle⟩) (fun hc ↦ (P.pool_byte P.since (P.pool_in (hc.elim (fun h ↦ BarFix.sub h (by decide) (by decide))
        fun h ↦ h.elim (fun h ↦ BarFix.sub h (by decide) (by decide)) fun h ↦ BarFix.sub h (by decide) (by decide)))).1 hq)
        fun hx ↦ (P.pool_byte P.since (late_pool P hx).1).1 hq
    have wordS : ∀ a q, 16 ≤ a → a + 8 ≤ 48 → InRange (c.fr.base - 8#64 + BitVec.ofNat 64 a) 8 q → d'.get? q = m.dmem.get? q := fun a q h1 h2 hq ↦ by
      have e : (c.fr.base - 8#64 + BitVec.ofNat 64 a).toNat = (siteF c).toNat + (a - 16) := by
        rw [show c.fr.base - 8#64 + BitVec.ofNat 64 a = siteF c + BitVec.ofNat 64 (a - 16) by
          obtain ⟨b, rfl⟩ : ∃ b, a = 16 + b := ⟨a - 16, by omega⟩
          rw [Nat.add_sub_cancel_left, BitVec.ofNat_add, ← BitVec.add_assoc]
          exact congrArg (· + BitVec.ofNat 64 b) (kit_rsp c), toNat_add_ofNat _ _ (by omega)]
      rw [Sym.inRange_iff (by rw [e]; omega), e] at hq
      exact keepS q ((onStk_iff he).2 (by omega)) (by omega)
    refine ⟨⟨?_, fun q hq ↦ ?_⟩, stp.1, stp.2.2.2.2.2.2, ⟨l', stp.2.1, fun q hq ↦ end_off J (offU q hq).1 (offU q hq).2⟩, fun q hq hm ↦ ?_, fun q hq ↦ ?_,
      fun q hq ↦ end_fixed P O AC hW J hq, end_woken P O AC hw, end_ids P O AC hid, fun b hb h ↦ end_live P rfl J hb h, fun j h0 hj ↦ end_thr P J h0 hj⟩
    · obtain ⟨hh, _, -, -, hparts⟩ := J.val
      exact partBytes_at (hparts i hi)
    · have hS := outS q hq
      have hb := (L.wr q hS).1
      exact ⟨(end_off J (by rw [AC.map]; exact hb.mapped) hb.off).1, fun hx ↦ hb.pool (late_pool P (hlf q hx)).1⟩
    · refine J.kept q (not_rtMem (sc := sc) hm ?_) hm
      rcases hq with hq | hq | hq | hq
      · exact (firm_byte P O AC (.inr (hfrS q hq))).2
      · exact (offU q (.inl hq)).2
      · exact (offU q (.inr hq)).2
      · exact (firm_byte P O AC (.inl (static_byte (.inr hq)))).2
    · rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩ | hq | ⟨hq, h1, h2⟩
      · exact wordS 24 q (by decide) (by decide) hq
      · exact wordS 40 q (by decide) (by decide) hq
      · have hq : q = tb + addrOf inTaskDtpoffLabel := by rw [← A.names.1]; exact hq
        subst hq
        refine J.loc _ ?_ fun hx ↦ slotIt _ hx rfl
        rintro (h | h | h | h)
        · obtain ⟨a1, a2⟩ := low_call P AC (show scratchRet m (Sd + drainFrame) (tb + addrOf inTaskDtpoffLabel) by unfold scratch at h; unfold scratchRet; unfold InRange at h ⊢; omega)
          exact hits ((onStk_iff he).2 (by omega))
        · rw [AC.rdim] at h
          exact hitp (h.elim (fun h ↦ BarFix.sub h (by decide) (by decide)) fun h ↦ h.elim (fun h ↦ BarFix.sub h (by decide) (by decide)) fun h ↦
            BarFix.sub h (by decide) (by decide))
        · exact hitl h
        · exact not_rtMem (by rw [hitv]; rfl) hit h
      · exact end_keep P O AC hW J (.inl (P.pool_in hq)) (fun h ↦ h.elim h2 h1) fun hx ↦ (late_pool P hx).2.1 hq

/-- **`Plan::new`'s dispatch from its head** (244), with the setups done, two threads or more and two tasks or more: the run is at the opening,
where C12.13's premises hold, so its end follows, with a refused allocation as the claims' only stop. -/
theorem to_plan_released (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data)
    (hk : c.fr.Keeps st.data) (hH : EoHints c nc hs ctrl N hp) (hG : EoGot c nc hs hp) (hro : EoPlanRo c) (hvt : EoVt c) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hbud : rt.budget + 656 ≤ Sd) (hd : DrainSpecMachine rt Sd cell off) (hcode : OnceCode) (ht : TopologyAt T st.data.dmem) (hu : ¬ PoolUninit st.data.dmem)
    (hT : 2 ≤ T) (hT64 : T < 2 ^ 64) (hn : 2 ≤ (hs.length + 1023) / 1024) {i : Nat}
    (hi : i < (eoPlan c g hs.length).tasks) :
    Eventually (step1 Host.exe) (fun o ↦ ∃ (r1 : RtState) (p wp : BitVec 64) (sc : Scratches) (s : MachineData),
      ProverAsm.Runtime.X64.DispSite.AtOpen site k rt r1 T p wp cell sc (entAt c s.dmem) [] (siteF c) sc.lines r1 s o ∧
      ProverAsm.Threads.Pool.SiteAtOpen site.row k rt Sd T cell p (siteF c) (planJob (eoPlan c g hs.length)) (fun d ↦ ∀ q, planJ s.dmem (eoPlan c g hs.length) (eoLists nc hs) hp q → d.get? q = s.dmem.get? q) o
        (site.row.view k Sd T p wp (siteF c) r1.thr o.data) ∧
      Released eoD k (planCtx rt c T p wp cell sc) r1 AllocAbort ((eoPlan c g hs.length).slot i + 40#64)
        (partBytes (numberTask (taskHints (eoLists nc hs) i))) o) st := by
  have hS : 8 ≤ c.S := by omega
  refine (enter_ends hp' he he2 hS hA R ht).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨-, h1⟩ | h1
  · rw [Nat.mod_eq_of_lt hT64] at h1; omega
  refine (lock_of_setups_same hp' he hS R hT64 ht hu h1).bind fun s2 h2 ↦ ?_
  obtain ⟨r1, H1, d1, E, -, p, wp, sc, M, t, A⟩ := h2
  exact (lock_released hp' he he2 hA R E hHq hrt hk hH hG hro hvt hSd (by omega) allocAbort_ok hd (once_claim hcode hbud fun _ h ↦ h) A hi).mono
    fun o h ↦ ⟨r1, p, wp, sc, s2.data, h⟩

end

#guard_axioms to_plan_released

end Deployment.C12.Openings
