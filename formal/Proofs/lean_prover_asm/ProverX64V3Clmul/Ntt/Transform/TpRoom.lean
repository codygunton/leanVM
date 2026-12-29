module

public import ProverX64V3Clmul.Ntt.Transform.AtRoom
public import ProverX64V3Clmul.Ntt.Transform.TpPool
public import ProverX64V3Clmul.Ntt.Transpose.JobAlone
public import ProverAsm.Runtime.LibcWitness.ClaimsAlone
import ProverAsm.Heavy

/-!
# `transform`'s transpose on the pool's path, with room in the heap

On a host of the witness's library the dispatch is one claim's run on the caller's thread. The claims' runtime has a
library whose allocations do not fail while the heap has room (`RoomLib`). So the dispatch meets no stop, and it leaves
the room that its claim did not use.

- `Call.PoolT.transposed_room`: from the cut at 305 to the entry of `drain`, and from there to the end of the wait
  (`Call.Transposed`).

This `drain` is a stand-in. Nothing here is a theorem on the pinned `drain`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Ntt.Transpose (Shared segs scratchMost tlm_lone TlmEnd)

set_option Elab.async false

@[expose] public section

/-- The room that the transpose's one claim takes: each of its segments asks for at most the largest scratch. -/
def Call.tpRoom (c : Call) : Nat := segs ⟨0, c.tcap.tiles, 0⟩ * alignedRoom (scratchMost c.tcap)

end

public section

variable [Host] {k kl kt kr ka kf : Nat} {lt lo lp : Option String} {c : Call} {Sc S a : Nat} {it : BitVec 64}
  {Rm : Nat → Runtime}

/-- **`transform`'s transpose on the pool, with room**: from directive 305 to the call of `drain`, and to the end of the
wait, with room for `a` bytes left. -/
theorem Call.PoolT.transposed_room
    (hl : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) kl)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true) (hfx : ∀ S, FutexWakeSpec S)
    (L : RoomLib c.rt Rm (c.sc.tbs 0)) (hbud : ∀ r, (Rm r).budget = c.rt.budget)
    (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (H : c.Entry it)
    (hI : (Rm (c.tpRoom + a)).Inv c.σ c.m0.dmem) (hSc : Sc + 624 ≤ c.S) (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 304 ≤ S)
    (hneed : c.tcap.need < 2 ^ 55) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 ((c.on (Rm (c.tpRoom + a)) (2 ^ 64)).PoolT Sc it) g s
      (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st0 => st0.pc = Kraken.label! drainLabel ∧ Eventually (step1 Host.exe) (fun st =>
      ∃ σ m, (c.on (Rm a) (2 ^ 64)).Transposed it k S σ s.data.dmem m st) st0) s := by
  have H0 := H.on hI
  have hp0 := H0.pre
  have hp := H.pre
  have hsh := H.offShared
  have hs := H.pub
  have hv := H.tp
  have hin := H.inl
  have ht := H.tls
  obtain ⟨σ, hlv, h0⟩ := Call.PoolT.site hp0 hSc hsh H0.pub hv.vt hA
  have hA' : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own) :=
    { hA with p := Call.PoolT.on (r := c.rt) (s := c.Ss) hA.p (L.weak _) }
  have h : PoolSite tileSite c it c.sc.lines σ s.data := h0.on (r := c.rt) (s := c.Ss) (L.weak _)
  have hJ := Call.PoolT.job hp hA'
  have hrl := hA.p.1.plan.noLanes
  have htl : ∀ q, TlsByte q → s.data.dmem.get? q = c.m0.dmem.get? q := fun q hq =>
    hA'.p.1.mem.far_same hp hSc (ht.stack q hq) (ht.own q hq) (ht.src q hq) (ht.inTask q hq)
      (BarFix.mapped ht.index.1 hq)
  refine (h0.to_drain hk tileSite_ok hp0 H0.pub hv.vt hS (by have := hbud (c.tpRoom + a); omega) hA.pc).bind
    fun o ⟨m, E0⟩ => ?_
  have E : DrainEntry tileSite c it k S c.sc.lines σ s.data.dmem o m :=
    E0.on (r := c.rt) (s := c.Ss) (L.weak _) (hbud _).symm
  have hDA0 := (E0.dispatchAt hk tileSite_ok hp0 H0.pub hv.vt hS h0).noStop
  have hDA := E.dispatchAt hk tileSite_ok hp hs hv.vt hS h
  have hout : Host.addrOf (k + tileSite.ret + tileSite.out) = Host.addrOf (k + 366) :=
    congrArg (fun i => Host.addrOf i) (Nat.add_assoc k 347 19)
  -- the job's site, on the caller's own stack
  let stk : Nat → BitVec 64 := fun _ => rspOf m - 16#64
  obtain ⟨hstk, halign, -⟩ := id hDA.pre
  obtain ⟨P, -⟩ := placed_own (T := c.T) (σ := σ) hstk halign
  obtain ⟨hsite, hmsg⟩ := E.tlm_site h hJ hp hrl hs hv hin ht htl hS hroom
    (fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil)
    (fun _ h => ProverAsm.Runtime.X64.Reserve.AtHandleError.atStop h) rfl (hDA.entry stk m.dmem)
    (hDA.pool stk m.dmem) P
  have two := hDA.there.two
  have hT1 : 1 ≤ c.T := by omega
  have hsub : ∀ {m0 : MachineData}, rspOf m0 = rspOf m - 16#64 → ∀ q, scratchRet m0 S q →
      scratch m (S + drainFrame) q := fun e q => callee_scratch e
  have hstkO : ∀ q, scratch m (S + drainFrame) q → OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q := fun q h =>
    hDA.loc q (scratch_scratchRet h)
  have hstM : ∀ q, scratch m (S + drainFrame) q → (m.dmem.get? q).isSome := fun q h =>
    mapped_of_scratchRet hstk (scratch_scratchRet h)
  have hstart : ∀ q, StartMem σ c.T c.sc.tbs q → OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q := fun q h =>
    (hDA.there.far q (.inr (.inr (.inr (.inl (.inl h)))))).1
  have hRt : ∀ {q}, OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q → (m.dmem.get? q).isSome →
      ¬ RtMem σ c.T c.sc.lines m.dmem q := fun {q} h1 h2 h => by
    rcases h with h | h | ⟨i, hi, h⟩
    · exact h1.1 h
    · exact ProverAsm.Runtime.not_none_of_some h2 h
    · exact h1.2.2 i hi (.inr h)
  have hpool : ∀ q, PoolMem (reg m .rdi) c.wp c.T m.dmem q → OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q ∧
      ¬ scratchRet m (S + drainFrame) q := fun q h => hDA.there.far q (.inl h)
  have hcnt : ∀ q, Counts (reg m .rdi) q → PoolMem (reg m .rdi) c.wp c.T m.dmem q := fun q h =>
    ⟨two, .inl (counts_pool h)⟩
  have hcm : ∀ q, Counts (reg m .rdi) q → (m.dmem.get? q).isSome := fun q h =>
    h.elim hDA.entry0.1.isSome_of_inRange hDA.exited0.1.isSome_of_inRange
  -- a byte of the output is none of the pool's
  have hoB : ∀ q, InRange c.tcap.out (8 * c.tcap.outLen) q → ¬ InRange (reg m .rdi) poolBytes q ∧
      ¬ PoolMem (reg m .rdi) c.wp c.T m.dmem q ∧ ¬ scratch m (S + drainFrame) q ∧ ¬ InRange (rspOf m) 8 q :=
    fun q hq => by
      obtain ⟨b1, -, -, b4, -⟩ := hsite.bytes q (.inr hq)
      refine ⟨fun h => b4 (.inl (.inl h)), fun h => b4 (.inl (.inr (.inl ?_))), fun h => b1 (.inl (.inr h)),
        fun h => hsite.fixed q hq (.inr (.inr (.inr (.inr (.inl h)))))⟩
      have e : Disp.wp (c.tdisp S σ m (tileSite.waitCtx c.pool m).Slot AtStop stk m.dmem) = c.wp := there_wp hDA.there
      show PoolMem _ (Disp.wp (c.tdisp S σ m (tileSite.waitCtx c.pool m).Slot AtStop stk m.dmem)) _ _ _
      rw [e]
      exact h
  have hn : 0 < c.tcap.tiles := by
    have h1 : 2 ≤ c.tpTasks := hA.p.2.1
    rw [hJ.tiles]
    omega
  have hclaim : ClaimOf 1 c.tcap.tiles ⟨0, c.tcap.tiles, 0⟩ := ⟨hn, Nat.le_refl _, Nat.one_pos⟩
  have hWo : ∀ q, c.tcap.ClaimW ⟨0, c.tcap.tiles, 0⟩ q → InRange c.tcap.out (8 * c.tcap.outLen) q := fun q hq =>
    ProverX64V3Clmul.Ntt.Transpose.TCapture.claim_out hJ.geometry hJ.outWrap hclaim hq
  -- what the claim may write is the output or none of what the site keeps
  have keepW : ∀ {m0 : MachineData}, rspOf m0 = rspOf m - 16#64 → Kept m.dmem m0.dmem → ∀ q,
      LoneW ((c.tdisp S σ m (tileSite.waitCtx c.pool m).Slot AtStop stk m.dmem).one m0.dmem) c.tcap.ClaimW
        ⟨0, c.tcap.tiles, 0⟩ m0 q → InRange c.tcap.out (8 * c.tcap.outLen) q ∨ scratch m (S + drainFrame) q ∨
          InRange (scratchCell (c.sc.tbs 0) c.sc.off) scratchCellBytes q ∨ RtMem σ c.T c.sc.lines m.dmem q :=
    fun e hk q hq => by
      rcases hq with hq | hq | hq | hq
      · exact .inl (hWo q hq)
      · exact .inr (.inl (hsub e q hq))
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (Disp.one_rtMem (D := c.tdisp S σ m (tileSite.waitCtx c.pool m).Slot AtStop stk m.dmem)
          hT1 hk hq)))
  have hn0 : 0 < c.tpTasks := by rw [← hJ.tiles]; exact hn
  refine (dispatch_called hl hno hfx hDA0 hn0
    (E := fun d => ∃ m0 σ' lines', AloneAt (Rm (c.tpRoom + a)) S c.T c.sc.tbs c.tlmJob c.cell σ m m0 ∧
      c.tcap.ClaimQ s.data.dmem ⟨0, c.tcap.tiles, 0⟩ [] d ∧
      SameOutside m0.dmem d (LoneW ((c.tdisp S σ m (tileSite.waitCtx c.pool m).Slot AtStop stk m.dmem).one m0.dmem)
        c.tcap.ClaimW ⟨0, c.tcap.tiles, 0⟩ m0) ∧
      RtStep (Rm a) c.T c.sc.tbs c.sc.off σ c.sc.lines σ' lines' m0 { m0 with dmem := d } ∧
      NewLiveIn σ σ' c.T c.sc.lines lines' [] ∧ (∀ p, InHole p → (m0.dmem.get? p).isNone → (d.get? p).isNone) ∧
      KeptOff (RtMem σ c.T c.sc.lines m0.dmem) m0.dmem d) fun m0 hm0 => ?_).mono
    fun st0 ⟨hpc0, hrun⟩ => ⟨hpc0, hrun.mono fun st h' => ?_⟩
  · -- the claim
    obtain ⟨hcp, hrsp, hsame, hkept, hrt0⟩ := id hm0
    have htls0 : TlsScratch σ c.T c.sc.tbs c.sc.off c.sc.lines m0.dmem := tlsScratch_congr hDA.tls hkept
      fun i hi q hq => hsame q (fun h => (hstkO q h).2.2 i hi (.inl hq)) fun h => (hstart q h).2.2 i hi (.inl hq)
    have he : ∀ q, Shared c.tcap (c.fr 176) q → m0.dmem.get? q = m.dmem.get? q := fun q hq => by
      obtain ⟨b1, -, -, b4, -⟩ := hsite.bytes q (.inl hq)
      exact hsame q (fun h => b1 (.inl (.inr h))) fun h => b4 (.inl (.inr (.inr (.inr (.inr ⟨two, h⟩)))))
    have hsite1 := hsite.one hT1 ⟨L.weak _ _ _ hrt0.1, hrt0.2⟩ htls0 hkept he
    have hmsg1 := hmsg.one hsite he
    obtain ⟨p1, p2, p3, p4, p5, -, p7, -, -, p10⟩ := hcp
    have run := tlm_lone hkt hkr hka hkf hsite1 hmsg1 hneed (c := ⟨0, c.tcap.tiles, 0⟩) (m0 := m0)
      (by rw [hJ.tiles] at hclaim ⊢; exact hclaim) rfl L hsite1.ok
      ⟨p1, p2, by rw [hJ.tiles]; exact p3, p4, p5, fun _ _ hx => hx, p7, trivial, trivial, p10⟩ hrsp
      (fun _ => by
        show WordAt m0.dmem (c.sc.tbs 0 + addrOf workerIdDtpoffLabel) 8 0
        rw [← hDA.cellEq]
        exact p7) rfl (T := c.T) hT1 htls0
      (fun w hw _ q hq => ⟨fun hx => (hsite.bytes q (.inr (hWo q hx))).2.2.2.2 w hw hq, fun hx =>
        (hstkO q (hsub hrsp q hx)).2.2 w hw (.inl hq)⟩) (a := a) hrt0.1
    refine run.mono fun st ⟨F, σ2, hσ2⟩ => .inl ⟨F.pc, F.rsp, F.regs, F.df, ?_, fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨bs, σ', lines', hQ, hst, hnew, hhole, hkd⟩ := F.run
      obtain rfl : bs = [] := hQ.1
      exact ⟨m0, σ', lines', hm0, hQ, F.same, ⟨⟨L.room _ _ _ _ hσ2 hst.1.1, hst.1.2⟩, hst.2⟩, hnew, hhole, hkd⟩
    · -- the site's slots, the counts and the return address
      refine F.same q fun hx => ?_
      have hx := keepW hrsp hkept q hx
      have hfix : OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q ∧ (m.dmem.get? q).isSome ∧
          ¬ scratch m (S + drainFrame) q ∧ ¬ InRange c.tcap.out (8 * c.tcap.outLen) q := by
        rcases hq with ⟨_, ho, _⟩ | h | h
        · exact absurd ho List.not_mem_nil
        · exact ⟨(hpool q (hcnt q h)).1, hcm q h, fun h' => (hpool q (hcnt q h)).2 (scratch_scratchRet h'),
            fun h' => (hoB q h').1 (counts_pool h)⟩
        · obtain ⟨i, hi, rfl⟩ := InRange.offset h
          exact ⟨hDA.loc _ (slot_scratchRet hstk hi), mapped_of_scratchRet hstk (slot_scratchRet hstk hi),
            ret_off_scratch hstk.1 hstk.2.1 h, fun h' => (hoB _ h').2.2.2 h⟩
      obtain ⟨o1, o2, o3, o4⟩ := hfix
      rcases hx with hx | hx | hx | hx
      · exact o4 hx
      · exact o3 hx
      · exact o1.2.2 0 hT1 (.inl hx)
      · exact hRt o1 o2 hx
    · obtain ⟨_, _, _, _, _, _, _, hkd⟩ := F.run
      exact hkd q (fun h => hRt (hstkO q hq) (hstM q hq) (rtMem_back hkept h)) (hkept q (hstM q hq))
  -- the end of the wait
  obtain ⟨hpc, hI, hw, d, ⟨m0, σ', lines', hm0, hQ, hso, hst, hnew, hhole, hkd⟩, -, hsd⟩ := h'.resolve_left id
  obtain ⟨-, b2, b3, b4⟩ := hm0.back hDA0 hst hhole hkd hw hsd
  have hen : ∀ {q}, InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q → InRange (reg m .rdi) poolBytes q :=
    fun h => entry_pool h
  refine ⟨σ, m, hpc.trans hout, hI, ⟨0, hw⟩, ⟨o, E0.on (L.mono (Nat.le_add_left _ _)) ((hbud _).trans (hbud _).symm)⟩,
    ⟨σ', lines', ⟨fun i hi j hj => ?_, b2, hnew, b3, b4, fun q hq => ?_⟩⟩, .of_kept fun q hq => ?_,
    ⟨_, rfl, hlv, h0.on (L.mono (Nat.le_add_left _ _))⟩⟩
  · exact (hQ.frame (d' := st.data.dmem) fun q hq => hsd q fun h => (hoB q (hWo q hq)).1 (hen h)).2 i (Nat.zero_le _) hi
      j hj
  · simp only [not_or] at hq
    obtain ⟨⟨n1, -, n3, n4⟩, n5, n6, n7⟩ := hq
    refine (hsd q fun h => n3 (.inl h)).trans ((hso q fun hx => ?_).trans (hm0.same q n1 fun h => n4 (.inl (.inl h))))
    rcases keepW hm0.rsp hm0.kept q hx with hx | hx | hx | hx
    · exact n7 hx
    · exact n1 hx
    · exact n6 ⟨0, hT1, hx⟩
    · exact n5 hx
  · -- the workers' array
    have ha : PoolMem (reg m .rdi) c.wp c.T m.dmem q := ⟨two, .inr (.inl hq)⟩
    obtain ⟨o1, o2⟩ := hpool q ha
    have hma := live_mapped hDA.rtAt hDA.there.live.2.1 hq
    refine (hsd q fun h => arr_pool hDA.rtAt hDA.there hq (hen h)).trans ((hso q fun hx => ?_).trans
      (hm0.same q (fun h => o2 (scratch_scratchRet h)) fun h => ((hDA.there.late two) q (.inl h)).2.1 hq))
    rcases keepW hm0.rsp hm0.kept q hx with hx | hx | hx | hx
    · exact (hoB q hx).2.1 ha
    · exact o2 (scratch_scratchRet hx)
    · exact o1.2.2 0 hT1 (.inl hx)
    · exact hRt o1 hma hx

end

#guard_axioms Call.PoolT.transposed_room

end ProverX64V3Clmul.Ntt.Transform
