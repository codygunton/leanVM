module

public import ProverX64V3Clmul.Pool.FinishCall.View

/-!
# A dispatch of `finish`, from its lock to its join's end (x86-64)

Both dispatches of `finish` run the same path: the lock and the job's words (`pub_open`), the pool's contract from the
opening store to the end of the wait (`ClaimRunIn.dispatch`), and the join (`disp_join`).

- `SiteCode`: the four certificates of one site (`OpenCode`, `WindowCode`, `WaitCode`, `OutCode`) fit together.
- `JobAt`: what the job's bytes must be, in the memory at which the job is complete.
- `site_opened`: the site's way from the opening to `drain`'s call (`QuietOpen`) and the call's state (`CallAt`).
- `site_dispatch`: the whole path.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-- **One site's certificates fit together**: the window starts at the opening store, the wait after the window's call,
the join at the wait's end; the lock's address is in the same frame word. -/
structure SiteCode (L : OpenCode) (W : WindowCode) (V : WaitCode) (J : OutCode) : Prop where
  opn : W.opn = L.opn
  ret : W.cert.call + 1 = V.ret
  out : J.out = V.ret + 17
  lo : L.lo = J.lo
  lo_ge : 72 ≤ J.lo

/-- The fixups' site. -/
theorem fixSite : SiteCode fixOpen fixWindow fixWait fixOut := ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- The count pass's site. -/
theorem cntSite : SiteCode cntOpen cntWindow cntWait cntOut := ⟨rfl, rfl, rfl, rfl, by decide⟩

section
variable [Kraken.Labels]

/-- **What the job's bytes are** in the memory `d` at which the job is complete, with the pool ready at `m0`: the
claims' bytes `B` are data memory, off the pool's bytes, the runtime's state and `drain`'s stack; a claim reads `B` and
the C library's GOT slots, and writes bytes of `B` off the frame, the vtable's slot and what a worker's start only
reads. -/
structure JobAt (vt : Label) (S Sd T : Nat) (R cell p wp : BitVec 64) (σ0 σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (sc : Scratches) (d0 d : DataMem) (B : BitVec 64 → Prop)
    (W Rd : Claim → BitVec 64 → Prop) : Prop where
  mapped : ∀ q, B q → (d.get? q).isSome
  pool : ∀ q, B q → ¬ PoolBytes σ0 T p wp cell sc.tbs d0 q
  rt : ∀ q, B q → OffRt σ T sc.tbs sc.off lines q
  low : ∀ q, B q → ¬ wakeSt R (Sd + drainFrame) q
  reads : ∀ c q, Rd c q → B q ∨ CallGot q
  writes : ∀ c q, W c q → B q ∧ ¬ stk R S q ∧ ¬ InRange (vtA vt + BitVec.ofNat 64 vtableCall) 8 q ∧ ¬ ThreadRo q

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {L : OpenCode} {W : WindowCode} {V : WaitCode} {J : OutCode} {tr : Label}
  {S Sw Sd S0 T n : Nat} {R it cell p wp : BitVec 64} {σ σ0 : RtState} {lines : Nat → BitVec 64 × Nat}
  {sc : Scratches} {rs : List (BitVec 64 × Nat)} {d : DataMem} {m0 : MachineData}

omit [Host] in
/-- A window has no slot of its own. -/
theorem WindowCode.own0 (W : WindowCode) {o : Nat} (h : o ∈ W.cert.own) : False := by
  unfold Open.Cert.own at h
  rw [W.rd0, W.wr0] at h
  exact absurd h List.not_mem_nil

/-- **The site at the opening store**, for the shared check of the way to `drain`'s call: its addresses (`Ctx.Ok`) and
its memory (`Mem`). `m` is the state of the call. -/
theorem open_ctx {lo : Nat} {vt : Label} {ret : Int64}
    (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) {o m : MachineData}
    (ho : OpenSt lo vt R p n d o) (hlo : lo + 8 ≤ 2448) (hC : CallAt lo vt S R p n ret d m)
    (hth : PoolThere Sd T sc.tbs sc.off cell σ lines (siteJob vt tr R n) wp m) :
    (siteCtx W Sd R p wp T σ o).Ok ∧ Open.Mem (siteCtx W Sd R p wp T σ o) o.dmem := by
  have hT := hI.two
  have hy := hI.hyp
  have hpp := hI.pool
  have hF := hy.frame
  have hanw := (PoolAt.array hpp.pre.pool).2
  have hsame : ∀ q, InRange (R + BitVec.ofNat 64 lo) 8 q ∨ InRange p poolBytes q → stk R S q ∨ InRange p poolBytes q :=
    fun q h ↦ h.imp_left (hF.win_stk (lo := lo) hlo (by decide))
  have hrt : RtAt rt σ o.dmem := RtAt.of_same hy.rt ho.kept ho.same (fun q hq ↦ (hI.wrote_off (hsame q hq)).1)
    fun l hl i hi hq ↦ (hsame _ hq).elim (hy.got l hl i hi) fun hq ↦ hpp.pre.got l hl i hi ⟨hT, .inl hq⟩
  -- The workers' array and its address are the job's memory's.
  have harr : ∀ q, InRange (p + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange wp (workerBytes * T) q →
      o.dmem.get? q = d.get? q := fun q hq ↦ by
    rcases hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ : ∃ j < 8, q = p + BitVec.ofNat 64 (poolWorkers + j) := by
        refine ⟨_, hq, ?_⟩
        rw [← add_ofNat_add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      exact ho.poolKeep _ (by unfold poolWorkers poolBytes; omega) (by unfold OpenOff poolWorkers; omega)
    · exact ho.same q fun h ↦ (hsame q h).elim (hpp.lowPool q ⟨hT, .inr (.inl hq)⟩)
        (not_inRange_of_apart hpp.pre.workers (PoolAt.bytes hpp.pre.pool).2 hanw hq)
  have hL := hI.since.trans (CallSince.write ho.kept hanw harr)
  have hpw := PoolAt.workers hpp.pre.pool
  have hlow := hF.lo
  have hsd := hy.sd
  refine ⟨Open.ctx_ok_of (K := siteCtx W Sd R p wp T σ o) hrt hth hC.rdi hC.rsp rfl rfl hpp.pre.workers
    (fun q hq ↦ (hI.stkOff q (hC.scratch_stk hy hq)).2.1) ?_ (fun _ h ↦ (W.own0 h).elim)
    (fun _ h ↦ (W.own0 h).elim) fun _ ⟨_, h, _⟩ ↦ (W.own0 h).elim,
    Open.mem_of (K := siteCtx W Sd R p wp T σ o) hrt (since_facts hT hI.entry hL hI.live).live rfl ?_ ?_ ?_
    (fun _ ⟨_, h, _⟩ ↦ (W.own0 h).elim) fun q hq ↦ ho.kept q (hy.lowOk q (wakeSt_stk hF hsd hq)).1⟩
  · show Sd + drainFrame + 8 ≤ R.toNat
    omega
  · show 24 * T ≤ 2 ^ 64
    unfold NoWrap workerBytes at hanw
    omega
  · exact wordAt_pool ho.poolKeep (by decide) (fun j hj ↦ by unfold OpenOff poolWorkers; omega) hpw.1
  · exact wordAt_pool ho.poolKeep (by decide) (fun j hj ↦ by unfold OpenOff poolWorkersLen; omega) hpw.2

/-- **From the opening store to `drain`'s call**: the call's state, the site's way to it, and that way's states keep the
callee-saved registers. -/
theorem site_opened (hp : Placed code k) (hS : SiteCode L W V J)
    (hI : DispIn L.vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) {o : MachineState}
    (hpc : o.pc = Host.addrOf (k + L.opn)) (ho : OpenSt L.lo L.vt R p n d o.data) :
    ∃ (m : MachineData) (Q : MachineState → Prop), CallAt J.lo L.vt S R p n (Host.addrOf (k + V.ret)) d m ∧
      (∃ μ, QuietOpen Host.exe rt Sd T wp σ (waitCtx p m).Slot (fun _ ↦ False) o m Q μ) ∧
      ∀ st₀, Q st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
        ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g := by
  have hpp := hI.pool
  have hC := callAt (W := W) L.lo_lt hI.hyp hpp hI.two ho (Host.addrOf (k + W.cert.call + 1))
  obtain ⟨hK, hM⟩ := open_ctx (W := W) hI ho L.lo_lt hC (hC.there hI)
  have hvr := Open.viewRegs_get (K := siteCtx W Sd R p wp T σ o.data) (fin := W.fin) o.data.regs
  have hal : (reg ((siteCtx W Sd R p wp T σ o.data).view W.fin (Host.addrOf (k + W.cert.call + 1)) o.data)
      .rdi).toNat % 128 = 0 := by
    rw [hC.rdi]
    exact hpp.pre.align
  have hgen : Open.Bytes o.data.dmem p 8 (BitVec.ofNat 64 (wordOf o.data.dmem p 8)) := by
    have hw : WordAt o.data.dmem p 8 (wordOf o.data.dmem p 8) :=
      ⟨fun i hi ↦ ho.kept _ ((PoolAt.bytes hpp.pre.pool).1 i (Nat.lt_of_lt_of_le hi (by decide))), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hsat := Open.sat_open (K := siteCtx W Sd R p wp T σ o.data) (pR := .rbp) (ps := []) hM ho.rsp ho.rbp rfl hgen
    (fun _ h ↦ (W.own0 (List.mem_append_left _ h)).elim) (fun _ h ↦ absurd h List.not_mem_nil) ho.df
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  obtain ⟨v, hv, hw⟩ := hpp.pre.closed
  have hq := Open.quietOpen_view (K := siteCtx W Sd R p wp T σ o.data) (rt := rt) (S := Sd) (σ := σ)
    (slot := (waitCtx p ((siteCtx W Sd R p wp T σ o.data).view W.fin (Host.addrOf (k + W.cert.call + 1)) o.data)).Slot)
    (priv := fun _ ↦ False) hfrag hK W.chk W.fixed (hpc.trans (by rw [hS.opn])) hsat rfl rfl hI.budget hpp.pre.align
    (fun _ ⟨_, h, _⟩ ↦ (W.own0 (List.mem_append_left _ h)).elim)
    (fun _ ↦ ⟨False.elim, fun ⟨_, h, _⟩ ↦ (W.own0 (List.mem_append_right _ h)).elim⟩)
    ⟨v, hv, wordAt_pool ho.poolKeep (by decide) (fun j hj ↦ by unfold OpenOff poolEntry; omega) hw⟩
  rw [← hS.lo, ← hS.ret, ← Nat.add_assoc]
  exact ⟨_, _, hC, ⟨_, hq⟩, Open.saved_of
    (K := (siteCtx W Sd R p wp T σ o.data).seen W.fin (Host.addrOf (k + W.cert.call + 1)) o.data) hal hvr.1 hvr.2.1⟩

/-- **The job's bytes at `drain`'s call** (`JobOk`), from their places at the job's memory (`JobAt`). -/
theorem JobAt.jobOk {vt : Label} {lo : Nat} {ret : Int64} {m : MachineData} {B : BitVec 64 → Prop}
    {Wc Rd : Claim → BitVec 64 → Prop} (hB : JobAt vt S Sd T R cell p wp σ0 σ lines sc m0.dmem d B Wc Rd)
    (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) (hC : CallAt lo vt S R p n ret d m)
    {stop : MachineState → Prop} {stk' : Nat → BitVec 64} {mem : DataMem} :
    JobOk (dispOf rt Sd T sc.tbs sc.off (siteJob vt tr R n) cell σ lines 0 m (waitCtx p m).Slot (fun _ ↦ False) stop
      stk' mem) B Rd Wc := by
  have hlow : ∀ {q}, B q → ¬ scratchRet m (Sd + drainFrame) q := fun hq h ↦ hB.low _ hq (by
    unfold scratchRet at h
    rwa [hC.rsp] at h)
  refine ⟨fun q hq ↦ hC.kept q (hB.mapped q hq), fun q hq ↦ ?_, fun c q _ hr ↦ hB.reads c q hr, fun c q _ hw ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := free_byte (job := siteJob vt tr R n) (S' := Sd) (c0 := 0) (stk := stk') (mem := mem)
      (slot := (waitCtx p m).Slot) (priv := fun _ ↦ False) (stop := stop) hI.two hI.entry (hC.since hI) hC.rdi
      (hB.pool q hq) (hB.rt q hq).2.1 not_false
    exact ⟨fun h ↦ hlow hq (ProverX64V3Clmul.Trace.scratchRet_of_scratch h), h2, h1, hB.rt q hq⟩
  · obtain ⟨hq, h1, h2, h3⟩ := hB.writes c q hw
    exact ⟨hq, free_write (hB.pool q hq) (hB.rt q hq).2.1 h2
      (fun h ↦ hlow hq (BarFix.ret (hC.pre hI.hyp hI.pool hI.two).1 h).1)
      (fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) h3⟩

/-- **A dispatch of `finish`**, for either site, from `POOL`'s test to the join's end: with two threads at least, from
the memory `d` at which the job is complete (`DispIn`, `JobAt`) and a claim's confined walk, a claim stops, or the join
ends in `DispEnd`, next to the state `m` of `drain`'s call. -/
theorem site_dispatch (hp : Placed code k) (hS : SiteCode L W V J)
    (hI : DispIn L.vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) (hroom : CounterRoom T n 0)
    (hn : n < 2 ^ 64) (hit : WordAt d (R + 64#64) 8 it.toNat) (hd : DrainSpecMachine rt Sd cell sc.off)
    {Inv : DataMem → Prop} {B : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {Wc Rd : Claim → BitVec 64 → Prop} {stop : MachineState → Prop} (hstop : StopsOk stop)
    (hrun : ClaimRunIn rt Sd T (siteJob L.vt tr R n) cell Inv B eff Wc Rd stop) (hc : Confined eff Wc Rd cell)
    (hap : ∀ c c', ClaimOf T n c → ClaimOf T n c' → RangesApart c c' → ∀ q, Wc c q → ¬ Wc c' q ∧ ¬ Rd c' q)
    (hB : JobAt L.vt S Sd T R cell p wp σ0 σ lines sc m0.dmem d B Wc Rd)
    (hInv : ∀ m, CallAt J.lo L.vt S R p n (Host.addrOf (k + V.ret)) d m → ∀ c d', ClaimOf T n c →
      (∀ q, Rd c q ∨ Wc c q → d'.get? q = m.dmem.get? q) → (∀ q, B q → (d'.get? q).isSome) → Inv d')
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + L.start)) (hrsp : reg st.data .rsp = R)
    (hdf : st.data.df = false) (hdm : st.data.dmem = d) (hnS : NVal L.nS R n st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨ st'.pc = Host.addrOf (k + J.fin) ∧
      ∃ m d1 σ' lines', CallAt J.lo L.vt S R p n (Host.addrOf (k + V.ret)) d m ∧
        DispEnd rt Sd T (siteJob L.vt tr R n) eff sc.tbs sc.off σ lines R it p wp m st'.data d1 σ' lines') st := by
  have hT := hI.two
  refine Eventually.bind (pub_open hp L hI.hyp hI.pool hT hn hpc hrsp hdf hdm hnS) fun o ⟨hpo, ho⟩ ↦ ?_
  obtain ⟨m, Q, hC, hop, hsv⟩ := site_opened hp hS hI hpo ho
  have hA := dispatchAt hp V hI hC hroom hop hsv hstop
  refine Eventually.bind (ClaimRunIn.dispatch hd hA hrun hc hap (fun _ _ ↦ hB.jobOk hI hC) (hInv m hC))
    fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, hQ, ⟨j, hw⟩, ⟨σ', lines', hE⟩, hwk⟩
  · exact .done _ (.inl h1)
  rw [hC.rdi] at hw
  refine (disp_join (Wr := fun q ↦ ∃ c, Wc c q) hp V J hS.out hS.lo_ge hI hit hC hpc1 hQ hw hE hwk hc
    (fun c _ h ↦ ⟨c, h⟩) fun q ⟨c, h⟩ ↦ ?_).mono fun st' ⟨h1, h2⟩ ↦ .inr ⟨h1, m, _, σ', lines', hC, h2⟩
  obtain ⟨hq, h1, -⟩ := hB.writes c q h
  exact ⟨h1, fun h ↦ hB.pool q hq (.inl (.inl ⟨hT, .inl h⟩)),
    fun h ↦ hB.pool q hq (.inl (.inr (.inr (.inr (.inr h)))))⟩

#guard_axioms site_dispatch

end

end

end ProverX64V3Clmul.Pool.FinishCall
