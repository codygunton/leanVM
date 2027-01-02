module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SiteEnd
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsInl
public import ProverX64V3Clmul.KeccakGkr.Layer.Slot
public import ProverX64V3Clmul.Runtime.DispKit.Threads

/-!
# A dispatch of `open` whose claims fill their workers' slots (x86-64)

A site `K` of `map_reduce_with_state`, inlined in `open`, publishes a job whose claims each use their worker's slot and may write bytes of the job's output besides.

- `SiteJobB`, `JobEndB`: as `SiteJob` and `JobEnd`, where a claim also keeps blocks that its output names, as the folds do;
- `SiteKit`: the site's walks and their checks; `SiteLib`: what a site needs of the program and the C library; `SiteG`: where a job's bytes may be; `SiteJob`: the job at the head, its bytes and its claims' walk;
- `SlotsAt`, `JobEnd`: what the dispatch leaves at its end, by either path;
- `job_pool`: the pool's path; `job_tramp`, `job_clear`, `job_inl`: where the site calls the closure itself, with fewer than two threads or tasks; `job_run`: from the head, by either path, to the end or to a refused allocation;
- `JobEnd.run`: the run goes on from there, and holds the blocks that the slots hold.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (Used used_shared eq_add_of_inRange inRange_of_lt tls_lone not_unm_of_isSome)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **The site's walks and their checks.** The inline path may test for no task (`InlCode`) or not (`InlCodeT`). -/
structure SiteKit [Kraken.Labels] (K : DispSite) where
  D : DispCode code K
  I : InlCode code K D.rs ⊕ InlCodeT code K D.rs
  C : SiteCert
  ok : C.Ok code
  jtO : List (Nat × Nat)
  cutsO : List Nat
  lvO : List Leaf
  wO : run code jtO cutsO D.H.pool (lockS K.fsz) = some lvO
  okO : leavesOk (fun lf ↦ lockCore K D.rs C.pR C.opn lf && (openRest lf && C.keep.all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad lvO = true
  pR : D.pR = C.pR
  kr : D.kr = C.keep
  un : C.ret + C.over = D.un
  itR : K.itRegs = []
  lockR : K.lockRegs = []

/-- **What a site needs of the program and the C library**, for claims with `S` bytes of stack: `drain`'s contract with that stack; the library's contracts, for the closure that the site calls itself; no byte that the
linked file fixes is one that the pool uses. -/
structure SiteLib [Host] (c : OCall) (S : Nat) : Prop where
  free : ImgFree c
  cellNw : NoWrap c.X.cell 8
  hole : ∀ σ d, RtAt c.rt σ d → HoleUnmapped d
  budget : c.rt.budget ≤ S
  stack : S + drainFrame + 8 ≤ c.dc.S
  drain : DrainSpecMachine c.rt S c.X.cell c.X.off
  lone : LoneLib c.rt (c.X.tbs 0)

/-- **Where a job's bytes may be**: in the frame from `16` on, off the site's slots; among those that the run may write; among those that the call only reads. -/
def SiteG [Kraken.Labels] (K : DispSite) (c : OCall) (bl : List Region) (x : BitVec 64) : Prop :=
  (∃ o, 16 ≤ o ∧ o < 840 ∧ (∀ s ∈ K.slots, o < s.1 ∨ s.1 + s.2.1 ≤ o) ∧ x = c.l + BitVec.ofNat 64 o) ∨ Ours c bl x ∨ RoB c x

/-- **The job at the head** `d0`, for `n` tasks on the slots `W`: its bytes `J`, of which the claims read `R` and write `Bf`; in each memory that has the bytes `SiteG` as at the head, the slots are empty and the claims' walk ends at its return or at a refused allocation
among `calls`. Claim `cl` writes the bytes `Wc cl`, its worker's slot among them, keeps blocks `bs` and leaves `Q cl bs` there. `ids`: a claim may read its worker's number. -/
structure SiteJobB [Host] (K : DispSite) (c : OCall) (bl : List Region) (d0 : MachineData) (n S : Nat) (ids : Prop) (W : Slots) (J R Bf : BitVec 64 → Prop)
    (Wc : Claim → BitVec 64 → Prop) (Q : Claim → List Region → DataMem → Prop) (calls : List LibSite) : Prop where
  lt : n < 2 ^ 58
  use : ∀ e : DataMem, (∀ x, SiteG K c bl x → e.get? x = d0.dmem.get? x) → SlotUse c.X.T n J W (fun _ ↦ R) Wc Q e
  post : ∀ cl bs d d', ClaimOf c.X.T n cl → Q cl bs d → (∀ q, Wc cl q ∨ InRegions bs q → d'.get? q = d.get? q) → Q cl bs d'
  run : ∃ N : Claim → Nat, ∀ e : DataMem, (∀ x, SiteG K c bl x → e.get? x = d0.dmem.get? x) →
    ClaimRunSlots c.rt S c.X.T c.X.tbs ids (K.job c.dc n) c.X.cell J W (fun _ ↦ R) Wc Q N (ClaimNull calls) e
  reads : ∀ x, R x → J x
  src : ∀ x, J x → SiteG K c bl x
  line : ∀ w < c.X.T, ∀ x, W.V w x → Bf x
  wr : ∀ cl x, ClaimOf c.X.T n cl → Wc cl x → Bf x
  out : ∀ x, Bf x → J x ∧ Ours c bl x
  calls : AllocExits calls

/-- **The job at the head** (`SiteJobB`) whose claims keep blocks in their workers' slots only: claim `cl` leaves `Q cl`. -/
structure SiteJob [Host] (K : DispSite) (c : OCall) (bl : List Region) (d0 : MachineData) (n S : Nat) (W : Slots) (J R Bf : BitVec 64 → Prop)
    (Wc : Claim → BitVec 64 → Prop) (Q : Claim → DataMem → Prop) (calls : List LibSite) : Prop where
  lt : n < 2 ^ 58
  pos : 0 < n
  use : ∀ e : DataMem, (∀ x, SiteG K c bl x → e.get? x = d0.dmem.get? x) → SlotUse c.X.T n J W (fun _ ↦ R) Wc (fun cl _ ↦ Q cl) e
  post : ∀ cl d d', ClaimOf c.X.T n cl → Q cl d → (∀ q, Wc cl q → d'.get? q = d.get? q) → Q cl d'
  run : ∃ N : Claim → Nat, ∀ e : DataMem, (∀ x, SiteG K c bl x → e.get? x = d0.dmem.get? x) →
    ClaimRunSlots c.rt S c.X.T c.X.tbs True (K.job c.dc n) c.X.cell J W (fun _ ↦ R) Wc (fun cl _ ↦ Q cl) N (ClaimNull calls) e
  reads : ∀ x, R x → J x
  src : ∀ x, J x → SiteG K c bl x
  line : ∀ w < c.X.T, ∀ x, W.V w x → Bf x
  wr : ∀ cl x, ClaimOf c.X.T n cl → Wc cl x → Bf x
  out : ∀ x, Bf x → J x ∧ Ours c bl x
  calls : AllocExits calls

/-- **The workers' slots after the claims `cs`** in the memory `d`, for the runtime `σ'` and the scratch lines `lines'` there: worker `w`'s slot is as its claims leave it; its blocks
are live, come from what the runtime could hand out at the head's `d0`, and are neither another slot's nor a scratch line. -/
structure SlotsAt [Kraken.Labels] (c : OCall) (W : Slots) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d0 : DataMem) (n : Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (cs : List Claim)
    (d : DataMem) : Prop where
  tiles : Tiles c.X.T 0 n cs
  after : ∀ w < c.X.T, W.I w (cs.filter (·.worker == w)) d
  live : ∀ w < c.X.T, ∀ b ∈ W.H w d, b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → RtMem σc c.X.T lines d0 q
  apart : ∀ w < c.X.T, ∀ b ∈ W.H w d, (∀ w' < c.X.T, w' ≠ w → b ∉ W.H w' d) ∧ ∀ w' < c.X.T, b ∉ lineTok (lines' w')

/-- **What the claims `cs` left and kept** in the memory `d`, the claim `cl` the blocks `gs cl`: these are live, in no worker's line, and were not live before or were a line; no block is two claims'. -/
structure ClaimsKept (c : OCall) (Q : Claim → List Region → DataMem → Prop) (n : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (cs : List Claim) (gs : Claim → List Region)
    (d : DataMem) : Prop where
  tiles : Tiles c.X.T 0 n cs
  holds : ∀ cl ∈ cs, Q cl (gs cl) d ∧ ∀ b ∈ gs cl, b ∈ σ'.live ∧ (∀ w < c.X.T, b ∉ lineTok (lines' w)) ∧ (b ∉ σc.live ∨ ∃ w < c.X.T, b ∈ lineTok (lines w))
  apart : ∀ cl ∈ cs, ∀ cl' ∈ cs, cl ≠ cl' → ∀ b ∈ gs cl, b ∉ gs cl'

/-- **The dispatch's end** from the head's data `d0`: the site's registers, `IN_TASK`'s address still in its word, what the dispatch did, the slots after claims `cs`, and what claims that tile the tasks left and kept. -/
structure JobEndB [Host] (K : DispSite) (k : Nat) (c : OCall) (W : Slots) (Bf : BitVec 64 → Prop) (Q : Claim → List Region → DataMem → Prop) (n : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData)
    (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (cs : List Claim) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.done)
  regs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c.dc d0
  /-- The words that the head put in the frame. -/
  words : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt st.data.dmem (c.l + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c.dc d0).toNat
  site : SiteEnd K c σc lines Bf d0 σ' lines' st.data
  keep : ∀ b ∈ σc.live, (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live
  born : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ q, InRange b.1 b.2 q → RtMem σc c.X.T lines d0.dmem q
  slots : SlotsAt c W σc lines d0.dmem n σ' lines' cs st.data.dmem
  post : ∃ cs' gs, ClaimsKept c Q n σc lines σ' lines' cs' gs st.data.dmem

/-- **The dispatch's end** (`JobEndB`) where the claims keep blocks in their workers' slots only: the site's registers, `IN_TASK`'s address still in its word, what the dispatch did, the slots after claims `cs`, and claims that tile the tasks have each left their part of the output. -/
structure JobEnd [Host] (K : DispSite) (k : Nat) (c : OCall) (W : Slots) (Bf : BitVec 64 → Prop) (Q : Claim → DataMem → Prop) (n : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData)
    (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (cs : List Claim) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.done)
  regs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c.dc d0
  /-- The words that the head put in the frame. -/
  words : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt st.data.dmem (c.l + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c.dc d0).toNat
  site : SiteEnd K c σc lines Bf d0 σ' lines' st.data
  keep : ∀ b ∈ σc.live, (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live
  born : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ q, InRange b.1 b.2 q → RtMem σc c.X.T lines d0.dmem q
  slots : SlotsAt c W σc lines d0.dmem n σ' lines' cs st.data.dmem
  post : ∃ cs', Tiles c.X.T 0 n cs' ∧ ∀ cl ∈ cs', Q cl st.data.dmem

/-- **At the closure's entry**, called by the site with `S` bytes of stack, the head's data `d0`: the job's bytes as at the head, and none of them, of the stack and of the thread's own words the runtime's
or each other's. -/
structure InlPre [Kraken.Labels] (K : DispSite) (c : OCall) (bl : List Region) (J : BitVec 64 → Prop) (d0 : MachineData) (S : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  read : ∀ x, SiteG K c bl x → m.dmem.get? x = d0.dmem.get? x
  kept : Kept d0.dmem m.dmem
  job : ∀ x, J x → (m.dmem.get? x).isSome ∧ ¬σc.own x ∧ GotApart x 1 ∧ ¬scratchRet m S x
  stk : ∀ x, scratchRet m S x → ¬σc.own x ∧ GotApart x 1
  rt : RtAt c.rt σc m.dmem
  tls : TlsScratch σc c.X.T c.X.tbs c.X.off lines m.dmem
  cells : ∀ i < c.X.T, ∀ x, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes x → ¬J x ∧ ¬scratchRet m S x
  num : ∀ x, Num (c.X.tbs 0) x → ¬σc.own x ∧ (m.dmem.get? x).isSome ∧ ¬J x ∧ ¬scratchRet m S x

/-- **What the one thread did of the job itself**, from the memory of `m` to that of `d`: the bytes `Z` of its stack, the output, and what the runtime could hand out. -/
structure InlEff [Kraken.Labels] (c : OCall) (W : Slots) (Bf : BitVec 64 → Prop) (Q : Claim → List Region → DataMem → Prop) (n : Nat) (Z : BitVec 64 → Prop) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData)
    (σ' : RtState) (cs : List Claim) (d : MachineData) : Prop where
  step : RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σ' lines m d
  kept : KeptOff (RtMem σc c.X.T lines m.dmem) m.dmem d.dmem
  same : SameOutside m.dmem d.dmem fun x ↦ Z x ∨ Bf x ∨ RtMem σc c.X.T lines m.dmem x
  slots : SlotsAt c W σc lines m.dmem n σ' lines cs d.dmem
  post : ∃ gs, ClaimsKept c Q n σc lines σ' lines cs gs d.dmem

/-- **The closure's return** `s`, called with `m`: what one claim on all tasks does alone. -/
structure InlRet [Kraken.Labels] (c : OCall) (W : Slots) (Bf : BitVec 64 → Prop) (Q : Claim → List Region → DataMem → Prop) (n S : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (σ' : RtState)
    (s : MachineState) : Prop extends InlEff c W Bf Q n (scratchRet m S) σc lines m σ' [⟨0, n, 0⟩] s.data where
  pc : s.pc = retOf m
  rsp : rspOf s.data = rspOf m + 8#64
  regs : ∀ r, calleeSaved r = true → reg s.data r = reg m r
  df : s.data.df = false

end

public section

section
variable [Host] {K : DispSite} {c : OCall} {lines lines' : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ' : RtState} {d0 : MachineData} {d1 d2 : DataMem}
  {st st1 : MachineState} {k n S : Nat} {W : Slots} {J R Bf : BitVec 64 → Prop} {Wc : Claim → BitVec 64 → Prop} {ids : Prop} {Q : Claim → List Region → DataMem → Prop} {calls : List LibSite} {cs : List Claim}

/-- A byte that the runtime could hand out is none that a dispatch keeps fixed. -/
theorem ORun.fixed_rt (h : ORun c lines bl sp' pf' pv σc d0) {x : BitVec 64} (hx : RtMem σc c.X.T lines d0.dmem x) : ¬c.X.Fixed d0.dmem x := fun hf ↦ by
  have hS := Disp.shared_iff.mpr (.inl hf : _ ∨ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 x)
  rcases hx with hx | hx | ⟨i, hi, hx⟩
  · exact (h.disp.own x hS).1 hx
  · exact not_isNone_of_isSome (h.disp.mapped x hS) hx
  · exact h.disp.linesApart i hi x hx hf

omit [Host] in
/-- The slots across what leaves their bytes alone. -/
theorem SlotsAt.move [Kraken.Labels] (hS : SlotsAt c W σc lines d1 n σ' lines' cs d2) {e : DataMem} (use : SlotUse c.X.T n J W (fun _ ↦ R) Wc Q e) {d3 : DataMem}
    (h : ∀ w < c.X.T, ∀ x, W.V w x ∨ (∃ b ∈ W.H w d2, InRange b.1 b.2 x) → d3.get? x = d2.get? x) : SlotsAt c W σc lines d1 n σ' lines' cs d3 := by
  have hH : ∀ w < c.X.T, W.H w d3 = W.H w d2 := fun w hw ↦ use.blocks w _ _ fun x hx ↦ h w hw x hx
  refine ⟨hS.tiles, fun w hw ↦ use.keep w _ _ _ (hS.after w hw) fun x hx ↦ h w hw x (hx.imp_right fun hx ↦ hx), fun w hw b hb ↦ ?_, fun w hw b hb ↦ ?_⟩
  · rw [hH w hw] at hb
    exact hS.live w hw b hb
  · rw [hH w hw] at hb
    exact ⟨fun w' hw' hne ↦ by rw [hH w' hw']; exact (hS.apart w hw b hb).1 w' hw' hne, (hS.apart w hw b hb).2⟩

/-- **Where a byte of a job is**, as the site needs it. -/
theorem SiteG.byte (hK : SiteFit K) (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d0) {x : BitVec 64} (hx : SiteG K c bl x) : SiteByte K c lines σc d0 x := by
  rcases hx with ⟨o, h1, h2, h3, rfl⟩ | hx | hx
  · exact site_frame hK he h h1 h2 h3
  · exact site_ours hK he h hx
  · exact site_ro hK he h hx

/-- **The dispatch on the pool's path**: a claim stops at a refused allocation, or the dispatch's end. -/
theorem job_pool (P : SiteKit K) (hp : Placed code k) (he : OEntry c) (hK : SiteFit K) (L : SiteLib c S) (hr : ORun c lines bl sp' pf' pv σc st.data) (hk : AtHeadK K k c.dc σc lines n st)
    (j : SiteJobB K c bl st.data n S ids W J R Bf Wc Q calls) (h : AtPool P.D.H k c.dc n st.data st1) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull calls s ∨ ∃ σ' lines' cs, JobEndB K k c W Bf Q n σc lines st.data σ' lines' cs s) st1 := by
  have hT : 2 ≤ c.X.T := h.T2
  have HP := hr.openPre hK he L.free hT hk.rsp
  have hdisp := hr.disp
  have PP := hdisp.pool hT
  have hbud : c.rt.budget ≤ S + drainFrame := by have := L.budget; omega
  refine Eventually.bind (SiteCert.open_stepK (H := P.D.H) hp hk P.wO P.okO P.D.okN P.D.okSl h) fun o ⟨hcore, hshut, hbp⟩ ↦ ?_
  have OF := SiteCert.facts hk.inv HP hk.rsp hT P.ok P.D.okSl P.D.okData L.stack hcore
  have hroom : CounterRoom c.X.T n 0 := by
    have hnw := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
    unfold NoWrap workerBytes at hnw
    have := j.lt
    exact ⟨Nat.zero_le _, by omega⟩
  have DA := SiteCert.dispatchAt (claimNull_ok j.calls) hk.inv hT P.ok hp L.stack hbud hcore hshut hroom hdisp.w0E hdisp.cellE hdisp.cellsGot OF
  have hVR := SiteCert.view_regs (k := k) (c := c.dc) (Sd := S) (o := o) P.ok σc.thr
  generalize P.C.view code k c.dc S σc.thr o.data = m at OF DA hVR
  have hsrc : ∀ {x}, SiteG K c bl x → SiteByte K c lines σc st.data x := fun hx ↦ hx.byte hK he hr
  have hag : ∀ x, SiteG K c bl x → m.dmem.get? x = st.data.dmem.get? x := fun x hx ↦ (hsrc hx).pub hK OF.memV.keep
  have use := j.use _ hag
  have hids : ∀ w < c.X.T, NoWrap (c.X.tbs w + addrOf workerIdDtpoffLabel) 8 := fun w hw ↦ by
    rcases Nat.eq_zero_or_pos w with rfl | h0
    · exact hdisp.cellE ▸ L.cellNw
    · exact (HP.E.shared.2.2.2.2.2 hT).2.1.2 w h0 hw
  obtain ⟨N, hrun⟩ := j.run
  refine Eventually.bind (ClaimRunSlots.dispatch L.drain DA (hrun _ hag) use (fun stk mem ↦ ?_) (L.hole σc _ OF.rtV) fun _ ↦ hids) fun st2 h2 ↦ h2.elim (fun h ↦ .done _ (.inl h)) ?_
  · exact ⟨fun x hx ↦ OF.memV.keep.kept x (hsrc (j.src x hx)).map, fun x hx ↦ (hsrc (j.src x hx)).off hK he hr hT L.stack HP OF (P.C.wait c.X.p m).Slot stk mem, fun _ x _ hx ↦ .inl (j.reads x hx),
      fun cl x hcl hx ↦ ⟨(j.out x (j.wr cl x hcl hx)).1, SiteByte.fixedO hK he L.free hr hT OF (j.out x (j.wr cl x hcl hx)).2 (fun _ ↦ SiteCert.noSlot) stk mem⟩⟩
  rintro ⟨p1, p2, p3, γ, hSR⟩
  obtain ⟨cs, p4, p5, hL⟩ := hSR.outS
  obtain ⟨r1, r2, r3⟩ := SiteCert.out P.ok hp p2 p1
  have hwp : WordAt m.dmem (c.X.p + BitVec.ofNat 64 poolWorkers) 8 c.X.wp.toNat := by
    refine (ProverX64V3Clmul.Runtime.PoolAt.workers PP.pool).1.of_agree fun i hi ↦ ?_
    have hw : poolWorkers = 576 := rfl
    have hpb : poolBytes = 640 := rfl
    rw [Prove.add_add_ofNat]
    exact OF.memV.pool _ (by omega) (by unfold ProverX64V3Clmul.Runtime.PubOff; omega)
  obtain ⟨cs', gs, lines', q1, q2, q3, hWM, hwk, hll⟩ := hL.waitMemL (c := c.dc) (K := K) (n := n) (Bf := Bf) hwp OF.rdi fun cl x hcl hx ↦ j.wr cl x hcl hx
  rw [OF.rdi] at p3
  have hBk : ∀ x, Bf x → ¬K.Stk c.dc x ∧ ¬c.dc.X.Shared lines st.data.dmem x := fun x hx ↦ by
    obtain ⟨o1, -, -, -⟩ := ours_off he hr (j.out x hx).2
    exact ⟨ours_notStk hK he hr (j.out x hx).2, fun h ↦ o1 (used_shared (shared_used h))⟩
  have hkn : ∀ x v, knDrain K P.D.kr x v = true → reg st2.data x = v.eval c.dc st.data := fun x v hx ↦ by
    simp only [knDrain, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨r, hr', rfl, rfl⟩, y, hy, rfl⟩ := hx
    have e1 : reg st2.data r.1 = reg st1.data r.1 := by
      rw [P.kr] at hy
      exact (r2 r.1 (List.mem_cons_of_mem _ hy)).trans ((hVR.2.2.2 r.1 hy).trans (hbp r.1 hy))
    have hc := List.all_eq_true.mp P.D.okCR r hr'
    simp only [Bool.and_eq_true] at hc
    have hs' := hc.2
    cases hsym : r.2.headSym K with
    | none =>
      rw [hsym] at hs'
      have h3 : (decide (r.2 = DVal.lock) && regIn K.lockRegs r.1) = true := hs'
      rw [P.lockR] at h3
      simp [regIn] at h3
    | some s =>
      rw [hsym] at hs'
      have hs' : P.D.rs.any (fun q ↦ decide (q = (r.1, s))) = true := hs'
      simp only [List.any_eq_true, decide_eq_true_eq] at hs'
      obtain ⟨q, hq, rfl⟩ := hs'
      exact e1.trans ((h.regs _ hq).trans (DVal.headSym_eval hk.it hsym))
  refine (after_waitMem hp hk HP hT P.D.okSl (kr := P.D.kr) P.D.okIt P.itR P.lockR (fun hl ↦ by simpa [hl] using P.D.okLo) P.D.wU P.D.okU L.stack hBk OF hWM p3 hwk
    (by rw [← P.un, ← Nat.add_assoc]; exact p1) (by rw [show reg st2.data .rsp = _ from r1, hVR.2.1, BitVec.sub_add_cancel]) (by rw [P.pR]; exact (r2 _ (List.mem_cons_self ..)).trans hVR.2.2.1) r3 hkn).mono fun st' E ↦ .inr ?_
  have hrt2 : ∀ {x}, RtMem σc c.X.T lines m.dmem x → RtMem σc c.X.T lines st.data.dmem x := fun {x} hx ↦ hx.imp_right fun hx ↦ hx.imp_left fun hx ↦ by
    cases hy : st.data.dmem.get? x with
    | none => rfl
    | some v => exact absurd hx (not_isNone_of_isSome (OF.memV.keep.kept x (by rw [hy]; rfl)))
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := id hWM.step
  have hjoin : ∀ {x}, ¬c.X.Fixed st.data.dmem x → st'.data.dmem.get? x = st2.data.dmem.get? x := fun {x} hF ↦
    E.join x (fun h ↦ hF (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))) fun h ↦ hF (.inl ⟨hT, hT, .inl h⟩)
  have hBF : ∀ {x}, Bf x → ¬c.X.Fixed st.data.dmem x := fun hx hf ↦ (ours_off he hr (j.out _ hx).2).1 (Disp.shared_iff.mpr (.inl hf))
  have S2 : SlotsAt c W σc lines st.data.dmem n γ.rt lines' cs st2.data.dmem :=
    ⟨p4, fun w hw ↦ (p5 w hw).1, fun w hw b hb ↦ ⟨((p5 w hw).2 b hb).1, fun x hx ↦ hrt2 (((p5 w hw).2 b hb).2.1 x hx)⟩,
      fun w hw b hb ↦ ⟨((p5 w hw).2 b hb).2.2.1, fun w' hw' ↦ by rw [hll w' hw']; exact ((p5 w hw).2 b hb).2.2.2 w' hw'⟩⟩
  have hwords : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c.dc st.data).toNat := fun s hs h8 ↦ by
    have hsl := List.all_eq_true.mp P.D.okHs s hs
    have hsl := of_decide_eq_true hsl
    have hs8 : 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8 := of_decide_eq_true (List.all_eq_true.mp P.D.okSl s hsl)
    have hw := OF.memV.keep.slots s hsl
    rw [h8] at hw
    refine hw.of_agree fun i hi ↦ ?_
    have hf := (hr.headInv hK he L.free).fr
    rw [show c.dc.base = c.l from rfl, Prove.add_add_ofNat]
    have hx := he.stk_ret (he.frameOk.1.frame_stack (o := s.1 + i) (by have := hK.slots s hsl; show s.1 + i < 840; omega))
    have hnS := hr.stackX _ (.inl hx)
    have hnF : ¬c.X.Fixed st.data.dmem (c.l + BitVec.ofNat 64 (s.1 + i)) := fun h ↦ hnS (Disp.shared_iff.mpr (.inl h))
    refine (hjoin hnF).trans (hWM.keep _ (fun hs ↦ ?_) (fun {o} h1 _ hp ↦ hnF (.inl ⟨hT, hT, .inl (inRange_sub hp h1)⟩)) (fun h ↦ ?_) (fun h ↦ hnS (.inl (.inl (hr.late_pool hT h)))) fun h ↦ (ours_off he hr (j.out _ h).2).2.2.1 hx)
    · have hb : (c.dc.base + BitVec.ofNat 64 (s.1 + i)).toNat = c.dc.base.toNat + (s.1 + i) := hf.base_add (by omega)
      have h8 : (c.dc.base + 8#64).toNat = c.dc.base.toNat + 8 := by have := hf.top; have := hf.f24; exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      have := hf.lo; have := hf.top; have := hf.f24; have hst' := L.stack
      have e1 : (c.dc.base + 8#64 - BitVec.ofNat 64 (S + drainFrame)).toNat = c.dc.base.toNat + 8 - (S + drainFrame) := by
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
      unfold scratch at hs
      rw [show rspOf m = c.dc.base + 8#64 from OF.rsp, show c.l = c.dc.base from rfl, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, hb] at hs
      omega
    · rcases hrt2 h with h' | h' | ⟨i, hi, h'⟩
      · exact hr.fix_off he (.inl hx) (.inl h')
      · exact hr.fix_off he (.inl hx) (.inr h')
      · exact hnS (Disp.shared_iff.mpr (.inr ⟨i, hi, h'⟩))
  refine ⟨γ.rt, lines', cs, E.pc, E.regs, hwords, .of_open hT L.hole E, fun b hb hne ↦ s4 b hb hne, fun b hb hn x hx ↦ hrt2 (s6 b hb hn x hx), S2.move use fun w hw x hx ↦ hjoin fun hf ↦ ?_,
    cs', gs, q1, fun cl hcl ↦ ⟨?_, (q2 cl hcl).2⟩, q3⟩
  · rcases hx with hx | ⟨b, hb, hx⟩
    · exact hBF (j.line w hw x hx) hf
    · exact hr.fixed_rt ((S2.live w hw b hb).2 x hx) hf
  · have hcO := Tiles.claimOf q1 cl hcl
    refine j.post cl _ _ _ hcO (q2 cl hcl).1 fun x hx ↦ hjoin ?_
    rcases hx with hx | ⟨b, hb, hx⟩
    · exact hBF (j.wr cl x hcO hx)
    · obtain ⟨b1, -, b3⟩ := (q2 cl hcl).2 b hb
      refine hr.fixed_rt (hrt2 ?_)
      rcases b3 with b3 | ⟨w, hw, b3⟩
      · exact s6 b b1 b3 x hx
      · exact .inr (.inr ⟨w, hw, by rw [← (mem_lineTok.mp b3).1]; exact hx⟩)

/-- **The closure's call**: a stop at a refused allocation, or its return with the one worker's slot filled. -/
theorem job_tramp {m : MachineData} (L : SiteLib c S) (hn : 0 < n) (j : SiteJobB K c bl d0 n S ids W J R Bf Wc Q calls) (hcell : c.X.cell = c.X.tbs 0 + addrOf workerIdDtpoffLabel) (p1 : reg m .rdi = K.e c.dc) (p2 : reg m .rsi = 0#64)
    (p3 : reg m .rdx = BitVec.ofNat 64 n) (p5 : StackOk m S) (p6 : (rspOf m).toNat % 16 = 8) (p7 : m.df = false) (p8 : WordAt m.dmem c.X.cell 8 0) (hT0 : 0 < c.X.T) (P : InlPre K c bl J d0 S σc lines m) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull calls s ∨ ∃ σ', InlRet c W Bf Q n S σc lines m σ' s) ⟨m, Kraken.label! K.tramp⟩ := by
  have use := j.use m.dmem P.read
  have hp8 : WordAt m.dmem (c.X.tbs 0 + addrOf workerIdDtpoffLabel) 8 0 := hcell ▸ p8
  have hlt := j.lt
  have hnum0 : NoWrap (c.X.tbs 0 + addrOf workerIdDtpoffLabel) 8 := hcell ▸ L.cellNw
  let cl : Claim := ⟨0, n, 0⟩
  have hcl : ClaimOf c.X.T n cl := ⟨hn, Nat.le_refl _, hT0⟩
  have hinit := fun w (hw : w < c.X.T) ↦ use.init w hw
  have hH0 : W.H 0 m.dmem = [] := (hinit 0 hT0).1
  have hself : ∀ {x l i}, l ∈ runtimeSyms → i < 8 → GotApart x 1 → x ≠ gotAddr l + BitVec.ofNat 64 i := fun {x l i} hl hi hg e ↦
    hg l hl i hi (by rw [← e]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)
  obtain ⟨N, hrun⟩ := j.run
  have hgo := hrun m.dmem P.read cl hcl m [] ⟨p1, by rw [p2]; rfl, by rw [p3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], p5, p6, fun x hx hj ↦ (P.job x hj).2.2.2 hx, by rw [hcell]; exact hp8, trivial, trivial, p7⟩
    ⟨fun l hl ↦ ⟨(P.rt.2.2.1 l hl).1, (P.rt.2.2.1 l hl).2.1⟩, fun x hx ↦ (P.stk x hx).2⟩
    (fun _ ↦ ⟨hp8, hnum0, fun x hx ↦ (P.num x hx).2.2.2, fun x hx ↦ (P.num x hx).2.2.1⟩) (fun x hx ↦ (P.job x hx).1) (L.hole σc _ P.rt) (fun _ _ ↦ rfl) (hinit 0 hT0).2
    (by rw [show cl.worker = 0 from rfl, hH0]; exact ⟨fun b hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ absurd hb List.not_mem_nil⟩)
  have hWl : ∀ {x}, W.Wr Wc m cl x → Wc cl x := fun {x} hx ↦ by
    rcases hx with hx | ⟨b, hb, _⟩
    · exact hx
    · rw [show cl.worker = 0 from rfl, hH0] at hb; exact absurd hb List.not_mem_nil
  have hWb : ∀ {x}, W.Wr Wc m cl x → Bf x := fun hx ↦ j.wr cl _ hcl (hWl hx)
  have hWs : ∀ {x}, W.Wr Wc m cl x → J x := fun hx ↦ (j.out _ (hWb hx)).1
  have hnz : ∀ {x}, (m.dmem.get? x).isSome → ¬σc.own x → ¬Topo.Zone σc [] m x := fun h1 h2 hz ↦
    hz.elim h2 fun hz ↦ hz.elim (not_isNone_of_isSome h1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have h0 : LonePre c.rt S σc (RdNum ids (c.X.tbs 0) R) (W.Wr Wc m cl) [] σc.live m := {
    rt := ⟨p5, P.rt.1, P.rt.2.1, fun x hx ↦ (P.stk x hx).1, P.rt.2.2, fun l hl i hi hx ↦ hself hl hi (P.stk _ hx).2 rfl⟩
    live := .refl _
    off := fun x ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
    use := fun x hx ↦ by
      rcases hx with (hx | ⟨_, hx⟩) | hx
      · exact ⟨(P.job x (j.reads x hx)).1, hnz (P.job x (j.reads x hx)).1 (P.job x (j.reads x hx)).2.1⟩
      · exact ⟨(P.num x hx).2.1, hnz (P.num x hx).2.1 (P.num x hx).1⟩
      · exact ⟨(P.job x (hWs hx)).1, hnz (P.job x (hWs hx)).1 (P.job x (hWs hx)).2.1⟩
    got := fun l hl i hi hx ↦ hself hl hi (P.job _ (hWs hx)).2.2.1 rfl
    hole := L.hole σc _ P.rt }
  refine (AllocGo.lone L.lone h0 _ [] σc ⟨m, Kraken.label! K.tramp⟩ h0.start hgo).monoR fun st h ↦ h.imp_right fun ⟨σ', bs, A, D1, D2, D3, D4, ⟨D0, D5, D6⟩, _⟩ ↦ ⟨σ', ?_⟩
  have hz : ∀ {x}, Topo.Zone σc [] m x → RtMem σc c.X.T lines m.dmem x := fun hz ↦
    hz.elim .inl fun hz ↦ hz.elim (fun h ↦ .inr (.inl h)) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have hborn : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ x, InRange b.1 b.2 x → RtMem σc c.X.T lines m.dmem x := fun b hb hn x hx ↦ hz ((A.body.new b hb).resolve_left hn x hx)
  have htls := tls_lone P.tls A fun i hi x hx ↦ ⟨fun hw ↦ (P.cells i hi x hx).1 (hWs hw), (P.cells i hi x hx).2⟩
  have hold : ∀ b ∈ σc.live, b ∈ σ'.live := fun b hb ↦ A.live.mem_iff.mpr (List.mem_append_right _ hb)
  have hnd : (bs ++ σc.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := (A.live.pairwise_iff fun {_ _} h ↦ Or.symm h).mp A.body.at_.2.1.2.1
  -- A block that the claim keeps is none that was live.
  have hfresh : ∀ b ∈ bs, b ∉ σc.live := fun b hb hl ↦ by
    have hap := (List.pairwise_append.mp hnd).2.2 b hb b hl
    have := (A.body.at_.2.1.2.2 b (hold b hl)).2.2.2.2.1
    unfold Apart at hap
    omega
  -- The other workers' slots are as they were: empty.
  have hoth : ∀ w < c.X.T, w ≠ 0 → W.H w st.data.dmem = [] ∧ W.I w [] st.data.dmem := fun w hw hne ↦ by
    have hl : ∀ x, W.V w x → st.data.dmem.get? x = m.dmem.get? x := fun x hx ↦ by
      have hj := P.job x (use.slot w x hw hx)
      refine A.body.same _ fun hx' ↦ hx'.elim (hnz hj.1 hj.2.1) fun hx' ↦ hx'.elim (fun hx' ↦ ?_) hj.2.2.2
      exact hne (use.mine cl w x hcl hw (hWl hx') hx).symm
    exact ⟨(use.blocks w _ _ fun x hx ↦ hl x (hx.resolve_right fun ⟨b, hb, _⟩ ↦ by rw [(hinit w hw).1] at hb; exact absurd hb List.not_mem_nil)).trans (hinit w hw).1, use.keep w [] _ _ (hinit w hw).2 fun x hx ↦ hl x (hx.resolve_right fun ⟨b, hb, _⟩ ↦ by rw [(hinit w hw).1] at hb; exact absurd hb List.not_mem_nil)⟩
  have hb0 : ∀ b ∈ W.H 0 st.data.dmem, b ∈ bs := fun b hb ↦ (D5 b hb).resolve_left fun h ↦ by rw [show cl.worker = 0 from rfl, hH0] at h; exact absurd h List.not_mem_nil
  refine ⟨⟨⟨A.body.at_, htls, fun i hi x hx ↦ .inr (.inr ⟨i, hi, hx⟩), fun b hb _ ↦ hold b hb, fun x hx ↦ hz (A.body.own x hx), hborn, A.body.thr⟩, fun x hx hm ↦ A.body.kept x (fun h ↦ hx (hz h)) hm, fun x hx ↦ A.body.same x fun h ↦ ?_,
    ⟨⟨rfl, hn, Nat.le_refl _, hT0, Nat.le_refl _⟩, fun w hw ↦ ?_, fun w hw b hb ↦ ?_, fun w hw b hb ↦ ?_⟩, ⟨fun _ ↦ bs, ⟨rfl, hn, Nat.le_refl _, hT0, Nat.le_refl _⟩, fun cl' h ↦ ?_, fun _ h _ h' hne ↦ absurd ((List.mem_singleton.mp h).trans (List.mem_singleton.mp h').symm) hne⟩⟩, D1, D2, D3, D4⟩
  · rcases h with h | h | h
    · exact hx (.inr (.inr (hz h)))
    · exact hx (.inr (.inl (hWb h)))
    · exact hx (.inl h)
  · rcases Nat.eq_zero_or_pos w with rfl | h
    · exact D6 [] (hinit 0 hT0).2
    · have e : [cl].filter (·.worker == w) = [] := by simp [cl]; omega
      rw [e]
      exact (hoth w hw (by omega)).2
  · rcases Nat.eq_zero_or_pos w with rfl | h
    · have hb := hb0 b hb
      have hl := A.live.mem_iff.mpr (List.mem_append_left _ hb)
      exact ⟨hl, hborn b hl (hfresh b hb)⟩
    · rw [(hoth w hw (by omega)).1] at hb; exact absurd hb List.not_mem_nil
  · rcases Nat.eq_zero_or_pos w with rfl | h
    · refine ⟨fun w' hw' hne h ↦ by rw [(hoth w' hw' hne).1] at h; exact absurd h List.not_mem_nil, fun w' hw' hl ↦ hfresh b (hb0 b hb) ?_⟩
      obtain ⟨rfl, hpos⟩ := mem_lineTok.mp hl
      exact (P.tls w' hw').2.1 hpos
    · rw [(hoth w hw (by omega)).1] at hb; exact absurd hb List.not_mem_nil
  · obtain rfl := List.mem_singleton.mp h
    refine ⟨D0, fun b hb ↦ ⟨A.live.mem_iff.mpr (List.mem_append_left _ hb), fun w' hw' hl ↦ hfresh b hb ?_, .inl (hfresh b hb)⟩⟩
    obtain ⟨rfl, hpos⟩ := mem_lineTok.mp hl
    exact (P.tls w' hw').2.1 hpos

/-- The workers' scratches in memory that only the site's own code changed. -/
theorem keep_tls (hr : ORun c lines bl sp' pf' pv σc st.data) (he : OEntry c) (hK : SiteFit K) (hk : AtHeadK K k c.dc σc lines n st) {sl : List (Nat × Nat × DVal)} {d : DataMem} (h : PubKeep K c.dc sl st.data d) :
    TlsScratch σc c.X.T c.X.tbs c.X.off lines d := by
  have hI := hk.inv
  have hdisp := hr.disp
  refine ProverX64V3Clmul.DispKit.tls_of_same hI.tls h.kept h.same fun i hi x hq hx ↦ ?_
  have hs : c.X.Shared lines st.data.dmem x := used_shared (.inr (.inr (.inl ⟨i, hi, hq⟩)))
  rcases hx with hx | hx | hx | hx
  · exact (hdisp.apart x (.inr (.inl (by rw [hx]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi hq
  · exact (hr.site_stk hK he (hI.fr.frame_stk hx)).1 hs
  · exact (hdisp.apart x (.inl ⟨hx.1, .inl hx.2⟩)).2.2.2.1 i hi hq
  · exact (hr.site_stk hK he (hI.fr.out_stack hx).1).1 hs

/-- **At the closure's entry from the site.** -/
theorem job_inlPre (he : OEntry c) (hK : SiteFit K) (L : SiteLib c S) (hr : ORun c lines bl sp' pf' pv σc st.data) (hk : AtHeadK K k c.dc σc lines n st) (j : SiteJobB K c bl st.data n S ids W J R Bf Wc Q calls)
    (h : AtTramp K k c.dc n st.data st1) : InlPre K c bl J st.data S σc lines st1.data := by
  have hI := hk.inv
  have hf := hI.fr
  have hdisp := hr.disp
  have hsrc : ∀ {x}, J x → SiteByte K c lines σc st.data x := fun hx ↦ (j.src _ hx).byte hK he hr
  have hSi : S + 8 ≤ c.dc.S := by have := L.stack; omega
  have hstk : ∀ {x}, scratchRet st1.data S x → K.Stk c.dc x := fun {x} hq ↦ ProverX64V3Clmul.DispKit.scratchRet_stk hf h.rsp hSi hq
  have h8 : (c.dc.base + 8#64).toNat = c.dc.base.toNat + 8 := by have := hf.top; have := hf.f24; exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hlow : ∀ {x}, scratchRet st1.data S x → x.toNat < c.dc.base.toNat + 16 := fun {x} hq ↦ by
    have := hf.lo; have := hf.top; have := hf.f24
    have e1 : (c.dc.base + 8#64 - BitVec.ofNat 64 S).toNat = c.dc.base.toNat + 8 - S := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
    unfold scratchRet at hq
    rw [show rspOf st1.data = c.dc.base + 8#64 from h.rsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
    omega
  have hnst : ∀ {x}, J x → ¬scratchRet st1.data S x := fun {x} hq hs ↦ by
    have h1 : c.dc.base.toNat + 16 ≤ x.toNat := (hsrc hq).stack (hK.stk_low he (hstk hs) (by have := hlow hs; show x.toNat < c.dc.base.toNat + 840; omega))
    have := hlow hs
    omega
  have hst : ∀ {x}, scratchRet st1.data S x → ¬c.X.Shared lines st.data.dmem x := fun hs ↦ (hr.site_stk hK he (hstk hs)).1
  have hcellS : ∀ i < c.X.T, ∀ x, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes x → Used c.X lines st.data.dmem x := fun i hi x hq ↦ .inr (.inr (.inl ⟨i, hi, hq⟩))
  have hcW : ∀ {x}, Num (c.X.tbs 0) x → InRange c.X.cell 8 x := fun hx ↦ by rw [hdisp.cellE]; exact hx
  have hcS : ∀ {x}, Num (c.X.tbs 0) x → c.X.Shared lines st.data.dmem x := fun hx ↦ .inr (.inl (.inr (.inr (hcW hx))))
  refine ⟨fun x hx ↦ (hx.byte hK he hr).pub hK h.keep, h.keep.kept, fun x hx ↦ ⟨h.keep.kept x (hsrc hx).map, (hsrc hx).own, (hsrc hx).got, hnst hx⟩,
    fun x hq ↦ ⟨hI.stkOwn x (hstk hq), fun l hl i hi hin ↦ hI.stkGot l hl i hi (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin ▸ hstk hq)⟩, h.keep.rtAt hI,
    keep_tls hr he hK hk h.keep, fun i hi x hq ↦ ⟨fun hj ↦ (hsrc hj).used (hcellS i hi x hq), fun hs ↦ hst hs (used_shared (hcellS i hi x hq))⟩,
    fun x hx ↦ ⟨(hdisp.own x (hcS hx)).1, h.keep.kept x (hdisp.mapped x (hcS hx)), fun hj ↦ (hsrc hj).used (.inr (.inl (.inr (.inr (hcW hx))))), fun hs ↦ hst hs (hcS hx)⟩⟩

/-- **The clear of `IN_TASK`** after the one thread did the job itself, to the dispatch's end. `m` is the data at the closure's entry, or where there is no task at the clear. The pool, if there is one, is as at the head. -/
theorem job_clear (P : SiteKit K) (hp : Placed code k) (he : OEntry c) (hK : SiteFit K) (L : SiteLib c S) (hr : ORun c lines bl sp' pf' pv σc st.data) (hk : AtHeadK K k c.dc σc lines n st)
    (j : SiteJobB K c bl st.data n S ids W J R Bf Wc Q calls) {dm : MachineData} {s2 : MachineState} (hkp : PubKeep K c.dc K.hslots st.data dm.dmem)
    (hpo : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T st.data.dmem q → dm.dmem.get? q = st.data.dmem.get? q) {Z : BitVec 64 → Prop} (hZ : ∀ x, Z x → K.Stk c.dc x)
    (hZl : ∀ x, Z x → InRange c.dc.base 16 x ∨ InRange c.dc.lo (c.dc.S - 8) x) (R : InlEff c W Bf Q n Z σc lines dm σ' cs s2.data) {u : Nat} {jt : List (Nat × Nat)} {cu : List Nat} {lv : List Leaf}
    {tr : List (Reg64 × DVal)} {itR : List Reg64} (hitR : itROk K tr itR = true) (hw : run code jt cu u (clrS K itR) = some lv) (hok : clrOk K tr lv = true) (hpc : s2.pc = Host.addrOf (k + u)) (hrsp : rspOf s2.data = c.dc.base + 16#64) (hdf : s2.data.df = false)
    (hregs : ∀ r ∈ tr, reg s2.data r.1 = r.2.eval c.dc st.data) :
    Eventually (step1 Host.exe) (fun s ↦ JobEndB K k c W Bf Q n σc lines st.data σ' lines cs s) s2 := by
  have hI := hk.inv
  have hf := hI.fr
  have hdisp := hr.disp
  have hkm : Kept st.data.dmem dm.dmem := hkp.kept
  have hm0 : ∀ {x}, RtMem σc c.X.T lines dm.dmem x → RtMem σc c.X.T lines st.data.dmem x := fun {x} hx ↦ hx.imp_right fun hx ↦ hx.imp_left fun hx ↦ by
    cases hy : st.data.dmem.get? x with
    | none => rfl
    | some v => exact absurd hx (not_isNone_of_isSome (hkm x (by rw [hy]; rfl)))
  have hBs : ∀ {x}, Bf x → ¬c.X.Shared lines st.data.dmem x ∧ ¬K.Stk c.dc x := fun hx ↦
    have o := ours_off he hr (j.out _ hx).2
    ⟨o.1, ours_notStk hK he hr (j.out _ hx).2⟩
  have hstkS : ∀ {x}, K.Stk c.dc x → ¬c.X.Shared lines st.data.dmem x := fun hx ↦ (hr.site_stk hK he hx).1
  have hstkR : ∀ {x}, K.Stk c.dc x → ¬RtMem σc c.X.T lines st.data.dmem x := fun {x} hx h' ↦ by
    rcases h' with h' | h' | ⟨i, hi, h'⟩
    · exact hI.stkOwn _ hx h'
    · exact not_isNone_of_isSome (hI.stkMapped _ hx) h'
    · exact hstkS hx (Disp.shared_iff.mpr (.inr ⟨i, hi, h'⟩))
  have hfsz := hK.fsz
  -- The call leaves the frame from `16` on alone.
  have hfr2 : ∀ {o : Nat}, 16 ≤ o → o < K.fsz → s2.data.dmem.get? (c.l + BitVec.ofNat 64 o) = dm.dmem.get? (c.l + BitVec.ofNat 64 o) := fun {o} h16 ho ↦ by
    have hst : K.Stk c.dc (c.l + BitVec.ofNat 64 o) := hf.frame_stack (by omega)
    have hb : (c.dc.base + BitVec.ofNat 64 o).toNat = c.dc.base.toNat + o := hf.base_add (by omega)
    refine R.same _ fun hx' ↦ ?_
    rcases hx' with h' | h' | h'
    · rcases hZl _ h' with h' | h'
      · rw [show c.l = c.dc.base from rfl, ProverX64V3Clmul.Runtime.inRange_iff (by have := hf.top; omega), hb] at h'
        omega
      · have := (hf.out_stack h').2
        rw [show c.l = c.dc.base from rfl, hb] at this
        omega
    · exact (hBs h').2 hst
    · exact hstkR hst (hm0 h')
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8 := fun s hs ↦ of_decide_eq_true (List.all_eq_true.mp P.D.okSl s hs)
  have hhs : ∀ s ∈ K.hslots, s ∈ K.slots := fun s hs ↦ of_decide_eq_true (List.all_eq_true.mp P.D.okHs s hs)
  have hsl2 : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt s2.data.dmem (c.dc.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c.dc st.data).toNat := fun s hs h8 ↦ by
    have hw := hkp.slots s hs
    rw [h8] at hw
    refine hw.of_agree fun i hi ↦ ?_
    have := hsl8 s (hhs s hs)
    rw [show c.dc.base = c.l from rfl, Prove.add_add_ofNat]
    exact hfr2 (by omega) (by omega)
  have hff2 : ∀ o, frameFree K o 8 = true → ∀ i < 8, s2.data.dmem.get? (c.dc.base + BitVec.ofNat 64 (o + i)) = st.data.dmem.get? (c.dc.base + BitVec.ofNat 64 (o + i)) := fun o hf' i hi ↦ by
    have hf2 := hf'
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf2
    rw [show c.dc.base = c.l from rfl, hfr2 (by omega) (by omega)]
    exact frame_same hI hkp (by omega) (by omega) (offSlots_of_free hf P.D.okSl hf' hi)
  have hrt2 : ∀ {x}, (st.data.dmem.get? x).isSome → ¬RtMem σc c.X.T lines st.data.dmem x → (s2.data.dmem.get? x).isSome := fun {x} h1 h2 ↦ R.kept x (fun h ↦ h2 (hm0 h)) (hkm x h1)
  refine (clear_step hp hk hitR hw hok hpc hrsp (fun {x} hq ↦ ?_) (fun hh ↦ itW_of hk hh hsl2 hff2) hregs hsl2 hff2).mono fun s3 h3 ↦ ?_
  · rcases hq with hq | hq
    · exact hrt2 (hI.stkMapped x hq) (hstkR hq)
    · exact hrt2 (hdisp.mapped x (Disp.shared_iff.mpr (.inl (fixed_disp hq)))) fun h' ↦ hr.fixed_rt h' (fixed_disp hq)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := id R.step
  have hitF : c.X.Fixed st.data.dmem c.X.it := .inr (.inl (ProverX64V3Clmul.Mle.FillTab.inRange_self _))
  have hrt : RtAt c.rt σ' s3.data.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same t1 e5 e6 (fun x hq ho ↦ hr.fixed_rt (hm0 (t5 x ho)) ((show x = c.X.it from hq) ▸ hitF))
    fun l hl i hi hq ↦ hdisp.pub.itGot l hl i hi (by rw [show gotAddr l + BitVec.ofNat 64 i = c.X.it from hq]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)
  have hit : ∀ {x}, ¬c.X.Fixed st.data.dmem x → s3.data.dmem.get? x = s2.data.dmem.get? x := fun hF ↦ e6 _ fun h ↦ hF ((show _ = c.X.it from h) ▸ hitF)
  have hkept : KeptOff (RtMem σc c.X.T lines st.data.dmem) st.data.dmem s3.data.dmem := fun x hx hm ↦ e5 x (hrt2 hm hx)
  -- A fixed byte but `IN_TASK` is as at the closure's entry, and so is a worker's number.
  have hfix2 : ∀ {x}, x ≠ c.X.it → c.X.Shared lines st.data.dmem x → ¬RtMem σc c.X.T lines st.data.dmem x → s3.data.dmem.get? x = dm.dmem.get? x := fun {x} h1 h2 h3 ↦
    (e6 x h1).trans (R.same x fun h ↦ h.elim (fun h ↦ hstkS (hZ _ h) h2) fun h ↦ h.elim (fun h ↦ (hBs h).1 h2) fun h ↦ h3 (hm0 h))
  have hS2 := R.slots
  obtain ⟨gs, hgs⟩ := R.post
  refine ⟨e1, e4, fun s hs h8 ↦ (hsl2 s hs h8).of_agree fun i hi ↦ e6 _ fun h ↦ hstkS (x := c.l + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 i) (by
      have := hsl8 s (hhs s hs)
      rw [Prove.add_add_ofNat]
      exact hf.frame_stack (o := s.1 + i) (by omega)) (by rw [show c.l + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 i = c.X.it from h]; exact Disp.shared_iff.mpr (.inl hitF)), ⟨e2, e3.trans hdf, hkept, fun x hx ↦ ?_, e7, fun x hx ↦ hm0 (t5 x hx), fun i hi x hx ↦ hm0 (t3 i hi x hx), t7,
      ProverX64V3Clmul.DispKit.tls_of_same t2 e5 e6 fun i hi x hq hx ↦ ?_, hrt, fun x hx _ ↦ L.hole _ _ hrt x hx, fun hT ↦ ?_⟩, t4, fun b hb hn x hx ↦ hm0 (t6 b hb hn x hx), ?_,
      cs, gs, hgs.tiles, fun cl hcl ↦ ⟨?_, (hgs.holds cl hcl).2⟩, hgs.apart⟩
  · refine (e6 x fun h ↦ hx (.inl (.inl h))).trans ((R.same x fun h ↦ hx ?_).trans ?_)
    · rcases h with h | h | h
      · refine .inl ?_
        rcases hZl _ h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (hm0 h)))
    · by_cases hin : InRange c.dc.base K.fsz x
      · exact hkp.frame x (fun h ↦ hx (.inl h)) hin
      · refine hkp.same x fun h ↦ hx (.inl ?_)
        rcases h with h | h | h | h
        · exact .inl h
        · exact absurd h hin
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
  · exact (hdisp.apart x (.inr (.inl (by rw [show x = c.X.it from hx]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi hq
  · have PP := hI.pool hT
    have HP := hr.openPre hK he L.free hT hk.rsp
    have hpl : ∀ q, PoolMem c.X.p c.X.wp c.X.T st.data.dmem q ∨ ProverX64V3Clmul.Runtime.Statics q → s3.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
      rcases hq with hq | hq
      · have hF : c.X.Fixed st.data.dmem q := .inl ⟨hT, hq⟩
        exact (hfix2 (fun e ↦ PP.itApart ((show q = c.dc.X.it from e) ▸ hq)) (Disp.shared_iff.mpr (.inl hF)) fun h ↦ hr.fixed_rt h hF).trans (hpo q hT hq)
      · have hF : c.X.Fixed st.data.dmem q := .inr (.inr (.inl (.inl hq)))
        obtain ⟨a, b, e⟩ := statics_shared hI hT hq
        exact (hfix2 e (Disp.shared_iff.mpr (.inl hF)) fun h ↦ hr.fixed_rt h hF).trans (hkp.shared hI a b e)
    have hpa := pool_of_agree hk hT hpl
    refine ⟨.of_agree (fun q hn hm ↦ hkept q (fun h ↦ hn (.inl h)) hm) (fun q hq ↦ .inl (hm0 (t5 q hq))) (fun i hi q hq ↦ .inl (hm0 (t3 i hi q hq))) t7 (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
      (fun q hq ↦ ?_) fun q hq ↦ ?_, ?_⟩
    · rcases hq with hq | hq
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        exact (WordAt.byte (ProverX64V3Clmul.Runtime.PoolAt.workers hpa.1.1).1 hi).trans (WordAt.byte (ProverX64V3Clmul.Runtime.PoolAt.workers PP.pool).1 hi).symm
      · exact hpa.2 q hq
    · obtain ⟨o1, o2, o3⟩ := HP.ids q hq
      have hs := hdisp.shared_of_id (lines := lines) (d' := st.data.dmem) hq
      refine (hfix2 o2 hs fun hx ↦ ?_).trans (hkp.same q fun hx ↦ ?_)
      · rcases hx with hx | hx | ⟨i', hj, hin⟩
        · exact (hdisp.own _ hs).1 hx
        · exact not_isNone_of_isSome (hdisp.mapped _ hs) hx
        · obtain ⟨i, -, hi, hx⟩ := hq
          have hpos : 0 < (lines i').2 := Nat.pos_of_ne_zero fun h0 ↦ by
            simp only [lineBlock, lineBytes, InRange, h0] at hin
            omega
          rw [(hdisp.tls i hi).2.2.2.2.1] at hx
          exact (hdisp.tls i hi).2.2.2.2.2.2 q (.inr (.inl hx)) _ ((hdisp.tls i' hj).2.1 hpos) hin
      · rcases hx with hx | hx | hx | hx
        · exact o2 hx
        · exact o1 (hf.frame_stk hx)
        · exact o3 hx.2
        · exact o1 (hf.out_stack hx).1
    · obtain ⟨_, _, _, _, a, b, c', e, f, _⟩ := hpa.1.1
      exact ⟨a, b, c', hpa.1.2, e, f⟩
  · have S2 : SlotsAt c W σc lines st.data.dmem n σ' lines cs s2.data.dmem := ⟨hS2.tiles, hS2.after, fun w hw b hb ↦ ⟨(hS2.live w hw b hb).1, fun x hx ↦ hm0 ((hS2.live w hw b hb).2 x hx)⟩, hS2.apart⟩
    refine S2.move (j.use st.data.dmem fun _ _ ↦ rfl) fun w hw x hx ↦ hit fun hf ↦ ?_
    rcases hx with hx | ⟨b, hb, hx⟩
    · exact (hBs (j.line w hw x hx)).1 (Disp.shared_iff.mpr (.inl hf))
    · exact hr.fixed_rt ((S2.live w hw b hb).2 x hx) hf
  · have hcO := Tiles.claimOf hS2.tiles cl hcl
    refine j.post _ _ _ _ hcO (hgs.holds cl hcl).1 fun x hx ↦ hit fun hf ↦ ?_
    rcases hx with hx | ⟨b, hb, hx⟩
    · exact (hBs (j.wr _ x hcO hx)).1 (Disp.shared_iff.mpr (.inl hf))
    · obtain ⟨b1, -, b3⟩ := (hgs.holds cl hcl).2 b hb
      refine hr.fixed_rt (hm0 ?_) hf
      rcases b3 with b3 | ⟨w, hw, b3⟩
      · exact t6 b b1 b3 x hx
      · exact .inr (.inr ⟨w, hw, by rw [← (mem_lineTok.mp b3).1]; exact hx⟩)

/-- **The dispatch where the site calls the closure itself**, from the closure's entry. -/
theorem job_inlT (P : SiteKit K) (hp : Placed code k) (he : OEntry c) (hK : SiteFit K) (L : SiteLib c S) (hr : ORun c lines bl sp' pf' pv σc st.data) (hk : AtHeadK K k c.dc σc lines n st)
    (j : SiteJobB K c bl st.data n S ids W J R Bf Wc Q calls) {s1 : MachineState} {tr : List (Reg64 × DVal)} {itR : List Reg64} {jt : List (Nat × Nat)} {cu : List Nat} {lv : List Leaf} (hitR : itROk K tr itR = true) (wT : run code jt cu K.tback (clrS K itR) = some lv)
    (okT : clrOk K tr lv = true) (okSv : savedOk tr = true) (ht : AtTramp K k c.dc n st.data s1) (htr : ∀ r ∈ tr, reg s1.data r.1 = r.2.eval c.dc st.data) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull calls s ∨ ∃ σ' lines' cs, JobEndB K k c W Bf Q n σc lines st.data σ' lines' cs s) s1 := by
  have hI := hk.inv
  have hf := hI.fr
  have hdisp := hr.disp
  have hPre := job_inlPre he hK L hr hk j ht
  obtain ⟨dm, pcm⟩ := s1
  have hpc0 : pcm = Kraken.label! K.tramp := ht.pc
  subst hpc0
  have hkm : Kept st.data.dmem dm.dmem := ht.keep.kept
  have hSi : S + 8 ≤ c.dc.S := by have := L.stack; omega
  have hq8 : (c.dc.base + 8#64).toNat = c.dc.base.toNat + 8 := by have := hf.top; have := hf.f24; exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hcell : WordAt dm.dmem c.X.cell 8 0 := by
    have h0 := hI.pub.cellW
    rw [show c.dc.X.w0 = 0 from hdisp.w0E] at h0
    exact h0.of_agree fun i hi ↦ by
      have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) := inRange_of_lt _ hi
      exact ht.keep.shared hI (.inr (.inr (.inr hin))) (fun hm ↦ (hI.pool hm.1).cellApart i hi hm.2) fun he' ↦ hI.pub.itCell (he' ▸ hin)
  have hT0 : 0 < c.X.T := Nat.lt_of_le_of_lt (Nat.zero_le _) hI.pub.w0
  refine Eventually.bind (job_tramp L ht.pos j hdisp.cellE ht.rdi ht.rsi ht.rdx (stackOk_of hf ht.rsp hSi fun x hx ↦ hkm x (hI.stkMapped x hx)) (by rw [show rspOf dm = _ from ht.rsp, hq8]; have := hf.al; omega) ht.df hcell hT0 hPre) fun s2 h2 ↦ ?_
  rcases h2 with h2 | ⟨σ', R⟩
  · exact .done _ (.inl h2)
  exact (job_clear P hp he hK L hr hk j ht.keep (fun q hT hq ↦ ht.pool q hT hq) (fun x hx ↦ ProverX64V3Clmul.DispKit.scratchRet_stk hf ht.rsp hSi hx) (fun x hx ↦ scratchRet_low hf ht.rsp hSi hx) R.toInlEff hitR wT okT
    (R.pc.trans ht.retA) (by rw [R.rsp, show rspOf dm = _ from ht.rsp, BitVec.add_assoc]; rfl) R.df fun r hr ↦ (R.regs r.1 (List.all_eq_true.mp okSv r hr)).trans (htr r hr)).mono fun _ h ↦ .inr ⟨_, _, _, h⟩

/-- **The dispatch where the site calls the closure itself**: a stop at a refused allocation, or the dispatch's end; without a task no claim runs. -/
theorem job_inl (P : SiteKit K) (hp : Placed code k) (he : OEntry c) (hK : SiteFit K) (L : SiteLib c S) (hr : ORun c lines bl sp' pf' pv σc st.data) (hk : AtHeadK K k c.dc σc lines n st)
    (j : SiteJobB K c bl st.data n S ids W J R Bf Wc Q calls) (hn : 0 < n ∨ P.I.isLeft = true) (h : AtInl K k c.dc P.D.rs st.data st1) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull calls s ∨ ∃ σ' lines' cs, JobEndB K k c W Bf Q n σc lines st.data σ' lines' cs s) st1 := by
  have hcr : rsOk K K.callRegs P.D.rs = true := List.all_eq_true.mpr fun r hr ↦ by
    have := List.all_eq_true.mp P.D.okCR r hr
    simp only [Bool.and_eq_true] at this
    have h2 := this.2
    revert h2
    cases r.2.headSym K with
    | some s => exact id
    | none =>
      intro h2
      have h3 : (decide (r.2 = DVal.lock) && regIn K.lockRegs r.1) = true := h2
      rw [P.lockR] at h3
      simp [regIn] at h3
  rcases hI : P.I with I | I
  · refine (inl_step hp hk P.D.okSl P.D.okHs P.D.okN hcr I.okRs I.wI I.okI h).bind fun s1 h1 ↦ ?_
    rcases h1 with h1 | ⟨rfl, h1, h2, h3, h4, h5⟩
    · exact job_inlT P hp he hK L hr hk j I.okItR I.wT I.okT I.okSv h1.1 h1.2
    have hkp : PubKeep K c.dc K.hslots st.data s1.data.dmem := by rw [h4]; exact h.keep
    have hag : ∀ x, SiteG K c bl x → s1.data.dmem.get? x = st.data.dmem.get? x := fun x hx ↦ (hx.byte hK he hr).pub hK hkp
    have use := j.use _ hag
    have E : InlEff c W Bf Q 0 (fun _ ↦ False) σc lines s1.data σc [] s1.data :=
      { step := ProverX64V3Clmul.Runtime.rtStep_of_offRt (W := fun _ ↦ False) (hkp.rtAt hk.inv) (keep_tls hr he hK hk hkp) (fun _ h ↦ h) (fun _ _ ↦ rfl) fun _ h ↦ h.elim
        kept := fun _ _ h ↦ h
        same := fun _ _ ↦ rfl
        slots := ⟨Nat.le_refl 0, fun w hw ↦ (use.init w hw).2, fun w hw b hb ↦ (by rw [(use.init w hw).1] at hb; cases hb), fun w hw b hb ↦ (by rw [(use.init w hw).1] at hb; cases hb)⟩
        post := ⟨fun _ ↦ [], Nat.le_refl 0, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩ }
    exact (job_clear P hp he hK L hr hk j hkp (fun q hT hq ↦ by rw [h4]; exact h.pool q hT hq) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) E I.okItR I.wE I.okE h1 h2 h3 h5).mono fun _ h ↦ .inr ⟨_, _, _, h⟩
  · have hn : 0 < n := hn.resolve_right (by rw [hI]; exact Bool.false_ne_true)
    exact (inl_stepT hp hk hn P.D.okSl P.D.okHs P.D.okN hcr I.okRs I.wI I.okI h).bind fun s1 h1 ↦ job_inlT P hp he hK L hr hk j I.okItR I.wT I.okT I.okSv h1.1 h1.2

/-- **The dispatch**, from its head by either path: a stop at a refused allocation of a claim, or the dispatch's end. -/
theorem job_runB (P : SiteKit K) (hp : Placed code k) (he : OEntry c) (hK : SiteFit K) (L : SiteLib c S) (hr : ORun c lines bl sp' pf' pv σc st.data) (hk : AtHeadK K k c.dc σc lines n st)
    (j : SiteJobB K c bl st.data n S ids W J R Bf Wc Q calls) (hn : 0 < n ∨ P.I.isLeft = true) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull calls s ∨ ∃ σ' lines' cs, JobEndB K k c W Bf Q n σc lines st.data σ' lines' cs s) st :=
  (head_ends P.D.H hp hk).bind fun _ h1 ↦ h1.elim (fun h ↦ job_inl P hp he hK L hr hk j hn h.1) fun h ↦ job_pool P hp he hK L hr hk j h

/-- **The dispatch** of claims that keep blocks in their workers' slots only. -/
theorem job_run {Q : Claim → DataMem → Prop} (P : SiteKit K) (hp : Placed code k) (he : OEntry c) (hK : SiteFit K) (L : SiteLib c S) (hr : ORun c lines bl sp' pf' pv σc st.data) (hk : AtHeadK K k c.dc σc lines n st)
    (j : SiteJob K c bl st.data n S W J R Bf Wc Q calls) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull calls s ∨ ∃ σ' lines' cs, JobEnd K k c W Bf Q n σc lines st.data σ' lines' cs s) st :=
  (job_runB P hp he hK L hr hk (Q := fun cl _ ↦ Q cl) ⟨j.lt, j.use, fun cl _ d d' h h1 h2 ↦ j.post cl d d' h h1 fun q hq ↦ h2 q (.inl hq), j.run, j.reads, j.src, j.line, j.wr, j.out, j.calls⟩ (.inl j.pos)).mono fun _ h ↦ h.imp_right
    fun ⟨σ', lines', cs, E⟩ ↦ ⟨σ', lines', cs, E.pc, E.regs, E.words, E.site, E.keep, E.born, E.slots, by obtain ⟨cs', gs, h⟩ := E.post; exact ⟨cs', h.tiles, fun cl hcl ↦ (h.holds cl hcl).1⟩⟩

/-! ## The run after the dispatch -/

/-- The blocks that the workers' slots hold. -/
@[expose] def slotsB (W : Slots) (T : Nat) (d : DataMem) : List Region := (List.range T).flatMap fun w ↦ W.H w d

omit [Host] in
/-- Two different blocks of a list of blocks that are apart. -/
theorem apart_mem2 {l : List Region} (h : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {a b : Region} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact hp i j hi hj hij
  · exact absurd rfl hne
  · exact (hp j i hj hi hij).symm

/-- **A block that is new after the dispatch** is in memory that the library hands out, or in an old line. -/
theorem JobEndB.newLive (E : JobEndB K k c W Bf Q n σc lines d0 σ' lines' cs st1) : ∀ b ∈ σ'.live, b ∈ σc.live ∨ ∀ q, InRange b.1 b.2 q → Born σc d0.dmem q ∨ LineB c lines q := fun b hb ↦
  or_iff_not_imp_left.mpr fun hn q hq ↦ (E.born b hb hn q hq).elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr h)) .inr

/-- **The run goes on after the dispatch**, and holds the slots' blocks too. The blocks of one slot have positive sizes, no two of them the same. -/
theorem JobEnd.run {Q : Claim → DataMem → Prop} (he : OEntry c) (hK : SiteFit K) (hf : ImgFree c) (hr : ORun c lines bl sp' pf' pv σc d0) (hrsp : rspOf d0 = c.l + 16#64) (hdf : d0.df = false) (hBf : ∀ q, Bf q → Ours c bl q)
    (hsz : ∀ w < c.X.T, (∀ b ∈ W.H w st1.data.dmem, 0 < b.2) ∧ List.Pairwise (fun a b ↦ a.2 ≠ b.2) (W.H w st1.data.dmem)) (E : JobEnd K k c W Bf Q n σc lines d0 σ' lines' cs st1) :
    ORun c lines' (slotsB W c.X.T st1.data.dmem ++ bl) sp' pf' pv σ' st1.data ∧
      LSt c.dc 16 (KeepBut c σc d0.dmem (LineB c lines) fun q ↦ c.X.W lines d0.dmem q ∨ Bf q) (siteDr K) d0 σ' st1.data := by
  have hS := E.slots
  have hLA := E.site.rt.2.1
  have hap : ∀ a ∈ σ'.live, ∀ b ∈ σ'.live, a ≠ b → Apart a.1 a.2 b.1 b.2 := fun a ha b hb hne ↦ apart_mem2 hLA.2.1 ha hb hne
  have hnotIn : ∀ {a b : Region} {x : BitVec 64}, a ∈ σ'.live → b ∈ σ'.live → a ≠ b → InRange a.1 a.2 x → ¬InRange b.1 b.2 x := fun {a b x} ha hb hne h1 h2 ↦
    ProverX64V3Clmul.Runtime.not_inRange_of_apart (hap b hb a ha (Ne.symm hne)) (hLA.2.2 b hb).2.1 (hLA.2.2 a ha).2.1 h1 h2
  have hRB : ∀ {x}, RtMem σc c.X.T lines d0.dmem x → Born σc d0.dmem x ∨ LineB c lines x := fun hx ↦ hx.elim (fun h ↦ .inl (.inl h)) fun hx ↦ hx.elim (fun h ↦ .inl (.inr h)) .inr
  refine hr.siteO (nb := slotsB W c.X.T st1.data.dmem) hK he hf hrsp hdf E.site hBf E.keep (fun b hb ↦ or_iff_not_imp_left.mpr fun hn x hx ↦ hRB (E.born b hb hn x hx))
    (fun b hb ↦ ?_) (List.pairwise_flatMap.mpr ⟨fun w hw ↦ ?_, List.pairwise_lt_range.imp_of_mem fun {w w'} hw hw' hlt a ha b hb ↦ ?_⟩)
  · obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp hb
    have hw := List.mem_range.mp hw
    obtain ⟨l1, l2⟩ := hS.live w hw b hb
    refine ⟨l1, (hsz w hw).1 b hb, fun x hx ↦ ⟨hRB (l2 x hx), fun ⟨i, hi, hl⟩ ↦ ?_⟩⟩
    have hp : 0 < (lines' i).2 := by
      by_contra h0
      have h0 : (lines' i).2 = 0 := by omega
      unfold lineBlock InRange at hl
      simp [h0] at hl
    exact hnotIn l1 ((E.site.tls i hi).2.1 hp) (fun e ↦ (hS.apart w hw b hb).2 i hi (mem_lineTok.mpr ⟨e, hp⟩)) hx hl
  · have hw := List.mem_range.mp hw
    exact (hsz w hw).2.imp_of_mem fun {a b} ha hb hne ↦ hap a (hS.live w hw a ha).1 b (hS.live w hw b hb).1 fun e ↦ hne (by rw [e])
  · have hw := List.mem_range.mp hw
    have hw' := List.mem_range.mp hw'
    exact hap a (hS.live w hw a ha).1 b (hS.live w' hw' b hb).1 fun e ↦ (hS.apart w hw a ha).1 w' hw' (by omega) (e ▸ hb)

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.job_runB
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.job_run
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.JobEnd.run
