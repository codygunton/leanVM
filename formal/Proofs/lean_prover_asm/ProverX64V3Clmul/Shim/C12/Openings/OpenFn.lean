import ProverX64V3Clmul.KeccakGkr.OpenFn.Join
import ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen
import ProverX64V3Clmul.KeccakGkr.RowsSums.SiteKit
import ProverX64V3Clmul.Runtime.Threads.Pool.SiteKit
import ProverAsm.Heavy

/-!
# C12.11, clauses 15 and 17: the openings of the dispatches in the Keccak GKR's `open`

From the entry of `open::open` (`OEntry`), with two threads and two tasks or more, a run is at the store that opens the dispatch, or it stops at a
refused allocation (`OpenRefused`):

- `to_openSums`: the step sums' dispatch (601), with `StepSums.SiteOpen.AtOpen`;
- `to_openFirst`: the dispatch that makes the first rows (1010), with `OpenSite.AtOpen` and the site's checks (`firstSite_ok`);
- `to_openNext`: the one that folds the rows in round `r` (1453), with the same (`nextSite_ok`).

Each opening is also in the pool's form (`SiteAtOpen`), with the job's invariant at the view of `drain`'s call; `sum_kit` to `next_row` are the checks of the three rows.
-/

namespace Deployment.C12.Openings

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.OpenOpen ProverX64V3Clmul.KeccakGkr.OpenFn
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange)
open ProverX64V3Clmul.KeccakGkr.Rows (openStack)
open ProverX64V3Clmul.Mle.EvalPar (closed_budget)
open LeanVM.Parameters LeanVM.Protocol.Compile

section
variable [Host] {K : DispSite} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}
  {st : MachineState} {k n S : Nat}

theorem threads_lt (hr : ORun c lines bl sp pf pv σ st.data) (hT : 2 ≤ c.X.T) : c.X.T < 2 ^ 60 := by
  have h := (ProverX64V3Clmul.Runtime.PoolAt.array (hr.disp.pool hT).pool).2
  unfold NoWrap workerBytes at h
  omega

/-- **From a dispatch's head to its opening**, with two threads and two tasks or more: no other end. -/
theorem job_open (P : SiteKit K) (hp : Placed openCode k) (he : OEntry c) (hK : SiteFit K) (L : SiteLib c S) (hr : ORun c lines bl sp pf pv σ st.data)
    (hk : AtHeadK K k c.dc σ lines n st) (hT : 2 ≤ c.X.T) (hn : 2 ≤ n) :
    Eventually (step1 Host.exe) (fun o ↦ AtCore K k c.dc P.C.pR P.C.opn n st.data o ∧
      (∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
      OpenFacts K c.dc σ lines n S st.data o.data (P.C.view openCode k c.dc S σ.thr o.data)) st := by
  have HP := hr.openPre hK he L.free hT hk.rsp
  have hT60 := threads_lt hr hT
  refine (head_ends P.D.H hp hk).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨-, hlt⟩ | h
  · have hlt : n < 2 ∨ c.X.T % 2 ^ 64 < 2 := hlt
    rw [Nat.mod_eq_of_lt (by omega)] at hlt
    omega
  · exact (SiteCert.open_stepK (H := P.D.H) hp hk P.wO P.okO P.D.okN P.D.okSl h).mono fun o ⟨hcore, hshut, _⟩ ↦
      ⟨hcore, hshut, SiteCert.facts hk.inv HP hk.rsp hT P.ok P.D.okSl P.D.okData L.stack hcore⟩

theorem room_of (hr : ORun c lines bl sp pf pv σ st.data) (hT : 2 ≤ c.X.T) (hn : n < 2 ^ 58) : CounterRoom c.X.T n 0 := by
  have := threads_lt hr hT
  exact ⟨Nat.zero_le _, by omega⟩

/-- **The opening in the pool's form**, from the kit's facts there. -/
theorem kit_form (P : SiteKit K) (he : OEntry c) (hK : SiteFit K) (L : SiteLib c S) (hr : ORun c lines bl sp pf pv σ st.data) (hT : 2 ≤ c.X.T) (hn : n < 2 ^ 58) {o : MachineState}
    (hcore : AtCore K k c.dc P.C.pR P.C.opn n st.data o) (OF : OpenFacts K c.dc σ lines n S st.data o.data (P.C.view openCode k c.dc S σ.thr o.data)) {JobAt : DataMem → Prop}
    (hjob : JobAt (P.C.view openCode k c.dc S σ.thr o.data).dmem) :
    ProverAsm.Threads.Pool.SiteAtOpen (P.C.row openCode) k c.rt S c.X.T c.X.cell c.X.p (c.l + 16#64) (K.job c.dc n) JobAt o
      ((P.C.row openCode).view k S c.X.T c.X.p c.X.wp (c.l + 16#64) σ.thr o.data) :=
  SiteCert.siteAtOpen (hr.headInv hK he L.free) L.stack (by have := L.budget; show c.rt.budget ≤ _; omega) hcore (room_of hr hT hn) hr.disp.w0E OF hjob

/-! The checks of the three rows. -/

omit [Host] in
theorem sum_kit : (sumC.row openCode).KitOk = true := by decide +kernel

omit [Host] in
theorem sum_row : (sumC.row openCode).Ok = true := by decide +kernel

omit [Host] in
theorem first_kit : (firstC.row openCode).KitOk = true := by decide +kernel

omit [Host] in
theorem first_row : (firstC.row openCode).Ok = true := by decide +kernel

omit [Host] in
theorem next_kit : (nextC.row openCode).KitOk = true := by decide +kernel

omit [Host] in
theorem next_row : (nextC.row openCode).Ok = true := by decide +kernel

/-- The rows' invariant at the view of the call. -/
theorem rows_at (hK : SiteFit K) (he : OEntry c) (hr : ORun c lines bl sp pf pv σ st.data) {E : RowsSums.RsEnv} {src : RowsSums.RowSrc} {lc : Label} {N : Nat} (hs : src.Local)
    (hinv : RowsSums.RsInv E src lc c.X.T N st.data.dmem) (hrd : ∀ x, RowsSums.RsRd E src lc x → SiteG K c bl x) (hrw : (E.rowsP, 96 * N) ∈ bl) (hsl : (E.slots, 128 * c.X.T) ∈ bl)
    {o m : MachineData} (OF : OpenFacts K c.dc σ lines n S st.data o m) : RowsSums.RsInv E src lc c.X.T N m.dmem := by
  have src' : ∀ x, RowsSums.RsJ E src lc c.X.T N x → SiteG K c bl x := fun x hx ↦
    hx.elim (hrd x) fun hx ↦ .inr (.inl (.inr (hx.elim (fun h ↦ ⟨_, hrw, h⟩) fun h ↦ ⟨_, hsl, h⟩)))
  exact hinv.frame hs (fun q hq ↦ (SiteG.byte hK he hr (hrd q hq)).pub hK OF.memV.keep) fun q hq ↦ OF.memV.keep.kept q (SiteG.byte hK he hr (src' q hq)).map

/-! ## The sites of the rows -/

/-- The dispatch that makes the first rows. -/
def firstSite : OpenSite.Site := ⟨firstC.cert, 1010, 19⟩

/-- The dispatch that folds the rows. -/
def nextSite : OpenSite.Site := ⟨nextC.cert, 1453, 19⟩

omit [Host] in
theorem firstSite_ok : firstSite.Ok where
  check := by decide +kernel
  fixed := by decide +kernel
  pool := by decide +kernel
  quiet := by decide +kernel
  regs := by decide +kernel
  last := by decide +kernel
  own := rfl
  rd := rfl
  wr := rfl

omit [Host] in
theorem nextSite_ok : nextSite.Ok where
  check := by decide +kernel
  fixed := by decide +kernel
  pool := by decide +kernel
  quiet := by decide +kernel
  regs := by decide +kernel
  last := by decide +kernel
  own := rfl
  rd := rfl
  wr := rfl

/-- **A site at its opening**, from the kit's facts there. -/
theorem site_atOpen (Q : OpenSite.Site) {j : Nat} (hj : Q.o = j) (he : OEntry c) (hK : SiteFit K) (L : SiteLib c S) (hr : ORun c lines bl sp pf pv σ st.data)
    (hT : 2 ≤ c.X.T) (hn : n < 2 ^ 58) {o : MachineState} (hcore : AtCore K k c.dc .r12 j n st.data o)
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v)
    (OF : OpenFacts K c.dc σ lines n S st.data o.data (OpenSite.view Q k S c.X.T c.X.p c.X.wp (c.l + 16#64) σ.thr o.data)) :
    OpenSite.AtOpen Q k c.rt S c.X.T c.X.tbs c.X.off c.X.cell σ lines c.X.p c.X.wp (c.l + 16#64) (K.job c.dc n) o := by
  have hdisp := hr.disp
  have PP := hdisp.pool hT
  have hf := hK.frameOk he
  have hS := L.stack
  have hb := L.budget
  have h16 : (c.l + 16#64).toNat = c.l.toNat + 16 := by
    have := hf.top; have := hf.f24
    exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by show c.dc.base.toNat + 16 < _; omega)
  have hlo := hf.lo
  have htop := hf.top
  have h24 := hf.f24
  exact {
    pc := by rw [hj]; exact hcore.pc
    rsp := hcore.rsp
    pool := hcore.pool
    df := hcore.df
    room := by rw [h16]; show _ ≤ c.dc.base.toNat + 16; omega
    budget := by omega
    shut := hshut
    rtO := OF.rtO
    live := OF.live
    array := OF.array
    poolN := ⟨(ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2, (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2, PP.workers⟩
    exited := OF.memO.exited
    cellEq := hdisp.cellE
    cells := hdisp.cellsGot
    tasks := room_of hr hT hn
    pre := by have := OF.pre; rwa [show c.dc.X.w0 = 0 from hdisp.w0E] at this
    rtAt := OF.rtV
    tls := OF.tls
    loc := OF.loc
    there := OF.there
    stk := OF.stk
    top := OF.top
    bar := fun slot hsl stk mem ↦ OF.bar slot hsl AtStop stk mem }

end

/-! ## The step sums -/

section
variable [Host] {k S : Nat} {c : OCall} {st : MachineState} {lines : Nat → BitVec 64 × Nat} {inP : BitVec 64} {hs hd ho : VecHdr}
  {tn : Nat → BitVec 64 × BitVec 64} {gs : List (List Nat)} {suP : BitVec 64} {σ : RtState}

/-- **The step sums' site at its opening**, from the head of the dispatch (559). -/
theorem sums_open (hp : Placed openCode k) (he : OEntry c) (hK : SiteFit sumK) (L : SiteLib c S) (H : At559 k c lines inP hs hd ho tn gs suP σ st)
    (hT : 2 ≤ c.X.T) (hn : 2 ≤ c.n / 512) :
    Eventually (step1 Host.exe) (fun o ↦ StepSums.SiteOpen.AtOpen k c.rt S c.X.T c.X.tbs c.X.off c.X.cell σ lines c.X.p c.X.wp (c.l + 16#64)
      (sumY c inP hs hd ho tn gs suP) o ∧
      ProverAsm.Threads.Pool.SiteAtOpen (sumC.row openCode) k c.rt S c.X.T c.X.cell c.X.p (c.l + 16#64) (StepSums.job (sumY c inP hs hd ho tn gs suP)) (StepSums.Inv (sumY c inP hs hd ho tn gs suP)) o
        ((sumC.row openCode).view k S c.X.T c.X.p c.X.wp (c.l + 16#64) σ.thr o.data)) st := by
  obtain ⟨-, hn5, hn56⟩ := he.n_ge
  have hR := H.s.run
  have htk := (sumY_tasks (inP := inP) (hs := hs) (hd := hd) (ho := ho) (tn := tn) (gs := gs) (suP := suP) he).1
  have hk := H.head he L.free hK
  rw [htk] at hk
  have HP := hR.openPre hK he L.free hT hk.rsp
  have hinv0 := H.inv he L.free hK
  refine (job_open sumKit hp he hK L hR hk hT hn).mono fun o ⟨hcore, hshut, OF0⟩ ↦ ?_
  have OF : OpenFacts sumK c.dc σ lines (c.n / 512) S st.data o.data (StepSums.SiteOpen.view k S c.X.T c.X.p c.X.wp (c.l + 16#64) σ.thr o.data) := OF0
  generalize hm : StepSums.SiteOpen.view k S c.X.T c.X.p c.X.wp (c.l + 16#64) σ.thr o.data = m at OF
  have hbuf : ∀ {q}, InRange (sumY c inP hs hd ho tn gs suP).buf (24 * (sumY c inP hs hd ho tn gs suP).N) q → InRange suP (24 * c.n) q := fun {q} h ↦ by
    rw [sumY_N] at h; exact h
  have hours : ∀ {q}, InRange suP (24 * c.n) q → Ours c ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) q := fun hq ↦
    .inr ⟨_, List.mem_cons_self .., hq⟩
  have hbyte : ∀ {q}, StepSums.Bytes (sumY c inP hs hd ho tn gs suP) q → SiteByte sumK c lines σ st.data q := fun {q} hq ↦
    SiteG.byte hK he hR (hq.elim (fun h ↦ sumRd_site (sum_reads he L.free H.s.dat h)) fun h ↦ .inr (.inl (hours (hbuf h))))
  have hjob : sumK.job c.dc (c.n / 512) = StepSums.job (sumY c inP hs hd ho tn gs suP) := by rw [← htk]; rfl
  have hinv : StepSums.Inv (sumY c inP hs hd ho tn gs suP) m.dmem := hinv0.congr (fun q hq ↦ by
      rcases hq with hq | hq
      · exact (hbyte (.inl hq)).pub hK OF.memV.keep
      · refine OF.memV.keep.same q fun h ↦ ?_
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
        exact (pub_offRt hk.inv h).2 "memset" (by simp [runtimeSyms]) j hj (ProverX64V3Clmul.Mle.FillTab.inRange_self _))
    fun q hq ↦ OF.memV.keep.kept q (hbyte hq).map
  have hzero : ∀ q, InRange (sumY c inP hs hd ho tn gs suP).buf (24 * (sumY c inP hs hd ho tn gs suP).N) q → m.dmem.get? q = some 0 := fun q hq ↦ by
    rw [(hbyte (.inr hq)).pub hK OF.memV.keep]
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange (hbuf hq)
    exact H.zero j hj
  have hbytes : ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem, StepSums.SiteBytes (sumY c inP hs hd ho tn gs suP) (dispOf c.rt S c.X.T c.X.tbs c.X.off
      (sumK.job c.dc (c.n / 512)) c.X.cell σ lines 0 m slot (fun _ ↦ False) AtStop stk mem) := fun slot hsl stk mem ↦
    ⟨fun q hq ↦ (hbyte hq).off hK he hR hT L.stack HP OF slot stk mem, fun q hq ↦ SiteByte.fixedO hK he L.free hR hT OF (hours (hbuf hq)) hsl stk mem⟩
  subst hm
  have hdisp := hR.disp
  have PP := hdisp.pool hT
  have hf := hK.frameOk he
  have hS := L.stack
  have hb := L.budget
  have hlo := hf.lo
  have htop := hf.top
  have h24 := hf.f24
  have h16 : (c.l + 16#64).toNat = c.l.toNat + 16 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by show c.dc.base.toNat + 16 < _; omega)
  refine ⟨?_, by rw [← hjob]; exact kit_form sumKit he hK L hR hT (by omega) hcore OF0 hinv⟩
  exact {
    pc := hcore.pc
    rsp := hcore.rsp
    pool := hcore.pool
    df := hcore.df
    room := by rw [h16]; show _ ≤ c.dc.base.toNat + 16; omega
    budget := by omega
    shut := hshut
    rtO := OF.rtO
    live := OF.live
    array := OF.array
    poolN := ⟨(ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2, (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2, PP.workers⟩
    exited := OF.memO.exited
    cellEq := hdisp.cellE
    cells := hdisp.cellsGot
    tasks := by rw [htk]; exact room_of hR hT (by omega)
    pre := by rw [← hjob]; have := OF.pre; rwa [show c.dc.X.w0 = 0 from hdisp.w0E] at this
    rtAt := OF.rtV
    tls := OF.tls
    loc := OF.loc
    there := by rw [← hjob]; exact OF.there
    stk := OF.stk
    top := OF.top
    bar := by rw [← hjob]; exact fun slot hsl stk mem ↦ OF.bar slot hsl AtStop stk mem
    inv := hinv
    bytes := by rw [← hjob]; exact hbytes
    zero := hzero }

/-- **From the entry of `open` to the opening of the step sums' dispatch**, or to a refused allocation. -/
theorem to_openSums {S0 : Nat} (L : OpenLibs S0 k c) (he : OEntry c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0))
    (hT : 2 ≤ c.X.T) (hn : 2 ≤ c.n / 512) :
    Eventually (step1 Host.exe) (OutL k st fun o ↦ ∃ (y : StepSums.Layout) (σ : RtState) (lines : Nat → BitVec 64 × Nat),
      StepSums.SiteOpen.AtOpen k c.rt (claimRoom S0) c.X.T c.X.tbs c.X.off c.X.cell σ lines c.X.p c.X.wp (c.l + 16#64) y o ∧
      ProverAsm.Threads.Pool.SiteAtOpen (sumC.row openCode) k c.rt (claimRoom S0) c.X.T c.X.cell c.X.p (c.l + 16#64) (StepSums.job y) (StepSums.Inv y) o
        ((sumC.row openCode).view k (claimRoom S0) c.X.T c.X.p c.X.wp (c.l + 16#64) σ.thr o.data)) st := by
  obtain ⟨_, _, _, _, _, L⟩ := L.start
  have hp := L.code
  refine bindR (((prologue hp he h0 hpc).bind fun _ h ↦ gamma_run L.duplex hp he h).mono fun _ h ↦ .inl h) fun s1 h1 _ ↦ ?_
  refine bindR (slotOne_run L.weights L.room.1 L.room.2.1 L.room.2.2 hp he h1) fun s2 ⟨lines, inP, σ2, h2⟩ _ ↦ ?_
  refine bindR (A := fun st' ↦ At100 k c lines inP σ2 st' ∨ ∃ s, At250 k c lines inP s σ2 st') ((first_scan hp he 63 (s := 0) rfl h2.in_ ⟨h2.r8, h2.r15, h2.rbx, h2.rax, h2.rcx, h2.r14⟩ h2.vec rfl).mono fun _ h ↦ .inl h) fun s3 h3 _ ↦ ?_
  refine bindR (A := fun st' ↦ ∃ σ, At100 k c lines inP σ st' ∨ ∃ vP C, At368 k c lines inP vP C σ st') (h3.elim (fun h ↦ .done _ (.inl ⟨_, .inl h⟩)) fun ⟨s, h⟩ ↦
    bindR (push_first L.lib hp he h) fun t1 ⟨vP, σ, g⟩ _ ↦ g.elim (fun g ↦ .done _ (.inl ⟨_, .inr ⟨_, _, g⟩⟩)) fun g ↦
      bindR ((to_286 hp he g).mono fun _ h ↦ .inl h) fun t2 g2 _ ↦ (scan_rest L.lib L.realloc hp he (64 - (s + 1)) (by have := g2.lt; omega) g2).mono fun _ h ↦ h.imp_left fun ⟨vP, C, σ, h⟩ ↦ ⟨σ, .inr ⟨vP, C, h⟩⟩) fun s4 ⟨σ4, h4⟩ _ ↦ ?_
  refine bindR (folds_head L.grow L.lib.fits L.rustAlloc L.tls L.plt L.lib.fits hp he h4) fun s5 ⟨hs, hd, ho, gs, σ5, h5⟩ _ ↦ ?_
  refine bindR (folds_run hp he L.vts.1 L.site L.jobs L.claims.1 L.claims.2.1 h5) fun s6 ⟨lines6, σ6, tn, h6⟩ _ ↦ ?_
  refine bindR (sums_head L.lib hp he h6) fun s7 ⟨suP, σ7, h7⟩ _ ↦ ?_
  exact (sums_open hp he (sumFit L.vts.2) L.site h7 hT hn).mono fun _ h ↦ .inl ⟨_, _, _, h⟩

/-- **From the entry of `open` to the opening of the dispatch that makes the first rows**, or to a refused allocation. -/
theorem to_openFirst {S0 : Nat} (L : OpenLibs S0 k c) (he : OEntry c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0))
    (hT : 2 ≤ c.X.T) (hn : 2 ≤ RowsSums.tasks c.n) :
    Eventually (step1 Host.exe) (OutL k st fun o ↦ firstSite.Ok ∧ ∃ (σ : RtState) (lines : Nat → BitVec 64 × Nat),
      OpenSite.AtOpen firstSite k c.rt (claimRoom S0) c.X.T c.X.tbs c.X.off c.X.cell σ lines c.X.p c.X.wp (c.l + 16#64)
        (firstK.job c.dc (RowsSums.tasks c.n)) o ∧
      ∃ E src, ProverAsm.Threads.Pool.SiteAtOpen (firstC.row openCode) k c.rt (claimRoom S0) c.X.T c.X.cell c.X.p (c.l + 16#64) (firstK.job c.dc (RowsSums.tasks c.n))
        (RowsSums.RsInv E src RowsSums.C12.tabL c.X.T c.n) o ((firstC.row openCode).view k (claimRoom S0) c.X.T c.X.p c.X.wp (c.l + 16#64) σ.thr o.data)) st := by
  obtain ⟨_, _, C⟩ := L.steps
  obtain ⟨_, _, _, _, _, B⟩ := L.start
  refine bindR (open_start B he h0 hpc) fun _ ⟨p, _, _, _, _, H⟩ _ ↦ ?_
  refine H.toMid C.lib C.code he L.eqTable (closed_budget S0).2.2.2.2.2.1 (L.fits L.eqFits) p (.refl _) fun _ σ1 lines1 P _ _ M p1 r1 ↦ ?_
  refine M.toHead C.lib C.code he C.threads p1 r1 fun s2 σ2 sl pe ef M2 p2 _ ↦ ?_
  have hk := M2.at he C.file p2
  have hlt : RowsSums.tasks c.n < 2 ^ 58 := by
    have := he.n_ge.2.2
    unfold RowsSums.tasks RowsSums.rowChunk
    omega
  exact (job_open firstKit C.code he (firstFit C.file) C.site M2.body.run hk hT hn).mono fun o ⟨hcore, hshut, OF⟩ ↦
    .inl ⟨firstSite_ok, _, _, site_atOpen firstSite (j := 1010) rfl he (firstFit C.file) C.site M2.body.run hT hlt hcore hshut OF, firstE c P sl, firstSrc c P _,
      kit_form firstKit he (firstFit C.file) C.site M2.body.run hT hlt hcore OF (rows_at (firstFit C.file) he M2.body.run (RowsSums.openSrc_local ..) (M2.inv he C.file).1 (M2.inv he C.file).2
        (by simp [firstE, StepPtrs.blocks]) (List.mem_cons_self ..) OF)⟩

/-- **From the entry of `open` to the opening of the dispatch that folds the rows** in round `r` over the step, or to a refused allocation. -/
theorem to_openNext {S0 : Nat} (L : OpenLibs S0 k c) (he : OEntry c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0))
    (hT : 2 ≤ c.X.T) {r : Nat} (hr : r < c.nv) (hn : 2 ≤ RowsSums.tasks (2 ^ (c.nv - (r + 1)))) :
    Eventually (step1 Host.exe) (OutL k st fun o ↦ nextSite.Ok ∧ ∃ (σ : RtState) (lines : Nat → BitVec 64 × Nat),
      OpenSite.AtOpen nextSite k c.rt (claimRoom S0) c.X.T c.X.tbs c.X.off c.X.cell σ lines c.X.p c.X.wp (c.l + 16#64)
        (nextK.job c.dc (RowsSums.tasks (2 ^ (c.nv - (r + 1))))) o ∧
      ∃ E src, ProverAsm.Threads.Pool.SiteAtOpen (nextC.row openCode) k c.rt (claimRoom S0) c.X.T c.X.cell c.X.p (c.l + 16#64) (nextK.job c.dc (RowsSums.tasks (2 ^ (c.nv - (r + 1)))))
        (RowsSums.RsInv E src RowsSums.C1.tabL c.X.T (2 ^ (c.nv - (r + 1)))) o ((nextC.row openCode).view k (claimRoom S0) c.X.T c.X.p c.X.wp (c.l + 16#64) σ.thr o.data)) st := by
  obtain ⟨_, _, C⟩ := L.steps
  refine bindR (L.toRound he hr h0 hpc) fun _ ⟨p, _, _, _, _, _, _, _, _, H⟩ _ ↦ ?_
  refine H.draw C.code he C.add C.addRoom C.duplex p (.refl _) fun _ σ1 pv1 ch sp1 pf1 H1 p1 r1 ↦ ?_
  refine H1.toHead C.lib C.code he C.threads p1 r1 fun _ σ2 rwN sl pe ef H2 p2 _ ↦ ?_
  have hk := H2.at he C.file p2
  have hlt : RowsSums.tasks (2 ^ (c.nv - (r + 1))) < 2 ^ 58 := by
    have h1 : c.n < 2 ^ 56 := he.n_ge.2.2
    have h2 : 2 ^ (c.nv - (r + 1)) ≤ c.n := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    unfold RowsSums.tasks RowsSums.rowChunk
    omega
  exact (job_open nextKit C.code he (nextFit C.file) C.site H2.body.run hk hT hn).mono fun o ⟨hcore, hshut, OF⟩ ↦
    .inl ⟨nextSite_ok, _, _, site_atOpen nextSite (j := 1453) rfl he (nextFit C.file) C.site H2.body.run hT hlt hcore hshut OF, nextE c rwN sl, nextSrc c _ _ ch (2 ^ (c.nv - r)) (2 ^ (c.nv - (r + 1))),
      kit_form nextKit he (nextFit C.file) C.site H2.body.run hT hlt hcore OF (rows_at (nextFit C.file) he H2.body.run (RowsSums.pairsSrc_local ..) (H2.inv he C.file).1 (H2.inv he C.file).2
        (by simp [nextE, headBl]) (by simp [nextE, headBl]) OF)⟩

end

#guard_axioms to_openSums
#guard_axioms to_openFirst
#guard_axioms to_openNext
#guard_axioms sum_kit
#guard_axioms sum_row
#guard_axioms first_kit
#guard_axioms first_row
#guard_axioms next_kit
#guard_axioms next_row

end Deployment.C12.Openings
