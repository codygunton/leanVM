module

public import ProverAsm.Layout.X64.Build.Disp.Cfg
public import ProverAsm.Layout.X64.Build.PastL
public import ProverAsm.Runtime.PoolCarry
public import ProverAsm.Runtime.BarNet

/-!
# A dispatch of the build, whatever its job: from the publication to the opening (x86-64)

The state before the publication has the runtime and the pool as `PastL` says, at any lines and with any blocks given
back.

- `JobByte`: a byte that a job's claims may use at such a point; `JobByte.frame`, `JobByte.live`, `JobByte.still`: a
byte of the frame, of a live block, of a region that nobody writes.
- `PastL.fixedAt`, `PastL.statics`: what the fragment's code left as at the start, with the words that a dispatch reads.
- `AtOpen`, `at_open`: the store that opens the dispatch, reached by the publication (`pub_run`).
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- **A byte that a job's claims may use** at `d`: data memory, none of the pool's (its statics are read-only, not
barred), the runtime's or the workers' scratches', and not on the stack below the frame. -/
structure JobByte [Kraken.Labels] (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData)
    (l : Nat → BitVec 64 × Nat) (σ : RtState) (d : MachineData) (q : BitVec 64) : Prop where
  mapped : (d.dmem.get? q).isSome
  pool : ¬ BarFix.PoolNet σ0 T pool wp cell sc.tbs m0.dmem q
  off : OffRt σ T sc.tbs sc.off l q
  stack : ¬ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat)

/-- What a dispatch reads and nobody writes: the statics, the words of the threads' code, the job's vtable,
`GLOBAL_PANIC_COUNT`. -/
def ReadOnly [Kraken.Labels] (cell : BitVec 64) (vt : Label) (q : BitVec 64) : Prop :=
  DispatchStatics cell q ∨ ThreadRo q ∨ InRange (addrOf vt) (vtableCall + 8) q ∨ InRange (addrOf globalPanicCountLabel)
      8 q

/-- A byte of the frame's words that the publication writes. -/
def FrW (C : SiteC) (F : BitVec 64) (q : BitVec 64) : Prop := ∃ s ∈ C.frW, InRange (F + BitVec.ofNat 64 s.1) s.2 q

/-- **At the store that opens the dispatch**, from the state `s` before the publication. -/
structure AtOpen [Host] (C : SiteC) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec
    64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (σ : RtState) (s : MachineData) (o : MachineState) :
    Prop where
  pub : PubEnd C k pool (rspOf m0) s o
  rt : RtAt rt σ o.data.dmem
  tls : TlsScratch σ T sc.tbs sc.off l o.data.dmem
  since : CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ l o.data.dmem
  fixed : ∀ q, ReadOnly cell C.vt q → o.data.dmem.get? q = m0.dmem.get? q
  workers : WordAt o.data.dmem (pool + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  len : WordAt o.data.dmem (pool + BitVec.ofNat 64 poolWorkersLen) 8 T
  shut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (pool + BitVec.ofNat 64 poolEntry) 8 v
  poison : WordAt o.data.dmem (pool + BitVec.ofNat 64 540) 1 0
  mutex : WordAt o.data.dmem (pool + BitVec.ofNat 64 544) 5 0
  payload : WordAt o.data.dmem (pool + BitVec.ofNat 64 552) 8 0
  keep : ∀ q, ¬ InRange pool poolBytes q → ¬ FrW C (rspOf m0) q → o.data.dmem.get? q = s.dmem.get? q

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop} {q : BitVec 64}

/-- **What the fragment's code leaves as at the start.** -/
theorem _root_.ProverAsm.Layout.X64.Build.PastL.fixedAt {it : BitVec 64} (P : PastL rt S σ0 T pool wp cell sc a it m0 l
    fr Ex σ d) (hm : (m0.dmem.get? q).isSome)
    (hb : ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange it 1 q)
    (hp : ¬ PoolMem pool wp T m0.dmem q ∧ ¬ (2 ≤ T ∧ LateMem σ0 T sc.tbs q)) (hr : ¬ InRegions (sc.regions T) q)
    (ht : ¬ InRegions a.taken q)
    (hx : ¬ TabB q) : d.dmem.get? q = m0.dmem.get? q := P.same q (by
  rintro ((h1 | h1 | h1 | (h1 | h1) | ⟨i, hi, h1 | h1⟩ | h1 | h1) | h1 | h1 | ⟨b, hb', h1⟩ | h1)
  · refine hb.2.1 ?_
    unfold scratch at h1
    unfold scratchRet
    exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  · exact hb.1 h1
  · exact unm_none h1 hm
  · exact hp.1 h1
  · exact hp.2 h1
  · exact hr ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h1⟩
  · exact hr ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  · exact hb.1 h1
  · exact unm_none h1 hm
  · exact hb.2.2.1 h1
  · exact hb.2.2.2 h1
  · exact ht ⟨b, P.sub b hb', h1⟩
  · exact hx (P.tab q h1))

/-- The pool's memory is data memory off `POOL`, the statics and the words of the threads' code. -/
theorem pool_off (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hT : 2 ≤ T)
    {v : Label × Label}
    (hv : v ∈ buildJobVtables) (hq : ReadOnly cell v.1 q) : ¬ PoolMem pool wp T m0.dmem q := by
  have PP := h.2.2.2.2.1.1.2.1 hT
  intro hin
  rcases hq with hq | hq | hq | hq
  · exact (PP.statics q hin).1 hq
  · exact ((h.2.2.2.2.1.2.2.2 hT).2.2 q hq).1 hin
  · exact (back_byte h hS8 (r := (addrOf v.1, vtableCall + 8)) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem hv)))) hq).2 (.inl (.inl hin))
  · exact (PP.statics q hin).2 hq

/-- **What a dispatch reads and nobody writes** is at any point as at the start: data memory, and none of the runtime's,
of the frame and of `IN_TASK`. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastL.statics (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hT : 2 ≤ T)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) {v : Label × Label}
    (hv : v ∈ buildJobVtables)
    (hq : ReadOnly cell v.1 q) : d.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧ ¬ Fragment.InFrag m0 2888
    q := by
  have hpo := pool_off h hS8 hT hv hq
  have stat : InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → d.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧
          ¬ Fragment.InFrag m0 2888 q := fun hq ↦ by
    have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inr hq)
    have hx := pool_byte h hb
    have hm := pool_mapped h hT hb
    have hf := pool_firm h hb hm
    refine ⟨P.same q ?_, hm, hx.2.2.1⟩
    rintro (hy | hy | hy | ⟨r, hr, hy⟩ | hy)
    · exact static_dispatch h hq hm hy
    · exact hx.2.2.1 hy
    · exact hx.2.2.2.1 hy
    · exact hx.2.2.2.2.2.2 ⟨r, P.sub r hr, hy⟩
    · exact hf.2 (P.tab q hy)
  rcases hq with (hq | hq | hq) | hq | hq | hq
  · exact stat (.inl hq)
  · exact stat (.inr (.inl hq))
  · exact stat (.inr (.inr (.inl hq)))
  · have hx := ro_byte h hT hq
    obtain ⟨-, -, -, h4, h5⟩ := h.frame.sharedApart.2.2.2.2.1 hT q hq
    refine ⟨P.fixedAt hx.2.2.2.2 ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩ ⟨hpo, fun hl ↦ ((h.2.2.2.2.1.2.2.2 hT).2.2 q hq).2
        hl.2⟩ h4
      ((h.entryOk hv).ro hT q hq) fun hin ↦ ?_, hx.2.2.2.2, hx.2.2.1⟩
    have := congrArg Prod.snd (List.mem_singleton.1
        (h5 _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) hin))
    exact absurd this (by show ¬ 56 = 16; decide)
  · have hvm : (addrOf v.1, vtableCall + 8) ∈ ProverAsm.Statement.vtableRegions buildVtables :=
      List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem hv)
    have hr : (addrOf v.1, vtableCall + 8) ∈ ProverAsm.Statement.vtableRegions buildVtables ++
        ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
            List.mem_append_left _ (List.mem_append_left _ hvm)
    have hb := back_byte h hS8 hr hq
    have hs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (addrOf v.1, vtableCall + 8)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hvm)))
    have hm := BarFix.mapped hs.1 hq
    refine ⟨P.fixedAt hm hb.1 ⟨hpo, fun hl ↦ hb.2 (lateMem_bytes hl.1 hl.2)⟩ (back_scratch h hr hq) (back_taken h hr hq)
        fun hin ↦ ?_, hm, hb.1.2.2.1⟩
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨_, List.mem_cons_self, hin⟩
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ hr), hq⟩
  · exact stat (.inr (.inr (.inr hq)))

/-! ## The bytes of a job -/

/-- The frame's byte at `F + c`. -/
theorem frame_iff (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) :
    InRange (rspOf m0) 2888 q ↔ (rspOf m0).toNat ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 2888 :=
        Sym.inRange_iff h.frame.2.1

/-- What is not on the runtime's side at the start, and not loose, is off the runtime at a later point. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastL.offRt {it : BitVec 64} (P : PastL rt S σ0 T pool wp cell sc a it m0 l fr
    Ex σ d) (hl : ¬ LooseF σ0 T sc fr m0 q)
    (hg : GotApart q 1) (hr : ¬ InRegions (sc.regions T) q) : OffRt σ T sc.tbs sc.off l q :=
  ⟨fun ho ↦ hl (P.own q ho), hg, fun i hi hs ↦
      hs.elim (fun hs ↦ hr ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hs⟩)
    fun hs ↦ hl (P.lines i hi q hs)⟩

/-- **A byte of the frame.** -/
theorem JobByte.frame (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {it : BitVec 64}
    (P : PastL rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) (hq : InRange (rspOf m0) 2888 q) :
    JobByte S σ0 T pool wp cell sc m0 l σ d q := by
  have hf : Fragment.InFrag m0 2888 q := h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hq; omega)
  obtain ⟨-, h2, h3⟩ := P.inFrag h hS8 hf
  exact ⟨h3, fun hb ↦ (pool_byte h hb.bytes).2.2.1 hf, P.offRt (fun hx ↦ (frame_firm h hS8 (.inl hf)).2
      (loose_mono P.sub hx)) h2 (h.frame.byte hf).2, fun hx ↦ by
    have := (frame_iff h).1 hq
    omega⟩

/-- **A byte of a live block** that is no worker's line. -/
theorem JobByte.live {it : BitVec 64} (P : PastL rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live)
    (hn : ∀ i < T, b ≠ lineBlock (l i)) (hq : InRange b.1 b.2 q) (hp : ¬ BarFix.PoolNet σ0 T pool wp cell sc.tbs m0.dmem
    q)
    (hs : ¬ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat)) : JobByte S σ0 T pool wp cell sc m0 l σ d
    q := by
  obtain ⟨hla, hld, hlm⟩ := P.rt.1.2.1
  refine ⟨BarFix.mapped (hlm b hb).1 hq, hp, ⟨fun ho ↦ ?_, gotApart_byte (P.rt.1.2.2.2.1 _ hb) hq, fun i hi hin ↦ ?_⟩,
      hs⟩
  · have := hla b hb _ hq
    rw [BarFix.at_off] at this
    exact this ho
  · obtain ⟨-, t2, -, -, -, -, t7⟩ := P.tls i hi
    rcases hin with hin | hin
    · exact t7 q (.inl hin) b hb hq
    · exact live_not_both P.rt.1.2.1 hb (t2 (line_pos hin)) (hn i hi) hq hin

/-- **A byte of a block handed out along the fragment.** -/
theorem JobByte.fresh (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T) {it : BitVec 64}
    (P : PastL rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hn : ∀ i < T, b ≠ lineBlock (l i)) (hq : InRange b.1 b.2 q) (hl : LooseF σ0 T sc fr m0 q) :
    JobByte S σ0 T pool wp cell sc m0 l σ d q := by
  have ha := loose_mono P.sub hl
  refine .live P hb hn hq (fun hx ↦ ?_) fun hx ↦ ?_
  · exact (pool_firm h hx.bytes (pool_mapped h hT hx.bytes)).1 ha
  · refine (stack_firm h (q := q) ?_).2 ha
    have h1 := h.rtPre.1.1
    have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
    unfold scratchRet
    rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
    omega

end

section
variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}
      {s : MachineState}

omit [Host] in
theorem frW_frame (hC : C.Ok) {q : BitVec 64} (hq : FrW C (rspOf m0) q) :
    InRange (rspOf m0) 2888 q := by
  obtain ⟨x, hx, hin⟩ := hq
  exact BarFix.sub hin (hC.frW x hx).1 (by decide)

/-- **The publication reaches the opening**, with two threads or more. -/
theorem at_open (hC : C.Ok) (hp : Placed code k) (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hT : 2 ≤ T)
    {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s.data)
    (hpc : s.pc = Host.addrOf (k + C.start))
    (hrsp : rspOf s.data = rspOf m0) (hdf : s.data.df = false) :
    Eventually (step1 Host.exe) (AtOpen C k rt S σ0 T pool wp cell sc a m0 l σ s.data) s := by
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have PP := h.2.2.2.2.1.1.2.1 hT
  have hpnw : NoWrap pool 640 := PP.pool.2.2.2.1
  have hanw := PP.pool.2.2.2.2.2.2.2.2.2.2.1
  have hpb : ∀ {q}, InRange pool poolBytes q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦
      .inl (.inl ⟨hT, .inl hq⟩)
  have hla := P.rt.1.2.1
  have hidle := P.idle hT
  have st := fun {q} hq ↦ P.statics h hS8 hT hv (q := q) hq
  have sP : ∀ {q}, InRange (addrOf poolLabel) poolStaticBytes q → ReadOnly cell C.vt q := fun hq ↦ .inl (.inr (.inl hq))
  have sG : ∀ {q}, InRange (addrOf globalPanicCountLabel) 8 q → ReadOnly cell C.vt q := fun hq ↦ .inr (.inr (.inr hq))
  have w0 : ∀ {b : BitVec 64} {n v : Nat}, WordAt m0.dmem b n v → (∀ i < n, ReadOnly cell C.vt (b + BitVec.ofNat 64 i))
      → WordAt s.data.dmem b n v :=
    fun hw hx ↦ hw.of_agree fun i hi ↦ (st (hx i hi)).1
  have apart : ∀ {x y : BitVec 64} {u v : Nat}, 0 < u → 0 < v → (∀ q, InRange x u q → ¬ InRange y v q) →
      Apart x u y v :=
    fun h1 h2 hx ↦ ProverX64V3Clmul.Trace.apart_of_not_inRange h1 h2 fun i hi hin ↦ hx _ hin (inR _ hi)
  have hfr : ∀ {q}, InRange (rspOf m0) 2888 q → Fragment.InFrag m0 2888 q := fun hq ↦ h.frame.inFrag_iff.2 (by
    have := (frame_iff h).1 hq
    omega)
  have np : ∀ {q}, ReadOnly cell C.vt q → ¬ InRange pool poolBytes q := fun hq hx ↦
      pool_off h hS8 hT hv hq ⟨hT, .inl hx⟩
  have L := P.since hT
  have hpm : Mapped s.data.dmem pool 640 := fun i hi ↦ by
    have hb := hpb (inR pool hi)
    exact P.kept _ (fun hx ↦ (pool_firm h hb (pool_mapped h hT hb)).1 (loose_mono P.sub hx)) (pool_mapped h hT hb)
  refine (pub_run hC hp hpc hrsp hdf (fun i hi ↦ (P.inFrag h hS8 (hfr (inR _ hi))).2.2) hfn hpm hpnw
    (fun i hi ↦ by rw [(st (sP (inR _ hi))).1]; exact (st (sP (inR _ hi))).2.1) h.frame.sharedApart.2.2.1
    (lab_ok h hS8 (q := (globalPanicCountLabel, 82, 8)) (by decide)).1
    (apart (by decide) (by decide) fun q h1 h2 ↦ (pool_byte h (hpb h2)).2.2.1 (hfr h1))
    (apart (by decide) (by decide) fun q h1 h2 ↦ (st (sP h2)).2.2 (hfr h1))
    (apart (by decide) (by decide) fun q h1 h2 ↦ (st (sG h2)).2.2 (hfr h1))
    (apart (by decide) (by decide) fun q h1 h2 ↦ np (sP h2) h1) (apart (by decide) (by decide) fun q h1 h2 ↦
    np (sG h2) h1)
    (w0 PP.pool.1 fun i hi ↦ sP (inR _ (by unfold poolStaticBytes; omega)))
    (w0 (b := addrOf poolLabel + BitVec.ofNat 64 8) PP.pool.2.1 fun i hi ↦
    sP (by rw [add_ofNat_add]; exact inR _ (by unfold poolStaticBytes; omega)))
    (w0 (h.2.2.2.2.1.1.2.2.2.2.2.2.2.2) fun i hi ↦ sG (inR _ hi)) hidle.lock).mono fun o R ↦ ?_
  have keep : ∀ q, ¬ InRange pool poolBytes q → ¬ FrW C (rspOf m0) q → o.data.dmem.get? q = s.data.dmem.get? q :=
      fun q h1 h2 ↦
    R.off q h1 fun x hx hin ↦ h2 ⟨x, hx, hin⟩
  have hW : SameOutside s.data.dmem o.data.dmem fun q ↦ InRange pool poolBytes q ∨ FrW C (rspOf m0) q := fun q hq ↦
    keep q (fun hx ↦ hq (.inl hx)) fun hx ↦ hq (.inr hx)
  have hWf : ∀ {q}, FrW C (rspOf m0) q → Fragment.InFrag m0 2888 q := fun hq ↦ hfr (frW_frame hC hq)
  have wP : ∀ {c n v : Nat}, c + n ≤ 640 → (∀ i < n, ¬ (128 ≤ c + i ∧ c + i < 136 ∨ 384 ≤ c + i ∧ c + i < 392 ∨
      512 ≤ c + i ∧ c + i < 540)) →
      WordAt s.data.dmem (pool + BitVec.ofNat 64 c) n v → WordAt o.data.dmem (pool + BitVec.ofNat 64 c) n v :=
          fun h1 h2 hw ↦
    hw.of_agree fun i hi ↦ by rw [add_ofNat_add]; exact R.words _ (by omega) (h2 i hi)
  have hmut : ∀ {c n : Nat}, 540 ≤ c → c + n ≤ 576 → WordAt s.data.dmem (pool + BitVec.ofNat 64 c) n 0 →
      WordAt o.data.dmem (pool + BitVec.ofNat 64 c) n 0 := fun h1 h2 hw ↦ wP (by omega) (fun i hi ↦ by omega) hw
  have hown : ∀ q, InRange pool poolBytes q → ¬ σ.own q := fun q hq ho ↦
    (pool_firm h (hpb hq) (pool_mapped h hT (hpb hq))).1 (loose_mono P.sub (P.own q ho))
  obtain ⟨v, hv0, hclosed⟩ := hidle.closed
  exact {
    pub := R
    rt := RtAt.of_same P.rt.1 R.kept hW (fun q hq ho ↦ hq.elim (fun hq ↦ hown q hq ho) fun hq ↦
        (P.inFrag h hS8 (hWf hq)).1 ho)
      fun x hx i hi hq ↦ hq.elim (fun hq ↦ (pool_byte h (hpb hq)).2.2.2.2.1 x hx i hi (BarFix.self _)) fun hq ↦
          h.frame.gotApart x hx i hi (hWf hq)
    tls := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside P.tls R.kept hW fun i hi q hq hin ↦ hin.elim
      (fun hx ↦ (pool_byte h (hpb hx)).2.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩,
          hq⟩)
      fun hx ↦ (cell_byte h hi hq).2.2.1 (hWf hx)
    since := L.trans (CallSince.write R.kept hanw fun q hq ↦ by
      rcases hq with hq | hq
      · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
        rw [add_ofNat_add]
        exact R.words _ (by unfold poolWorkers; omega) (by unfold poolWorkers; omega)
      · exact keep q (fun hx ↦ Fragment.not_apart hpnw hanw hx hq PP.workers)
          fun hx ↦ (pool_byte h (.inl (.inl ⟨hT, .inr (.inl hq)⟩))).2.2.1 (hWf hx))
    fixed := fun q hq ↦ (keep q (np hq) fun hx ↦ (st hq).2.2 (hWf hx)).trans (st hq).1
    workers := wP (by decide) (by unfold poolWorkers; omega) hidle.workers
    len := wP (by decide) (by unfold poolWorkersLen; omega) hidle.len
    shut := ⟨v, hv0, wP (by decide) (by unfold poolEntry; omega) hclosed⟩
    poison := hmut (by decide) (by decide) (wordAt_zero_iff.mpr fun i hi ↦ by
      have := wordAt_zero_iff.mp hidle.lock (4 + i) (by omega)
      rw [add_ofNat_add] at this ⊢
      rw [show 540 + i = poolDispatchLock + (4 + i) by unfold poolDispatchLock; omega]
      exact this)
    mutex := hmut (by decide) (by decide) hidle.panicLock
    payload := hmut (by decide) (by decide) hidle.payload
    keep := keep }

end

end

#guard_axioms ProverAsm.Layout.X64.Build.Disp.at_open

end ProverAsm.Layout.X64.Build.Disp
