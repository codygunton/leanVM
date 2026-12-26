module

public import ProverAsm.Layout.X64.Build.D1Wake

/-!
# `g_powers`' dispatch (D1): the facts around `drain`'s call

What the dispatch keeps of the start (`RunW.topology`, `RunW.workerId`, `RunW.tls`, `line_notB`), the facts after
`drain` (`PJ`, the buffer's words `GBuf`), its call as a step (`SegD1`; `D1DrainSite` proves it from the pool's dispatch
contract), and the join after it (`cJ_step`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's 8-byte word** holds its value at the cut. -/
theorem cut_word8 (hA : At2 k m0 fsz Out H A P g st) {r o : Nat} {v : Sym} (hw : ⟨r, o, 8, v⟩ ∈ A.words) :
    WordAt st.data.dmem ((A.envAt k g st.data).base r + BitVec.ofNat 64 o) 8 (v.eval (A.envAt k g st.data)).toNat :=
  wordAt_of_digits (v.eval _).isLt fun i hi => by
    rw [add_ofNat_add, ← ProverAsm.Commit.X64.Keep.byteOf_digit]
    exact hA.m.known _ hw i hi

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **A word the dispatch keeps** (`KeptBytes` but the pool's memory it writes): as at the start along the
dispatch. -/
theorem RunW.word {σ : RtState} {d : MachineData} (hr : RunW rt σs T pool wp cell sc m0 σ d) {b : BitVec 64}
    {n v : Nat} (hw : WordAt m0.dmem b n v) (hk : ∀ i < n, KeptBytes pool wp T cell sc m0.dmem (b + BitVec.ofNat 64 i))
    (hp : ∀ i < n, ¬ PoolW pool wp T m0.dmem (b + BitVec.ofNat 64 i)) : WordAt d.dmem b n v :=
  hw.of_agree fun i hi => hr.2.2 _ (hk i hi) (hp i hi) (hw.1 i hi)

/-- **`TOPOLOGY` along the dispatch**: its bytes are none of the pool's memory (`SharedApart`). -/
theorem RunW.topology (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState}
    {d : MachineData} (hr : RunW rt σs T pool wp cell sc m0 σ d) : TopologyAt T d.dmem := by
  obtain ⟨perf, eff, h0, h8, h16, hT, hT1⟩ := h.2.2.2.2.1.1.1
  have hk : ∀ o n, o + n ≤ topoBytes → ∀ i < n,
      KeptBytes pool wp T cell sc m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        ¬ PoolW pool wp T m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n hon i hi =>
      have hin := inR2 (addrOf topologyLabel) (show o + i < topoBytes by omega)
      ⟨.inl (.inl (.inr (.inl hin))), fun hp => h.frame.sharedApart.1 _ hp.mem (.inl hin)⟩
  have w : ∀ o n v, o + n ≤ topoBytes → WordAt m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) n v →
      WordAt d.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) n v := fun o n v hon hw =>
    hr.word hw (fun i hi => (hk o n hon i hi).1) fun i hi => (hk o n hon i hi).2
  refine ⟨perf, eff, ?_, w 8 8 eff (by decide) h8, w 16 4 0 (by decide) h16, hT, hT1⟩
  have h0' : WordAt m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf := by
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have := w 0 8 perf (by decide) h0'
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **The dispatcher's `WORKER_ID` along the dispatch**: some worker `w0 < T` (`PoolReady`). -/
theorem RunW.workerId (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState}
    {d : MachineData} (hr : RunW rt σs T pool wp cell sc m0 σ d) : ∃ w0, WordAt d.dmem cell 8 w0 ∧ w0 < T := by
  obtain ⟨w0, hw, hlt⟩ := h.2.2.2.2.1.1.2.2.1
  exact ⟨w0, hr.word hw (fun i hi => .inl (.inl (.inr (.inr (.inr (.inl (inR _ hi)))))))
    (fun i hi hp => (h.2.2.2.2.1.1.2.1 hp.1).cellApart i hi hp.mem), hlt⟩

/-- **The workers' scratches along the dispatch**: their cells kept (`KeptBytes`, none of the pool's memory), their
lines' blocks still live and mapped, none of the runtime's. -/
theorem RunW.tls (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState} {d : MachineData}
    (hr : RunW rt σs T pool wp cell sc m0 σ d) (hk : Kept m0.dmem d.dmem) :
    TlsScratch σ T sc.tbs sc.off sc.lines d.dmem := by
  intro i hi
  obtain ⟨hsa, hlive, hdisj, hnown⟩ := h.2.2.2.2.1.1.2.2.2.1 i hi
  have hcell : ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → (m0.dmem.get? q).isSome →
      d.dmem.get? q = m0.dmem.get? q := fun q hq hm =>
    hr.2.2 q (.inl (.inr ⟨i, hi, hq⟩)) (fun hp => (h.frame.sharedApart.2.2.2 q (.inl hp.mem)).2.2.2
      ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩), hq⟩) hm
  refine ⟨hsa.of_sameOutside hk (R := fun q => d.dmem.get? q ≠ m0.dmem.get? q) (fun q hq => not_not.mp hq)
      fun j hj hm hR => hR (hcell _ (inR _ hj) hm),
    fun h0 => ?_, hdisj, fun q hq => ⟨fun ho => ?_, (hnown q hq).2⟩⟩
  · exact hr.2.1.1 _ (hlive h0)
  rcases hr.1.2.2.2.1 q ho with ho | hu
  · exact (hnown q hq).1 ho
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have := hsa.2.2.2.2.2.2.2.2.1 j hj
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

/-- **A byte the dispatch keeps is in no scratch's line** at the start. -/
theorem kept_offLines (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : KeptBytes pool wp T cell sc m0.dmem q) {i : Nat} (hi : i < T) :
    ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := by
  intro hl
  have hreg : InRegions (sc.regions T) q :=
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩
  have hts := h.2.2.2.2.1.1.2.2.2.1
  rcases hq with (hq | ⟨j, hj, hq⟩) | hq | ⟨r, hr, hq⟩ | hq | hq
  · obtain ⟨r, hr, hin⟩ := hreg
    exact (h.frame.sharedApart.2.2.2 q hq).2.2.2 ⟨r, List.mem_append_left _ hr, hin⟩
  · by_cases hij : j = i
    · subst hij
      exact ((hts j hj).2.2.2 q hq).2 hl
    · exact (hts j hj).2.2.1 i hi hij q (.inl hq) (.inr hl)
  · exact h.scratchPre q hreg ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      List.mem_cons_self)), hq⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact h.scratchPre q hreg ⟨r, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr)), hq⟩
    · exact h.scratchPre q hreg ⟨r, List.mem_append_right _ (List.mem_append_right _ hr), hq⟩
  · exact h.scratchTables hreg hq
  · exact h.scratchGPow hreg hq

/-- **A scratch's line is none of S1's regions** at the start: apart from the frame, from `BuildPre`'s regions
(`ScratchPre`), from the statics a dispatch reads, and, a live block when nonempty, from the GOT's slots. -/
theorem line_notB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {i : Nat} (hi : i < T)
    {q : BitVec 64} (hq : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) :
    ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q := by
  have hreg : InRegions (sc.regions T) q :=
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩
  have rs : ∀ {r}, r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) →
      InRange r.1 r.2 q → False := fun hr hin => h.scratchPre q hreg ⟨_, hr, hin⟩
  have rd : ∀ {r}, r ∈ buildReads proveBuildLoc m0 → InRange r.1 r.2 q → False := fun hr hin =>
    rs (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))) hin
  have hpos : 0 < (sc.lines i).2 := by
    obtain ⟨j, hj, -⟩ := inRange_eq hq
    simp only [lineBlock, lineBytes] at hj
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hj; omega
  have hlive := (h.2.2.2.2.1.1.2.2.2.1 i hi).2.1 hpos
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 q → False := fun l hl hin => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    exact h.rtPre.2.2.2.2.1.2.1 _ hlive l hl j hj hq
  rintro ⟨r, hr, hin⟩
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
  · exact (h.frame.byte (show Fragment.InFrag m0 2888 q from hin)).2 hreg
  · exact rd (by simp [buildReads]) hin
  · exact rd (by simp [buildReads]) hin
  · exact got "malloc" (by simp [runtimeSyms]) hin
  · exact rs (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self)))) hin
  · exact got l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl) hin
  · rcases lab_in hx hin with hs | ⟨r, hr, hin⟩
    · obtain ⟨r, hr, hq'⟩ := hreg
      exact (h.frame.sharedApart.2.2.2 q (.inr (hs.imp_right fun hs => hs.imp_right .inr))).2.2.2
        ⟨r, List.mem_append_left _ hr, hq'⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact rs (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr))) hin
      · exact rs (List.mem_append_right _ (List.mem_append_right _ hr)) hin
  · exact rd (by simp [buildReads]) hin

omit [Kraken.Labels] in
/-- **`drain`'s counter is the `Pool`'s.** -/
theorem counter_pool {q : BitVec 64} (hq : InRange (pool + BitVec.ofNat 64 poolCounter) 8 q) :
    InRange pool poolBytes q := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  exact inR2 pool (show poolCounter + j < poolBytes by unfold poolCounter poolBytes; omega)

end

/-! ## After `drain`'s call -/

section
variable [Host]

/-- **`g_powers`' buffer holds the trampoline's words** (`gWord`): its `n` words (ghost 26) at ghost 22. -/
def GBuf (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ j < (g 26).toNat, WordAt d.dmem (g 22 + BitVec.ofNat 64 (8 * j)) 8 (ProverX64V3Clmul.Pool.GPowers.gWord j).toNat

/-- The facts after `drain`: `PW`'s and the buffer's words. -/
def PJ (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PW rt σs T pool wp cell sc k tb it m0 g d ∧ GBuf g d

end

section
variable {σs : RtState} {m0 : MachineData}

/-- **A block handed out along the fragment holds no byte that was data memory at the start and not the
runtime's.** -/
theorem FreshK_byte {σ : RtState} {b : BitVec 64 × Nat} {d : MachineData}
    (hf : ProverAsm.Commit.X64.Keep.FreshK σs σ m0 b d) {q : BitVec 64} (hq : InRange b.1 b.2 q)
    (hs : (m0.dmem.get? q).isSome) (ho : ¬ σs.own q) : False := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  rcases hf.2.2.2.2 j hj with h | h
  · exact ho h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hs
    cases hs

/-- **Two distinct live blocks share no byte.** -/
theorem live_disjoint {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b b' : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') {q : BitVec 64} (h1 : InRange b.1 b.2 q)
    (h2 : InRange b'.1 b'.2 q) : False :=
  Fragment.not_apart (h.2.2 b hb).2.1 (h.2.2 b' hb').2.1 h1 h2
    (@List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ h.2.1 _ hb _ hb' hne)

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

omit [Kraken.Labels] in
/-- A byte of one byte from `q` is `q`. -/
theorem inRange_one {q x : BitVec 64} (h : InRange q 1 x) : x = q := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq h
  rw [show j = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A byte data memory at the start, none of the runtime's then, of no scratch and apart from the GOT's slots
is off the runtime along the dispatch** (`OffRt`). -/
theorem RunW.offRt {σ : RtState} {d : MachineData} (hr : RunW rt σs T pool wp cell sc m0 σ d) {q : BitVec 64}
    (hs : (m0.dmem.get? q).isSome) (ho : ¬ σs.own q) (hreg : ¬ InRegions (sc.regions T) q) (hg : GotApart q 1) :
    OffRt σ T sc.tbs sc.off sc.lines q := by
  refine ⟨fun h' => (hr.1.2.2.2.1 q h').elim ho fun hu => ?_, hg, fun i hi hin => hreg ?_⟩
  · unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hs
    cases hs
  · rcases hin with h1 | h1
    · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h1⟩
    · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩

/-- **A byte of a block handed out along the fragment, live at `σ`**, is none of the runtime's memory there
(`RtMem`: the runtime's, unmapped, a scratch's line) and off the runtime (`OffRt`). -/
theorem RunW.fresh (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState} {d : MachineData}
    (hr : RunW rt σs T pool wp cell sc m0 σ d) (hk : Kept m0.dmem d.dmem) {b : BitVec 64 × Nat}
    (hf : ProverAsm.Commit.X64.Keep.FreshK σs σ m0 b d) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ RtMem σ T sc.lines d.dmem q ∧ OffRt σ T sc.tbs sc.off sc.lines q := by
  have hla := hr.1.2.1
  have hts0 := h.2.2.2.2.1.1.2.2.2.1
  have hts := hr.tls h hk
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  have hno : ¬ σ.own (b.1 + BitVec.ofNat 64 j) := hla.1 b hf.1 j hj
  have line : ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 (b.1 + BitVec.ofNat 64 j) :=
    fun i hi hin => by
      have hpos : 0 < (sc.lines i).2 := by
        obtain ⟨l, hl, -⟩ := inRange_eq hin
        simp only [lineBlock, lineBytes] at hl
        exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hl; omega
      exact live_disjoint hla hf.1 ((hts i hi).2.1 hpos)
        (fun he => hf.2.1 (he ▸ (hts0 i hi).2.1 hpos)) hq hin
  refine ⟨fun hm => ?_, hno, ProverAsm.Commit.X64.Keep.GotApart.sub (hr.1.2.2.1.2.1 b hf.1)
    fun x hx => inRange_one hx ▸ hq, fun i hi hin => ?_⟩
  · rcases hm with ho | hn | ⟨i, hi, hin⟩
    · exact hno ho
    · have := hf.2.2.1 j hj
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
    · exact line i hi hin
  · rcases hin with hin | hin
    · obtain ⟨l, hl, he⟩ := inRange_eq hin
      have hm := (hts0 i hi).1.2.2.2.2.2.2.2.2.1 l hl
      rw [← he] at hm
      exact FreshK_byte hf hq hm ((hts0 i hi).2.2.2 _ hin).1
    · exact line i hi hin

/-- **A byte of the vtables and tables the fragment reads** is kept along the dispatch (`KeptBytes`, none of the
pool's memory), data memory at the start and none of the runtime's then. -/
theorem rod_facts (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ buildRod) {i : Nat} (hi : i < r.2) :
    KeptBytes pool wp T cell sc m0.dmem (r.1 + BitVec.ofNat 64 i) ∧
      ¬ PoolW pool wp T m0.dmem (r.1 + BitVec.ofNat 64 i) ∧ (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬ σs.own (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hro⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rod_ro hr)
  exact ⟨.inr (.inr (.inl ⟨r, hr, inR _ hi⟩)), fun hp => (hro i hi).2 hp.mem, hmap i hi, (hro i hi).1⟩

/-- **A word of the vtables and tables the fragment reads** holds along the dispatch. -/
theorem RunW.rod (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState} {d : MachineData}
    (hr : RunW rt σs T pool wp cell sc m0 σ d) {r : BitVec 64 × Nat}
    (hrr : r ∈ vtableRegions buildVtables ++ buildRod) {o n v : Nat} (hon : o + n ≤ r.2)
    (hw : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt d.dmem (r.1 + BitVec.ofNat 64 o) n v :=
  hr.word hw (fun i hi => add_ofNat_add r.1 o i ▸ (rod_facts h hrr (by omega)).1)
    fun i hi => add_ofNat_add r.1 o i ▸ (rod_facts h hrr (by omega)).2.1

end

section
variable [Host]

/-- **`drain`'s call in D1**: with two threads or more, from `cS` to `cJ`, the buffer holding the trampoline's words, or
a stop. It is the one step of D1 that needs the pool's dispatch contract (`cS_step`, `D1DrainSite`). -/
def SegD1 (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (m0 : MachineData) : Prop :=
  2 ≤ T → ∀ g st, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cS
      (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st →
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cJ
        (PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The buffer's words across a walk** that writes only frame bytes, `IN_TASK`, the `Pool` and parker words: the
buffer, handed out along the fragment, is none of them. -/
theorem GBuf.walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {σ : RtState}
    {g : Nat → BitVec 64} {d d' : MachineData}
    (hbuf : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d) (hG : GBuf g d)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      PoolW pool wp T m0.dmem q) : GBuf g d' := by
  intro j hj
  refine (hG j hj).of_agree fun i hi => hs _ fun hw => ?_
  rcases hbuf with h0 | hf
  · rw [h0] at hj
    simp at hj
  have hin : InRange (g 22) (8 * (g 26).toNat) (g 22 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
    rw [add_ofNat_add]
    exact inR _ (by omega)
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  rcases hW _ hw with hf' | hi' | hp
  · exact FreshK_byte hf hin (h.frame.isSome h.rtPre.1 hS hf') (h.frame.byte hf').1
  · obtain ⟨l, hl, he⟩ := inRange_eq hi'
    rw [he] at hin
    exact FreshK_byte hf hin (h.read_mapped hIt l hl) ((h.read hIt).2.1 l hl)
  · have hpp := h.2.2.2.2.1.1.2.1 hp.1
    exact FreshK_byte hf hin (hpp.pool.2.2.2.2.2.2.2.2.2.2.2.1 _ hp.mem) (hpp.own _ hp.mem)

/-- **The join** (`cJ` to `split_stack`'s start `c339Q`): it writes the frame and the `Pool`. -/
theorem cJ_step [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cJ
      (PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) c339Q (PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st := by
  obtain ⟨hP, hG⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, -, hbuf⟩, -⟩, h83, -, -, h87⟩ := id hP
  have hit : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  obtain ⟨hok, hcov⟩ := wJ_ok
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA wJ1 ⟨trivial, trivial⟩ ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hw := writes_of_edgeOk2 hok
  have hW : ∀ q, InLim (cJ.envAt k g st.data) dirtyQ q → Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ PoolW pool wp T m0.dmem q := fun q hq =>
    dirtyQ_in h hA (rest := []) rfl hit h83 hq
  exact .done _ ⟨_, At2.next (B := c339Q) (σ := []) (p := rD) (lim := dirtyQ) (H' := fun _ _ => False)
    (P' := PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok (fresh2_none (by decide))
    (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := c339Q) (rest' := []) rfl (fun _ _ => rfl) h87 _ q hq)
    (boundsD_at h hA (B := c339Q) rfl rfl rfl rfl h87 _)
    (fun q hq => .inl (hq.elim (fun hq => covered_all (fun _ _ => rfl) hcov hq) False.elim))
    ⟨PR.step hP (fun _ _ => rfl) hm.df (hm.kept_ro hA.wf) fun σ hr => RunW.walk h hS8 hA hr hm hw hW,
      GBuf.walk h hS8 hbuf hG (hm.sameOutside_within hA.wf hw) hW⟩⟩

end

end

end ProverAsm.Layout.X64.Build
