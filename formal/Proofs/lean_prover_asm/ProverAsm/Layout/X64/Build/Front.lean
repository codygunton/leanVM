module

public import ProverAsm.Layout.X64.Build.D1InlineRun
public import ProverAsm.Layout.X64.Build.D1Pub
public import ProverAsm.Layout.X64.Build.D1End
public import ProverAsm.Layout.X64.Build.Move

/-!
# The build's first part: from its start (118) to the end of `g_powers`' dispatch (339) (x86-64)

`front_run`: one theorem for a pool that is ready, for every thread count and every length of `g_powers`. The runtime's
calls (`malloc`,
`__tls_get_addr`), `IN_TASK` set, then the inline path or the dispatch. Both reach `split_stack`'s start `c339` with
the same facts (`PF`): the cut's
words, the `n` powers in the buffer, the buffer's block, and `Past`, what the runtime, the pool and all other memory
are from the start.

- `keep_dispatch`: a dispatch changes no byte of the cuts' regions but the slot of `drain`'s return address.
- `done_past`: `Past` after the dispatch, from `Along` before the publication and `AtDone`.
- `done_front`: the dispatch's end is at `c339` (`c339F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Pool.GPowers (gWord)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open D1

@[expose] public section

/-- **The facts at `c339`**: the ghosts of the start; the runtime and the pool from the start (`Past`); `g_powers`'
buffer (ghost 22), a block
handed out along the fragment, or empty, holds the `n` powers (ghost 26); `TOPOLOGY`'s counts and `.LCPI325_0`'s base.
-/
def PFAt [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (k : Nat)
    (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB k it m0 g d ∧ g 23 = tb ∧ (g 84).toNat + (g 85).toNat = threadsOf cold T ∧ g 87 = addrOf ".LCPI325_0" ∧
      Done g d (nOf g) ∧
    ∃ σ, PastAt cold rt S σ0 T pool wp cell sc a it m0 σ d ∧ (g 26 = 0 ∨ FreshK σ0 σ m0 (g 22, 8 * (g 26).toNat) d)

/-- **`PFAt` for a pool that is ready.** -/
abbrev PF [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (k : Nat)
    (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PFAt none rt S σ0 T pool wp cell sc a k tb it m0 g d

/-- What changes in the cuts' regions from `cP` to `c339`: the slot of `drain`'s return address, the guard's two slots.
-/
def chgD : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 88, 92), (0, 128, 136)]

end

public section

section
variable [Host] {k kt : Nat} {rt rt₀ : Runtime} {S Sr : Nat} {σ0 σ' σ1 : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {g : Nat → BitVec 64} {st o e : MachineState} {t : BitVec 64} {lines1 : Nat →
      BitVec 64 × Nat}
  {Stp : MachineState → Prop} [StopOk Stp a]

/-- The inline path's end has the facts. -/
theorem inline_front (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {d : MachineData}
    (hP : PDI rt S σ0 (threadsOf cold T) k tb m0 g d ∧ Done g d (nOf g)) : PFAt cold rt S σ0 T pool wp cell sc a k tb
    (tb + addrOf inTaskDtpoffLabel) m0 g d := by
  obtain ⟨⟨⟨⟨hB, σ, hr, hbuf⟩, h23⟩, hT, h87⟩, hD⟩ := hP
  exact ⟨hB, h23, hT, h87, hD, σ, hr.past h, hbuf⟩

omit [Host] in
theorem move_ok : moveOk cP chgD = true := by decide +kernel

omit [Host] in
theorem dirtyFD_sub : ∀ q ∈ dirtyFD, ∃ d ∈ dirtyD, d.1 = q.1 ∧ d.2.1 ≤ q.2.1 ∧ q.2.2 ≤ d.2.2 := by decide

/-- **`c339F` widened to `c339`**, where S2 begins: its dirty ranges grow to `dirtyD`. -/
theorem AtB.wide339 {it : BitVec 64} {P : (Nat → BitVec 64) → MachineData → Prop} {e : MachineState}
    (hA : AtB k σ0 T sc a it m0 c339F P g e) : AtB k σ0 T sc a it m0 c339 P g e :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept,
    hA.frame.mono fun _ hx ↦ hx.imp_left fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦
      let ⟨d, hd, hdq, l, r⟩ := dirtyFD_sub q hq
      ⟨d, hd, b, sz, by rw [hdq]; exact hb, by omega, by omega⟩, hA.outer, hA.born, hA.p⟩

/-- A cut's regions are regions of the start. -/
theorem regionsD_elem {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {Out : BitVec 64 → Prop} {H : (Nat →
    BitVec 64) → BitVec 64 → Prop}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs = rsD) (hl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel) (h87 : g 87 = addrOf ".LCPI325_0") {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (A.regions g)[r]? = some (b, n)) :
    (b, n) ∈ keptRegions (tb + addrOf inTaskDtpoffLabel) m0 := by
  have hr20 : r < 20 := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    rwa [Cut.regions, List.length_map, hrs] at this
  by_cases h19 : r < 19
  · exact List.mem_append_left _ (s1_region_mem (rest := [(87, 16)]) hA hrs hl hg h19 hr)
  · obtain rfl : r = 19 := by omega
    rw [Cut.regions_get, hrs] at hr
    have hr : some (g 87, 16) = some (b, n) := hr
    rw [h87] at hr
    rw [← Option.some.inj hr]
    exact List.mem_append_right _ List.mem_cons_self

/-- A byte of a cut's regions is one of the start's. -/
theorem regionsD_mem {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {Out : BitVec 64 → Prop} {H : (Nat →
    BitVec 64) → BitVec 64 → Prop}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs = rsD) (hl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel) (h87 : g 87 = addrOf ".LCPI325_0") {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (A.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) :=
  ⟨_, regionsD_elem hA hrs hl hg h87 hr, inR _ hi⟩

/-- **The `Layout`'s 208 bytes at `2432(%rsp)` at `c339F` are the start's**: they are outside `dirtyFD`, in the cuts'
regions and data memory at the start. -/
theorem layout339 {cold : Option Nat} (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {e : MachineState}
    (hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339F P g e)
    (hB : PB k (tb + addrOf inTaskDtpoffLabel) m0 g e.data) (h87 : g 87 = addrOf ".LCPI325_0") {i : Nat}
    (hi : i < 208) :
    e.data.dmem.get? (frameAt m0 2432 + BitVec.ofNat 64 i) = m0.dmem.get? (frameAt m0 2432 + BitVec.ofNat 64 i) := by
  have h8 : 8 ≤ (rspOf m0).toNat := h.frame.1
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hfb := Fragment.fragBase_toNat (m := m0) h8
  have h0 : (c339F.regions g)[0]? = some (Fragment.fragBase m0, 2888 + 8) := Fragment.region0 hA rfl e.data
  have hq : frameAt m0 2432 + BitVec.ofNat 64 i = Fragment.fragBase m0 + BitVec.ofNat 64 (2440 + i) := by
    rw [Fragment.fragBase_add m0 (show 8 ≤ 2440 + i by omega), show 2440 + i - 8 = 2432 + i by omega]
    exact ProverAsm.Runtime.add_ofNat_add _ _ _
  have hqn : (Fragment.fragBase m0 + BitVec.ofNat 64 (2440 + i)).toNat = (rspOf m0).toNat - 8 + 2440 + i := by
    rw [toNat_add_ofNat _ _ (by omega), hfb]; omega
  rw [hq]
  refine hA.frame _ ?_
  rintro (⟨d, hd, b, sz, hb, h1, h2⟩ | hx | hx | hx)
  · simp only [c339F, dirtyFD, dirtyF, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    all_goals first
      | (have hb : (c339F.regions g)[0]? = some (b, sz) := hb
         rw [h0] at hb
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
         dsimp only at h1 h2
         omega)
      | (have hb : (c339F.regions g)[4]? = some (b, sz) := hb
         have h4 : (c339F.regions g)[4]? = some (g 56, 1) := rfl
         rw [h4] at hb
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
         have := hA.wf.disjointOf 0 4 _ _ _ _ (show 0 ∉ roD by decide) (by decide) h0 h4
         dsimp only at h1 h2
         rw [hfb] at this
         omega)
  · exact hx
  · exact hx (regionsD_mem hA rfl rfl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h87 h0 (i := 2440 + i) (by omega))
  · refine unm_none hx (BarFix.mapped h.frame.2.2.1 ?_)
    rw [← hq]
    show InRange (rspOf m0) 2888 (rspOf m0 + BitVec.ofNat 64 2432 + BitVec.ofNat 64 i)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)

/-- **A byte that code which dispatches may not write from the start, it may not write from a later point either**,
before the first dispatch. -/
theorem dispatch_from (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ' st.data) (R : PubEnd k pool (rspOf m0)
        (g 22) t st.data.dmem o)
    {q : BitVec 64} (hq : DispatchMem S σ' pool wp T sc o.data q) : DispatchMem S σ0 pool wp T sc m0 q := by
  have hrspo : rspOf o.data = rspOf m0 := R.rsp
  have own : ∀ {q}, σ'.own q → DispatchMem S σ0 pool wp T sc m0 q := fun ho ↦
    (hr.own _ ho).elim (fun ho ↦ .inr (.inl ho)) fun hu ↦ .inr (.inr (.inl hu))
  have unm : ∀ {q}, (o.data.dmem.get? q).isNone → DispatchMem S σ0 pool wp T sc m0 q := fun {q} hn ↦ by
    have : (st.data.dmem.get? q).isNone := by
      cases hs : st.data.dmem.get? q with
      | none => rfl
      | some _ =>
        have := R.kept q (by rw [hs]; rfl)
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
    exact (hr.none this).elim (fun ho ↦ .inr (.inl ho)) fun hu ↦ .inr (.inr (.inl hu))
  rcases hq with hq | hq | hq | (hq | ⟨-, hq⟩) | hq
  · refine .inl ?_
    unfold scratch at hq ⊢
    rwa [hrspo] at hq
  · exact own hq
  · exact unm hq
  · rcases poolMem_thr (m := m0) hT (pub_since h hT R hr) hq with hq | ⟨i, h0, hi, hq⟩
    · exact .inr (.inr (.inr (.inl (.inl hq))))
    · exact .inr (.inr (.inr (.inl (.inr ⟨hT, .inl (.inl ⟨i, h0, hi, .inl hq⟩)⟩))))
  · exact .inr (.inr (.inr (.inl (.inr ⟨hT, lateMem_same hr.threads hq⟩))))
  · rcases hq with hq | hq | hq
    · exact .inr (.inr (.inr (.inr (.inl hq))))
    · exact own hq
    · exact unm hq

/-- What a byte of the cuts' regions is: of the frame, of the run's data and `IN_TASK`, of a GOT slot, of a static, or
read-only. -/
theorem kept_cases {q : BitVec 64} (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) :
    Fragment.InFrag m0 2888 q ∨ (∃ r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)],
        InRange r.1 r.2 q) ∨
      (∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q) ∨
      (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange
          (addrOf globalPanicCountLabel) 8 q) ∨
      ∃ r ∈ ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions [addrOf
          inTaskTlsIndexLabel] ++ buildRod,
        InRange r.1 r.2 q := by
  obtain ⟨r, hr, hin⟩ := hq
  rcases List.mem_append.1 hr with hr | hr
  swap
  · exact .inr (.inr (.inr (.inr (mem_back (lcpi_back hr hin)))))
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
  · exact .inl hin
  · exact .inr (.inl ⟨_, by simp [buildReads], hin⟩)
  · exact .inr (.inl ⟨_, by simp [buildReads], hin⟩)
  · exact .inr (.inr (.inl ⟨"malloc", by simp [runtimeSyms], hin⟩))
  · exact .inr (.inl ⟨_, List.mem_append_right _ List.mem_cons_self, hin⟩)
  · exact .inr (.inr (.inl ⟨l, (by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl, hin⟩))
  · exact (lab_in hx hin).elim (fun hs ↦ .inr (.inr (.inr (.inl hs)))) fun hb ↦ .inr (.inr (.inr (.inr (mem_back hb))))
  · exact .inr (.inl ⟨_, by simp [buildReads], hin⟩)

/-- **A dispatch does not write in the cuts' regions**, but for the stack below the frame. -/
theorem keep_dispatch (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {q : BitVec 64}
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q)
        (hs : ¬ scratch m0 S q) : ¬ DispatchMem S σ0 pool wp T sc m0 q := by
  obtain ⟨h1, h2, -⟩ := keep_off h hS8 hq
  have hlo := keep_loose h hS8 hq
  have hc := kept_cases hq
  -- a region that `FragmentFrame` lists holds no byte of the pool and of its threads
  have rsP : ∀ {r : BitVec 64 × Nat}, r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel,
      1)] → InRange r.1 r.2 q →
      ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun {r} hr hin hb ↦ (h.frame.sharedApart.2.2.2.1 q hb).2.2.2
    ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append] at hr ⊢
      exact hr.elim (fun hr ↦ .inl (.inl (.inl (.inr hr)))) fun hr ↦ .inl (.inl (.inl (.inl (.inr hr)))))), hin⟩
  have got : ∀ {l}, l ∈ runtimeSyms → InRange (gotAddr l) 8 q → GotApart q 1 → False := fun {l} hl hin hg ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    exact hg l hl j hj (BarFix.self _)
  have np : ¬ ((PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q)) := fun hp ↦ by
    have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := hp.elim (fun hp ↦ .inl
        (.inl hp)) fun hp ↦ lateMem_bytes hp.1 hp.2
    have hx := pool_byte h hb
    rcases hc with hc | ⟨r, hr, hc⟩ | ⟨l, hl, hc⟩ | hc | ⟨r, hr, hc⟩
    · exact hx.2.2.1 hc
    · exact rsP hr hc hb
    · exact got hl hc hx.2.2.2.2.1
    · rcases hp with hp | ⟨hT, hp⟩
      · exact h.frame.sharedApart.1 q hp (hc.imp_right fun hc ↦ hc.imp_right .inr)
      · obtain rfl := h.2.2.2.2.1.two hT
        have hy := h.2.2.2.2.1.2.2.1 hT q hp
        rcases hc with hc | hc | hc
        · exact hy.2.2.1 (.inl hc)
        · exact hy.2.2.1 (.inr (.inl hc))
        · exact hy.2.2.2 hc
    · exact (back_byte h hS8 hr hc).2 hb
  rintro (hq | hq | hq | hq | ⟨i, hi, hq | hq⟩ | hq | hq)
  · exact hs hq
  · exact h1 hq
  · exact unm_none hq h2
  · exact np hq
  · have hr : InRegions (sc.regions T) q := ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
    rcases hc with hc | ⟨r, hm, hc⟩ | ⟨l, hl, hc⟩ | hc | ⟨r, hm, hc⟩
    · exact (h.frame.byte hc).2 hr
    · exact h.scratchPre q hr ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)), hc⟩
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hc
      exact (h.2.2.2.2.1.cellsGot i hi).1 l hl j hj hq
    · exact (pool_byte h (.inl (.inr (hc.imp_right fun hc ↦ hc.imp_right .inr)))).2.2.2.2.2.1 hr
    · exact back_scratch h hm hc hr
  · exact hlo (.inl (.inr (.inr ⟨i, hi, hq⟩)))
  · exact h1 hq
  · exact unm_none hq h2

omit [Host] in
theorem tls_congr [Kraken.Labels] {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat} {l l' : Nat → BitVec 64 × Nat} {d
    : DataMem}
    (h : TlsScratch σ T tbs off l d) (he : ∀ i < T, l i = l' i) : TlsScratch σ T tbs off l' d := fun i hi ↦ by
  obtain ⟨t1, t2, t3, t⟩ := h i hi
  rw [he i hi] at t1 t2 t3 t
  exact ⟨t1, t2, fun j hj hne p hp ↦ he j hj ▸ t3 j hj hne p hp, t⟩

/-- The buffer's bytes are the runtime's at the start or were not data memory then. -/
theorem done_buf (D : AtDone k rt S σ0 T pool wp cell sc a m0 σ' (g 22) (nOf g) o e σ1 lines1) {q : BitVec 64}
    (hq : InRange (g 22) (8 * nOf g) q) : σ0.own q ∨ Unm m0 q := by
  rcases D.buf with h0 | hf
  · rw [h0] at hq
    exact absurd hq (Nat.not_lt_zero _)
  · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    exact hf.2.2.2.2 i hi

section
variable (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hT : 2 ≤ T)
  (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ' st.data) (R : PubEnd k pool (rspOf m0)
      (g 22) t st.data.dmem o)
  (D : AtDone k rt S σ0 T pool wp cell sc a m0 σ' (g 22) (nOf g) o e σ1 lines1)
include h hT hr R D

/-- **`Past` after the dispatch.** -/
theorem done_past : Past rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ1 e.data := by
  obtain ⟨d1, d2, d3, -, -, d6, d7, d8⟩ := D.rt
  have htls := tls_congr d3.1.2.2.2.1 D.lines
  have hready : PoolReady σ1 T pool wp cell sc e.data.dmem :=
    let ⟨⟨a1, a2, a3, _, a5⟩, a6⟩ := d3
    ⟨⟨a1, a2, a3, htls, a5⟩, a6⟩
  have L : CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ1 sc.lines e.data.dmem :=
    { D.since with lines := fun w hw q hq ↦ D.since.lines w hw q (by rw [D.lines w hw]; exact hq) }
  have L0 := pub_since h hT R hr
  have hlv : ∀ b ∈ σ0.live, b ∈ σ1.live := fun b hb ↦ by
    by_cases hl : b ∈ sc.blocks T
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      refine (htls i (List.mem_range.1 hi)).2.1 (Nat.pos_of_ne_zero fun h0 ↦ ?_)
      have := (h.rtPre.2.2.1.2.2 _ hb).2.2.2.2.1
      simp only [lineBlock, h0, Nat.mul_zero, Nat.lt_irrefl] at this
    · exact d2 b (hr.live b hb) hl List.not_mem_nil
  have hown : ∀ q, σ1.own q → σ0.own q ∨ Unm m0 q := fun q hq ↦ by
    rcases d7 q hq with hx | hx | ⟨b, hb, hx⟩
    · exact hr.own q hx
    · refine hr.none ?_
      cases hs : st.data.dmem.get? q with
      | none => rfl
      | some _ =>
        have := R.kept q (by rw [hs]; rfl)
        rw [Option.isNone_iff_eq_none.mp hx] at this
        cases this
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (show b ∈ sc.blocks T from hb)
      have hl := (htls i (List.mem_range.1 hi)).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by
        unfold InRange at hx
        simp only [lineBlock, h0, Nat.mul_zero, Nat.not_lt_zero] at hx)
      obtain ⟨j, hj, rfl⟩ := inRange_eq hx
      exact absurd hq (d1.2.1.1 _ hl j hj)
  refine ⟨⟨d1, fun b hb _ _ ↦ hlv b hb, hready, fun q hq ↦ poolMem_thr (m := m0) hT L hq,
      fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)),
    fun b hb hb0 q hq ↦ ?_, fun q hq ↦ (hown q hq).imp_right .inl, ⟨d8.1.trans hr.threads.1, d8.2.trans hr.threads.2⟩⟩,
        hlv, hown, fun q hq hu ↦ ?_,
    L.kept, fun _ ↦ L, fun q hq ↦ ?_⟩
  · by_cases hb1 : b ∈ σ'.live
    · exact .inl ((hr.new b hb1 hb0 q hq).imp_right .inl)
    · exact L0.loose ((d6 b hb hb1 q hq).imp_right fun ⟨r, hx, _⟩ ↦ absurd hx List.not_mem_nil)
  · have h1 := hr.hole q hq hu
    refine D.hole q hq ?_
    rw [R.off q (fun hx ↦ ?_) (fun hx ↦ ?_) fun hx ↦ ?_]
    · exact h1
    · exact unm_none hu (pool_mapped h hT (pool_pb hT hx))
    · exact unm_none hu (BarFix.mapped h.frame.2.2.1 (BarFix.sub (N := 2888) hx (by decide) (by decide)))
    · exact unm_none hu (BarFix.mapped h.frame.2.2.1 (BarFix.sub (N := 2888) hx (by decide) (by decide)))
  · have hnd : ¬ DispatchMem S σ0 pool wp T sc m0 q := fun hx ↦ hq (.inl hx)
    rw [D.mem q (fun hx ↦ hx.elim (fun hx ↦ hnd (dispatch_from h hT hr R hx)) fun hx ↦
        hnd ((done_buf D hx).elim (fun hx ↦ .inr (.inl hx)) fun hx ↦ .inr (.inr (.inl hx)))),
      pub_off h R (fun hx ↦ hnd (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩)))))) fun hx ↦ hq (.inr (.inl hx))]
    exact (hr.past h).same q hq

include hS8

/-- A byte of the cuts' regions off the stack and off the publication's slots is as at the publication's start. -/
theorem done_same {q : BitVec 64} (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q)
    (hs : ¬ scratch m0 S q)
    (h80 : ¬ InRange (rspOf m0 + BitVec.ofNat 64 80) 4 q) (h120 : ¬ InRange (rspOf m0 + BitVec.ofNat 64 120) 8 q) :
    e.data.dmem.get? q = st.data.dmem.get? q := by
  have hnd := keep_dispatch h hS8 hq hs
  rw [D.mem q (fun hx ↦ hx.elim (fun hx ↦ hnd (dispatch_from h hT hr R hx)) fun hx ↦
      hnd ((done_buf D hx).elim (fun hx ↦ .inr (.inl hx)) fun hx ↦ .inr (.inr (.inl hx))))]
  exact R.off q (fun hx ↦ hnd (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩)))))) h80 h120

/-- **The dispatch's end is at `c339`.** -/
theorem done_front (hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP (PD rt S σ0 T k tb
    (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339F
      (PF rt S σ0 T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e := by
  obtain ⟨⟨⟨hB, -⟩, h23⟩, hTT, h87⟩ := id hA.p
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have h8 := h.frame.1
  have hS := h.rtPre.1.1
  have hfb := Fragment.fragBase_toNat (m := m0) h8
  have h0 : (cP.regions g)[0]? = some (Fragment.fragBase m0, 2888 + 8) := Fragment.region0 hA rfl st.data
  have hnw0 : NoWrap (Fragment.fragBase m0) (2888 + 8) := h.frame.noWrap
  have hg3 : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel := ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hkr : ∀ {r b n i}, (cP.regions g)[r]? = some (b, n) → i < n →
      InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0)
          (b + BitVec.ofNat 64 i) := fun hb hi ↦ regionsD_mem hA rfl rfl hg3 h87 hb hi
  -- a kept byte of the stack is in the slot below the frame
  have low : ∀ {q}, InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q → scratch m0 S q →
      (rspOf m0).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := fun {q} hk hs ↦ by
    have hb := (keep_off h hS8 hk).2.2
    have hsb := Fragment.sub_toNat (x := rspOf m0) hS
    unfold scratch at hs
    rw [Sym.inRange_iff (by rw [hsb]; omega), hsb] at hs hb
    omega
  have slotN : ∀ {c n : Nat} {q}, c + n < 2888 → (InRange (rspOf m0 + BitVec.ofNat 64 c) n q ↔
      (rspOf m0).toNat + c ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + c + n) := fun {c n q} hc ↦ by
    have e : (rspOf m0 + BitVec.ofNat 64 c).toNat = (rspOf m0).toNat + c := toNat_add_ofNat _ _ (by omega)
    rw [Sym.inRange_iff (by rw [e]; omega), e]
  have dirt : ∀ {q : BitVec 64}, (rspOf m0).toNat - 8 ≤ q.toNat → q.toNat < (rspOf m0).toNat + 128 →
      InLim (c339F.envAt k g e.data) c339F.dirty q := fun h1 h2 ↦
    ⟨(0, 0, 480), List.mem_append_left _ List.mem_cons_self, _, _, h0, by rw [hfb]; show _ + 0 ≤ _; omega,
        by rw [hfb]; show _ < _ + 480; omega⟩
  refine hA.move (B := c339F) (C := chgD) rfl rfl rfl rfl rfl rfl rfl rfl move_ok D.pc (fun p hp ↦ ?_)
      (fun r b n hb i hi hC ↦ ?_)
    (fun r b n hb i hi ↦ ?_) D.since.kept.rel (fun q hq ↦ ?_) ⟨?_, h23, hTT, h87, D.words, σ1, done_past h hT hr R D,
        ?_⟩
  · simp only [c339F, c339, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine D.rsp.trans ((eval_ptr (env := c339F.envAt k g e.data) h0 8).trans ?_).symm
      rw [Fragment.fragBase_add m0 (Nat.le_refl 8)]
      exact BitVec.add_zero _
    · exact D.rbp
    · exact D.r13
    · have hw := pub_frame h hT R hA (c := 192) (v := .ptr 1 0) (by decide) (by decide) (by decide) rfl
      refine D.r14.trans ?_
      rw [hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl
    · exact D.r15
  · have hk := hkr hb hi
    have hnwb := hA.wf.noWrap r b n hb
    have hbi : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
    have key : ∀ {lo hi' : Nat}, (0, lo, hi') ∈ chgD → hi' ≤ 2896 →
        (rspOf m0).toNat - 8 + lo ≤ b.toNat + i → b.toNat + i < (rspOf m0).toNat - 8 + hi' → False := by
      intro lo hi' hm hle h1 h2
      by_cases hr0 : r = 0
      · subst hr0
        rw [h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact hC _ hm rfl ⟨show lo ≤ i by omega, show i < hi' by omega⟩
      · have := hA.wf.disjointOf 0 r _ _ _ _ (show 0 ∉ roD by decide) (Ne.symm hr0) h0 hb
        rw [hfb] at this
        omega
    refine done_same h hS8 hT hr R D hk (fun hs ↦ ?_) (fun hx ↦ ?_) fun hx ↦ ?_
    · have := low hk hs
      rw [hbi] at this
      exact key (lo := 0) (hi' := 8) (by decide) (by decide) (by omega) (by omega)
    · rw [slotN (by decide), hbi] at hx
      exact key (lo := 88) (hi' := 92) (by decide) (by decide) (by omega) (by omega)
    · rw [slotN (by decide), hbi] at hx
      exact key (lo := 128) (hi' := 136) (by decide) (by decide) (by omega) (by omega)
  · have hk := hkr hb hi
    exact D.since.kept _ (keep_loose h hS8 hk) (keep_off h hS8 hk).2.1
  · have hk : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q := Classical.byContradiction fun hn ↦ hq
      (.inr (.inr (.inl hn)))
    have hd : ¬ ((rspOf m0).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 128) := fun hx ↦ hq (.inl
        (dirt hx.1 hx.2))
    rw [done_same h hS8 hT hr R D hk (fun hs ↦ hd (by have := low hk hs; omega)) (fun hx ↦ hd
        (by rw [slotN (by decide)] at hx; omega))
      fun hx ↦ hd (by rw [slotN (by decide)] at hx; omega)]
    exact hA.frame q fun hx ↦ hq hx
  · exact ⟨D.df, hB.2⟩
  · refine D.buf.imp (fun h0 ↦ BitVec.eq_of_toNat_eq ?_) id
    exact h0

end

omit [StopOk Stp a] in
/-- **From the build's start (118) to `split_stack`'s start (339), or to `g_powers`' publication (230)**, or a stop, for
a pool that is ready or not set up, with `g_powers`' failed allocation named: a null block of `malloc` (186) is a stop
of `Stp` with its call (`StopOkC`), for the stage `G` that lists it. The publication is reached only with two threads
or more and more than `4096` words. -/
theorem front_openC {G : Stage} [StopOkC G Stp a]
    (hG : LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit ∈ G.libs) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun e ↦ ((∃ g, AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339F
      (PFAt cold rt S σ0 T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
      2 ≤ threadsOf cold T ∧ ∃ g, 4096 < a.run.span ∧ AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP
        (PD rt S σ0 (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
            Stp e) ⟨m0, Host.addrOf (k + 118)⟩ := by
  have hS8 : 8 ≤ S := by omega
  have fromZ : ∀ {g st}, AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ (PZ rt S σ0 k
      (tb + addrOf inTaskDtpoffLabel) m0) g st →
      Eventually (step1 Host.exe) (fun e ↦ ((∃ g, AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339F
        (PFAt cold rt S σ0 T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
        2 ≤ threadsOf cold T ∧ ∃ g, 4096 < a.run.span ∧ AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP
          (PD rt S σ0 (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨ Stp e) st := fun hA ↦
    (cZ_step hp h hSr htls hplt hA).bind fun s ⟨g, hA⟩ ↦ (cT_step hp h hS8 hA).bind fun s ⟨g, hA⟩ ↦
    (cD_step hp h hS8 hA).bind fun s hs ↦ by
      rcases hs with ⟨-, g, hA⟩ | hs
      · exact (inline_run hp h hS8 hA).mono fun e ⟨g, hA⟩ ↦ .inl (.inl ⟨g, { hA with p := inline_front h hA.p }⟩)
      · obtain ⟨hT, g, hn, hA⟩ := hs
        refine .done _ (.inl (.inr ⟨hT, g, ?_, hA⟩))
        have e : (g 26).toNat = a.run.span := by
          rw [hA.p.1.1.1.2.2.2.2.1 26 (by decide) (by decide)]
          exact nS_span h
        exact e ▸ hn
  have hst : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c0 (P0 m0) (startG (tb + addrOf inTaskDtpoffLabel) m0)
      ⟨m0, Host.addrOf (k + c0.i)⟩ :=
    (start_at h hS8 (fun q hq hx ↦ hq (let ⟨r, hr, hin⟩ := hx; ⟨r, List.mem_append_left _ hr, hin⟩)) rfl).toRel
  refine (s1_named (Stp := Stp) hG hp h hSr hmal hst).bind fun s hs ↦ ?_
  rcases hs with ⟨g, hA⟩ | hs
  · exact fromZ hA
  · exact .done _ (.inr hs)

/-- **From the build's start (118) to `split_stack`'s start (339), or to `g_powers`' publication (230)**, or a stop, for
a pool that is
ready or not set up. The publication is reached only with two threads or more and more than `4096` words. -/
theorem front_open (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun e ↦ ((∃ g, AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339F
      (PFAt cold rt S σ0 T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
      2 ≤ threadsOf cold T ∧ ∃ g, 4096 < a.run.span ∧ AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP
        (PD rt S σ0 (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
            Stp e) ⟨m0, Host.addrOf (k + 118)⟩ :=
  haveI : StopOkC ⟨[LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit], [], [], []⟩ Stp a :=
    StopOkC.of_stopOk (fun s hs _ he ↦ by
      obtain rfl := List.mem_singleton.1 hs
      exact he) fun _ hd ↦ absurd hd List.not_mem_nil
  front_openC (G := ⟨[LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit], [], [], []⟩) List.mem_cons_self hp h hSr hmal htls
    hplt

omit [StopOk Stp a] in
/-- **From the build's start (118) to `split_stack`'s start (339)**, for a pool that is ready: every thread count and
every length, or a stop, with `g_powers`' failed allocation named (`front_openC`). `g_powers`' dispatch (D1) has no
stop: its claims' contract (`DrainSpecMachine`) answers, with the pool's `drain` or on the build's own thread. -/
theorem front_runC {G : Stage} [StopOkC G Stp a]
    (hG : LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit ∈ G.libs) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") {Sd : Nat} (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd)
        (hSd : Sd + drainFrame + 8 ≤ S)
    (hbud : rt.budget ≤ Sd + drainFrame) :
    Eventually (step1 Host.exe) (fun e ↦ (∃ g, AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339F
      (PF rt S σ0 T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
          Stp e) ⟨m0, Host.addrOf (k + 118)⟩ := by
  have hS8 : 8 ≤ S := by omega
  refine (front_openC (Stp := Stp) (cold := none) hG hp h hSr hmal htls hplt).bind fun s hs ↦ ?_
  rcases hs with (hs | ⟨hT, g, -, hA⟩) | hs
  · exact .done _ (.inl hs)
  · have e : (⟨s.data, Host.addrOf (k + 230)⟩ : MachineState) = s :=
      by rw [show Host.addrOf (k + 230) = s.pc from hA.pc.symm]
    exact e ▸ (pub_open hp (.inl rfl) h hS8 hT hA).bind fun o ⟨σ', hr, ho, t, R⟩ ↦
      (d1_run hp hpT h hd h40 hSd hbud hT ho).mono fun e ⟨σ1, lines1, D⟩ ↦ .inl ⟨g, done_front h hS8 hT hr R D hA⟩
  · exact .done _ (.inr hs)

/-- **From the build's start (118) to `split_stack`'s start (339)**, for a pool that is ready: every thread count and
every length, or a stop; at 339 the `Layout`'s bytes at `2432(%rsp)` as at the start (`c339F`). -/
theorem front_runF (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") {Sd : Nat} (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd)
        (hSd : Sd + drainFrame + 8 ≤ S)
    (hbud : rt.budget ≤ Sd + drainFrame) :
    Eventually (step1 Host.exe) (fun e ↦ (∃ g, AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339F
      (PF rt S σ0 T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
          Stp e) ⟨m0, Host.addrOf (k + 118)⟩ :=
  haveI : StopOkC ⟨[LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit], [], [], []⟩ Stp a :=
    StopOkC.of_stopOk (fun s hs _ he ↦ by
      obtain rfl := List.mem_singleton.1 hs
      exact he) fun _ hd ↦ absurd hd List.not_mem_nil
  front_runC (G := ⟨[LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit], [], [], []⟩) List.mem_cons_self hp hpT h hSr hmal
    htls hplt hd h40 hSd hbud

/-- **From the build's start (118) to `split_stack`'s start (339)**, for a pool that is ready: every thread count and
every length, or a stop. -/
theorem front_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") {Sd : Nat} (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd)
        (hSd : Sd + drainFrame + 8 ≤ S)
    (hbud : rt.budget ≤ Sd + drainFrame) :
    Eventually (step1 Host.exe) (fun e ↦ (∃ g, AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339
      (PF rt S σ0 T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
          Stp e) ⟨m0, Host.addrOf (k + 118)⟩ :=
  (front_runF (Stp := Stp) hp hpT h hSr hmal htls hplt hd h40 hSd hbud).mono fun _ hs ↦
    hs.imp_left fun ⟨g, hA⟩ ↦ ⟨g, hA.wide339⟩

end

end

#guard_axioms ProverAsm.Layout.X64.Build.front_openC
#guard_axioms ProverAsm.Layout.X64.Build.front_runF
#guard_axioms ProverAsm.Layout.X64.Build.front_open
#guard_axioms ProverAsm.Layout.X64.Build.front_runC
#guard_axioms ProverAsm.Layout.X64.Build.front_run

end ProverAsm.Layout.X64.Build
