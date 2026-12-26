module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadAlloc

/-!
# `merge`'s head in `segments::run` (x86-64): `cHead`'s read-only regions, and the call from `MergeHead`

`allocA_step` asks that `cHead`'s regions other than the writable ones be neither the runtime's
nor on the call's stack (`hro`). `cHead_ro` proves it region by region:

- the plan's header (`2`): not the runtime's (`entry0_not_own`); off the stack, its first word by
  `Layout.planHeadOff`, the rest shared reads (`K.shared_hdr`, `RunEnv.readsOk`);
- the GOT slots (`6` to `9`): `Sofar.got`, `GotOffStack` (`Sofar.rtPre`);
- the constant pools (`10`, `11`): `RunEnv.runRo`;
- `TOPOLOGY` (`12`): the pool's reads (`DispatchEnv.topoReads`, `Sofar.reads`);
- output `j`'s window (`13`) and `bounds[j + 1]`'s (`14`): in live blocks (`live_off`).

`mergeHead_allocA` feeds `allocA_step` from `MergeHead j` and `headP`: the windows lie in the
outputs' block and the bounds' (`MergeHead.model`, `MergeHead.bounds`, the frame's words `176` and
`112` matching `headP`'s).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame runRoData)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes)
open ProverAsm.Commit.X64 (not_inRange_of_apart')

public section

variable [Host] {c : Ctx}

/-- **A byte of a live block** is neither the runtime's nor on the call's stack. -/
theorem live_off {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ σ.live) {p : BitVec 64}
    (hp : InRange x.1 x.2 p) : ¬ σ.own p ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) p := by
  obtain ⟨hi, he⟩ := eq_add_of_inRange hp
  refine ⟨fun ho ↦ h.apart.1 x hx _ hi (by rw [he]; exact ho), fun hs ↦ ?_⟩
  exact not_inRange_of_apart' (h.stackLive x hx) (h.apart.2.2 x hx).2.1 h.stack_noWrap hp hs

/-- **The plan's header and `TOPOLOGY`** are not the runtime's: the header by the entry's facts (`Layout.entry0`,
`writes0`; `Sofar.own`), `TOPOLOGY` as the pool reads it (`Sofar.reads`). -/
theorem entry0_not_own (hL : Layout c) {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d : DataMem} (h : Sofar c σ lv tb d) {p : BitVec 64}
    (hp : InRegions [(c.pl, 48), (addrOf ProverAsm.Runtime.topologyLabel, 20)] p) : ¬ σ.own p := by
  obtain ⟨r, hr, hin⟩ := id hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨e1, e2, e3⟩ := hL.entry0 p hp
    intro ho
    rcases h.own p ho with h1 | h1 | h1 | ⟨b, hb, hb'⟩
    · exact e1 h1
    · rw [Option.isNone_iff_eq_none.mp h1] at e3
      cases e3
    · exact e2 h1
    · exact hL.writes0 p (.inr hin) (c.E.line_writes _ _ _ _ hb hb')
  · obtain ⟨hi, he⟩ := eq_add_of_inRange hin
    have h1 := (h.reads _ (c.E.topoReads σ (c.virt d) c.threads h.pool _ hi)).1
    rwa [he] at h1

/-- **`cHead`'s regions but the writable ones** are neither the runtime's nor on the call's stack,
its windows (ghosts `45`, `46`) in live blocks. -/
theorem cHead_ro (hL : Layout c) {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d : DataMem} (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) {it : BitVec 64}
    {g : Nat → BitVec 64} (hg : BaseG c it g)
    (hw45 : ∀ i < 584, ∃ x ∈ σ.live, InRange x.1 x.2 (g 45 + BitVec.ofNat 64 i))
    (hw46 : ∀ i < 8, ∃ x ∈ σ.live, InRange x.1 x.2 (g 46 + BitVec.ofNat 64 i)) :
    ∀ r b n, (cHead.regions g)[r]? = some (b, n) → r ∉ wIdx → ∀ i < n,
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := by
  have hRH : cHead.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 8)] :=
    hg.regions 2241 [] mw [outR, (46, 8)] [outAl, (boundAddr, 14, 0)] [14] [] [] 2259 [] [] []
  intro r b n hr hw i hi
  rw [hRH] at hr
  have hlt : r < 15 := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    simpa [Top.baseRegions] using this
  have hgot : ∀ l ∈ runtimeSyms, (b, n) = (gotAddr l, 8) →
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := fun l hl he ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨(h.got.1 l hl).2.2 i hi, h.rtPre.2.2.2.2.2 l hl i hi⟩
  have hro : ∀ q ∈ runRoData, (b, n) = (addrOf q.1, 16) →
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := fun q hq he ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨-, -, hs, ho⟩ := (henv.runRo q hq).1
    exact ⟨ho i hi, hs i hi⟩
  have e : ∀ x, (Top.baseRegions c ++ [(g 45, 584), (g 46, 8)])[r]? = some x → x = (b, n) :=
    fun x hx ↦ Option.some.inj (hx.symm.trans hr)
  interval_cases r
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · -- the plan's header
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e _ rfl).symm
    refine ⟨entry0_not_own hL h ⟨_, List.mem_cons_self, inRange_of_lt (by norm_num) hi⟩, ?_⟩
    by_cases h8 : i < 8
    · exact hL.planHeadOff i h8
    · obtain ⟨ph, hsh, -⟩ := henv.shared
      have hrd := (c.K.shared_hdr _ _ _ _ _ hsh).2 (i - 8) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at hrd
      exact (henv.readsOk _ hrd).2.2.1
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · exact hgot "malloc" (by decide) (e _ rfl).symm
  · exact hgot "free" (by decide) (e _ rfl).symm
  · exact hgot "calloc" (by decide) (e _ rfl).symm
  · exact hgot "bcmp" (by decide) (e _ rfl).symm
  · exact hro _ List.mem_cons_self (e _ rfl).symm
  · exact hro _ (List.mem_cons_of_mem _ List.mem_cons_self) (e _ rfl).symm
  · -- `TOPOLOGY`
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e _ rfl).symm
    obtain ⟨h1, h2, -⟩ := h.reads _ (c.E.topoReads σ (c.virt d) c.threads h.pool i hi)
    exact ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e _ rfl).symm
    obtain ⟨x, hx, hin⟩ := hw45 i hi
    exact live_off h hx hin
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e _ rfl).symm
    obtain ⟨x, hx, hin⟩ := hw46 i hi
    exact live_off h hx hin

/-- **`wHead`'s call of `__rust_alloc` from `MergeHead j`** (`allocA_step` with `MergeHead`'s
facts and `headP`'s): with `nn` the cursors' count (`0 < nn`, `head_step`'s), the call returns to
`cAllocA` with the facts `P'` (`hP'`). -/
theorem mergeHead_allocA (hL : Layout c) (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    {g : Nat → BitVec 64} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead (headP c j) g st)
    (hpos : 0 < min p.at2.cursors.length p.dcur.length)
    {st1 : MachineState} (hm : Match (cHead.envAt c.k g st.data) wHead.S2 st1.data)
    (hsoL : SameOutside st.data.dmem st1.data.dmem (InLim (cHead.envAt c.k g st.data) limH))
    (hpc : Stop.Ok (cHead.envAt c.k g st.data) c.k st1 (.call rustAllocLabel 2259))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ (st2 : MachineState) (σ' : RtState) (al : BitVec 64 → Prop),
      Allocated c.rt (c.S + WalkMem.walkFrame) σ σ' st1.data st2.data (reg st2.data .rax)
        (8 * min p.at2.cursors.length p.dcur.length) al →
      (reg st2.data .rax = 0 ∧ Sofar c σ' (bl ++ own) tb st2.data.dmem ∨
        reg st2.data .rax ≠ 0 ∧ Sofar c σ' ((reg st2.data .rax,
          8 * min p.at2.cursors.length p.dcur.length) :: (bl ++ own)) tb st2.data.dmem) →
      st2.data.df = false →
      P' (gC [(50, .load 14 0 8)] [(.rax, 70)] [] (cHead.envAt c.k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocA P'
      (gC [(50, .load 14 0 8)] [(.rax, 70)] [] (cHead.envAt c.k g st.data) st2.data) st2) st1 := by
  obtain ⟨⟨it, hg⟩, h176, bp', h112, h46⟩ := hA.p
  obtain ⟨hnn, -, h312, -⟩ := hM.setup
  obtain ⟨_, gs, _, ob, _, -, hlen, hj, -, -, -, -, hob, -, -, -, -, -, h176m⟩ := hM.model
  obtain ⟨bp, hbp, -, -, hbo, -, -⟩ := hM.bounds
  have e45 : g 45 = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176m.2)
  have ebp : bp' = bp := BitVec.eq_of_toNat_eq (h112.2.symm.trans hbp.2)
  have hw45 : ∀ i < 584, ∃ x ∈ σ.live, InRange x.1 x.2 (g 45 + BitVec.ofNat 64 i) :=
    fun i hi ↦ ⟨_, (hM.ownLive _ hob).1, by
      rw [e45]
      show InRange ob (outBytes * gs.length) (ob + BitVec.ofNat 64 (outBytes * j) + BitVec.ofNat 64 i)
      exact ProverX64V3Clmul.Hints.inRange_off (by unfold outBytes; omega)⟩
  have hw46 : ∀ i < 8, ∃ x ∈ σ.live, InRange x.1 x.2 (g 46 + BitVec.ofNat 64 i) :=
    fun i hi ↦ ⟨_, (hM.ownLive _ hbo).1, by
      rw [h46, ebp]
      show InRange bp (8 * (segmentCount n c.threads + 1))
        (bp + BitVec.ofNat 64 (8 * (j + 1)) + BitVec.ofNat 64 i)
      exact ProverX64V3Clmul.Hints.inRange_off (by rw [← hlen]; omega)⟩
  exact allocA_step hL hRA hg hA hM.base.sofar hM.env.1.table.1 hM.base.df h312 hnn hpos h176
    (cHead_ro hL hM.base.sofar hM.env.1 hg hw45 hw46) hm hsoL hpc hP'

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
