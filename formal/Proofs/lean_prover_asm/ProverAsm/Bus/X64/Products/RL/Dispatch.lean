module

public import ProverAsm.Bus.X64.Products.RL.Step
public import ProverAsm.Bus.X64.Products.BL.Inline

/-!
# `gkr::prove_products_with`: `RL` across a dispatch on this thread

A call that runs a job's claims on this thread (a trampoline, `drain`) takes the runtime from `σ`
to `σ'` and the scratches' lines from `L` to `L'` (`RtStep`), not `RtPost`'s fixed lines: a claim
may regrow its scratch's line, freeing the old one.

- `live0_not_line`: an entry's live block the call keeps is none of the scratches' lines now;
- `Owns.dispatch`: the blocks a part holds across a dispatch (each live and no line, the new lines
  from memory the runtime could change);
- `PR.dispatch`: `PR` across a dispatch (`PoolNow.dispatch`, `RtStep.entry`);
- `rl_dispatchS`: a dispatch between two `Plain` cuts, `PR` carried (`rl_callGS` with `RtStep`).
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **An entry's live block the call keeps** (none it may free, no entry line), not empty, is none of
the scratches' lines `L` (`LinesIn`: each line memory a call may change at the entry, which such a
block's bytes are not, `live0_not_freed`). -/
theorem live0_not_line (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {b : BitVec 64 × Nat} (hb : b ∈ σ0.live) (hf : b ∉ freedB a) (hl : b ∉ sc.blocks T) (h0 : 0 < b.2)
    {L : Nat → BitVec 64 × Nat} (hLi : LinesIn σ0 m0 T sc (freedB a) L) {i : Nat} (hi : i < T) :
    b ≠ lineBlock (L i) := by
  intro e
  have hx : InRange (lineBlock (L i)).1 (lineBlock (L i)).2 (b.1 + BitVec.ofNat 64 0) := by
    rw [← e]
    exact inRange_add_self h0
  refine R.live0_not_freed hpre hb hf hl h0 ?_
  rcases hLi i hi _ hx with h | h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨r, List.mem_append_right _ hr, h⟩)
  · exact .inr (.inr ⟨r, List.mem_append_left _ hr, h⟩)

omit [Host] in
/-- **The blocks a part holds across a dispatch** (`RtStep` from the lines `L` the scratches hold,
`TlsScratch`, to `L'`), none empty: each is live and no line of `L` (`NoLine`), so still live; a
line of `L'` is memory the runtime could change (`RtMem`), which no live block of `σ` but `L`'s
holds (`LiveApart`), so none of them. -/
theorem Owns.dispatch [Kraken.Labels] {bk : BitVec 64 × Nat → Prop} {bs : List (BitVec 64 × Nat)}
    {σ σ' : RtState} {L L' : Nat → BitVec 64 × Nat} {d d' : MachineData} (h : Owns bk T sc bs σ d.dmem)
    (hpos : ∀ b ∈ bs, 0 < b.2) (hla : LiveApart σ d.dmem) (hts : TlsScratch σ T sc.tbs sc.off L d.dmem)
    (hs : RtStep rt T sc.tbs sc.off σ L σ' L' d d') : Owns bk T sc bs σ' d'.dmem := by
  have eL : ∀ i < T, L i = lineAt d.dmem (scratchCell (sc.tbs i) sc.off) := fun i hi =>
    ScratchAt.line_eq (hts i hi).1
  have eL' : ∀ i < T, L' i = lineAt d'.dmem (scratchCell (sc.tbs i) sc.off) := fun i hi =>
    ScratchAt.line_eq (hs.2.1 i hi).1
  have hne : ∀ b ∈ bs, ∀ i < T, b ≠ lineBlock (L i) := fun b hb i hi e => by
    by_cases h0 : (L i).2 = 0
    · have := hpos b hb
      rw [e] at this
      simp [lineBlock, h0] at this
    · exact h.noLine i hi (by rw [← eL i hi]; omega) (by rw [← eL i hi, ← e]; exact hb)
  refine ⟨fun b hb => ⟨hs.2.2.2.1 b (h.live b hb).1 (hne b hb), (h.live b hb).2⟩, h.nodup, fun i hi h0 hm => ?_,
    fun i hi h0 => ?_⟩
  · rw [← eL' i hi] at h0 hm
    have hb := (h.live _ hm).1
    have hx : InRange (lineBlock (L' i)).1 (lineBlock (L' i)).2 ((lineBlock (L' i)).1 + BitVec.ofNat 64 0) :=
      inRange_add_self (hpos _ hm)
    rcases hs.2.2.1 i hi _ hx with ho | hu | ⟨j, hj, hl⟩
    · exact hla.1 _ hb 0 (hpos _ hm) ho
    · have := (hla.2.2 _ hb).1 0 (hpos _ hm)
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · by_cases hj0 : (L j).2 = 0
      · unfold InRange lineBlock at hl
        simp only [hj0, Nat.mul_zero] at hl
        exact Nat.not_lt_zero _ hl
      · exact BL.apart_live hla hb ((hts j hj).2.1 (Nat.pos_of_ne_zero hj0)) (hne _ hm j hj) hx hl
  · rw [← eL' i hi] at h0 ⊢
    exact (hs.2.1 i hi).2.1 h0

/-- **`PR` across a dispatch** (`RtStep` from the lines `L` the scratches hold to `L'`), memory
changed only in `W`, which misses `PoolReady`'s bytes: the runtime at `σ'` (`RtStep.entry`), the
pool ready now (`PoolNow.dispatch`), the entry's live blocks kept, none empty (`h0`), none a line
(`live0_not_line`). -/
theorem PR.dispatch (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (h0 : ∀ b ∈ σ0.live, 0 < b.2) {d1 d2 : MachineData} (hk0 : Kept m0.dmem d1.dmem)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d1) {σ : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (hlive : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) {L : Nat → BitVec 64 × Nat}
    (hpr : PoolReady σ T pool wp cell { sc with lines := L } d1.dmem) (hLi : LinesIn σ0 m0 T sc (freedB a) L)
    (hk : Kept d1.dmem d2.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d1.dmem d2.dmem W)
    (hW : ∀ q, W q → ¬PoolFoot T pool wp cell sc q) {σ' : RtState} {L' : Nat → BitVec 64 × Nat}
    (hstep : RtStep rt T sc.tbs sc.off σ L σ' L' d1 d2) (hb : Base m0 g' d2) (hg : ∀ j, PRG j → g' j = g j)
    (hX : X' σ' g' d2) : PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d2 :=
  h.at hb hg (RtStep.entry hrt hLi hk0 hstep).1
    (fun b hb h1 h2 => hstep.2.2.2.1 b (hlive b hb h1 h2) fun _ hi => live0_not_line hpre hb h1 h2 (h0 b hb) hLi hi)
    (PoolNow.dispatch hrt hk0 hpr hLi hk hs hW hstep) hX

/-- **A dispatch between two `Plain` cuts**, `PR` carried (`rl_callGS` with the runtime's step
`RtStep`): the leaf writes only the stack and `IN_TASK`'s byte before the call; given the runtime at
`σ` and the scratches' lines `L` at the call (`PoolReady`, `LinesIn`), the callee's contract
(`SpecOrStop`, a stop of the run its other end) and, after it, the runtime at `σ'` with lines `L'` (`RtStep`), memory changed only in
the callee's stack, memory the runtime may change (`RtMem`) and `W` (memory a call may change along
the dispatch, none of `PoolReady`'s bytes), the direction flag clear and the part's facts `X'`. The
entry's live blocks are none empty (`h0`). -/
theorem rl_dispatchS (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (h0 : ∀ b ∈ σ0.live, 0 < b.2)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {A B : Cut2} (hAp : Plain A) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9)
    (hBp : Plain B) {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [] [] A B p Sy lim [] [] = true) (hp : 26 ≤ p) (hkeys : KeepsBase σs = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hlim : ∀ q ∈ lim, StackLim q = true ∨ q = (24, 0, 1))
    (hcall : ∀ σ L, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data →
      PoolReady σ T pool wp cell { sc with lines := L } st1.data.dmem → LinesIn σ0 m0 T sc (freedB a) L →
      CellsKept T sc st.data.dmem st1.data.dmem → X σ g st.data →
      ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
        SpecOrStop (Kraken.Labels.label! l) Pc Qc ∧ Pc st1.data ∧ ∀ st2 : MachineState, Qc st1.data st2.data →
        ∃ (σ' : RtState) (L' : Nat → BitVec 64 × Nat) (W : BitVec 64 → Prop),
          RtStep rt T sc.tbs sc.off σ L σ' L' st1.data st2.data ∧ Saved st1.data st2.data ∧
          SameOutside st1.data.dmem st2.data.dmem
            (fun p => scratch st1.data Sr p ∨ RtMem σ T L st1.data.dmem p ∨ W p) ∧
          (∀ x, W x → (RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) ∧ ¬PoolFoot T pool wp cell sc x) ∧
          st2.data.df = false ∧ X' σ' (gC σs [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gC σs [] [] (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hb := hA.p.1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAp.std hm hrsp
  have h41 : g 41 = sc.tbs 0 + dtpoff := hA.p.2.inTask.2
  have hlim' : ∀ q ∈ lim ++ [], StackLim q = true ∨ q = (24, 0, 1) := by
    rw [List.append_nil]
    exact hlim
  /- the leaf's ranges: the entry's stack or `IN_TASK`'s byte, off the pool -/
  have hR : ∀ x, InLim (A.envAt k g st.data) lim x → scratchRet m0 S x ∨ x = sc.tbs 0 + dtpoff :=
    fun x ⟨q, hq, hx⟩ => (hlim q hq).elim
      (fun h => .inl (E.stackLim_scratch hpre hS hAp.std hA.fixed hb (lim := [q])
        (fun q' hq' => by rw [List.mem_singleton.mp hq']; exact h) ⟨q, List.mem_singleton_self _, hx⟩))
      (fun h => .inr (by subst h; rw [hAp.task_eq ⟨_, List.mem_singleton_self _, hx⟩]; exact h41))
  have hnp : ∀ x, InLim (A.envAt k g st.data) lim x → ¬PoolFoot T pool wp cell sc x :=
    fun x hx hf => (hR x hx).elim (fun hs => PoolFoot.not_stack hpre hs hf) fun ht => (task_off hpre).2.1 (ht ▸ hf)
  /- `PR` at the call, the part's facts as at the cut -/
  have hPR1 : PR rt σ0 m0 T pool wp cell dtpoff sc a (fun σ _ _ => X σ g st.data) g st1.data :=
    PR.stackT hpre hA.p.2 (hb.next (fun _ _ => rfl) (hm.df.trans hb.df)) (fun _ _ => rfl) hk1
      (hm.sameOutside_within hA.wf (E.writes_of_call hok)) hR (fun _ _ hx => hx)
  obtain ⟨σ, hrt, hlive, ⟨L, hpr, hLi⟩, hx⟩ := hPR1.rt
  have hc1 : CellsKept T sc st.data.dmem st1.data.dmem := CellsKept.of_pool fun x hf =>
    hm.sameOutside_within hA.wf (E.writes_of_call hok) x fun hx => hnp x hx hf
  obtain ⟨Pc, Qc, hspec, hPc, hQ⟩ := hcall σ L hrt hpr hLi hc1 hx
  /- `IN_TASK`'s byte is dirty at `B` too, ghost 41 kept -/
  have htask : ∀ x, InLim (A.envAt k g st.data) [(24, 0, 1)] x → ∀ st2 : MachineState,
      InLim (B.envAt k (gC σs [] [] (A.envAt k g st.data) st2.data) st2.data) B.dirty x := by
    intro x hx st2
    obtain ⟨q, hq, b, sz, hb', h1, h2⟩ := hx
    simp only [List.mem_singleton] at hq
    subst hq
    have eA : (A.envAt k g st.data).regions[24]? = some (g 41, 1) := by
      show (A.regions g)[24]? = _
      rw [Cut.regions_get, hAp.rs, rs_24]; rfl
    refine ⟨(24, 0, 1), by rw [hBp.dirty]; simp, b, sz, ?_, h1, h2⟩
    rw [eA] at hb'
    show (B.regions _)[24]? = _
    rw [Cut.regions_get, hBp.rs, rs_24, ← hb']
    show some (gC σs [] [] (A.envAt k g st.data) st2.data 41, 1) = _
    rw [gC_keep (hkeep 41 (by simp [PRG])) (by decide)]
  refine pcallS hpre hS hAp.std hBp.std hA hm hpc (Stp := AtStop) hspec hPc hok hkeys (by decide) (fun q hq => ?_)
    (Rc := RtFootG σ0 T sc (freedB a) m0 σ Sr st1.data) fun st2 hq2 => ?_
  · rw [hAp.dirty] at hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.tail_cons, List.mem_singleton] at hq
      subst hq
      exact .inr fun x hx st2 => .inl (htask x hx st2)
    · rcases hlim' q hq with h | rfl
      · exact .inl h
      · exact .inr fun x hx st2 => .inl (htask x hx st2)
  obtain ⟨σ', L', W, hstep, hsv, hso, hW, hdf, hX'⟩ := hQ st2 hq2
  have hpost := RtStep.rtPost hstep hsv hso
  /- the bytes the dispatch gives the runtime: the old lines and `W` -/
  have hE : ∀ x, ((∃ i < T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 x) ∨ W x) →
      RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := by
    rintro x (hx | hx)
    · exact RtMem.entry hrt hLi hk01 (.inr (.inr hx))
    · exact (hW x hx).1
  have hgs : ∀ j, PRG j → gC σs [] [] (A.envAt k g st.data) st2.data j = g j :=
    fun j hj => gC_keep (hkeep j hj) rfl
  refine ⟨(rt_callEffM hpre hSr hA hm hr (List.Subset.refl _) hrt hpost (clim := [])
      (fun x hx => .inr (hE x hx)) (fun x hx _ => hE x hx)
      (Plain.rtApart hpre hS hSr hAp hAb hA h41 hr hk1 hrt)).1,
    fresh2_none (by rw [hBp.length]; exact hp), hBp.alias _ _,
    fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq List.not_mem_nil, hdf, ?_⟩
  have hlo := hb.loc
  refine PR.dispatch hpre h0 hk01 hPR1 hrt hlive hpr hLi hsv.2 hso (fun q hq hf => ?_) hstep
    (hb.next (fun j hj => gC_base hkeys (by decide) hj) hdf) hgs hX'
  rcases hq with hq | (hq | hq | hq) | hq
  · exact foot_not_pool hpre hSr hlo hr hrt hpr hf (.inr (.inl hq))
  · exact foot_not_pool hpre hSr hlo hr hrt hpr hf (.inl hq)
  · exact foot_not_pool hpre hSr hlo hr hrt hpr hf (.inr (.inr hq))
  · exact R.heap_not_pool hpre (hE q (.inl hq)) hf
  · exact (hW q hq).2 hf

end

end

end ProverAsm.Bus.X64.Products.RL
