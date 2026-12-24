module

public import ProverAsm.Bus.X64.Products.Q.Inv
public import ProverAsm.Bus.X64.Products.BL.Step
public import Elf.X64.Sym.Cfg.Div

/-!
# `gkr::prove_products_with`: `Q`'s steps

Each step takes a cut of `Q` carrying `PQ` to the next, its callee's contract a hypothesis:

- `q_update`: a ghost `PQ` does not read set at a cut (`At2.update`, `PQ.set`): the quotient and the
  remainder of a division at a leaf of the cut's walk (ghosts `691` to `694`), which `step_div` then
  gives RAX and RDX;
- `q_edge`: a leaf at the next cut whose writes are the stack's (`pstep`, `PQ.stack`);
- `q_rtcall`: a call of the runtime (`posix_memalign`, `malloc`, a `RawVec`'s growth, `coarsen`'s and
  `eq_table`'s allocations) entered from the local area's base, the leaf's writes the stack's, the
  bytes the callee is given (`G`) in the leaf's call ranges in the stack and not the runtime's after
  it; the call's effect by `rt_callEffE`, `PQ` after it by `PQ.rtCall`;
- `handed_off`: a block a runtime call hands out holds no byte of the entry's stack, so it keeps
  `LiveOff`.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A block a runtime call hands out is off the entry's stack** (`Handed`, the caller giving
nothing), the call entered at `d1` with the runtime at `σ` along the dispatches and memory kept
mapped since the entry: each byte was the runtime's (memory a call may change, or a block it may
free) or not data memory. -/
theorem handed_off (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ σ' : RtState}
    {d1 d2 : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) (hk : Kept m0.dmem d1.dmem)
    {Sr : Nat} {q : BitVec 64} {n : Nat} (h : Handed Sr σ σ' (fun _ => False) d1 d2 q n) :
    ∀ i < n, ¬scratchRet m0 S (q + BitVec.ofNat 64 i) := fun i hi => by
  rcases (h.2.2 i hi).1 with ho | hn | hf
  · exact rtMemT_not_stack hpre (hrt.2.2 _ ho)
  · refine new_not_stack hpre (.inr ?_)
    unfold Unm
    cases h0 : m0.dmem.get? (q + BitVec.ofNat 64 i)
    · rfl
    · have := hk _ (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
  · exact hf.elim

/-- `PQP` with a ghost it does not read (`PQG`, `BaseG`) set. -/
theorem PQP.set (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {Pl : RtState → DataMem → Prop} (hPS : PlStack m0 S Pl)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (h : PQP Pl rt S σ0 m0 T dtpoff sc a kr sp bytes held X g d) {j : Nat} (hjP : ¬PQG j)
    (hjB : ¬BaseG j) {x : BitVec 64} (hX : ∀ σr, X σr g d → X σr (setG g j x) d) :
    PQP Pl rt S σ0 m0 T dtpoff sc a kr sp bytes held X (setG g j x) d :=
  have hne : ∀ i, (PQG i ∨ BaseG i) → setG g j x i = g i := fun i hi =>
    setG_ne fun e => by subst e; exact hi.elim hjP hjB
  PQP.stack hpre hPS h (h.base.next (fun i hi => hne i (.inr hi)) h.base.df) (fun i hi => hne i (.inl hi))
    (W := fun _ => False) (fun _ _ => rfl) (fun _ h => h) (fun _ h => h.elim) fun σr _ hx => hX σr hx

/-- **A `Pool` byte is off the heap but for being the pool's** (`BL.OffHeap` but its `PoolFoot`
clause): `SharedApart` keeps it from the runtime, its GOT slots, the arguments, the round constants
and the scratches; it is data memory (`PoolAt`). -/
theorem pool_off (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRange pool poolBytes x) :
    ¬(RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) ∧
      ¬InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ x := by
  have hd := (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 x (.inl (.inl hx)))
  refine ⟨fun h => R.heap_not_pool hpre h (.inl hx), fun ⟨r, hr, hxr⟩ => hd.2.2.2 ⟨r, ?_, hxr⟩,
    fun l hl i hi e => hd.2.2.1 l hl i hi (by rw [e]; unfold InRange; simp)⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr))))
  · obtain rfl := List.mem_singleton.mp hr
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))

/-- **`PQP` across writes to the stack, off the heap (`BL.OffHeap`: `IN_TASK`'s byte, the wake
loop's parker words) and to the `Pool`** (a publication's, the join's), under ghosts `g'` that keep
`PQ`'s: the pool after them (`hPl`: `PoolMid.write`) and `X` given. -/
theorem PQP.frameT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {Pl Pl' : RtState → DataMem → Prop} {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8}
    {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PQP Pl rt S σ0 m0 T dtpoff sc a kr sp bytes held X g d)
    (hb : Base m0 g' d') (hg : ∀ j, PQG j → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ BL.OffHeap σ0 m0 T pool wp cell sc a x ∨ InRange pool poolBytes x)
    (hPl : ∀ σ, Pl σ d.dmem → Pl' σ d'.dmem)
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' → X σ g d → X' σ g' d') :
    PQP Pl' rt S σ0 m0 T dtpoff sc a kr sp bytes held X' g' d' := by
  have hsa := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  /- an argument's byte or a round constant's is not written -/
  have hA : ∀ y, InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) y → ¬W y :=
    fun y hy hw => by
      rcases hR y hw with h | h | h
      · exact regionsRc_not_stack hpre hy h
      · exact h.2.2.1 hy
      · exact (pool_off hpre h).2.1 hy
  have hpsR : ∀ y, InRange (reg m0 .rdx) 288 y → InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr,
      TranscriptTier.rcSize)]) y := fun y hy => ⟨_, List.mem_append_left _ R.ps_mem, hy⟩
  refine h.frameH hb hg hs hk (fun y hy hw => ?_) (fun l hl i hi hw => ?_) (fun i hi o _ ho hw => ?_)
    (fun i hi => hA _ (hpsR _ (inRange_add_self (by omega)))) h.rest (fun σ hps => ?_) hPl hX
  · rcases hR y hw with h | h | h
    · exact rtMemT_not_stack hpre hy h
    · exact h.not_heap hy
    · exact (pool_off hpre h).1 hy
  · rcases hR _ hw with h | h | h
    · exact (pre_rt hpre).2.2.2.2.2 l hl i hi h
    · exact h.2.2.2.2.2 l hl i hi rfl
    · exact (pool_off hpre h).2.2 l hl i hi rfl
  · have hc : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes
        (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) :=
      inRange_add_self (Nat.lt_of_lt_of_le ho (by decide))
    rcases hR _ hw with h | h | h
    · exact PoolFoot.not_stack hpre h (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))
    · exact h.2.2.2.2.1 (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))
    · exact (hsa.2.2.2 _ (.inl (.inl h))).2.2.2
        ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩), hc⟩
  · obtain ⟨-, ⟨hfs, -⟩, -⟩ := id hps
    refine R.PsAt.frameT hpre hps hs hk (fun x hw => ?_) (ProverAsm.Transcript.X64Tier.FsAt.keep hfs hs
      fun i hi => hA _ (hpsR _ (inRange_add_self (Nat.lt_of_lt_of_le hi (by show 240 ≤ 288; decide)))))
    rcases hR x hw with h | h | h
    · exact .inl h
    · exact .inr (.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    · have ho := (pool_off hpre h).1
      refine .inr (.inr ⟨fun h' => ho (.inl (.inl h')), fun h' => ho (.inl (.inr (.inl h'))), (pool_off hpre h).2.1,
        fun ⟨r, hr, hxr⟩ => ?_⟩)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      exact ho (.inl (.inr (.inr ⟨j, List.mem_range.mp hj, hxr⟩)))

/-- **A ghost set at a cut of `Q`** (`At2.update`): the value a division at a leaf of the cut's walk
computes (ghosts `691` to `694`), set before the walk so that `step_div` can give it RAX and RDX. -/
theorem q_update (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {A : Cut2}
    {Pl : RtState → DataMem → Prop} (hPS : PlStack m0 S Pl) {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQP Pl rt S σ0 m0 T dtpoff sc a kr sp bytes held X g d) g st)
    {j : Nat} (hj : 18 ≤ j) (hrs : ∀ p ∈ A.rs, p.1 ≠ j) (hS : stFree (some j) A.S = true) (hjP : ¬PQG j)
    (hjB : ¬BaseG j) {x : BitVec 64} (hX : ∀ σr, X σr g st.data → X σr (setG g j x) st.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQP Pl rt S σ0 m0 T dtpoff sc a kr sp bytes held X g d) (setG g j x) st :=
  hA.update hj hrs hS (fun _ => Iff.rfl)
    ⟨hA.p.1.next (fun i hi => setG_ne fun e => by subst e; exact hjB hi) hA.p.1.df, hA.p.2.set hpre hPS hjP hjB hX⟩

/-- **A leaf at the next cut** whose writes are the stack's (`lim`, `StackLim`), `A`'s own dirty
ranges the stack's or `B`'s: `PQ` at `B` under `σ`, its ghosts `PQG` kept, `X'` from `X`. -/
theorem q_edge (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Pl : RtState → DataMem → Prop} (hPS : PlStack m0 S Pl) {A B : Cut2} (hAs : Std A) (hBs : Std B) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQP Pl rt S σ0 m0 T dtpoff sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hkeys : KeepsBase σ = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hAd : ∀ q ∈ A.dirty.tail, StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨ Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hg : ∀ j, PQG j → gOf σ (A.envAt k g st.data) j = g j)
    (hX : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st'.data → X σr g st.data →
      X' σr (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQP Pl rt S σ0 m0 T dtpoff sc a kr sp bytes held X' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hw : writesWithin Sy lim = true := E.writes_of_edge hok
  have hso := hm.sameOutside_within hA.wf hw
  have hR : ∀ x, InLim (A.envAt k g st.data) lim x → scratchRet m0 S x :=
    fun x h => E.stackLim_scratch hpre hS hAs hA.fixed hb hlimS h
  have hb' : Base m0 (gOf σ (A.envAt k g st.data)) st'.data :=
    Base.next (fun j hj => gOf_base hkeys hj) hb (hm.df.trans hb.df)
  refine pstep hpre hS hAs hBs hA hm hpc hok hkeys (fun q hq => ?_) hfr hal hbd
    (PQP.stack hpre hPS hA.p.2 hb' hg hso (hm.kept_ro hA.wf) hR hX)
  rcases List.mem_append.mp hq with hq | hq
  · exact hAd q hq
  · exact .inl (hlimS q hq)

omit [Host] in
/-- A byte of the `Pool` is memory a dispatch may write (`Hp`'s `PoolMem`). -/
theorem hp_pool {g : Nat → BitVec 64} {x : BitVec 64} (h : InRange pool poolBytes x) :
    Hp S σ0 T pool wp sc a m0 g x :=
  .inl (.inr (.inr (.inr (.inl (.inl h)))))

/-- **A leaf at the next cut writing the heap**: `q_edge` whose leaf's writes (`lim`) are the stack's,
off the heap (`BL.OffHeap`: `IN_TASK`'s byte, the wake loop's parker words) or the `Pool`'s
(`hW`), each a range of `B`'s dirty ones or memory a dispatch may write (`hlim`); the pool after them
(`hPl`: `PoolMid.write`, `PoolMid.join`) given; `PQP.frameT`. -/
theorem q_edgeW (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Pl Pl' : RtState → DataMem → Prop} {A B : Cut2} (hAs : Std A) (hBs : Std B)
    {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQP Pl rt S σ0 m0 T dtpoff sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hkeys : KeepsBase σ = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ lim, StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨ Hp S σ0 T pool wp sc a m0 g x)
    (hW : ∀ x, InLim (A.envAt k g st.data) lim x →
      scratchRet m0 S x ∨ BL.OffHeap σ0 m0 T pool wp cell sc a x ∨ InRange pool poolBytes x)
    (hPl : ∀ σr, Pl σr st.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) → Pl' σr st'.data.dmem)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hg : ∀ j, PQG j → gOf σ (A.envAt k g st.data) j = g j)
    (hX : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st'.data → X σr g st.data →
      X' σr (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQP Pl' rt S σ0 m0 T dtpoff sc a kr sp bytes held X' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  have hb' : Base m0 (gOf σ (A.envAt k g st.data)) st'.data :=
    Base.next (fun j hj => gOf_base hkeys hj) hb (hm.df.trans hb.df)
  exact pstep hpre hS hAs hBs hA hm hpc hok hkeys hlim hfr hal hbd
    (PQP.frameT hpre hA.p.2 hb' hg hso (hm.kept_ro hA.wf) hW (fun σr h => hPl σr h hso) hX)

/-- **At a cut of `Q` between two dispatches, the workers' array as at the entry**: `PQP` with the pool
ready now and the array kept (`BL.PoolNowA`, `QPl` at phase `0`). -/
abbrev PQA [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (k : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge) (X : RtState → (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PQP (BL.PoolNowA σ0 m0 T pool wp cell sc a) rt S σ0 m0 T dtpoff sc a k sp bytes held X g d

/-- **A call of the runtime** from a cut of `Q` (`l`, its contract at the runtime's state `σ`, which
may stop at `Stp`, as `SpecOrStop`), entered from the local area's base, the leaf's writes the stack's (`lim`): the call's
precondition from the runtime at `σ` along the dispatches (`hPc`); after it (`hQc`) the runtime at
`σ'` (`RtPost`) keeping the live blocks, the bytes `G` it is given in the leaf's call ranges `clim`,
which are the stack's (`hclimS`), none of them the runtime's after it, the blocks it hands out off
the stack, `B`'s new regions, aliases and bounds and `X'`. `A`'s regions from 25 on are off the
call's footprint and the stack (`hown`); its own dirty ranges and the leaf's and the callee's ranges
as `pcall` has them (`hlim`); the ghosts `PQG` kept (`hg`). The pool ready with the workers' array as
at the entry (`BL.PoolNowA`) before and after: the leaf writes the stack, the call the runtime's
bytes, its stack and `G` (`RtPost`), none of the array's (`foot_not_pool`). -/
theorem q_rtcallS (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    {Stp : MachineState → Prop}
    (hspec : ∀ σr m, Pc σr m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc σr m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    (hclimS : ∀ x, InLim (A.envAt k g st.data) clim x → scratchRet m0 S x)
    (hown : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hXl : ∀ σr, X σr g st.data → X σr g st1.data)
    (hPc : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → X σr g st1.data → Pc σr st1.data)
    (hg : ∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j)
    (hQc : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → X σr g st1.data →
      ∀ st2 : MachineState, Qc σr st1.data st2.data → ∃ σ' G, RtPost rt Sr σr σ' G st1.data st2.data ∧
        KeepsLive σr σ' ∧ (∀ x, G x → InLim (A.envAt k g st.data) clim x) ∧ (∀ x, G x → ¬σ'.own x) ∧
        (∀ b ∈ σ'.live, b ∈ σr.live ∨ ∀ i < b.2, ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) ∧
        st2.data.df = false ∧
        Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
        (∀ q ∈ B.aliases.tail,
          q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        (∀ q ∈ B.bounds.drop 17,
          (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
        (RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data →
          X' σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  have hak0 : BL.ArrKept m0 wp T st.data.dmem := let ⟨_, hσ0⟩ := hA.p.2.rt; hσ0.2.2.2.1.2
  have hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st :=
    { hA with p := ⟨hA.p.1, hA.p.2.pl fun _ _ h => h.1⟩ }
  have hb := hA.p.1
  let env := A.envAt k g st.data
  /- the leaf: writes to the stack only -/
  have hw : writesWithin Sy lim = true := E.writes_of_call hok
  have hso := hm.sameOutside_within hA.wf hw
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env lim x → scratchRet m0 S x :=
    fun x h => E.stackLim_scratch hpre hS hAs hA.fixed hb hlimS h
  have hak1 : BL.ArrKept m0 wp T st1.data.dmem :=
    BL.ArrKept.keep (pool := pool) (cell := cell) (sc := sc) hak0 hso fun _ hq hf =>
      PoolFoot.not_stack hpre (hR _ hq) hf
  have hb1 : Base m0 g st1.data := Base.next (fun _ _ => rfl) hb (hm.df.trans hb.df)
  have hq1 := hA.p.2.stack hpre hb1 (fun _ _ => rfl) hso hk1 hR fun σr _ h => hXl σr h
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  obtain ⟨σr, hσ⟩ := hq1.rt
  obtain ⟨hrt, -, hlo, ⟨L, hpr, -⟩, -, -, -, hx1⟩ := id hσ
  refine pcallS hpre hS hAs hBs hA hm hpc (hspec σr) (hPc σr hrt hx1) hok hkeys hres hlim
    (Rc := fun x => RtFoot σr Sr st1.data x ∨ False) fun st2 hq => ?_
  obtain ⟨σ', G, hpost, hkl, hGc, hGo, hnl, hdf2, hfr, hal, hbd, hX'⟩ := hQc σr hrt hx1 st2 hq
  /- the workers' array kept: the call writes the runtime's bytes, its stack and `G`, which are the
  local area's -/
  have hak2 : BL.ArrKept m0 wp T st2.data.dmem :=
    BL.ArrKept.keep (pool := pool) (cell := cell) (sc := { sc with lines := L }) hak1 hpost.2.2.2.1
      fun q hq hf => by
        rcases hq with h | h | h | h
        · exact foot_not_pool hpre hSr hb1.loc hr hrt hpr hf (.inl h)
        · exact foot_not_pool hpre hSr hb1.loc hr hrt hpr hf (.inr (.inl h))
        · exact PoolFoot.not_stack hpre (hclimS q (hGc q h)) hf
        · exact foot_not_pool hpre hSr hb1.loc hr hrt hpr hf (.inr (.inr h))
  have hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      ∀ i < n, ¬(RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∨ False) := fun r b n hbr i hi h =>
    BL.rt_apart hpre hS hSr hAs hAborn hAt hA hA.p.2.task hk1 hr hrt (hown σr hrt) r b n hbr i hi
      (h.resolve_right id)
  obtain ⟨hce, hrt2⟩ := rt_callEffE (B := B) (p := p) (g' := gC σ res resM env st2.data) hpre hSr hA hm hr
    (List.Subset.refl _) hrt hpost (E := fun _ => False) (fun _ h => h.elim) (fun x h => .inl (hGc x h))
    (fun x h ho => (hGo x h ho).elim) hap
  have hGs : ∀ x, G x → scratchRet m0 S x := fun x h => hclimS x (hGc x h)
  refine ⟨hce, hfr, hal, hbd, hdf2, ?_⟩
  exact (hq1.rtCall hpre hSr hr (Base.next (fun j hj => gC_base hkeys hres hj) hb hdf2) (hg st2) hσ
    ⟨σ', hpost, hkl, fun x h ⟨c, hc, hxc⟩ => by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hxc
      exact hlo c hc i hi (hGs _ h), hnl, hrt2, hX' hrt2⟩
    (fun x h hx => regionsRc_not_stack hpre hx (hGs x h))
    (fun x h hf => PoolFoot.not_stack hpre (hGs x h) hf)).pl fun _ _ h => ⟨h, hak2⟩

/-- **A call of the runtime** whose contract is a `Spec` (`q_rtcallS`, nothing to stop at). -/
theorem q_rtcall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σr, Spec (Kraken.Labels.label! l) (Pc σr) (Qc σr))
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    (hclimS : ∀ x, InLim (A.envAt k g st.data) clim x → scratchRet m0 S x)
    (hown : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hXl : ∀ σr, X σr g st.data → X σr g st1.data)
    (hPc : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → X σr g st1.data → Pc σr st1.data)
    (hg : ∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j)
    (hQc : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → X σr g st1.data →
      ∀ st2 : MachineState, Qc σr st1.data st2.data → ∃ σ' G, RtPost rt Sr σr σ' G st1.data st2.data ∧
        KeepsLive σr σ' ∧ (∀ x, G x → InLim (A.envAt k g st.data) clim x) ∧ (∀ x, G x → ¬σ'.own x) ∧
        (∀ b ∈ σ'.live, b ∈ σr.live ∨ ∀ i < b.2, ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) ∧
        st2.data.df = false ∧
        Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
        (∀ q ∈ B.aliases.tail,
          q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        (∀ q ∈ B.bounds.drop 17,
          (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
        (RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data →
          X' σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 :=
  (q_rtcallS hpre hS hSr hAs hBs hAborn hAt hA hm hrsp hpc (Stp := fun _ => False)
    (fun σr m h => (hspec σr m h).mono fun _ h => .inl h) hok hkeys hres hlimS hlim hclimS hown hXl hPc hg
    hQc).mono fun _ h => h.resolve_right id

/-! ## The blocks `PQ` reads are in the heap -/

/-- **A byte of a block `PQ` reads** (`QRd`) **is in the heap as the entry has it** (`R.Heapy`): a
tree's layers' block or a layer's buffer memory a call may change at the entry or a block it may free
(`R.LayersAt.blk`), a clone's block new since the entry (`CloneOk`), a block of the `ProverState`'s an
argument's or, the proof's handed out since the entry, the runtime's, data memory or freed then. -/
theorem QRd.heapy {Pl : RtState → DataMem → Prop} {bytes : List UInt8} {held : Sponge}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {σ : RtState} {g : Nat → BitVec 64}
    {d : MachineData} (hσ : PQRtP Pl rt S σ0 m0 T sc a bytes held X σ g d) {b : BitVec 64 × Nat}
    (hb : QRd m0 a g d b) {i : Nat} (hi : i < b.2) : R.Heapy σ0 m0 T sc a (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, hcl, hps, hly, -⟩ := hσ
  have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_add_self hi
  rcases hb with ⟨t, hb⟩ | ⟨t, hn, rfl⟩ | ⟨pv, w0, w8, hb⟩
  · obtain ⟨ls, hl, -⟩ := hly t
    rcases (R.LayersAt.blk hl hb hi).1 with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (line_blocks h)))
    · exact .inr (.inr (.inl (freed_regions h)))
  · rcases hcl t with h0 | ⟨-, -, ⟨-, -, hbn⟩, -⟩
    · exact (hn h0.1).elim
    · exact (hbn i hi).1.elim .inl fun h => .inr (.inl h)
  · obtain ⟨pv', hP, hprov, -⟩ := hps
    have hc : pv.cap = pv'.cap := BitVec.eq_of_toNat_eq (w0.2.symm.trans hP.2.1.1.1.2)
    have hp : pv.ptr = pv'.ptr := BitVec.eq_of_toNat_eq (w8.2.symm.trans hP.2.1.1.2.1.2)
    obtain ⟨c, p⟩ := pv
    obtain ⟨c', p'⟩ := pv'
    obtain rfl : c = c' := hc
    obtain rfl : p = p' := hp
    have hent : b ∈ a.ps.heap.blocks → R.Heapy σ0 m0 T sc a (b.1 + BitVec.ofNat 64 i) := fun hb =>
      .inr (.inr (.inl ⟨b, by
        simp only [ProductsArgs.regions, List.mem_append]
        exact .inl (.inr (List.mem_cons_of_mem _ hb)), hin⟩))
    simp only [TranscriptTier.PsHeap.blocks, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · rcases hprov with he | hh
      · exact hent (by
          simp only [TranscriptTier.PsHeap.blocks, List.mem_append]
          exact .inl (.inl (by rw [show a.ps.heap.proof.block 1 = _ from he.symm]; exact hb)))
      · rcases ((hh b hb).2.2 i hi).1 with h | h | ⟨r, hr, hy⟩
        · exact .inl h
        · exact .inr (.inl h)
        · rcases List.mem_append.mp hr with hr | hr
          · exact .inr (.inr (.inl (freed_regions ⟨r, hr, hy⟩)))
          · exact .inr (.inr (.inr ⟨r, hr, hy⟩))
    · exact hent (by simp only [TranscriptTier.PsHeap.blocks, List.mem_append]; exact .inl (.inr hb))
    · exact hent (by simp only [TranscriptTier.PsHeap.blocks, List.mem_append]; exact .inr hb)

/-- **A byte of the pool's memory at the entry** (`PoolMem`) **is not in the heap** (`R.Heapy`):
`SharedApart` keeps it from the runtime, the arguments and the scratches' lines; it is data memory
(`PoolAt`). -/
theorem poolMem_not_heapy (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : PoolMem pool wp T m0.dmem x) : ¬R.Heapy σ0 m0 T sc a x := by
  obtain ⟨-, hno, -, hr⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 x (.inl hx)
  rintro (h | h | ⟨r, hr', hxr⟩ | h)
  · exact hno h
  · have hs := hpre.2.2.2.1.2.1.2.2.2.2.2.2.2.2.2.2.2.1 x hx
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hs
    cases hs
  · exact hr ⟨r, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr')))), hxr⟩
  · obtain ⟨r, hr', hxr⟩ := blocks_regions h
    exact hr ⟨r, List.mem_append_left _ hr', hxr⟩

/-- **The blocks `PQ` reads** (`QRd`) **miss `IN_TASK`'s byte and the pool's memory at the entry**:
their bytes are in the heap (`QRd.heapy`), those not (`R.task_not_heapy`, `poolMem_not_heapy`). -/
theorem qrd_apart (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {Pl : RtState → DataMem → Prop} {bytes : List UInt8} {held : Sponge}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {σ : RtState} {g : Nat → BitVec 64}
    {d : MachineData} (hσ : PQRtP Pl rt S σ0 m0 T sc a bytes held X σ g d)
    (hgt : g taskG = sc.tbs 0 + dtpoff) {b : BitVec 64 × Nat} (hb : QRd m0 a g d b) {x : BitVec 64}
    (hx : InRange (g taskG) 1 x ∨ PoolMem pool wp T m0.dmem x) : ¬InRange b.1 b.2 x := fun hin => by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
  have hh := QRd.heapy hσ hb hi
  rcases hx with hx | hx
  · obtain ⟨j, hj, e⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    obtain rfl : j = 0 := by omega
    have e' : b.1 + BitVec.ofNat 64 i = sc.tbs 0 + dtpoff := by rw [e, ← hgt]; simp
    rw [e'] at hh
    exact R.task_not_heapy hpre hh
  · exact poolMem_not_heapy hpre hx hh

end

end

end ProverAsm.Bus.X64.Products.Q
