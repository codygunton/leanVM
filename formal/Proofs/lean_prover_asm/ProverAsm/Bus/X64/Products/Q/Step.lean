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

/-- `PQ` with a ghost it does not read (`PQG`, `BaseG`) set. -/
theorem PQ.set (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (h : PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) {j : Nat} (hjP : ¬PQG j)
    (hjB : ¬BaseG j) {x : BitVec 64} (hX : ∀ σr, X σr g d → X σr (setG g j x) d) :
    PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X (setG g j x) d :=
  have hne : ∀ i, (PQG i ∨ BaseG i) → setG g j x i = g i := fun i hi =>
    setG_ne fun e => by subst e; exact hi.elim hjP hjB
  h.stack hpre (h.base.next (fun i hi => hne i (.inr hi)) h.base.df) (fun i hi => hne i (.inl hi))
    (W := fun _ => False) (fun _ _ => rfl) (fun _ h => h) (fun _ h => h.elim) fun σr _ hx => hX σr hx

/-- **A ghost set at a cut of `Q`** (`At2.update`): the value a division at a leaf of the cut's walk
computes (ghosts `691` to `694`), set before the walk so that `step_div` can give it RAX and RDX. -/
theorem q_update (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {A : Cut2}
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
    {j : Nat} (hj : 18 ≤ j) (hrs : ∀ p ∈ A.rs, p.1 ≠ j) (hS : stFree (some j) A.S = true) (hjP : ¬PQG j)
    (hjB : ¬BaseG j) {x : BitVec 64} (hX : ∀ σr, X σr g st.data → X σr (setG g j x) st.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) (setG g j x) st :=
  hA.update hj hrs hS (fun _ => Iff.rfl)
    ⟨hA.p.1.next (fun i hi => setG_ne fun e => by subst e; exact hjB hi) hA.p.1.df, hA.p.2.set hpre hjP hjB hX⟩

/-- **A leaf at the next cut** whose writes are the stack's (`lim`, `StackLim`), `A`'s own dirty
ranges the stack's or `B`'s: `PQ` at `B` under `σ`, its ghosts `PQG` kept, `X'` from `X`. -/
theorem q_edge (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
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
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hw : writesWithin Sy lim = true := E.writes_of_edge hok
  have hso := hm.sameOutside_within hA.wf hw
  have hR : ∀ x, InLim (A.envAt k g st.data) lim x → scratchRet m0 S x :=
    fun x h => E.stackLim_scratch hpre hS hAs hA.fixed hb hlimS h
  have hb' : Base m0 (gOf σ (A.envAt k g st.data)) st'.data :=
    Base.next (fun j hj => gOf_base hkeys hj) hb (hm.df.trans hb.df)
  refine pstep hpre hS hAs hBs hA hm hpc hok hkeys (fun q hq => ?_) hfr hal hbd
    (hA.p.2.stack hpre hb' hg hso (hm.kept_ro hA.wf) hR hX)
  rcases List.mem_append.mp hq with hq | hq
  · exact hAd q hq
  · exact .inl (hlimS q hq)

/-- **A call of the runtime** from a cut of `Q` (`l`, its contract at the runtime's state `σ`, which
may stop at `Stp`, as `SpecOrStop`), entered from the local area's base, the leaf's writes the stack's (`lim`): the call's
precondition from the runtime at `σ` along the dispatches (`hPc`); after it (`hQc`) the runtime at
`σ'` (`RtPost`) keeping the live blocks, the bytes `G` it is given in the leaf's call ranges `clim`,
which are the stack's (`hclimS`), none of them the runtime's after it, the blocks it hands out off
the stack, `B`'s new regions, aliases and bounds and `X'`. `A`'s regions from 25 on are off the
call's footprint and the stack (`hown`); its own dirty ranges and the leaf's and the callee's ranges
as `pcall` has them (`hlim`); the ghosts `PQG` kept (`hg`). -/
theorem q_rtcallS (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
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
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  have hb := hA.p.1
  let env := A.envAt k g st.data
  /- the leaf: writes to the stack only -/
  have hw : writesWithin Sy lim = true := E.writes_of_call hok
  have hso := hm.sameOutside_within hA.wf hw
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env lim x → scratchRet m0 S x :=
    fun x h => E.stackLim_scratch hpre hS hAs hA.fixed hb hlimS h
  have hb1 : Base m0 g st1.data := Base.next (fun _ _ => rfl) hb (hm.df.trans hb.df)
  have hq1 := hA.p.2.stack hpre hb1 (fun _ _ => rfl) hso hk1 hR fun σr _ h => hXl σr h
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  obtain ⟨σr, hσ⟩ := hq1.rt
  obtain ⟨hrt, -, hlo, -, -, -, -, hx1⟩ := id hσ
  refine pcallS hpre hS hAs hBs hA hm hpc (hspec σr) (hPc σr hrt hx1) hok hkeys hres hlim
    (Rc := fun x => RtFoot σr Sr st1.data x ∨ False) fun st2 hq => ?_
  obtain ⟨σ', G, hpost, hkl, hGc, hGo, hnl, hdf2, hfr, hal, hbd, hX'⟩ := hQc σr hrt hx1 st2 hq
  have hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      ∀ i < n, ¬(RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∨ False) := fun r b n hbr i hi h =>
    BL.rt_apart hpre hS hSr hAs hAborn hAt hA hA.p.2.task hk1 hr hrt (hown σr hrt) r b n hbr i hi
      (h.resolve_right id)
  obtain ⟨hce, hrt2⟩ := rt_callEffE (B := B) (p := p) (g' := gC σ res resM env st2.data) hpre hSr hA hm hr
    (List.Subset.refl _) hrt hpost (E := fun _ => False) (fun _ h => h.elim) (fun x h => .inl (hGc x h))
    (fun x h ho => (hGo x h ho).elim) hap
  have hGs : ∀ x, G x → scratchRet m0 S x := fun x h => hclimS x (hGc x h)
  refine ⟨hce, hfr, hal, hbd, hdf2, ?_⟩
  exact hq1.rtCall hpre hSr hr (Base.next (fun j hj => gC_base hkeys hres hj) hb hdf2) (hg st2) hσ
    ⟨σ', hpost, hkl, fun x h ⟨c, hc, hxc⟩ => by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hxc
      exact hlo c hc i hi (hGs _ h), hnl, hrt2, hX' hrt2⟩
    (fun x h hx => regionsRc_not_stack hpre hx (hGs x h)) (fun x h hf => PoolFoot.not_stack hpre (hGs x h) hf)

/-- **A call of the runtime** whose contract is a `Spec` (`q_rtcallS`, nothing to stop at). -/
theorem q_rtcall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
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
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 :=
  (q_rtcallS hpre hS hSr hAs hBs hAborn hAt hA hm hrsp hpc (Stp := fun _ => False)
    (fun σr m h => (hspec σr m h).mono fun _ h => .inl h) hok hkeys hres hlimS hlim hclimS hown hXl hPc hg
    hQc).mono fun _ h => h.resolve_right id

end

end

end ProverAsm.Bus.X64.Products.Q
