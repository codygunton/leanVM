module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.BL.Inline

/-!
# `gkr::prove_products_with`: `Q`'s calls of `eq_table`

`q_eqTableS`: `eq_table(out, r)` from a cut of `Q`, its contract (`EqTableSpec`) on the dispatch's
parameters `Xd` that `ProductsPre` fixes (the pool, the workers' array, `WORKER_ID`'s cell, the
scratches, `IN_TASK` at ghost `taskG`), the bytes the dispatch may write `D` exactly `Disp.W`. Its
`Frame` is a dispatch (`RtStep`) from the scratches' lines `L` that `PQ`'s pool holds: the runtime at
the `Frame`'s `σ'` (`RtAt`), the scratches holding the new lines `L'` (`DispAt`), each new line memory
the runtime could change (`D`'s pool bytes and `IN_TASK` are none of a line's, `DispAt.linesApart`,
the array kept), every block newly live `buf`'s or a new line. Its writes besides the runtime's
memory are `out`, and with two threads the `Pool` and the started workers' parker words (`W`; the
workers' array is kept; `IN_TASK`'s byte is clear before and after, `DispAt`'s `PubPre`, so kept):
`out` and the `Pool` in the leaf's call ranges (`hclimW`), the parker words outer memory
(`ParkerW`, the array as at the entry, `ArrKept`), the old
lines memory a call may change (`RtMem.entry`). The call's effect by `rt_callEffO`, `PQ` after it by
`PQP.dispatch`, the pool ready after it from `DispAt` (with one thread, `PoolAt` kept), the workers'
array as at the entry after it (the dispatch keeps it, `ArrKept`).

`q_eqTableQ`: the call's leaf of a walk of `Q` from `QAt` at a cut between two dispatches to `QR`:
`q_eqTableS`, its `hout` and `hclimW` by `eqTable_ranges`, its `hak` by `arrKept_call`, its `hlim`
from a decided check of the leaf's and the cut's ranges (the stack's, `IN_TASK`'s byte, the `Pool`).

Named hypotheses beyond `EqTabPost`: no live block empty at the call (`hlv0`, `LiveMapped`'s
`0 < b.2`; the contract keeps the live blocks of at least one byte), and no block newly live but
`buf`'s and the new lines (`hlv`: `NewLiveIn σ σ' T L L'
[(buf, 24 · 2^n)]`'s body, `prover-fv/b-filltablive`).
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.EqTab (EqTableSpec EqTabPre EqTabPost)
open ProverX64V3Clmul.Mle.FillTab (DispAt)
open ProverX64V3Clmul.KeccakGkr (Frame)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A byte of the pool's memory at the entry** (`PoolMem`) is off the stack, the arguments, the
round constants and the workers' `SCRATCH` cells (`SharedApart`). -/
theorem poolMem_off (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {x : BitVec 64}
    (hx : PoolMem pool wp T m0.dmem x) :
    ¬scratchRet m0 S x ∧ ¬InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x ∧
      ∀ i < T, ¬InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes x := by
  obtain ⟨hs, -, -, hr⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 x (.inl hx)
  refine ⟨hs, fun ⟨r, hr', hxr⟩ => hr ⟨r, ?_, hxr⟩, fun i hi hc => hr ⟨_, List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩), hc⟩⟩
  rcases List.mem_append.mp hr' with hr' | hr'
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr'))))
  · obtain rfl := List.mem_singleton.mp hr'
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))

/-- **`eq_table(out, r)`'s call** from a cut of `Q` (`pcallS`), its contract on the dispatch's
parameters `Xd` (`hXT` to `hXit`) with the lines `L` that `PQ`'s pool holds and `D` the bytes the
dispatch may write (`Disp.W`), entered from the local area's base, the leaf's writes the stack's
(`lim`): `out` on the stack (`hout`); `out` and, with two threads, the `Pool` in the leaf's call
ranges (`hclimW`); the workers' array as at the entry (`hak`); `B`'s born regions apart from the
started workers' parker words (`hpk`). The blocks `PQ` reads miss `IN_TASK` and the pool's memory
(`qrd_apart`). The precondition (`hPc`); the contract's `Frame` and the rest that `hlv0` and `hlv` name;
after the call (`hQc`) the blocks `PQ` reads no old line, `A`'s regions from 25 on apart from the old
lines, `B`'s new regions, aliases and bounds and `X'`. After it the pool ready with the workers' array
as at the entry (`BL.PoolNowA`). -/
theorem q_eqTableS (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {Sc : Nat} {Xd : ProverX64V3Clmul.Mle.FillTab.Disp}
    (heq : EqTableSpec rt Sc Xd)
    (hXT : Xd.T = T) (hXp : Xd.p = pool) (hXwp : Xd.wp = wp) (hXcell : Xd.cell = cell)
    (hXtbs : Xd.tbs = sc.tbs) (hXoff : Xd.off = sc.off) {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) (hXit : Xd.it = g taskG)
    {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel B.i))
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    (hout : ∀ x, InRange (reg st1.data .rdi) 24 x → scratchRet m0 S x)
    (hclimW : ∀ x, InRange (reg st1.data .rdi) 24 x ∨ (2 ≤ T ∧ InRange pool poolBytes x) →
      InLim (A.envAt k g st.data) clim x)
    (hak : ArrKept m0 wp T st1.data.dmem)
    (hown : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hpk : ∀ r ∈ A.born, ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ParkerW T m0.dmem (b + BitVec.ofNat 64 i))
    (hXl : ∀ σr, X σr g st.data → X σr g st1.data) {pt : List E}
    (hPc : ∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      PoolReady σr T pool wp cell { sc with lines := L } st1.data.dmem → LinesIn σ0 m0 T sc (freedB a) L →
      X σr g st1.data → EqTabPre rt Sr Sc σr Xd L (Xd.W L st1.data.dmem) pt st1.data)
    (hlv : ∀ σr L m' σ' (buf : BitVec 64) L', Frame rt σr σ' (fun p ↦ scratch st1.data Sr p ∨
        InRange (reg st1.data .rdi) 24 p ∨ Xd.W L st1.data.dmem p)
        (fun p ↦ ∃ i < Xd.T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 p) st1.data m' →
      (buf, 24 * 2 ^ pt.length) ∈ σ'.live → DispAt Xd σ' L' m'.dmem →
      ∀ b ∈ σ'.live, (b ∉ σr.live ∨ ∃ i < Xd.T, b = lineBlock (L i)) →
        b ∈ [(buf, 24 * 2 ^ pt.length)] ∨ ∃ i < Xd.T, b = lineBlock (L' i))
    -- ← LiveMapped's `0 < b.2` (main 4b83a712b9), union-8 JOIN
    (hlv0 : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ b ∈ σr.live, 0 < b.2)
    (hg : ∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j)
    (hQc : ∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      PoolReady σr T pool wp cell { sc with lines := L } st1.data.dmem → X σr g st1.data →
      ∀ st2 : MachineState, EqTabPost rt Sr σr Xd L (Xd.W L st1.data.dmem) pt st1.data st2.data →
        (∀ b, QBlk σ0 m0 T sc a g st1.data b → ∀ i < T, b ≠ lineBlock (L i)) ∧
        (∀ r, 25 ≤ r → ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n, ∀ j < T,
          ¬InRange (lineBlock (L j)).1 (lineBlock (L j)).2 (b + BitVec.ofNat 64 i)) ∧
        Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
        (∀ q ∈ B.aliases.tail,
          q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        (∀ q ∈ B.bounds.drop 17,
          (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
        ∀ σ', RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data →
          X' σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧
        PQP (BL.PoolNowA σ0 m0 T pool wp cell sc a) rt S σ0 m0 T sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hb := hA.p.1
  let env := A.envAt k g st.data
  /- the leaf: writes to the stack only -/
  have hw : writesWithin Sy lim = true := E.writes_of_call hok
  have hso1 := hm.sameOutside_within hA.wf hw
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hR : ∀ x, InLim env lim x → scratchRet m0 S x :=
    fun x h => E.stackLim_scratch hpre hS hAs hA.fixed hb hlimS h
  have hb1 : Base m0 g st1.data := Base.next (fun _ _ => rfl) hb (hm.df.trans hb.df)
  have hq1 := hA.p.2.stack hpre hb1 (fun _ _ => rfl) hso1 hk1 hR fun σr _ h => hXl σr h
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hl := hb.loc
  obtain ⟨σr, hσ⟩ := hq1.rt
  obtain ⟨hrt, -, hlo, ⟨L, hpr, hLi, -⟩, -, -, -, hx1⟩ := id hσ
  have hPA := pre_poolAt hpre
  have hT1 : ∀ x, InRange (g taskG) 1 x → x = g taskG := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    obtain rfl : j = 0 := by omega
    simp
  /- `D`'s bytes: with two threads the pool's memory (as at the entry: `ArrKept`), `IN_TASK`, the
  old lines -/
  have hWd : ∀ x, Xd.W L st1.data.dmem x → (2 ≤ T ∧ PoolMem pool wp T m0.dmem x) ∨ InRange (g taskG) 1 x ∨
      ∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x := fun x h => by
    unfold ProverX64V3Clmul.Mle.FillTab.Disp.W at h
    rw [hXT, hXp, hXwp, hXit] at h
    exact h.imp_left fun h => ⟨h.1, (ProverX64V3Clmul.Runtime.poolMem_congr_of hak x).mp h.2⟩
  have hpc1 := hPc σr L hrt hpr hLi hx1
  refine pcallS hpre hS hAs hBs hA hm hpc (fun m hm' => heq Sr σr L (Xd.W L st1.data.dmem) pt m hm')
    hpc1 hok hkeys hres hlim
    (Rc := fun x => RtFoot σr Sr st1.data x ∨
      ((∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x) ∨ ParkerW T m0.dmem x))
    fun st2 hq => ?_
  obtain ⟨hne, hreg, hfr, hal, hbd, hX'⟩ := hQc σr L hrt hpr hx1 st2 hq
  obtain ⟨hsv, hdf2, σ', buf, hf, -, -, -, -, -, -, hbl, hbuf, hkp, L', hdisp, hnew, -, hwp, -⟩ := hq
  have hnl := hlv σr L st2.data σ' buf L' hf hbl hdisp
  have hkeep : ∀ b ∈ σr.live, (∀ i < Xd.T, b ≠ lineBlock (L i)) → b ∈ σ'.live := fun b hb hn =>
    hkp b hb (hlv0 σr hrt b hb) hn
  rw [hXT] at hf hkeep hnew hnl
  rw [hXT, hXwp] at hwp
  /- the new lines: memory the runtime could change (not the pool's memory nor `IN_TASK`, which
  `DispAt` keeps apart from them) -/
  have hL'm : ∀ i < T, ∀ q, InRange (lineBlock (L' i)).1 (lineBlock (L' i)).2 q →
      RtMem σr T L st1.data.dmem q := fun i hi q hq => by
    have hap := hdisp.linesApart i (hXT ▸ hi) q hq
    unfold ProverX64V3Clmul.Mle.FillTab.Disp.Fixed at hap
    rw [hXT, hXp, hXwp, hXit] at hap
    rcases hnew i hi q hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hWd q h with ⟨h2, hpm⟩ | ht | hj
      · exact (hap (.inl ⟨h2, (ProverX64V3Clmul.Runtime.poolMem_congr (hwp h2) q).mpr
          ((ProverX64V3Clmul.Runtime.poolMem_congr_of hak q).mpr hpm)⟩)).elim
      · exact (hap (.inr (.inl ht))).elim
      · exact .inr (.inr hj)
  /- the call as a dispatch -/
  have hs : RtStep rt T sc.tbs sc.off σr L σ' L' st1.data st2.data :=
    ⟨⟨hf.2.1, hf.2.2.1, hf.2.2.2.2.2⟩, by rw [← hXT, ← hXtbs, ← hXoff]; exact hdisp.tls, hL'm, hkeep,
      hf.2.2.2.2.1, fun b hb hbl q hq => by
        rcases hnl b hb (.inl hbl) with hb' | ⟨i, hi, rfl⟩
        · obtain rfl := List.mem_singleton.mp hb'
          obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
          exact (hbuf j hj).elim .inl fun h => .inr (.inl h)
        · exact hL'm i hi q hq⟩
  /- its writes besides memory the runtime may change: `out`, the `Pool`, the parker
  words -/
  let W : BitVec 64 → Prop := fun x => InRange (reg st1.data .rdi) 24 x ∨
    (2 ≤ T ∧ (InRange pool poolBytes x ∨ ParkerW T m0.dmem x))
  /- `IN_TASK`'s byte clear before the call and after it (`DispAt`'s `PubPre`), so kept -/
  have hit : ∀ x, InRange (g taskG) 1 x → st2.data.dmem.get? x = st1.data.dmem.get? x := fun x hx => by
    have e := (ProverAsm.Runtime.WordAt.byte hdisp.pub.inTask Nat.one_pos).trans
      (ProverAsm.Runtime.WordAt.byte hpc1.disp.pub.inTask Nat.one_pos).symm
    rwa [show Xd.it + BitVec.ofNat 64 0 = x by rw [hT1 x hx, hXit]; simp] at e
  have hso : SameOutside st1.data.dmem st2.data.dmem
      (fun q => scratch st1.data Sr q ∨ RtMem σr T L st1.data.dmem q ∨ W q) := fun x hx => by
    by_cases ha : 2 ≤ T ∧ InRange wp (workerBytes * T) x
    · exact hwp ha.1 x ha.2
    by_cases ht : InRange (g taskG) 1 x
    · exact hit x ht
    refine hf.2.2.2.1 x fun h => hx ?_
    rcases h with h | (h | h | h) | h | h
    · exact .inr (.inl (.inl h))
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · rcases hWd x h with ⟨h2, -, hp | hw | hk⟩ | ht' | hj
      · exact .inr (.inr (.inr ⟨h2, .inl hp⟩))
      · exact absurd ⟨h2, hw⟩ ha
      · exact .inr (.inr (.inr ⟨h2, .inr (by unfold ParkerW; rw [workersOf_eq (hPA h2)]; exact ⟨h2, hk⟩)⟩))
      · exact absurd ht' ht
      · exact .inr (.inl (.inr (.inr hj)))
    · exact .inr (.inl (.inr (.inr h)))
    · exact .inr (.inl (.inr (.inl h)))
  have hpost := RtStep.rtPost hs hsv hso
  /- the call's effect: the old lines memory a call may change, the parker words outer memory -/
  have hE : ∀ x, (∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x) →
      RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := fun x hx =>
    RtMem.entry hrt hLi hk0 (.inr (.inr hx))
  have hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ¬(RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∨
        ((∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 (b + BitVec.ofNat 64 i)) ∨
          ParkerW T m0.dmem (b + BitVec.ofNat 64 i))) :=
    fun r b n hbr i hi h => by
      rcases h with h | h | h
      · exact BL.rt_apart hpre hS hSr hAs hAborn hAt hA hA.p.2.task hk1 hr hrt (hown σr hrt) r b n hbr i hi h
      · by_cases hr25 : r < 25
        · exact R.heap_apart hpre hS hAs hAborn hAt hA hA.p.2.task hr25 hbr hi (hE _ h)
        · obtain ⟨j, hj, hx⟩ := h
          exact hreg r (by omega) b n hbr i hi j hj hx
      · by_cases hbn : r ∈ A.born
        · exact hpk r hbn b n hbr i hi h
        · exact hA.outer r b n hbr hbn i hi (.inr (.inr (.inr (.inr h))))
  obtain ⟨hce, -⟩ := rt_callEffO (B := B) (p := p) (g' := gC σ res resM env st2.data) hpre hSr hA hm hr
    (List.Subset.refl _) hrt hpost
    (E := fun x => (∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x) ∨ ParkerW T m0.dmem x)
    (fun x h => h.elim (fun h => rtMem_out (List.Subset.refl _) (hE x h)) fun h => .inl (.inr (.inr (.inr (.inr h)))))
    (fun x h => by
      rcases h with h | h | ⟨h2, h | h⟩
      · exact .inr (.inl h)
      · exact .inl (hclimW x (.inl h))
      · exact .inl (hclimW x (.inr ⟨h2, h⟩))
      · exact .inr (.inr h))
    (fun x _ ho => RtMem.entry hrt hLi hk0 (hs.2.2.2.2.1 x ho)) (RtStep.liveStep hrt hLi hk0 hs) hap
  /- the pool ready after it: `DispAt`'s, with one thread `PoolAt` kept -/
  have hent := RtStep.entry hrt hLi hk0 hs
  /- the workers' array as at the entry after the call, with two threads: `DispAt` keeps it -/
  have hak2 : ArrKept m0 wp T st2.data.dmem := fun h2 q hq => (hwp h2 q hq).trans (hak h2 q hq)
  /- the pool's blocks stay live across the dispatch (`dispatch_keeps`) -/
  have hpl := dispatch_keeps hpre hLi hak hs
  have hPl : PlNow σ0 m0 T pool wp cell sc a σ' st2.data.dmem := by
    have hw0 := hdisp.pub.w0
    rw [hXT] at hw0
    /- with two threads the pool as the dispatch leaves it, with one no byte of `PoolReady`'s is written -/
    have hpool2 : (2 ≤ T → PoolPre pool wp T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell σ' st2.data.dmem) ∧
        NoPanic st2.data.dmem := by
      by_cases h2 : 2 ≤ T
      · have := hdisp.pool (hXT ▸ h2)
        rw [hXp, hXwp, hXT, hXit, hXcell, hA.p.2.task] at this
        exact ⟨fun _ => this, ProverX64V3Clmul.Runtime.PoolAt.noPanic this.pool⟩
      · refine ⟨fun h => absurd h h2, (PoolReady.keepL hpr hsv.2 hso (fun q hq hfp => ?_) hent.2.1 hpl
          fun q hq => PoolLive.notOwn hpr.1.2.2.2.2.2.2.1 hpl hs.1.2.1.1 hq).1.2.2.2.2.2.2.2.2⟩
        rcases hq with hq | hq | hq | ⟨h2', -⟩
        · exact foot_not_pool hpre hSr hl hr hrt hpr hfp (.inr (.inl hq))
        · exact R.heap_not_pool hpre (RtMem.entry hrt hLi hk0 hq) hfp
        · exact PoolFoot.not_stack hpre (hout q hq) hfp
        · exact h2 h2'
    refine ⟨L', ⟨⟨?_, hpool2.1, ⟨Xd.w0, by rw [← hXcell]; exact hdisp.pub.cellW, hw0⟩, hent.2.1, hpr.1.2.2.2.2.1,
      hpr.1.2.2.2.2.2.1, fun h2 => ProverAsm.Runtime.PoolLive.of_agree (hpr.1.2.2.2.2.2.2.1 h2) h2
        (fun q hq => (hak2 h2 q hq).trans (hak h2 q hq).symm) hpl,
      fun i hi => hsv.2 _ (hpr.1.2.2.2.2.2.2.2.1 i hi), hpool2.2⟩, hpr.2⟩, hent.2.2, hak2⟩
    rw [← hXT]
    exact hdisp.pub.topo
  /- `W` misses the `ProverState`, the round constants, the `SCRATCH` cells and the blocks `PQ`
  reads -/
  have hWa : ∀ x, W x → ¬(InRange (reg m0 .rdx) 288 x ∨
      InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) := fun x hx h => by
    have hr' : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x :=
      h.elim (fun h => ⟨_, List.mem_append_left _ R.ps_mem, h⟩)
        fun h => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩
    rcases hx with h' | ⟨h2, h' | h'⟩
    · exact regionsRc_not_stack hpre hr' (hout x h')
    · exact (poolMem_off hpre ⟨h2, .inl h'⟩).2.1 hr'
    · exact (poolMem_off hpre (ParkerW.poolMem hPA h')).2.1 hr'
  have hWc : ∀ x, W x → ∀ i < T, ¬InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes x :=
    fun x hx i hi hc => by
      rcases hx with h' | ⟨h2, h' | h'⟩
      · exact PoolFoot.not_stack hpre (hout x h') (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))
      · exact (poolMem_off hpre ⟨h2, .inl h'⟩).2.2 i hi hc
      · exact (poolMem_off hpre (ParkerW.poolMem hPA h')).2.2 i hi hc
  have hWF : ∀ x, W x → ∀ b ∈ σr.live, QRd m0 a g st1.data b → ¬InRange b.1 b.2 x :=
    fun x hx b hb hF hin => by
      have hDq := qrd_apart hpre hσ hq1.task hF (x := x)
      rcases hx with h' | ⟨h2, h' | h'⟩
      · obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hin
        exact hlo b hb j hj (by rw [← e]; exact hout x h')
      · exact hDq (.inr ⟨h2, .inl h'⟩) hin
      · exact hDq (.inr (ParkerW.poolMem hPA h')) hin
  refine ⟨hce, hfr, hal, hbd, hdf2, ?_⟩
  exact PQP.dispatch hpre hSr hq1 hr hk0 (Base.next (fun j hj => gC_base hkeys hres hj) hb hdf2) (hg st2) hσ
    hpr.1.2.2.2.1 hLi hne ⟨σ', L', hs, hsv, hso, ⟨hPl, hak2⟩, hX' σ' hent.1⟩ hWa hWc hWF
    fun i hi q hc => foot_not_pool hpre hSr hl hr hrt hpr (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))

/-- **`q_eqTableS`'s `hout` and `hclimW` at a call site** from the leaf's call ranges `clim`: `out`
(RDI) the local area's slot at offset `o` inside a range of `clim` on region 8, and with two threads
a region of `A` the `Pool` whole in `clim`. -/
theorem eqTable_ranges (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} {d : MachineData} (hb : Base m0 g d)
    {clim : List (Nat × Nat × Nat)} {o : Nat}
    {rdi : BitVec 64} (hrdi : rdi = g 24 + BitVec.ofNat 64 o)
    (hoc : ∃ q ∈ clim, q.1 = 8 ∧ q.2.1 ≤ o ∧ o + 24 ≤ q.2.2 ∧ q.2.2 ≤ 3072)
    (hpl : 2 ≤ T → ∃ r, (A.regions g)[r]? = some (pool, poolBytes) ∧ (r, 0, poolBytes) ∈ clim) :
    (∀ x, InRange rdi 24 x → scratchRet m0 S x) ∧
      ∀ x, InRange rdi 24 x ∨ (2 ≤ T ∧ InRange pool poolBytes x) → InLim (A.envAt k g d) clim x := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hb.loc
  obtain ⟨qo, hqo, h8, hlo, hhi, hq3⟩ := hoc
  have e8 : (A.envAt k g d).regions[8]? = some (g 24, 3072) := (hAs.region g (by omega)).trans rfl
  have hle : ∀ j, rdi + BitVec.ofNat 64 j = g 24 + BitVec.ofNat 64 (o + j) := fun j => by
    rw [hrdi, addr_add]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    rw [hle]
    exact R.loc_scratch hpre hS hb (by omega)
  rcases hx with hx | ⟨hT, hx⟩
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    rw [hle]
    refine ⟨qo, hqo, g 24, 3072, h8 ▸ e8, ?_, ?_⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega
  · obtain ⟨r, hr, hrc⟩ := hpl hT
    have hnw : pool.toNat + poolBytes ≤ 2 ^ 64 := (pre_poolAt hpre hT).2.2.2.1
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    refine ⟨(r, 0, poolBytes), hrc, pool, poolBytes, hr, ?_, ?_⟩ <;> dsimp only <;>
      rw [toNat_add_ofNat _ _ (by omega)] <;> omega

/-- **`q_eqTableS`'s `hak` at a call site**: the workers' array as at the entry at the cut stays so
through the leaf, whose writes are the stack's (`lim`), none of `PoolReady`'s bytes. -/
theorem arrKept_call (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} (hAs : Std A)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σ res resM A B p Sy lim clim [] = true)
    (hlimS : ∀ q ∈ lim, StackLim q = true) (h : ArrKept m0 wp T st.data.dmem) :
    ArrKept m0 wp T st1.data.dmem :=
  BL.ArrKept.keep (pool := pool) (cell := cell) (sc := sc) h
    (hm.sameOutside_within hA.wf (E.writes_of_call hok)) fun _ hq hf =>
      PoolFoot.not_stack hpre (E.stackLim_scratch hpre hS hAs hA.fixed hA.p.1 hlimS hq) hf

/-- **A byte of the whole `Pool` range** `(26, 0, poolBytes)`, region 26 the `Pool` (ghost 229, its
address `pool`), is the `Pool`'s. -/
theorem poolLim_in (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hT : 2 ≤ T) {A : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} (hA26 : A.rs[26]? = some (229, poolBytes)) (hpool : g 229 = pool)
    {x : BitVec 64} (hx : InLim (A.envAt k g d) [(26, 0, poolBytes)] x) : InRange pool poolBytes x := by
  obtain ⟨q', hq', b, sz, hrb, h1, h2⟩ := hx
  obtain rfl := List.mem_singleton.mp hq'
  simp only at h1 h2
  change (A.regions g)[26]? = some (b, sz) at hrb
  rw [R.regions_some hA26, hpool] at hrb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
  have hnw : pool.toNat + poolBytes ≤ 2 ^ 64 := (pre_poolAt hpre hT).2.2.2.1
  have e : x = pool + BitVec.ofNat 64 (x.toNat - pool.toNat) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rw [e]
  exact inRange_add_self (by omega)

/-- **`eq_table(out, r)`'s call leaf** of a walk of `Q` from a cut `A` between two dispatches
(`qPhase` `0` at `A` and at `B`) to `B` of `Bs`: `q_eqTableS`. `out` (RDI) the local area's slot at
offset `o` inside a range of `clim` on region 8, and the `Pool` (region 26, ghost 229 the pool by
`A`'s own facts, `hpool`) whole in `clim` give `hout` and `hclimW` (`eqTable_ranges`); `QPl`'s
workers' array as at the entry gives `hak` (`arrKept_call`); the cut's dirty ranges and the leaf's
the stack's, `IN_TASK`'s byte (in `B`'s dirty ranges) or the whole `Pool` (`hd`, decided) give
`hlim`. After the call `QPl` at `B` (`QPl.now`). -/
theorem q_eqTableQ (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {Sc : Nat} {Xd : ProverX64V3Clmul.Mle.FillTab.Disp}
    (heq : EqTableSpec rt Sc Xd)
    (hXT : Xd.T = T) (hXp : Xd.p = pool) (hXwp : Xd.wp = wp) (hXcell : Xd.cell = cell)
    (hXtbs : Xd.tbs = sc.tbs) (hXoff : Xd.off = sc.off) {A B : Cut2} {Bs : List Cut2} (hB : B ∈ Bs)
    (hAs : Std A) (hBs : Std B) (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r)
    (hphA : qPhase A.i = 0) (hphB : qPhase B.i = 0)
    (hA24 : A.rs[24]? = some (taskG, 1)) (hB24 : B.rs[24]? = some (taskG, 1))
    (hBd : B.dirty.contains (24, 0, 1) = true) (hA26 : A.rs[26]? = some (229, poolBytes))
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hpool : ∀ σr g d, Xc A σr g d → g 229 = pool ∧ 2 ≤ T)
    {g : Nat → BitVec 64} (hXit : Xd.it = g taskG) {st st1 : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell sc a kr sp bytes held (Xc A) A g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel B.i))
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hd : (A.dirty.tail ++ (lim ++ clim)).all
      (fun q => StackLim q || q == (24, 0, 1) || q == (26, 0, poolBytes)) = true)
    {o : Nat} (hrdi : Sy.reg .rdi = some (.ptr 8 o))
    (hoc : ∃ q ∈ clim, q.1 = 8 ∧ q.2.1 ≤ o ∧ o + 24 ≤ q.2.2 ∧ q.2.2 ≤ 3072)
    (hc26 : (26, 0, poolBytes) ∈ clim)
    (hown : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hpk : ∀ r ∈ A.born, ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ParkerW T m0.dmem (b + BitVec.ofNat 64 i))
    (hXl : ∀ σr, Xc A σr g st.data → Xc A σr g st1.data) {pt : List E}
    (hPc : ∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      PoolReady σr T pool wp cell { sc with lines := L } st1.data.dmem → LinesIn σ0 m0 T sc (freedB a) L →
      Xc A σr g st1.data → EqTabPre rt Sr Sc σr Xd L (Xd.W L st1.data.dmem) pt st1.data)
    (hlv : ∀ σr L m' σ' (buf : BitVec 64) L', Frame rt σr σ' (fun p ↦ scratch st1.data Sr p ∨
        InRange (reg st1.data .rdi) 24 p ∨ Xd.W L st1.data.dmem p)
        (fun p ↦ ∃ i < Xd.T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 p) st1.data m' →
      (buf, 24 * 2 ^ pt.length) ∈ σ'.live → DispAt Xd σ' L' m'.dmem →
      ∀ b ∈ σ'.live, (b ∉ σr.live ∨ ∃ i < Xd.T, b = lineBlock (L i)) →
        b ∈ [(buf, 24 * 2 ^ pt.length)] ∨ ∃ i < Xd.T, b = lineBlock (L' i))
    -- ← LiveMapped's `0 < b.2` (main 4b83a712b9), union-8 JOIN
    (hlv0 : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ b ∈ σr.live, 0 < b.2)
    (hg : ∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j)
    (hQc : ∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      PoolReady σr T pool wp cell { sc with lines := L } st1.data.dmem → Xc A σr g st1.data →
      ∀ st2 : MachineState, EqTabPost rt Sr σr Xd L (Xd.W L st1.data.dmem) pt st1.data st2.data →
        (∀ b, QBlk σ0 m0 T sc a g st1.data b → ∀ i < T, b ≠ lineBlock (L i)) ∧
        (∀ r, 25 ≤ r → ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n, ∀ j < T,
          ¬InRange (lineBlock (L j)).1 (lineBlock (L j)).2 (b + BitVec.ofNat 64 i)) ∧
        Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
        (∀ q ∈ B.aliases.tail,
          q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        (∀ q ∈ B.bounds.drop 17,
          (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
        ∀ σ', RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data →
          Xc B σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell sc a kr sp bytes held Xc Bs) st1 := by
  obtain ⟨σq, hσq⟩ := hA.p.2.rt
  obtain ⟨hp229, hT⟩ := hpool _ _ _ hσq.2.2.2.2.2.2.2
  have hak0 : ArrKept m0 wp T st.data.dmem := hσq.2.2.2.1.2
  have hrdi' : reg st1.data .rdi = g 24 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 8 + BitVec.ofInt 64 (o : Int) = _
    rw [hAs.base (by omega), BitVec.ofInt_natCast]
    rfl
  obtain ⟨hout, hclimW⟩ := eqTable_ranges (k := k) hpre hS hAs hA.p.1 hrdi' hoc
    fun _ => ⟨26, by rw [R.regions_some hA26, hp229], hc26⟩
  have hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x := fun q hq => by
    have h := List.all_eq_true.mp hd q hq
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | rfl) | rfl
    · exact .inl h
    · exact .inr fun x hx st2 => .inl (R.task_dirty (R.regions_some hA24) (R.regions_some hB24)
        (List.contains_iff_mem.mp hBd) (hg st2 taskG (.inr (.inl rfl))) hx)
    · exact .inr fun x hx _ => .inr (hp_pool ⟨hT, poolLim_in hpre hT hA26 hp229 hx⟩)
  have hA' : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell sc a kr sp bytes held (Xc A) g d) g st :=
    { hA with p := ⟨hA.p.1, hA.p.2.pl fun _ _ h => ((QPl.now hphA).mp h).1⟩ }
  refine (q_eqTableS hpre hS hSr heq hXT hXp hXwp hXcell hXtbs hXoff hAs hBs hAborn (R.regions_some hA24) hXit
    hA' hm hrsp hpc hok hkeys hres hlimS hlim hout hclimW (arrKept_call hpre hS hAs hA hm hok hlimS hak0)
    hown hpk hXl hPc hlv hlv0 hg hQc).mono fun st2 h => ?_
  rcases h with h | h
  · exact .inr ⟨B, hB, _, { h with p := ⟨h.p.1, h.p.2.pl fun _ _ hp => (QPl.now hphB).mpr hp⟩ }⟩
  · exact .inl h

/-- **What `q_eqTableQ` still takes at a call site** besides the walk's decided checks: the stack the
callee uses (`Sr`), `eq_table`'s contract on the dispatch's parameters `Xd` (`ProductsPre`'s), the
`Pool`'s address ghost 229 by `A`'s own facts, the regions from 25 on off the call's footprint, the
born ones off the parker words, `A`'s own facts across the leaf, the contract's precondition and
`Frame`'s new blocks (`hlv`, `hlv0`), the ghosts `PQG` kept and, after the call, the blocks `PQ`
reads no old line, `B`'s new regions, aliases and bounds and its own facts. -/
def EqTabRest (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs)
    (Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop) (A B : Cut2)
    (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (p : Nat)
    (g : Nat → BitVec 64) (st st1 : MachineState) : Prop :=
  ∃ (Sr Sc : Nat) (Xd : ProverX64V3Clmul.Mle.FillTab.Disp) (pt : List E), Sr + 3200 ≤ S ∧
    EqTableSpec rt Sc Xd ∧ Xd.T = T ∧ Xd.p = pool ∧ Xd.wp = wp ∧ Xd.cell = cell ∧ Xd.tbs = sc.tbs ∧
    Xd.off = sc.off ∧ Xd.it = g taskG ∧ (∀ σr g d, Xc A σr g d → g 229 = pool ∧ 2 ≤ T) ∧
    (∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) ∧
    (∀ r ∈ A.born, ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ParkerW T m0.dmem (b + BitVec.ofNat 64 i)) ∧
    (∀ σr, Xc A σr g st.data → Xc A σr g st1.data) ∧
    (∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      PoolReady σr T pool wp cell { sc with lines := L } st1.data.dmem → LinesIn σ0 m0 T sc (freedB a) L →
      Xc A σr g st1.data → EqTabPre rt Sr Sc σr Xd L (Xd.W L st1.data.dmem) pt st1.data) ∧
    (∀ σr L m' σ' (buf : BitVec 64) L', Frame rt σr σ' (fun p ↦ scratch st1.data Sr p ∨
        InRange (reg st1.data .rdi) 24 p ∨ Xd.W L st1.data.dmem p)
        (fun p ↦ ∃ i < Xd.T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 p) st1.data m' →
      (buf, 24 * 2 ^ pt.length) ∈ σ'.live → DispAt Xd σ' L' m'.dmem →
      ∀ b ∈ σ'.live, (b ∉ σr.live ∨ ∃ i < Xd.T, b = lineBlock (L i)) →
        b ∈ [(buf, 24 * 2 ^ pt.length)] ∨ ∃ i < Xd.T, b = lineBlock (L' i)) ∧
    -- ← LiveMapped's `0 < b.2` (main 4b83a712b9), union-8 JOIN
    (∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ b ∈ σr.live, 0 < b.2) ∧
    (∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j) ∧
    ∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      PoolReady σr T pool wp cell { sc with lines := L } st1.data.dmem → Xc A σr g st1.data →
      ∀ st2 : MachineState, EqTabPost rt Sr σr Xd L (Xd.W L st1.data.dmem) pt st1.data st2.data →
        (∀ b, QBlk σ0 m0 T sc a g st1.data b → ∀ i < T, b ≠ lineBlock (L i)) ∧
        (∀ r, 25 ≤ r → ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n, ∀ j < T,
          ¬InRange (lineBlock (L j)).1 (lineBlock (L j)).2 (b + BitVec.ofNat 64 i)) ∧
        Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
        (∀ q ∈ B.aliases.tail,
          q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        (∀ q ∈ B.bounds.drop 17,
          (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
        ∀ σ', RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data →
          Xc B σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data

/-- **`eq_table(out, r)`'s call leaf** (`q_eqTableQ`) with the rest of its hypotheses bundled
(`EqTabRest`). -/
theorem q_eqTableR (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} {Bs : List Cut2} (hB : B ∈ Bs)
    (hAs : Std A) (hBs : Std B) (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r)
    (hphA : qPhase A.i = 0) (hphB : qPhase B.i = 0)
    (hA24 : A.rs[24]? = some (taskG, 1)) (hB24 : B.rs[24]? = some (taskG, 1))
    (hBd : B.dirty.contains (24, 0, 1) = true) (hA26 : A.rs[26]? = some (229, poolBytes))
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell sc a kr sp bytes held (Xc A) A g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel B.i))
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hd : (A.dirty.tail ++ (lim ++ clim)).all
      (fun q => StackLim q || q == (24, 0, 1) || q == (26, 0, poolBytes)) = true)
    {o : Nat} (hrdi : Sy.reg .rdi = some (.ptr 8 o))
    (hoc : ∃ q ∈ clim, q.1 = 8 ∧ q.2.1 ≤ o ∧ o + 24 ≤ q.2.2 ∧ q.2.2 ≤ 3072)
    (hc26 : (26, 0, poolBytes) ∈ clim)
    (hR : EqTabRest k rt S σ0 m0 T pool wp cell sc a Xc A B σ res resM p g st st1) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell sc a kr sp bytes held Xc Bs) st1 :=
  let ⟨_, _, _, _, hSr, heq, hXT, hXp, hXwp, hXcell, hXtbs, hXoff, hXit, hpool, hown, hpk, hXl, hPc, hlv,
    hlv0, hg, hQc⟩ := hR
  q_eqTableQ hpre hS hSr heq hXT hXp hXwp hXcell hXtbs hXoff hB hAs hBs hAborn hphA hphB hA24 hB24 hBd hA26
    hpool hXit hA hm hrsp hpc hok hkeys hres hlimS hd hrdi hoc hc26 hown hpk hXl hPc hlv hlv0 hg hQc

end

end

end ProverAsm.Bus.X64.Products.Q
