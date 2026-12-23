module

public import ProverAsm.Bus.X64.Products.Q.Step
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
memory are `out`, `IN_TASK`, and with two threads the `Pool` and the started workers' parker words
(`W`; the workers' array is kept): `out`, `IN_TASK` and the `Pool` in the leaf's call ranges
(`hclimW`), the parker words outer memory (`ParkerW`, the array as at the entry, `ArrKept`), the old
lines memory a call may change (`RtMem.entry`). The call's effect by `rt_callEffO`, `PQ` after it by
`PQP.dispatch`, the pool ready after it from `DispAt` (with one thread, `PoolAt` kept).

Named hypotheses (`hlv`), beyond `EqTabPost`: every live block but the scratches' old lines kept,
of any size (the contract keeps those of at least one byte), and no block newly live but `buf`'s
and the new lines (`NewLiveIn σ σ' T L L' [(buf, 24 · 2^n)]`'s body, `prover-fv/b-filltablive`).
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
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A byte of the pool's memory at the entry** (`PoolMem`) is off the stack, the arguments, the
round constants and the workers' `SCRATCH` cells (`SharedApart`). -/
theorem poolMem_off (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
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
(`lim`): `out` on the stack (`hout`); `out`, `IN_TASK` and, with two threads, the `Pool` in the leaf's
call ranges (`hclimW`); the workers' array as at the entry (`hak`); `B`'s born regions apart from the
started workers' parker words (`hpk`); the blocks `PQ` reads apart from `IN_TASK` and the pool's
memory (`hDq`). The precondition (`hPc`); the contract's `Frame` and the rest that `hlv` names;
after the call (`hQc`) the blocks `PQ` reads no old line, `A`'s regions from 25 on apart from the old
lines, `B`'s new regions, aliases and bounds and `X'`. -/
theorem q_eqTableS (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {Sc : Nat} {Xd : ProverX64V3Clmul.Mle.FillTab.Disp}
    (heq : EqTableSpec rt Sc Xd)
    (hXT : Xd.T = T) (hXp : Xd.p = pool) (hXwp : Xd.wp = wp) (hXcell : Xd.cell = cell)
    (hXtbs : Xd.tbs = sc.tbs) (hXoff : Xd.off = sc.off) {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) (hXit : Xd.it = g taskG)
    {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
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
    (hclimW : ∀ x, InRange (reg st1.data .rdi) 24 x ∨ InRange (g taskG) 1 x ∨
      (2 ≤ T ∧ InRange pool poolBytes x) → InLim (A.envAt k g st.data) clim x)
    (hak : BL.ArrKept m0 wp T st1.data.dmem)
    (hown : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hpk : ∀ r ∈ A.born, ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ParkerW T m0.dmem (b + BitVec.ofNat 64 i))
    (hDq : ∀ b, QBlk σ0 m0 T sc a g st1.data b → ∀ x, InRange (g taskG) 1 x ∨ PoolMem pool wp T m0.dmem x →
      ¬InRange b.1 b.2 x)
    (hXl : ∀ σr, X σr g st.data → X σr g st1.data) {pt : List E}
    (hPc : ∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      PoolReady σr T pool wp cell { sc with lines := L } st1.data.dmem → LinesIn σ0 m0 T sc (freedB a) L →
      X σr g st1.data → EqTabPre rt Sr Sc σr Xd L (Xd.W L st1.data.dmem) pt st1.data)
    (hlv : ∀ σr L m' σ' (buf : BitVec 64) L', Frame rt σr σ' (fun p ↦ scratch st1.data Sr p ∨
        InRange (reg st1.data .rdi) 24 p ∨ Xd.W L st1.data.dmem p)
        (fun p ↦ ∃ i < Xd.T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 p) st1.data m' →
      (buf, 24 * 2 ^ pt.length) ∈ σ'.live → DispAt Xd σ' L' m'.dmem →
      (∀ b ∈ σr.live, b.2 = 0 → (∀ i < Xd.T, b ≠ lineBlock (L i)) → b ∈ σ'.live) ∧
        ∀ b ∈ σ'.live, (b ∉ σr.live ∨ ∃ i < Xd.T, b = lineBlock (L i)) →
          b ∈ [(buf, 24 * 2 ^ pt.length)] ∨ ∃ i < Xd.T, b = lineBlock (L' i))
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
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X' g d)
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
  obtain ⟨hrt, -, hlo, ⟨L, hpr, hLi⟩, -, -, -, hx1⟩ := id hσ
  have hPA : PoolAt pool wp T m0.dmem := hpre.2.2.2.1.2.1
  have hoffT : BL.OffHeap σ0 m0 T pool wp cell sc a (g taskG) := hA.p.2.task ▸ BL.task_off hpre
  have hT1 : ∀ x, InRange (g taskG) 1 x → x = g taskG := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    obtain rfl : j = 0 := by omega
    simp
  /- `D`'s bytes: with two threads the pool's memory (as at the entry: `ArrKept`), `IN_TASK`, the
  old lines -/
  have hWd : ∀ x, Xd.W L st1.data.dmem x → (2 ≤ T ∧ PoolMem pool wp T m0.dmem x) ∨ InRange (g taskG) 1 x ∨
      ∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x := fun x h => by
    unfold ProverX64V3Clmul.Mle.FillTab.Disp.W at h
    rw [hXT, hXp, hXwp, hXit] at h
    exact h.imp_left fun h => ⟨h.1, (ProverX64V3Clmul.Runtime.poolMem_congr hak x).mp h.2⟩
  refine pcallS hpre hS hAs hBs hA hm hpc (fun m hm' => heq Sr σr L (Xd.W L st1.data.dmem) pt m hm')
    (hPc σr L hrt hpr hLi hx1) hok hkeys hres hlim
    (Rc := fun x => RtFoot σr Sr st1.data x ∨
      ((∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x) ∨ ParkerW T m0.dmem x))
    fun st2 hq => ?_
  obtain ⟨hne, hreg, hfr, hal, hbd, hX'⟩ := hQc σr L hrt hpr hx1 st2 hq
  obtain ⟨hsv, hdf2, σ', buf, hf, -, -, -, -, -, -, hbl, hbuf, hkp, L', hdisp, hnew, -, hwp⟩ := hq
  obtain ⟨hkeep0, hnl⟩ := hlv σr L st2.data σ' buf L' hf hbl hdisp
  have hkeep : ∀ b ∈ σr.live, (∀ i < Xd.T, b ≠ lineBlock (L i)) → b ∈ σ'.live := fun b hb hn =>
    (Nat.eq_zero_or_pos b.2).elim (fun h0 => hkeep0 b hb h0 hn) fun hp => hkp b hb hp hn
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
          ((ProverX64V3Clmul.Runtime.poolMem_congr hak q).mpr hpm)⟩)).elim
      · exact (hap (.inr (.inl ht))).elim
      · exact .inr (.inr hj)
  /- the call as a dispatch -/
  have hs : RtStep rt T sc.tbs sc.off σr L σ' L' st1.data st2.data :=
    ⟨⟨hf.2.1, hf.2.2.1, hf.2.2.2.2.2⟩, by rw [← hXT, ← hXtbs, ← hXoff]; exact hdisp.tls, hL'm, hkeep,
      hf.2.2.2.2.1, fun b hb hbl q hq => by
        rcases hnl b hb (.inl hbl) with hb' | ⟨i, hi, rfl⟩
        · obtain rfl := List.mem_singleton.mp hb'
          obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hq
          exact (hbuf j hj).elim .inl fun h => .inr (.inl h)
        · exact hL'm i hi q hq⟩
  /- its writes besides memory the runtime may change: `out`, `IN_TASK`, the `Pool`, the parker
  words -/
  let W : BitVec 64 → Prop := fun x => InRange (reg st1.data .rdi) 24 x ∨ InRange (g taskG) 1 x ∨
    (2 ≤ T ∧ (InRange pool poolBytes x ∨ ParkerW T m0.dmem x))
  have hso : SameOutside st1.data.dmem st2.data.dmem
      (fun q => scratch st1.data Sr q ∨ RtMem σr T L st1.data.dmem q ∨ W q) := fun x hx => by
    by_cases ha : 2 ≤ T ∧ InRange wp (workerBytes * T) x
    · exact hwp ha.1 x ha.2
    refine hf.2.2.2.1 x fun h => hx ?_
    rcases h with h | (h | h | h) | h | h
    · exact .inr (.inl (.inl h))
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · rcases hWd x h with ⟨h2, hp | hw | hk⟩ | ht | hj
      · exact .inr (.inr (.inr (.inr ⟨h2, .inl hp⟩)))
      · exact absurd ⟨h2, hw⟩ ha
      · exact .inr (.inr (.inr (.inr ⟨h2, .inr (by unfold ParkerW; rw [workersOf_eq hPA]; exact hk)⟩)))
      · exact .inr (.inr (.inr (.inl ht)))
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
      rcases h with h | h | h | ⟨h2, h | h⟩
      · exact .inr (.inl h)
      · exact .inl (hclimW x (.inl h))
      · exact .inl (hclimW x (.inr (.inl h)))
      · exact .inl (hclimW x (.inr (.inr ⟨h2, h⟩)))
      · exact .inr (.inr h))
    (fun x _ ho => RtMem.entry hrt hLi hk0 (hs.2.2.2.2.1 x ho)) hap
  /- the pool ready after it: `DispAt`'s, with one thread `PoolAt` kept -/
  have hent := RtStep.entry hrt hLi hk0 hs
  have hPl : PlNow σ0 m0 T pool wp cell sc a σ' st2.data.dmem := by
    refine ⟨L', ⟨?_, ?_, ⟨Xd.w0, ?_⟩, hent.2.1⟩, hent.2.2⟩
    · rw [← hXT]; exact hdisp.pub.topo
    · by_cases h2 : 2 ≤ T
      · have := (hdisp.pool (hXT ▸ h2)).pool
        rwa [hXp, hXwp, hXT] at this
      · refine (PoolReady.keep hpr hsv.2 hso (fun q hq hfp => ?_) (fun i hi h0 => (hpr.2.2.2 i hi).2.1 h0)
          fun _ _ _ _ h => h).2.1
        rcases hq with hq | hq | hq | hq | ⟨h2', -⟩
        · exact foot_not_pool hpre hSr hl hr hrt hpr hfp (.inr (.inl hq))
        · exact R.heap_not_pool hpre (RtMem.entry hrt hLi hk0 hq) hfp
        · exact PoolFoot.not_stack hpre (hout q hq) hfp
        · rw [hT1 q hq] at hfp
          exact hoffT.2.2.2.2.1 hfp
        · exact h2 h2'
    · rw [← hXcell]; exact hdisp.pub.cellW
  /- `W` misses the `ProverState`, the round constants, the `SCRATCH` cells and the blocks `PQ`
  reads -/
  have hWa : ∀ x, W x → ¬(InRange (reg m0 .rdx) 288 x ∨
      InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) := fun x hx h => by
    have hr' : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x :=
      h.elim (fun h => ⟨_, List.mem_append_left _ R.ps_mem, h⟩)
        fun h => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩
    rcases hx with h' | h' | ⟨-, h' | h'⟩
    · exact regionsRc_not_stack hpre hr' (hout x h')
    · rw [hT1 x h'] at hr'
      exact hoffT.2.2.1 hr'
    · exact (poolMem_off hpre (.inl h')).2.1 hr'
    · exact (poolMem_off hpre (ParkerW.poolMem hPA h')).2.1 hr'
  have hWc : ∀ x, W x → ∀ i < T, ¬InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes x :=
    fun x hx i hi hc => by
      rcases hx with h' | h' | ⟨-, h' | h'⟩
      · exact PoolFoot.not_stack hpre (hout x h') (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))
      · rw [hT1 x h'] at hc
        exact hoffT.2.2.2.2.1 (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))
      · exact (poolMem_off hpre (.inl h')).2.2 i hi hc
      · exact (poolMem_off hpre (ParkerW.poolMem hPA h')).2.2 i hi hc
  have hWF : ∀ x, W x → ∀ b ∈ σr.live, QBlk σ0 m0 T sc a g st1.data b → ¬InRange b.1 b.2 x :=
    fun x hx b hb hF hin => by
      rcases hx with h' | h' | ⟨-, h' | h'⟩
      · obtain ⟨j, hj, e⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
        exact hlo b hb j hj (by rw [← e]; exact hout x h')
      · exact hDq b hF x (.inl h') hin
      · exact hDq b hF x (.inr (.inl h')) hin
      · exact hDq b hF x (.inr (ParkerW.poolMem hPA h')) hin
  refine ⟨hce, hfr, hal, hbd, hdf2, ?_⟩
  exact PQP.dispatch hpre hSr hq1 hr hk0 (Base.next (fun j hj => gC_base hkeys hres hj) hb hdf2) (hg st2) hσ
    hpr.2.2.2 hLi hne ⟨σ', L', hs, hsv, hso, hPl, hX' σ' hent.1⟩ hWa hWc hWF
    fun i hi q hc => foot_not_pool hpre hSr hl hr hrt hpr (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))

/-- **`q_eqTableS`'s `hout` and `hclimW` at a call site** from the leaf's call ranges `clim`: `out`
(RDI) the local area's slot at offset `o` inside a range of `clim` on region 8, `IN_TASK`'s byte
(region 24, `hAt`) a range of `clim`, and with two threads a region of `A` the `Pool` whole in
`clim`. -/
theorem eqTable_ranges (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} {d : MachineData} (hb : Base m0 g d)
    (hAt : (A.regions g)[24]? = some (g taskG, 1)) {clim : List (Nat × Nat × Nat)} {o : Nat}
    {rdi : BitVec 64} (hrdi : rdi = g 24 + BitVec.ofNat 64 o)
    (hoc : ∃ q ∈ clim, q.1 = 8 ∧ q.2.1 ≤ o ∧ o + 24 ≤ q.2.2 ∧ q.2.2 ≤ 3072) (htk : (24, 0, 1) ∈ clim)
    (hpl : 2 ≤ T → ∃ r, (A.regions g)[r]? = some (pool, poolBytes) ∧ (r, 0, poolBytes) ∈ clim) :
    (∀ x, InRange rdi 24 x → scratchRet m0 S x) ∧
      ∀ x, InRange rdi 24 x ∨ InRange (g taskG) 1 x ∨ (2 ≤ T ∧ InRange pool poolBytes x) →
        InLim (A.envAt k g d) clim x := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hb.loc
  obtain ⟨qo, hqo, h8, hlo, hhi, hq3⟩ := hoc
  have e8 : (A.envAt k g d).regions[8]? = some (g 24, 3072) := (hAs.region g (by omega)).trans rfl
  have hle : ∀ j, rdi + BitVec.ofNat 64 j = g 24 + BitVec.ofNat 64 (o + j) := fun j => by
    rw [hrdi, addr_add]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    rw [hle]
    exact R.loc_scratch hpre hS hb (by omega)
  rcases hx with hx | hx | ⟨hT, hx⟩
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    rw [hle]
    refine ⟨qo, hqo, g 24, 3072, h8 ▸ e8, ?_, ?_⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    obtain rfl : j = 0 := by omega
    refine ⟨(24, 0, 1), htk, g taskG, 1, hAt, ?_, ?_⟩ <;> simp
  · obtain ⟨r, hr, hrc⟩ := hpl hT
    have hnw : pool.toNat + poolBytes ≤ 2 ^ 64 := hpre.2.2.2.1.2.1.2.2.2.1
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    refine ⟨(r, 0, poolBytes), hrc, pool, poolBytes, hr, ?_, ?_⟩ <;> dsimp only <;>
      rw [toNat_add_ofNat _ _ (by omega)] <;> omega

/-- **`q_eqTableS`'s `hak` at a call site**: the workers' array as at the entry at the cut stays so
through the leaf, whose writes are the stack's (`lim`), none of `PoolReady`'s bytes. -/
theorem arrKept_call (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} (hAs : Std A)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σ res resM A B p Sy lim clim [] = true)
    (hlimS : ∀ q ∈ lim, StackLim q = true) (h : BL.ArrKept m0 wp T st.data.dmem) :
    BL.ArrKept m0 wp T st1.data.dmem :=
  BL.ArrKept.keep (pool := pool) (cell := cell) (sc := sc) h
    (hm.sameOutside_within hA.wf (E.writes_of_call hok)) fun _ hq hf =>
      PoolFoot.not_stack hpre (E.stackLim_scratch hpre hS hAs hA.fixed hA.p.1 hlimS hq) hf

end

end

end ProverAsm.Bus.X64.Products.Q
