module

public import ProverAsm.Layout.X64.Build.S2BWin

/-!
# `split_stack` (S2), its windows: the empty slices

From `c919` (`X919`) `split_stack` sets each of the `210` windows to the empty slice `(8, 0)`: `c919` to `c940`
(`c919_step`), the `vbroadcasti128` (`c940_step'`), `c941` to the vectorized loop's head (`c941_step`), and `13`
turns of `16` windows each (`cWinV_step`, `k < 12`). The windows' facts at a turn are `XWin`: the first `n` windows
`(8, 0)` (`WinE`).

- `noW_byte`: a byte a walk does not write;
- `WinE`, `XWin`, `XWin.blks`, `XWin.keep`;
- `winEdge`: an edge between two cuts of the windows;
- `c919_step`, `c940_step'`, `c941_step`, `cWinV_step`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- **A byte a walk does not write** (`noW`) holds the cut's. -/
theorem noW_byte [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {r o n : Nat}
    (hw : noW S r o n = true) {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hn : o + n ≤ sz)
    {i : Nat} (hi : i < n) : d.dmem.get? (b + BitVec.ofNat 64 (o + i)) = env.mem0.get? (b + BitVec.ofNat 64 (o + i)) := by
  rw [hm.mem r b sz hb (o + i) (by omega)]
  unfold memByte
  have := List.all_eq_true.mp hw i (List.mem_range.mpr hi)
  rw [beq_iff_eq] at this
  rw [this]

section
variable [Kraken.Labels]

/-- **Window `c` of the windows at `wa` the empty slice** `(8, 0)`. -/
def WinE (d : DataMem) (wa : BitVec 64) (c : Nat) : Prop :=
  UsizeAt d (off wa (16 * c)) 8 ∧ UsizeAt d (off wa (16 * c + 8)) 0

/-- **At a cut of the windows**: `X919`'s, the first `n` windows the empty slice. -/
def XWin (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (n : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  X919 σs T sc m0 a g σ d ∧ ∀ c < n, WinE d.dmem (g 173) c

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- What a cut of the windows asks of its blocks: the allocations' `Vec` buffers and the windows. -/
theorem XWin.blks {n : Nat}
    {g : Nat → BitVec 64} {σ : RtState} {d : MachineData} {A : Cut2} {k : Nat} (hAr : A.rs = rsB rsWin)
    (hx : XWin σs T sc m0 a n g σ d) : BlksB σs T sc m0 (A.envAt k g d) [(rD + 3, 0, 3360)] g σ d := by
  refine ⟨(X829.blks (env := A.envAt k g d) hx.1.1.1).1, fun q hq => ?_⟩
  have hb : Blk σs T sc m0 (gbOf g) (g 173, 3360) σ d :=
    hx.1.2.1.1 _ (List.mem_append_right _ (List.mem_singleton_self _)) (by show 0 < 3360; decide)
  refine ⟨_, hb, inRange_of_inLim (b := g 173) (n := 3360) ?_ hb.1.1.2.2.2.1 (Nat.le_refl _) hq⟩
  show (A.regions g)[rD + 3]? = _
  rw [Cut.regions_get, hAr]
  rfl

/-- **`X919` across a walk of a cut of the windows** that keeps the blocks handed out and `TABLES`' buffers. -/
theorem X919.walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rsB rsWin) (hAd : A.dirty = dirtyS2 true true ++ [(rD + 3, 0, 3360)])
    (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel) {σ : RtState} (hx : X919 σs T sc m0 a g σ st.data)
    {S' : SState} (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' (limS2 A) = true)
    (hkb : KeepsB σs T sc m0 σ σ st.data st1.data) (hgp : gPowBlocks st1.data.dmem = gPowBlocks st.data.dmem) :
    X919 σs T sc m0 a g σ st1.data := by
  obtain ⟨hx907, hbl, hg22⟩ := hx
  have hwin : ∀ q, InLim (A.envAt k g st.data) [(rD + 3, 0, 3360)] q → InRange (g 173) 3360 q := fun q hq =>
    inRange_of_inLim (b := g 173) (n := 3360) (by
      show (A.regions g)[rD + 3]? = _
      rw [Cut.regions_get, hAr]
      rfl) (hbl.1 _ (List.mem_append_right _ (List.mem_singleton_self _)) (by show 0 < 3360; decide)).1.1.2.2.2.1 (Nat.le_refl _) hq
  refine ⟨X907.keep hx907 hkb (fun _ h => h) hgp fun ps hpb hle => pairsB_walk h hS8 hA hAr hAd hg56 hx907.1 hpb hle
    (fun q hq hin => ?_) hm hw, hbl.keep hkb (fun _ h => h) hgp, hg22⟩
  have hap := List.pairwise_append.mp hbl.2
  obtain ⟨j, hj, rfl⟩ := inRange_eq hin
  exact hap.2.2 (g 166, 24 * (g 167).toNat) (by simp [blksPairs]) _ (List.mem_singleton_self _) _
    (inR _ (by have := Nat.mul_le_mul_left 24 hle; omega)) (hwin _ hq)

/-- **An edge between two cuts of the windows** (every region inherited, no new ghost): `X919` on, the first `n'`
windows the empty slice after the walk. -/
theorem winEdge (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {A B : Cut2}
    (hAr : A.rs = rsB rsWin) (hAd : A.dirty = dirtyS2 true true ++ [(rD + 3, 0, 3360)])
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hAl : A.S.aliases.lookup (.label ".LCPI325_1") = some (rD + 2, 0))
    (hin : dirtyIn A = true) (hBr : B.rs = rsB rsWin)
    (hBb : B.bounds = boundsD ++ []) (hBa : B.aliases = aliasD ++ alC) {n n' : Nat} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : AtB (k := k) S σs T pool wp tb sc m0 R A (XWin σs T sc m0 a n) g st) {lf : Leaf}
    (hm : Match (A.envAt k g st.data) lf.S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hσ : σIs (σB { B := B } lf.S) [] = true) (hpB : pB (σB { B := B } lf.S) [] A B = rD + 4)
    (hok : edgeOk2 (σB { B := B } lf.S) A B (pB (σB { B := B } lf.S) [] A B) lf.S (limS2 A) = true)
    (hcov : (covL A (pB (σB { B := B } lf.S) [] A B) A.dirty).all (covered (σB { B := B } lf.S) [] A B) = true)
    (hW : ∀ σ, XWin σs T sc m0 a n g σ st.data → ∀ c < n', WinE st1.data.dmem (g 173) c) :
    AtB (k := k) S σs T pool wp tb sc m0 R B (XWin σs T sc m0 a n') g st1 := by
  obtain ⟨⟨⟨hB, -⟩, -⟩, -, -, -, -⟩ := id hA.p
  have hg' : gOf (σB { B := B } lf.S) (A.envAt k g st.data) = g := σIs_nil hσ _
  have h165 : g 165 = addrOf ".LCPI325_1" := by
    rw [← lcpi1_base hA.m hAl]
    unfold Env.base
    rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr]
    rfl
  have hb := fun σ (hx : XWin σs T sc m0 a n g σ st.data) => XWin.blks (k := k) hAr hx
  have := edgeB (e := { B := B }) (X := XWin σs T sc m0 a n) (X' := XWin σs T sc m0 a n')
    (xs := rsWin) (ys := rsWin) (dx := [(rD + 3, 0, 3360)]) (ax := alC) (bx := []) h hS8 hRO hAr hAd hAa hin hBr hBb
    hBa hA hb hm hpc (fun _ h => absurd h List.not_mem_nil) hok hcov
    (by rw [hpB]; exact fresh2_none (by rw [hBr]; decide)) ?_ (fun _ h => absurd h List.not_mem_nil)
    fun σ _ hx hkb _ hgp => ?_
  · rwa [hg'] at this
  · intro q hq
    simp only [alC, List.mem_singleton] at hq
    subst hq
    show addrOf ".LCPI325_1" = ((B.regions _)[rD + 2]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
    rw [Cut.regions_get, hBr, show (rsB rsWin)[rD + 2]? = some (165, 16) from rfl, Option.map_some,
      Option.map_some, Option.getD_some, hg', h165]
    simp
  · rw [hg']
    exact ⟨X919.walk h hS8 hA hAr hAd hB.2.2.2.1 hx.1 hm (writes_of_edgeOk2' hok) hkb hgp, hW σ hx⟩

/-- `XWin`'s windows from the leaf: the first `n` kept, as `noW` says; windows `lo` to `hi - 1` written, as
`winsIn` says. -/
theorem winsE_leaf {A : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}
    (hm : Match (A.envAt k g st.data) S' st1.data) (hAr : A.rs = rsB rsWin) {n lo hi : Nat}
    (hold : ∀ c < n, WinE st.data.dmem (g 173) c) (hn : 16 * n ≤ 3360) (hnw : noW S' (rD + 3) 0 (16 * n) = true)
    (hhi : 16 * hi ≤ 3360) (hw : winsIn S' lo hi = true) :
    ∀ c < hi, (c < n ∨ lo ≤ c) → WinE st1.data.dmem (g 173) c := by
  have hreg : (A.envAt k g st.data).regions[rD + 3]? = some (g 173, 3360) := by
    show (A.regions g)[rD + 3]? = _
    rw [Cut.regions_get, hAr]
    rfl
  intro c hc hcs
  rcases hcs with hcn | hlo
  · have keep : ∀ o, o + 8 ≤ 16 * n → ∀ {x : Nat}, UsizeAt st.data.dmem (off (g 173) o) x →
        UsizeAt st1.data.dmem (off (g 173) o) x := fun o ho x hu =>
      ProverAsm.Runtime.usizeAt_congr hu fun i hi => by
        unfold off
        rw [addr_add]
        have := noW_byte hm hnw hreg (by omega) (show o + i < 16 * n by omega)
        rw [Nat.zero_add] at this
        exact this
    exact ⟨keep _ (by omega) (hold c hcn).1, keep _ (by omega) (hold c hcn).2⟩
  · have hj := List.all_eq_true.mp hw (c - lo) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true] at hj
    rw [show lo + (c - lo) = c by omega] at hj
    exact ⟨usize_of_words hm hj.1 hreg (by omega) rfl, usize_of_words hm hj.2 hreg (by omega) rfl⟩

omit [Host] in
theorem c919_dirty : c919.dirty = dirtyS2 true true ++ [(rD + 3, 0, 3360)] := rfl
omit [Host] in
theorem c919_dirtyIn : dirtyIn c919 = true := by decide +kernel
omit [Host] in
theorem c919_alookup : c919.aliases.lookup inTaskS = some (4, 0) := aliasD_lookup alC
omit [Host] in
theorem c940_rs : c940.rs = rsB rsWin := rfl
omit [Host] in
theorem c940_bounds : c940.bounds = boundsD ++ [] := rfl
omit [Host] in
theorem c940_aliases : c940.aliases = aliasD ++ alC := rfl
omit [Host] in
theorem c940_dirty : c940.dirty = dirtyS2 true true ++ [(rD + 3, 0, 3360)] := rfl
omit [Host] in
theorem c941_rs : c941.rs = rsB rsWin := rfl
omit [Host] in
theorem c941_dirty : c941.dirty = dirtyS2 true true ++ [(rD + 3, 0, 3360)] := rfl
omit [Host] in
theorem c941_dirtyIn : dirtyIn c941 = true := by decide +kernel
omit [Host] in
theorem c941_alookup : c941.aliases.lookup inTaskS = some (4, 0) := aliasD_lookup alC
omit [Host] in
theorem cWinV_rs (j : Nat) : (cWinV j).rs = rsB rsWin := rfl
omit [Host] in
theorem cWinV_bounds (j : Nat) : (cWinV j).bounds = boundsD ++ [] := rfl
omit [Host] in
theorem cWinV_aliases (j : Nat) : (cWinV j).aliases = aliasD ++ alC := rfl
omit [Host] in
theorem cWinV_dirty (j : Nat) : (cWinV j).dirty = dirtyS2 true true ++ [(rD + 3, 0, 3360)] := rfl
omit [Host] in
theorem cWinV_dirtyIn (j : Nat) : dirtyIn (cWinV j) = true :=
  (dirtyIn_eq (B := cWinV 0) rfl rfl).trans (by decide +kernel)
omit [Host] in
theorem cWinV_alookup (j : Nat) : (cWinV j).aliases.lookup inTaskS = some (4, 0) := aliasD_lookup alC
omit [Host] in
theorem cWinV_lcpi (j : Nat) : (cWinV j).S.aliases.lookup (.label ".LCPI325_1") = some (rD + 2, 0) :=
  (by decide +kernel : (cWinV 0).S.aliases.lookup (.label ".LCPI325_1") = some (rD + 2, 0))

omit [Host] in
/-- **A walk of a cut of the windows to one edge** (`edgeTo A tgt lf i [] (rD + 4)`): its parts. -/
theorem winEdge_parts {A : Cut2} {tgt : Nat → Option EdgeB} {lf : Leaf} {i : Nat} {B : Cut2}
    (htgt : tgt i = some { B := B }) (hl : leafOkB A tgt (limS2 A) lf = true)
    (hE : edgeTo A tgt lf i [] (rD + 4) = true) (hst : stopSites.contains i = false) :
    lf.stop = .at i ∧ σIs (σB { B := B } lf.S) [] = true ∧ pB (σB { B := B } lf.S) [] A B = rD + 4 ∧
      edgeOk2 (σB { B := B } lf.S) A B (pB (σB { B := B } lf.S) [] A B) lf.S (limS2 A) = true ∧
      (covL A (pB (σB { B := B } lf.S) [] A B) A.dirty).all (covered (σB { B := B } lf.S) [] A B) = true := by
  unfold edgeTo atI at hE
  simp only [Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨hs, hσ⟩, hpB⟩ := hE
  unfold σAt at hσ
  unfold pAt at hpB
  rw [hs] at hσ hpB
  simp only [htgt, Option.map_some, Option.getD_some] at hσ hpB
  rcases leafOkB_cases hl with ⟨i', hs', hi, -⟩ | ⟨i', e, hs', hi, he, hok, hcov⟩ | ⟨l, e, hs', -⟩
  · rw [hs] at hs'
    cases hs'
    rw [hst] at hi
    cases hi
  · rw [hs] at hs'
    cases hs'
    rw [htgt] at he
    cases he
    exact ⟨hs, hσ, hpB, hok, hcov⟩
  · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

/-- **`c919` to `c940`**: the windows' pointer kept at `80(%rsp)`. -/
theorem c919_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hw : walkOkBG c919 tgt919 f919 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R c919 (XWin σs T sc m0 a 0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      AtB (k := k) S σs T pool wp tb sc m0 R c940 (XWin σs T sc m0 a 0) g st2) st := by
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, -, hpc⟩ := hh
  obtain ⟨hs, hσ, hpB, hok, hcov⟩ := winEdge_parts (B := c940) rfl hl hf (by decide)
  rw [hs] at hpc
  exact .done _ (winEdge h hS8 hRO c919_rs c919_dirty c919_alookup (by decide +kernel) c919_dirtyIn c940_rs
    c940_bounds c940_aliases hA hm hpc hσ hpB hok hcov fun _ _ c hc => absurd hc (Nat.not_lt_zero _))

/-- **`vbroadcasti128`** (`c940` to `c941`): no byte written. -/
theorem c940_step' (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtB (k := k) S σs T pool wp tb sc m0 R c940 (XWin σs T sc m0 a 0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      AtB (k := k) S σs T pool wp tb sc m0 R c941 (XWin σs T sc m0 a 0) g st2) st := by
  obtain ⟨⟨⟨hB, -⟩, -⟩, -, -, -, h87⟩ := id hA.p
  refine c940_step hp h hA h87 fun st' hm => ?_
  have hw : writesWithin S941 (limS2 c940) = true := by decide +kernel
  refine PR.stepK hA.p (fun _ _ => rfl) hm.df (hm.kept_ro hA.wf) fun σ ⟨⟨hr, hG⟩, hx⟩ hbuf => ?_
  obtain ⟨hr', hkb, -, hgp⟩ := runB_walk h hS8 hRO hA c940_rs c940_dirty hB.2.2.2.1 hr
    (XWin.blks (k := k) c940_rs hx).1 (XWin.blks (k := k) c940_rs hx).2 hm hw
  refine ⟨⟨hr', gbuf_walkB h hS8 hA c940_rs c940_dirty hB.2.2.2.1 (XWin.blks (k := k) c940_rs hx).1
    (XWin.blks (k := k) c940_rs hx).2 hG hbuf hm hw⟩, ?_⟩
  exact ⟨X919.walk h hS8 hA c940_rs c940_dirty hB.2.2.2.1 hx.1 hm hw hkb hgp,
    fun c hc => absurd hc (Nat.not_lt_zero _)⟩

/-- **`c941` to the windows' loop** (`cWinV 0`). -/
theorem c941_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hw : walkOkBG c941 tgt941 f941 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R c941 (XWin σs T sc m0 a 0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      AtB (k := k) S σs T pool wp tb sc m0 R (cWinV 0) (XWin σs T sc m0 a 0) g st2) st := by
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, -, hpc⟩ := hh
  obtain ⟨hs, hσ, hpB, hok, hcov⟩ := winEdge_parts (B := cWinV 0) rfl hl hf (by decide)
  rw [hs] at hpc
  exact .done _ (winEdge h hS8 hRO c941_rs c941_dirty c941_alookup (by decide +kernel) c941_dirtyIn (cWinV_rs 0)
    (cWinV_bounds 0) (cWinV_aliases 0) hA hm hpc hσ hpB hok hcov fun _ _ c hc => absurd hc (Nat.not_lt_zero _))

/-- **A turn of the windows' loop** (`cWinV j`, `j < 12`): windows `16 j` to `16 j + 15` the empty slice, on to
`cWinV (j + 1)`. -/
theorem cWinV_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {j : Nat} (hj : j < 12)
    (hw : walkOkBG (cWinV j) (tgtWinV j) (fWinV j) = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cWinV j) (XWin σs T sc m0 a (16 * j)) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      AtB (k := k) S σs T pool wp tb sc m0 R (cWinV (j + 1)) (XWin σs T sc m0 a (16 * (j + 1))) g st2) st := by
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, -, hpc⟩ := hh
  unfold fWinV at hf
  simp only [hj, ↓reduceIte] at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨⟨hwin, hnw⟩, -⟩, hE⟩ := hf
  obtain ⟨hs, hσ, hpB, hok, hcov⟩ := winEdge_parts (B := cWinV (j + 1)) (tgt := tgtWinV j) rfl hl hE (by decide)
  rw [hs] at hpc
  refine .done _ (winEdge h hS8 hRO (cWinV_rs j) (cWinV_dirty j) (cWinV_alookup j) (cWinV_lcpi j)
    (cWinV_dirtyIn j) (cWinV_rs (j + 1)) (cWinV_bounds (j + 1)) (cWinV_aliases (j + 1)) hA hm hpc hσ hpB hok hcov
    fun σ hx c hc => ?_)
  rw [show 256 * j = 16 * (16 * j) by omega] at hnw
  exact winsE_leaf hm (cWinV_rs j) hx.2 (by omega) hnw (show 16 * (16 * j + 16) ≤ 3360 by omega) hwin c
    (by omega) (by omega)

end

end

end ProverAsm.Layout.X64.Build
