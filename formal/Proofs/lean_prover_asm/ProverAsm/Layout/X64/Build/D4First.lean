module

public import ProverAsm.Layout.X64.Build.D4Start

/-!
# From D4's start and the pages' buffer to the small fill's loop

`c5_small`: from D4's start (`c5`), a walk's leaf under `bigC` goes to the dispatch's head `cH4` and on by the memory
image's dispatch (`D4Big`, the large path); else the walk reaches `cP4` (`PP4`), the loop's head `cL4` before the first cell (`PL4`), or S5's start
`c6` with no cell (`P6`). `cP4_step`: from `cP4` to `cL4` with the first page, or to `c6`. No stop is reached: the
walks' stops are panics whose conditions are false (`bzhi_false`, `workers_false`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (Bufs Win)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **D4's facts at its start** (`Rest`'s: S4's buffers after the six tables' fills, `X4`, `TABLES` kept, `Win5`). -/
abbrev P5 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PF2 R₂ σs T sc pool wp k tb m0 M 6 g d ∧ X4D a M g d ∧ TabKeep m0 d ∧ Win5 a M g

/-- D4's outer memory, S4's. -/
abbrev Out4 (S : Nat) (σs : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (tb : BitVec 64)
    (m0 : MachineData) (a : BuildArgs) : BitVec 64 → Prop :=
  OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a

/-- At S5's start with `P6`, or a stop. -/
def Done6 (k S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) (st : MachineState) :
    Prop :=
  (∃ g, At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) c6
    (P6 R₂ σs T sc pool wp k tb m0 M a) g st) ∨ AtStop st

/-- **The facts at the dispatch's head** (`cH4`): S3's facts and S4's buffers after the six tables' fills, `KeepD4`,
the memory's four windows (`Win5`), and the memory of at least a block of cells. -/
abbrev PH4 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  (P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (b6 M) g d ∧ KeepD4 a M m0 g d) ∧ Win5 a M g ∧
    1024 ≤ a.mem.len

/-- **The memory image's dispatch** (D4's large path, from the dispatch's head `cH4`): to S5's start with `P6`, or a
stop. -/
def D4Big (k S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) : Prop :=
  ∀ g st, At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cH4
    (PH4 R₂ σs T sc pool wp k tb m0 M a) g st →
    Eventually (step1 Host.exe) (Done6 k S σs T pool wp sc tb a m0 R₂ M) st

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {R₂ : RtState → MachineData → Prop} {M : Model4}

omit [Host] in
/-- The regions of S3's are nonempty. -/
theorem rs3_pos : ∀ p ∈ rs3, 0 < p.2 := by decide

omit [Host] in
/-- A region below `rN` of a cut with S3's regions first, ghosts agreeing below `200`, is the source's. -/
theorem region_low {A B : Cut2} {exA exB : List (Nat × Nat)} (hA : A.rs = rs3 ++ exA) (hB : B.rs = rs3 ++ exB)
    {g g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) {r : Nat} (hr : r < rN) {x : BitVec 64 × Nat}
    (hx : (B.regions g')[r]? = some x) : (A.regions g)[r]? = some x ∧ 0 < x.2 := by
  refine ⟨(regionsX hA hB he hr).symm.trans hx, ?_⟩
  rw [Cut.regions_get, hB, List.getElem?_append_left hr] at hx
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact rs3_pos p (List.mem_of_getElem? hp)

/-- **No stop of the small fill's walks** from a cut whose panics are `pBzhi` and `pWorkers`. -/
theorem no_stop {A : Cut2} (hA : A.i ≠ 2362) {lf : Leaf} (h : leafD4Ok A lf = true) {j : Nat}
    (hj : lf.stop = .at j) (hjs : j ∈ stopSites) {env : Env} (hc : CondsOk env lf.conds) : False := by
  rcases leafD4_cases h with ⟨j', hj', -, -, hp⟩ | ⟨j', B, hj', hB, -⟩ | ⟨l, r, hj', -⟩
  · rw [hj] at hj'
    cases hj'
    obtain ⟨p, hp, hall⟩ := stop_panic hp hj hjs hc
    simp only [panicsD4, beq_iff_eq, hA, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact bzhi_false hall
    · exact workers_false hall
  · rw [hj] at hj'
    cases hj'
    obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ := cutD4_dom hB <;> revert hjs <;> decide
  · rw [hj] at hj'
    cases hj'

/-- **A walk of D4** reduces to its leaves, `leafD4Ok`'s. -/
theorem walkD4 (hp : Placed code k) {cuts : List Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) (hwk : leavesOk (run code jt cuts A.i A.S) (leafD4Ok A) = true)
    {Q : MachineState → Prop}
    (cont : ∀ lf, leafD4Ok A lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  unfold leavesOk at hwk
  revert hwk
  generalize hr : run code jt cuts A.i A.S = o
  rcases o with _ | lv
  · intro hwk
    cases hwk
  · intro hwk
    have hall := List.all_eq_true.mp hwk
    exact At2.walk hp hA hr (allOf_of_forall fun lf hl => leafGen_ret (leafD4_gen (hall lf hl)))
      (allOf_of_forall fun lf hl => cont lf (hall lf hl))

/-- **D4's facts carried to S5's start with no cell**: the memory empty, below a block. -/
theorem p6_empty {g : Nat → BitVec 64} {d : MachineData}
    (hP : P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (b6 M) g d) (hK : KeepD4 a M m0 g d)
    (h5 : Win5 a M g) (hl : a.mem.len = 0) : P6 R₂ σs T sc pool wp k tb m0 M a g d := by
  have e := memBuf4_len (M := M) (a := a) (by omega) 1
  rw [hl, memBuf4_zero] at e
  exact ⟨⟨1, Nat.one_pos, e ▸ hP⟩, hK.1, hK.2.1, h5⟩

/-- **From D4's start below a block of cells** (`c5`): to `cP4` with a page, to `cL4` before the first cell with
none, to `c6` with no cell; above, the dispatch's head `cH4` and on by the memory image's dispatch (`D4Big`). -/
theorem c5_small [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    (hbig : D4Big k S σs T pool wp sc tb a m0 R₂ M) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) c5 (P5 R₂ σs T sc pool wp k tb m0 M a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cP4 (PP4 R₂ σs T sc pool wp k tb m0 M a) g
        st2) ∨
      (∃ g, At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cL4 (PL4 R₂ σs T sc pool wp k tb m0 M a) g
        st2) ∨ Done6 k S σs T pool wp sc tb a m0 R₂ M st2) st := by
  obtain ⟨hP, hX, hT, h5⟩ := hA.p
  have hAr : c5.rs = rs3 ++ [] := (List.append_nil _).symm
  have hAo : c5.ro = c3.ro ++ [] := (List.append_nil _).symm
  have hAa : c5.aliases = c3.aliases ++ [] := (List.append_nil _).symm
  have hA0 : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) c5
      (P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (b6 M)) g st := { hA with p := hP }
  have hK : ∀ q, ArgBytes a m0 q → st.data.dmem.get? q = m0.dmem.get? q := fun q hq =>
    argBytes_kept h hS8 hAr rfl rfl hAo (fun _ h => absurd h List.not_mem_nil) hA0 hq
  have hA' : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) c5
      (fun g d => P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (b6 M) g d ∧ KeepD4 a M m0 g d) g st :=
    { hA with p := ⟨hP, hX, hT, hK⟩ }
  obtain ⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, -⟩, -⟩, h83, -, -, h87⟩ := hP.1
  have h165 : g 165 = addrOf ".LCPI325_1" := hP.2
  have hg3 : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel := ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  obtain ⟨h24, hlen64⟩ := start_memLen h hB
  replace hlen64 : a.mem.len < 2 ^ 64 := hlen64
  obtain ⟨hpb, hps, hcap⟩ := pages_vec h
  have h18 : g 18 = proveBuildLoc.exec m0 := hB.2.1
  refine walkD4 hp hA wkD4_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  have hlenv : (c5.envAt k g st.data).vars 24 = BitVec.ofNat 64 a.mem.len := h24
  rcases leafD4_path hl (by decide) with ⟨-, hb, hst, hw⟩ | ⟨j, hj, hjs⟩ | ⟨j, B, q, hj, hBj, hq, hcs, hg, hw⟩
  · -- the dispatch's head
    rw [hst] at hpc
    have hbig1 : 1024 ≤ a.mem.len := by
      have := smallC_true (cond_of hc hb)
      rwa [hlenv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at this
    have hok := leafD4_edge hl hst rfl (by decide)
    have hwin : Win5 a M (gOf (σE c5 cH4 lf.S) (c5.envAt k g st.data)) :=
      Win5.congr (fun c hc => gOf_low (σE_ge231 (A := c5) (B := cH4) (exB := []) rfl
        (fun _ h => absurd h List.not_mem_nil) rfl lf.S) _ (by omega)) h5
    refine (hbig _ st1 (edgeSmall4 h hS8 hRO (B := cH4) (exA := []) (exB := []) (alA := []) (alB := [])
      (rexA := []) hAr hAa rfl hAo (fun _ h => absurd h List.not_mem_nil) (List.append_nil _).symm
      (List.append_nil _).symm rfl (fun _ h => absurd h List.not_mem_nil) rfl hA' hm hpc hok.1 hw
      (fresh2_none (by decide)) (fun _ h => absurd h List.not_mem_nil)
      (P' := PH4 R₂ σs T sc pool wp k tb m0 M a) fun hP' hK' => ⟨⟨hP', hK'⟩, hwin, hbig1⟩)).mono
      fun _ h => .inr (.inr h)
  · exact (no_stop (by decide) hl hj hjs hc).elim
  have hw := hw rfl
  rw [hj] at hpc
  have hwin : Win5 a M (gOf (σE c5 B lf.S) (c5.envAt k g st.data)) :=
    Win5.congr (fun c hc => wins_of_way hq hg _ c hc) h5
  have hK1 := args_walk h hS8 hAr rfl hAo (fun _ h => absurd h List.not_mem_nil) hA0 hm hw hK
  have hsm : ∀ c ∈ q.1, c ∈ lf.conds := hcs
  have hjs : j ∉ stopSites := by
    rcases cutD4_dom hBj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ <;> decide
  have hok := leafD4_edge hl hj hBj hjs
  have hlen0 : lenZ.eval (c5.envAt k g st.data) = false → a.mem.len ≠ 0 := fun hz hl0 => by
    have := lenZ_false hz
    rw [hlenv, hl0] at this
    exact this rfl
  have hlen1 : lenZ.eval (c5.envAt k g st.data) = true → a.mem.len = 0 := fun hz => by
    have := lenZ_true hz
    rw [hlenv] at this
    have := congrArg BitVec.toNat this
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at this
  have hsmall : smallC.eval (c5.envAt k g st.data) = false → a.mem.len < 1024 := fun hz => by
    have := smallC_false hz
    rw [hlenv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at this
    exact this
  have hsize : (c5.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 a.mem.pages.size :=
    exec_load hAr h18 hK (by decide) hps
  rcases cutD4_dom hBj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · -- to `cP4`: a page
    obtain rfl := List.mem_singleton.mp hq
    have hsm1 := smallC_false (cond_of hc (hsm _ (by simp)))
    have hlt := hsmall (cond_of hc (hsm _ (by simp)))
    have hpz := pagesZ_false (cond_of hc (hsm (pagesZ, false) (by simp)))
    rw [hsize] at hpz
    have hs0 : 0 < a.mem.pages.size := Nat.pos_of_ne_zero fun h0 => hpz (by rw [h0]; rfl)
    have hcap0 : a.pagesCap ≠ 0 := by omega
    have hmb : (a.pagesBuf, 8 * a.pagesCap) ∈ memBlocks a := by simp [memBlocks, hcap0]
    have hmb' := memBlocks_taken hmb
    have harg : ∀ i < 8, ArgBytes a m0 (a.pagesBuf + BitVec.ofNat 64 i) := fun i hi =>
      .inr ⟨_, hmb, inR _ (by omega)⟩
    have h231 : gOf (σE c5 cP4 lf.S) (c5.envAt k g st.data) 231 = a.pagesBuf := by
      rw [gOf_of_sv (hg (231, .load 1 8 8) (by simp))]
      show (c5.envAt k g st.data).load 1 8 8 = _
      rw [exec_load hAr h18 hK (by decide) hpb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hnwb : NoWrap a.pagesBuf (8 * a.pagesCap) := (h.entry (taken_readsB (tb := tb) (m0 := m0) hmb')).1.1
    have hfr : Fresh2 m0 st1.data (Out4 S σs pool wp T sc tb m0 a) cP4
        (gOf (σE c5 cP4 lf.S) (c5.envAt k g st.data)) (pGen cP4) := by
      refine fresh_ro1 (p := rN) rfl (by decide) (by decide) (b := a.pagesBuf) (n := 8)
        (by rw [Cut.regions_get, show cP4.rs[rN]? = some (231, 8) from rfl, Option.map_some, h231])
        (fun i hi => by rw [hK1 _ (harg i hi)]; exact argBytes_some h (harg i hi))
        (by unfold NoWrap at hnwb ⊢; omega) (fun r2 b2 n2 hne hb2 _ => ?_)
        (fun i hi => argBytes_notOutF h (harg i hi))
      have hr : r2 < rN := by
        rcases Nat.lt_or_ge r2 (rN + 1) with h1 | h1
        · omega
        · have hl26 : cP4.rs.length = rN + 1 := rfl
          rw [Cut.regions_get, List.getElem?_eq_none (by rw [hl26]; exact h1)] at hb2
          cases hb2
      obtain ⟨hb2', hpos⟩ := region_low (A := c5) (B := cP4) hAr rfl (fun j hj => gOf_low (σE_ge (exB := [(231, 8)])
        rfl (by decide) lf.S) _ hj) hr hb2
      have hb2e : (c5.envAt k g st.data).regions[r2]? = some (b2, n2) := hb2'
      refine apart_of_bytes (by decide) hpos (by unfold NoWrap at hnwb ⊢; omega) (hA.wf.noWrap r2 _ _ hb2e)
        fun q h1 h2 => ?_
      obtain ⟨i, hi, rfl⟩ := inRange_eq h2
      exact taken_off3X h hS8 hA hAr rfl hg3 h83 h87 h165 hb3 hmb' hr hb2e hi
        (inRange_mono h1 (by omega))
    refine .done _ (.inl ⟨_, edgeSmall4 h hS8 hRO (exA := []) (exB := [(231, 8)]) (alA := []) (alB := [])
      (B := cP4) (rexA := []) hAr hAa rfl hAo (fun _ h => absurd h List.not_mem_nil) rfl (List.append_nil _).symm rfl
      (by decide) rfl hA' hm hpc hok.1 hw hfr (fun _ h => absurd h List.not_mem_nil)
      (P' := PP4 R₂ σs T sc pool wp k tb m0 M a) fun hP' hK' => ⟨⟨hP', hK', hwin, hlt⟩, h231, hs0⟩⟩)
  · exact absurd hq List.not_mem_nil
  · -- to `cL4`: no page, before the first cell
    obtain rfl := List.mem_singleton.mp hq
    have hlt := hsmall (cond_of hc (hsm _ (by simp)))
    have hpz := pagesZ_true (cond_of hc (hsm (pagesZ, true) (by simp)))
    rw [hsize] at hpz
    have hs0 : a.mem.pages.size = 0 := by
      have := congrArg BitVec.toNat hpz
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hps.1 (Nat.le_refl _))] at this
    have hn0 := hlen0 (cond_of hc (hsm (lenZ, false) (by simp)))
    have h232 : gOf (σE c5 cL4 lf.S) (c5.envAt k g st.data) 232 = 0 :=
      gOf_of_sv (hg (232, .lit 0) (by simp)) _
    have h233 : gOf (σE c5 cL4 lf.S) (c5.envAt k g st.data) 233 = 0 :=
      gOf_of_sv (hg (233, .lit 0) (by simp)) _
    refine .done _ (.inr (.inl ⟨_, edgeSmall4 h hS8 hRO (B := cL4) (exA := []) (exB := []) (alA := []) (alB := [])
      (rexA := []) hAr hAa rfl hAo (fun _ h => absurd h List.not_mem_nil) (List.append_nil _).symm
      (List.append_nil _).symm rfl (fun _ h => absurd h List.not_mem_nil) rfl hA' hm hpc hok.1 hw
      (fresh2_none (by decide)) (fun _ h => absurd h List.not_mem_nil)
      (P' := PL4 R₂ σs T sc pool wp k tb m0 M a) fun hP' hK' => ?_⟩))
    simp only [PL4]
    rw [h233, h232]
    exact ⟨⟨by rw [show (0 : BitVec 64).toNat = 0 from rfl, memBuf4_zero]; exact hP', hK', hwin, hlt⟩,
      by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega, .inl ⟨hs0, rfl⟩⟩
  · exact absurd hq List.not_mem_nil
  · exact absurd hq List.not_mem_nil
  · -- to `c6`: no cell
    obtain rfl := List.mem_singleton.mp hq
    have hl0 := hlen1 (cond_of hc (hsm (lenZ, true) (by simp)))
    refine .done _ (.inr (.inr (.inl ⟨_, edgeSmall4 h hS8 hRO (B := c6) (exA := []) (exB := []) (alA := []) (alB := [])
      (rexA := []) hAr hAa rfl hAo (fun _ h => absurd h List.not_mem_nil) (List.append_nil _).symm
      (List.append_nil _).symm rfl (fun _ h => absurd h List.not_mem_nil) rfl hA' hm hpc hok.1 hw
      (fresh2_none (by decide)) (fun _ h => absurd h List.not_mem_nil)
      (P' := P6 R₂ σs T sc pool wp k tb m0 M a) fun hP' hK' => p6_empty hP' hK' hwin hl0⟩)))

/-- **From the pages' buffer's first word** (`cP4`): to the loop's head `cL4` before the first cell with the first
page, or to `c6` with no cell. -/
theorem cP4_step [Fact (2 ≤ T)] (hp : Placed code k)
    (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cP4 (PP4 R₂ σs T sc pool wp k tb m0 M a) g
      st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cL4 (PL4 R₂ σs T sc pool wp k tb m0 M a) g
        st2) ∨ Done6 k S σs T pool wp sc tb a m0 R₂ M st2) st := by
  obtain ⟨⟨hP, hK4, h5, hlt⟩, h231, hs0⟩ := hA.p
  have hAr : cP4.rs = rs3 ++ [(231, 8)] := rfl
  have hAo : cP4.ro = c3.ro ++ [rN] := rfl
  have hAa : cP4.aliases = c3.aliases ++ [] := (List.append_nil _).symm
  have hrex : ∀ r ∈ [rN], rs3.length ≤ r := by decide
  have hA0 : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cP4
      (P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (b6 M)) g st := { hA with p := hP }
  have hA' : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cP4
      (fun g d => P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (b6 M) g d ∧ KeepD4 a M m0 g d) g st :=
    { hA with p := ⟨hP, hK4⟩ }
  obtain ⟨hB, -⟩ := hP.1.1.1
  obtain ⟨h24, hlen64⟩ := start_memLen h hB
  replace hlen64 : a.mem.len < 2 ^ 64 := hlen64
  refine walkD4 hp hA wkPD4_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafD4_path hl (by decide) with ⟨h0, -⟩ | ⟨j, hj, hjs⟩ | ⟨j, B, q, hj, hBj, hq, hcs, hg, -⟩
  · exact absurd h0 (by decide)
  · exact (no_stop (by decide) hl hj hjs hc).elim
  rw [hj] at hpc
  have hlenv : (cP4.envAt k g st.data).vars 24 = BitVec.ofNat 64 a.mem.len := h24
  have hwin : Win5 a M (gOf (σE cP4 B lf.S) (cP4.envAt k g st.data)) :=
    Win5.congr (fun c hc => wins_of_way hq hg _ c hc) h5
  have hjs : j ∉ stopSites := by
    rcases cutD4_dom hBj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ <;> decide
  have hok := leafD4_edge hl hj hBj hjs
  have hw : writesWithin lf.S lim4 = true := writes_lim4 hok.1 (by decide) (by decide)
  have hlen0 : lenZ.eval (cP4.envAt k g st.data) = false → a.mem.len ≠ 0 := fun hz hl0 => by
    have := lenZ_false hz
    rw [hlenv, hl0] at this
    exact this rfl
  have hlen1 : lenZ.eval (cP4.envAt k g st.data) = true → a.mem.len = 0 := fun hz => by
    have := lenZ_true hz
    rw [hlenv] at this
    have := congrArg BitVec.toNat this
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at this
  rcases cutD4_dom hBj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact absurd hq List.not_mem_nil
  · exact absurd hq List.not_mem_nil
  · -- to `cL4`: the first page, before the first cell
    obtain rfl := List.mem_singleton.mp hq
    have hn0 := hlen0 (cond_of hc (hcs (lenZ, false) (by simp)))
    have hb231 : (cP4.envAt k g st.data).base rN = a.pagesBuf := by
      show ((cP4.regions g)[rN]?.map (·.1)).getD 0 = _
      rw [Cut.regions_get, show cP4.rs[rN]? = some (231, 8) from rfl]
      exact h231
    have h232 : gOf (σE cP4 cL4 lf.S) (cP4.envAt k g st.data) 232 = a.pages 0 := by
      rw [gOf_of_sv (hg (232, .load rN 0 8) (by simp))]
      show (cP4.envAt k g st.data).load rN 0 8 = _
      rw [page0_load h hb231 hK4.2.2 hs0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h233 : gOf (σE cP4 cL4 lf.S) (cP4.envAt k g st.data) 233 = 0 :=
      gOf_of_sv (hg (233, .lit 0) (by simp)) _
    refine .done _ (.inl ⟨_, edgeSmall4 h hS8 hRO (B := cL4) (exA := [(231, 8)]) (exB := []) (alA := [])
      (alB := []) (rexA := [rN]) hAr hAa rfl hAo hrex (List.append_nil _).symm (List.append_nil _).symm rfl
      (fun _ h => absurd h List.not_mem_nil) rfl hA' hm hpc hok.1 hw (fresh2_none (by decide))
      (fun _ h => absurd h List.not_mem_nil) (P' := PL4 R₂ σs T sc pool wp k tb m0 M a) fun hP' hK' => ?_⟩)
    simp only [PL4]
    rw [h233, h232]
    exact ⟨⟨by rw [show (0 : BitVec 64).toNat = 0 from rfl, memBuf4_zero]; exact hP', hK', hwin, hlt⟩,
      by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega, .inr ⟨hs0, rfl⟩⟩
  · exact absurd hq List.not_mem_nil
  · exact absurd hq List.not_mem_nil
  · -- to `c6`: no cell
    obtain rfl := List.mem_singleton.mp hq
    have hl0 := hlen1 (cond_of hc (hcs (lenZ, true) (by simp)))
    exact .done _ (.inr (.inl ⟨_, edgeSmall4 h hS8 hRO (B := c6) (exA := [(231, 8)]) (exB := []) (alA := [])
      (alB := []) (rexA := [rN]) hAr hAa rfl hAo hrex (List.append_nil _).symm (List.append_nil _).symm rfl
      (fun _ h => absurd h List.not_mem_nil) rfl hA' hm hpc hok.1 hw (fresh2_none (by decide))
      (fun _ h => absurd h List.not_mem_nil) (P' := P6 R₂ σs T sc pool wp k tb m0 M a)
      fun hP' hK' => p6_empty hP' hK' hwin hl0⟩))

end

end

end ProverAsm.Layout.X64.Build
