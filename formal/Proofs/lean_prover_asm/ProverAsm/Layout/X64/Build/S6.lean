module

public import ProverAsm.Layout.X64.Build.S6Walks
public import ProverAsm.Layout.X64.Build.S6Facts
public import ProverAsm.Layout.X64.Build.EdgeGen

/-!
# The build's end (S6): its steps

S6 runs from `c7` (2584) with `P7` to the fragment's stop `c8` (2656). Its first step frees the windows' block
(`free(80(%rsp))` at 2585, back at `cF7`, 2586): the block is S2's, handed out along the fragment and none of
`TABLES`' buffers, so the runtime takes it back (`RunOk.free`). From `cF7` on the windows' region `rWin` is the
runtime's to write, so a later call lists it among its callee's ranges (`callEff_lim`), and S4's buffers are stated
without the windows (`Bufs6`).

- `leafS6_gen`, `leafS6_call`: what a leaf `leafS6Ok` accepts;
- `σGen_ge3`: an edge's or a call's ghosts into a cut with S3's regions are from `231`;
- `Blocks6`, `PF7`: S2's output and input words' buffers handed out, and the facts at `cF7`;
- `c7_step`: **from `c7` to `cF7`**, the windows' block freed.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Model.Witness.Columns (Bufs)

set_option Elab.async false

@[expose] public section

/-! ## The leaves -/

/-- A leaf `leafS6Ok` accepts is one `leafGen` accepts over S6's cuts and calls. -/
theorem leafS6_gen {A : Cut2} {lf : Leaf} (h : leafS6Ok A lf = true) : leafGen cut6 callS6 [] A lf = true := by
  unfold leafS6Ok at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- **A call leaf `leafS6Ok` accepts**: RSP at the return address's slot, back at the cut's `ret`, its call's
check (`callS6`). -/
theorem leafS6_call {A : Cut2} {cs : List (SBool × Bool)} {S : SState} {l : Label} {r : Nat}
    (h : leafS6Ok A ⟨cs, S, .call l r⟩ = true) :
    S.reg .rsp = some (.ptr 0 0) ∧ r = A.ret ∧ callS6 A l r S = true := by
  rcases leafGen_cases (leafS6_gen h) with ⟨j, hs, -⟩ | ⟨j, B, hs, -⟩ | ⟨l', r', hs, hrsp, hr, hc⟩ | ⟨j, hs, -⟩
  · cases hs
  · cases hs
  · cases hs
    exact ⟨hrsp, hr, hc⟩
  · cases hs

/-- **A walk of S6** reduces to its leaves. -/
theorem walkS6 [Host] {k : Nat} (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 8 Out H A P g st) {lv : List Leaf}
    (hw : run code jt cuts6 A.i A.S = some lv) (hok : leavesOk (some lv) (leafS6Ok A) = true)
    {Q : MachineState → Prop}
    (cont : ∀ lf ∈ lv, leafS6Ok A lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hall : ∀ lf ∈ lv, leafS6Ok A lf = true := fun lf hlf => List.all_eq_true.mp hok lf hlf
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => leafGen_ret (leafS6_gen (hall lf hlf)))
    (allOf_of_forall fun lf hlf => cont lf hlf (hall lf hlf))

/-- **An edge's or a call's ghosts into a cut with S3's regions** are from `231`: its registers' and frame
words' ghosts from `231` on, and no region of its own. -/
theorem σGen_ge3 {B : Cut2} (hBr : B.rs = rs3) {p : Nat} (hp : rN ≤ p) (S : SState) :
    ∀ q ∈ σGen B p S, 231 ≤ q.1 := by
  intro q hq
  unfold σGen at hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hq
    split at hx
    · split at hx
      · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp hx
        dsimp only
        omega
      · cases hx
    · rename_i r _
      split at hx
      · rename_i hpr
        split at hx
        · rename_i j n hj
          rw [hBr, List.getElem?_eq_none (by rw [rs3_len]; exact Nat.le_trans hp hpr)] at hj
          cases hj
        · cases hx
      · cases hx
    · cases hx
  · obtain ⟨w, -, hw⟩ := List.mem_filterMap.mp hq
    split at hw
    · split at hw
      · rename_i hj
        cases hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        dsimp only
        omega
      · cases hw
    · cases hw

/-- **The windows' `free`'s writes are S3's dirty ranges**: `c7`'s, its walk's (the frame, `IN_TASK`) and the
windows'. -/
theorem lim7_sub : ∀ q ∈ c7.dirty ++ limGen c7 ++ [(rWin, 0, 16 * nCols)], ∃ q' ∈ dirty3,
    q'.1 = q.1 ∧ q'.2.1 ≤ q.2.1 ∧ q.2.2 ≤ q'.2.2 := by
  decide

/-! ## The facts after the windows' `free` -/

section
variable [Kraken.Labels]

/-- **S2's output and input words' buffers** (ghosts 98 and 99) at `σ` in `d`: handed out along the fragment (the
blocks given back `tk`), none of `TABLES`' buffers. -/
def Blocks6 (σs : RtState) (T : Nat) (sc : Scratches) (tk : List (BitVec 64 × Nat)) (m0 : MachineData)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  FreshB σs T sc tk σ m0 (g 98, 864) d ∧ FreshB σs T sc tk σ m0 (g 99, 648) d ∧
    (g 98, 864) ∉ gPowBlocks d.dmem ∧ (g 99, 648) ∉ gPowBlocks d.dmem

/-- S2's blocks at S3 without the windows are S6's. -/
theorem Blocks3.blocks6 {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {g : Nat → BitVec 64}
    {σ : RtState} {d : MachineData} (h : Blocks3 σs T sc m0 g σ d) : Blocks6 σs T sc [] m0 g σ d :=
  ⟨h.1, h.2.1, h.2.2.2 _ List.mem_cons_self, h.2.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

end

section
variable [Host]

/-- **The facts after the windows' `free`** (`cF7`): `PR`'s with the runtime `R₂`, S2's output and input words'
buffers (`Blocks6`) and S4's buffers at the build's end without the windows (`Bufs6`) for some positive chunk,
`.LCPI325_1` at ghost 165; the model's links (`X4D`), `TABLES` kept (`TabKeep`) and the pages' buffer as at the start
(`PagesKept`). -/
def PF7 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  (∃ chunk, 0 < chunk ∧
    PR (fun σ d => R₂ σ d ∧ Blocks6 σs T sc [] m0 g σ d ∧ Bufs6 σs T sc [] m0 M.ba (bufsEnd chunk M a) g σ d)
      σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ g 165 = addrOf ".LCPI325_1") ∧
    X4D a M g d ∧ TabKeep m0 d ∧ PagesKept a m0 d

end

/-! ## The windows' `free` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {M : Model4}

/-- **From S6's start** (`c7`): the windows' block freed (`free` at 2585, back at `cF7`): it is S2's, handed out
along the fragment, none of `TABLES`' buffers, so the runtime takes it back (`RunOk.free`); the call's writes are the
runtime's, the callee's stack and the block, the windows' region (`callEff_lim`). -/
theorem c7_step [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Sf : Nat} (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a)
      (RunD rt σs T pool wp cell sc m0 (tkB a)))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False) c7
      (fun g d => P7 (RunD rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 M a g d ∧ PagesKept a m0 d)
      g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False)
      cF7 (PF7 (RunD rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 M a) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨⟨chunk, hc, hPB⟩, hX4, hTK, hgw⟩, hPK⟩ := hA.p
  obtain ⟨hPR, h165⟩ := hPB
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, -, hB4⟩, hbuf⟩, h23⟩, h83, h86, hT, h87⟩ := id hPR
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hstk := h.rtPre.1
  have htk : ∀ x ∈ tkB a, x ∈ a.taken := fun _ hx => tkB_sub hx
  have hok := wk7_ok
  rw [wk7] at hok
  refine walkS6 hp hA wk7 hok fun lf hlf hl st1 hh => ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc⟩ := hh
  obtain ⟨hrsp, -, hcall⟩ := leafS6_call hl
  have hcall' : wk7.S0.reg .rdi = some (.ptr rWin 0) ∧ callGen [] [(rWin, 0, 16 * nCols)] c7 cF7 wk7.S0 = true := by
    unfold callS6 at hcall
    simp only [show ("free" == "free") = true from rfl, show (2586 == 2586) = true from rfl, Bool.and_self,
      ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcall
    exact hcall
  obtain ⟨hrdi, hcg⟩ := hcall'
  have hok2 : callOk2 (σGen cF7 rN wk7.S0) [] [] c7 cF7 rN wk7.S0 (limGen c7) [(rWin, 0, 16 * nCols)] [] = true := by
    unfold callGen at hcg
    simp only [Bool.and_eq_true] at hcg
    exact hcg.1
  have hcov : (c7.dirty ++ c3.dirty ++ [(rWin, 0, 16 * nCols)]).all (covered [] [] c7 cF7) = true := by
    unfold callGen at hcg
    simp only [Bool.and_eq_true] at hcg
    exact hcg.2
  have hw4 : writesWithin wk7.S0 lim4 = true := writes_call_lim4 hcg rfl rfl
  have hrs0 : c7.rs[0]? = some (17, 2888 + 8) := rfl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hr1, hb31, hkb1, -, hgp1⟩ := run3_walk h hS8 hRO hA rfl hg.2.2 hr hb3 hm (writesWithin_mono hw4 lim4_sub3)
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hpre := hRO.pre hr1 hk0 hrsp1 hSf
  have hla : LiveApart σ st1.data.dmem := hpre.2.2.1
  -- the windows' block: S2's, handed out along the fragment, none of `TABLES`' buffers
  have hW : FreshB σs T sc [] σ m0 (g 173, 16 * nCols) st1.data := hb31.2.2.1
  have hWg : (g 173, 16 * nCols) ∉ gPowBlocks st1.data.dmem :=
    hb31.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hrdi1 : reg st1.data .rdi = g 173 := by
    have h1 := hm.regs _ _ hrdi
    simp only [Sym.eval] at h1
    rw [base3X (ex := []) (by rw [List.append_nil]; rfl) st.data
      (show rs3[rWin]? = some (173, 16 * nCols) from rfl)] at h1
    simpa using h1
  have hPc : FreePre rt Sf σ (16 * nCols) st1.data ∧ st1.data.df = false :=
    ⟨⟨hpre, .inr (hrdi1 ▸ ⟨hW.1.1, (hla.2.2 _ hW.1.1).1, (hla.2.2 _ hW.1.1).2.1⟩)⟩, hm.df.trans hB.1⟩
  have hσ : ∀ q ∈ σGen cF7 rN wk7.S0, 231 ≤ q.1 := σGen_ge3 rfl (Nat.le_refl _) _
  refine (At2.callS (Stp := AtStop) (B := cF7) (res := []) (resM := []) (p := rN) (cp := [])
    (Rc := fun q => (σ.own q ∨ scratch st1.data Sf q ∨ (st1.data.dmem.get? q).isNone) ∧
      ¬ InLim (c7.envAt k g st.data) [(rWin, 0, 16 * nCols)] q)
    (H' := fun _ _ => False) (P' := PF7 (RunD rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 M a) hA hm hpc
    (Qc := fun m m' => FreePost rt Sf σ (16 * nCols) m m' ∧ m'.df = false)
    (fun m hm => (hfree σ (16 * nCols) m hm).mono fun _ h => .inl h) hPc rfl hok2 fun st2 hq => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, h⟩) id
  obtain ⟨⟨σ', hpost⟩, hdf2⟩ := hq
  rcases hpost with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (hrdi1 ▸ h0) (hla.2.2 _ hW.1.1).2.2.1
  rw [hrdi1] at hpost hlive
  set g'' := gC (σGen cF7 rN wk7.S0) [] [] (c7.envAt k g st.data) st2.data with hg''
  have he : ∀ j < 231, g'' j = g j := fun j hj =>
    (gC_gok _ _ _ _ st2.data j (by simp [exOf])).trans (gOf_low (fun q hq => Nat.le_trans (by omega) (hσ q hq)) _ hj)
  have h87'' : g'' 87 = addrOf ".LCPI325_0" := (he 87 (by omega)).trans h87
  have h165'' : g'' 165 = addrOf ".LCPI325_1" := (he 165 (by omega)).trans h165
  have hk12 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hbW : (c7.envAt k g st.data).regions[rWin]? = some (g 173, 16 * nCols) := by
    show (c7.regions g)[rWin]? = _
    rw [Cut.regions_get, show c7.rs = rs3 from rfl, show rs3[rWin]? = some (173, 16 * nCols) from rfl,
      Option.map_some]
  have hinW : ∀ q, InRange (g 173) (16 * nCols) q → InLim (c7.envAt k g st.data) [(rWin, 0, 16 * nCols)] q :=
    fun q hq => by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      have hr : (g 173).toNat ≤ (g 173 + BitVec.ofNat 64 j).toNat ∧
          (g 173 + BitVec.ofNat 64 j).toNat < (g 173).toNat + 16 * nCols := range_of_addr hW.1.2.2.2.1 hj
      refine ⟨(rWin, 0, 16 * nCols), List.mem_singleton_self _, g 173, 16 * nCols, hbW, ?_, ?_⟩
      · show (g 173).toNat + 0 ≤ _
        omega
      · exact hr.2
  refine ⟨callEff_lim hpost hk0
      (fun _ ha => by
        rcases hRO.own hr1 ha with h1 | h1 | ⟨x, hx, hin⟩
        · exact .inl (.inl h1)
        · exact .inr h1
        · exact .inl (.inr (.inl ⟨x, htk x hx, hin⟩)))
      (fun _ ha => .inl (.inl (outB_below h hS8 (Fragment.callee_scratch hstk hSf hrsp1 ha).1)))
      hinW (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hrb i hi hn hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _),
    alias3 hA rfl rfl (B := cF7) rfl (fun j hj => he j (by omega)) h87'' h165'' st2.data,
    bounds3 h hA (B := cF7) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ?_⟩
  · -- a byte of S3's regions off the windows' is none of the runtime's and off the callee's stack
    obtain ⟨ho, hbel⟩ := rs3_off h hS8 hRO hA rfl rfl hg h83 h87 h165 hr1 hla hb31 hrb hi
    rcases hh with hh | hh
    · exact ho hh
    · exact hbel (Fragment.callee_scratch hstk hSf hrsp1 hh).1
  · -- the source's dirty ranges, its writes and the callee's are `cF7`'s dirty ranges
    rcases hq with hq | hq
    · exact .inl (inLim_sub (regions3 rfl rfl fun j hj => he j (by omega)) (fun q hq => lim7_sub q hq) hq)
    · exact hq.elim
  · -- the facts at `cF7`
    obtain ⟨hR', hkb⟩ := hRO.free hSf hr1 hk0 hrsp1 (hW.mono fun _ h => absurd h List.not_mem_nil) hWg hpost hlive
    have hk2 : Kept st.data.dmem st2.data.dmem := hk.trans hk12
    have hkeep : ∀ x ∈ σ.live, x ≠ (g 173, 16 * nCols) → x ∈ σ'.live := fun x hx hne' => by
      rw [hlive]
      exact (List.mem_erase_of_ne hne').mpr hx
    have hgp2 : gPowBlocks st2.data.dmem = gPowBlocks st1.data.dmem :=
      gPow_call h hS8 hRO htk hSf hr1 hrsp1 hpost fun q hq =>
        .inr (.inl ⟨_, hW.mono fun _ h => absurd h List.not_mem_nil, hq⟩)
    -- the call changes no byte of a live block other than the windows', off the callee's stack
    have hnot : ∀ {x : BitVec 64 × Nat}, x ∈ σ.live → x ≠ (g 173, 16 * nCols) →
        (∀ q, InRange x.1 x.2 q → ¬ scratch st1.data Sf q) → ∀ i < x.2,
        st2.data.dmem.get? (x.1 + BitVec.ofNat 64 i) = st1.data.dmem.get? (x.1 + BitVec.ofNat 64 i) :=
      fun {x} hx hne hns i hi => hpost.2.2.2.1 _ fun hq => by
        rcases hq with ho | hs | hg | hn
        · exact hla.1 x hx i hi ho
        · exact hns _ (inR _ hi) hs
        · exact live_apart hla hx hW.1.1 hne (inR _ hi) hg
        · have := (hla.2.2 x hx).1 i hi
          rw [Option.isNone_iff_eq_none.mp hn] at this
          cases this
    have hnsF : ∀ {x : BitVec 64 × Nat}, FreshB σs T sc [] σ m0 x st1.data → ∀ q, InRange x.1 x.2 q →
        ¬ scratch st1.data Sf q := fun hf q hq hs =>
      (fresh_off h hS8 (fun _ h => absurd h List.not_mem_nil) hf hq).1
        (Fragment.callee_scratch hstk hSf hrsp1 hs).1
    have hneB : ∀ {x : BitVec 64 × Nat}, 0 < x.2 → BlockApart (g 173, 16 * nCols) x → x ≠ (g 173, 16 * nCols) :=
      fun {x} hp hap e => by
        subst e
        exact hap _ (inR _ hp) (inR _ hp)
    obtain ⟨hO, hI, -, hng3⟩ := hb31
    have hneO : (g 98, 864) ≠ (g 173, 16 * nCols) := fun e => by
      have := congrArg Prod.snd e
      simp only [nCols] at this
      omega
    have hneI : (g 99, 648) ≠ (g 173, 16 * nCols) := fun e => by
      have := congrArg Prod.snd e
      simp only [nCols] at this
      omega
    -- S4's buffers at the walk's end, then without the windows across the call
    have hB41 := Bufs4.walk h hS8 hA rfl hg.2.2 (fun _ h => absurd h List.not_mem_nil) (fun _ _ => rfl) hm
      (writesWithin_mono hw4 (fun q hq => hq)) hkb1 hB4 hb3.2.2.1
    have hpw := hB41.2.2.1
    have hB6 : Bufs6 σs T sc [] m0 M.ba (bufsEnd chunk M a) g σ' st2.data := by
      refine hB41.bufs6.keep (fun x hx hp hf => hkb [] x hf (hkeep x hf.1.1 ?_))
        (fun x hx hp hf => hnot hf.1.1 ?_ (hnsF hf)) (by rw [hgp2])
      · exact hneB hp ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 x hx)
      · exact hneB hp ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 x hx)
    refine ⟨⟨chunk, hc, PR.move hPR (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm)
      ⟨hR', ⟨hkb _ _ hO (hkeep _ hO.1.1 hneO), hkb _ _ hI (hkeep _ hI.1.1 hneI), ?_, ?_⟩,
        Bufs6.congr ⟨he 98 (by omega), he 99 (by omega)⟩ hB6⟩ ?_, h165''⟩, ?_, ?_, ?_⟩
    · rw [he 98 (by omega), hgp2]
      exact hng3 _ List.mem_cons_self
    · rw [he 99 (by omega), hgp2]
      exact hng3 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · -- `g_powers`' buffer stays handed out: it is not the windows' block
      refine hbuf.imp id fun hb => hb.keep (hkeep _ hb.1 ?_) hk2
      rcases hgw with h0 | hne
      · exact fun e => by
          have h2 : 8 * (g 26).toNat = 16 * nCols := congrArg Prod.snd e
          rw [h0] at h2
          exact absurd h2 (by decide)
      · exact hne
    · -- `X4D`: `g_powers`' buffer and the words' `Vec`s keep their bytes
      have hA' : At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False) c7
          (P4B (RunD rt σs T pool wp cell sc m0 (tkB a)) (fun _ _ _ => True) σs T sc pool wp k tb m0 M
            (bufsEnd chunk M a)) g st := { hA with p := ⟨hPR, h165⟩ }
      have hX1 := X4D.walk h hS8 hA' rfl hm hw4 (g' := g) (fun _ _ => rfl) rfl hX4
      refine X4D.keepMem hX1 (fun j hj => he j (by omega)) (he 214 (by omega)) fun q hq => ?_
      rcases hq with hq | hq | hq
      · rcases hbuf with h0 | hb
        · rw [h0] at hq
          exact absurd hq (by simp [InRange])
        have hne : (g 22, 8 * (g 26).toNat) ≠ (g 173, 16 * nCols) := by
          rcases hgw with h0 | hne
          · rw [h0] at hq
            exact absurd hq (by simp [InRange])
          · exact hne
        obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        refine hnot hb.1 hne (fun q hq hs => ?_) j hj
        have hs' : scratchRet m0 S q :=
          inRange_mono (Fragment.callee_scratch hstk hSf hrsp1 hs).1 (by omega)
        obtain ⟨i, hi, rfl⟩ := inRange_eq hs'
        exact FreshK_byte hb hq (hstk.2.2 i hi) (h.rtPre.2.2.2.1 _ hs')
      · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        exact hnot hO.1.1 hneO (hnsF hO) j hj
      · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        exact hnot hI.1.1 hneI (hnsF hI) j hj
    · -- `TABLES` keeps its bytes: neither the walk nor the call writes it
      have hT1 := TabKeep.walk h hS8 hA rfl hg.2.2 hm hw4 hTK
      refine TabKeep.keep hT1 (keep_call h hS8 htk hr1 hSf hrsp1 hpost fun q hq =>
        .inr (.inr ⟨src_fresh (hW.mono fun _ h => absurd h List.not_mem_nil) hq, _, hW.1.1, hq⟩)).1
    · -- the pages' buffer keeps its bytes: a block of the start's, live, none of the frame, `IN_TASK`, the callee's
      -- stack or the windows' block
      intro hpc0 i hi
      have hx := pagesB_taken (a := a) hpc0
      have hq : InRange (pagesB a).1 (pagesB a).2 (a.pagesBuf + BitVec.ofNat 64 i) := inR _ hi
      have hs0 : pagesB a ∈ σs.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ hx)
      have hpos : 0 < (pagesB a).2 := by
        show 0 < 8 * a.pagesCap
        omega
      have hntk : pagesB a ∉ tkB a := fun hy => pagesB_tkB h hpc0 hy hq hq
      have hl : pagesB a ∈ σ.live := hRO.live hr1 hs0 (taken_noLine h hx hpos) hntk
      have hne : pagesB a ≠ (g 173, 16 * nCols) := fun e => by
        have := hW.1.2.1 (e ▸ hs0)
        rw [List.append_nil] at this
        exact taken_noLine h hx hpos (e ▸ this)
      have hfx : ¬ Fragment.InFrag m0 2888 (a.pagesBuf + BitVec.ofNat 64 i) ∧
          ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 (a.pagesBuf + BitVec.ofNat 64 i) :=
        ⟨fun hf => (fixed_frag h hS8 hf).2.2.2 ⟨_, hx, hq⟩, fun hf => (fixed_it h hS8 hf).2.2.2 ⟨_, hx, hq⟩⟩
      have h1 : st1.data.dmem.get? (a.pagesBuf + BitVec.ofNat 64 i) =
          st.data.dmem.get? (a.pagesBuf + BitVec.ofNat 64 i) :=
        hm.sameOutside_within hA.wf hw4 _ fun hl4 => (lim4_byte h hA rfl hg.2.2 hl4).elim hfx.1 hfx.2
      have hns : ∀ q, InRange (pagesB a).1 (pagesB a).2 q → ¬ scratch st1.data Sf q := fun q hq' hs => by
        obtain ⟨hoff, -⟩ := h.entry (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
        exact off_notScratch hstk hoff hq' (inRange_mono (Fragment.callee_scratch hstk hSf hrsp1 hs).1 (by omega))
      have e := hnot hl hne hns i hi
      unfold pagesB at e
      rw [e, h1]
      exact hPK hpc0 i hi

end

end

end ProverAsm.Layout.X64.Build
