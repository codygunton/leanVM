module

public import ProverAsm.Layout.X64.Build.S4.ColdStep
import ProverAsm.Layout.X64.Build.Back.Tables
import ProverX64V3Clmul.Runtime.HoleDispatch
import ProverAsm.Heavy

/-!
# The build's calls of the tables' fills, one by one (x86-64)

- `WarmCall`: the state at the build's call of table `t`'s fill with a pool: the fill's precondition holds, the pool is placed, and the run from there returns to the build with the
  pool ready and placed, `IN_TASK` clear and the table's columns written (`FillReturn`), or it stops;
- `ColdCall`: the same with no pool: the fill returns with no pool still or with the one that it set up (`ColdPost`);
- `warm_calls`: from the cut at 2009 with a pool the run reaches the call of each table's fill, or a stop;
- `ColdIn.calls`: the same from a start with no pool. After the fill that sets the pool up the calls are `WarmCall`s.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Layout.TableFill (Call ColdFill ColdPost FillPost)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp
    ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **The return of a fill**, from its call `c`, with the memory `m'`. -/
def FillReturn [Kraken.Labels] (c : Call) (m' : MachineData) : Prop :=
  ∃ σ' lines, DispatchPostAt c.rt c.S c.σ σ' c.pool c.wp c.cell c.T c.sc
    (fun q ↦ InRegions c.a.regions q ∨ InRange (reg c.m0 .rsi + 96#64) 8 q ∨ InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m'.dmem) q)
    c.m0.dmem lines c.m0 m' ∧
    PoolPlaced σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } m'.dmem ∧
    WordAt m'.dmem (c.tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
    UsizeAt m'.dmem (reg c.m0 .rsi + 96#64) c.kind.nCommittedColumns ∧
    ∀ i (h : i < c.a.windows.length), c.a.windows[i].2 = c.a.height →
      KsAt m'.dmem c.a.windows[i].1 ((c.kind.fill (c.a.ctx c.kind) c.a.out).getD i #[]).toList

/-- The arguments `x` of table `t`'s fill are those of the build `a`: its trace, program and memory, and the table's height. -/
structure CallArgs (a : BuildArgs) (t : Nat) (x : FillArgs) : Prop where
  trace : x.trace = a.trace
  prog : x.prog = a.prog
  mem : x.mem = a.mem
  height : x.height = 2 ^ a.layout.taus.toList.getD t 0

/-- **At the build's call of table `t`'s fill with a pool**: its precondition, the pool's placement, and the run from there to `FillReturn` at the build's directive `ret`, or to a stop. -/
def WarmCall [Host] (Stp : MachineState → Prop) (rt : Runtime) (Sf : Nat) (cell tb : BitVec 64) (off ret : Nat) (a : BuildArgs) (t : Nat) (s : MachineState) : Prop :=
  ∃ v, (v, kindOf t) ∈ tableKinds ∧ s.pc = Kraken.label! v.fill ∧ retOf s.data = Host.addrOf ret ∧
    ∃ σ T p wp sc x, sc.tbs 0 = tb ∧ sc.off = off ∧ CallArgs a t x ∧
      TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kindOf t, x, s.data, none⟩ ∧ PoolPlaced σ T p wp cell sc s.data.dmem ∧
      Eventually (step1 Host.exe) (fun e ↦ (e.pc = retOf s.data ∧ rspOf e.data = rspOf s.data + 8#64 ∧
        FillReturn ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kindOf t, x, s.data, none⟩ e.data) ∨ Stp e) s

/-- **At the build's call of table `t`'s fill with no pool**, `n` threads detected: its precondition, and the run from there to `ColdPost` at the build's directive `ret`, or to a stop. -/
def ColdCall [Host] (Stp : MachineState → Prop) (rt : Runtime) (Sf Si : Nat) (cell tb : BitVec 64) (off ret : Nat) (a : BuildArgs) (t n : Nat) (s : MachineState) : Prop :=
  ∃ v, (v, kindOf t) ∈ tableKinds ∧ s.pc = Kraken.label! v.fill ∧ retOf s.data = Host.addrOf ret ∧
    ∃ σ p wp sc x, sc.tbs 0 = tb ∧ sc.off = off ∧ CallArgs a t x ∧
      TableFill.Entry ⟨rt, Sf, σ, 1, p, wp, cell, tb, sc, kindOf t, x, s.data, some n⟩ ∧
      ColdFill ⟨rt, Sf, σ, 1, p, wp, cell, tb, sc, kindOf t, x, s.data, some n⟩ n ∧
      Eventually (step1 Host.exe) (fun e ↦ (e.pc = retOf s.data ∧ rspOf e.data = rspOf s.data + 8#64 ∧
        ColdPost ⟨rt, Sf, σ, 1, p, wp, cell, tb, sc, kindOf t, x, s.data, some n⟩ n Si (Disp.PlAt tb off) e.data) ∨ Stp e) s

end

public section

/-- **A fill's postcondition with the pool's placement at its call gives `FillReturn`.** -/
theorem fillReturn_of_post [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {p wp cell tb : BitVec 64} {sc : Scratches}
    {kind : ProverAsm.Model.Witness.Tables.TableKind} {x : FillArgs} {m m' : MachineData}
    (hE : TableFill.Entry ⟨rt, S, σ, T, p, wp, cell, tb, sc, kind, x, m, none⟩) (hP : PoolPlaced σ T p wp cell sc m.dmem)
    (hF : FillPost ⟨rt, S, σ, T, p, wp, cell, tb, sc, kind, x, m, none⟩ m') :
    FillReturn ⟨rt, S, σ, T, p, wp, cell, tb, sc, kind, x, m, none⟩ m' := by
  obtain ⟨σ1, l1, hd, -, -, -, hit, hu, hw, hg, -, hb, -⟩ := hF
  have hR : PoolReady σ T p wp cell sc m.dmem := hE.ready
  refine ⟨σ1, l1, ⟨hd.1, hd.2.1, hd.2.2.1, fun q hq ↦ hd.2.2.2 q fun hx ↦ hq (hx.imp_right fun hx ↦ hx.elim .inl fun hx ↦ .inr (.inl hx))⟩,
    hP.dispatch hd.1 (fun q hq ↦ ?_) hb, hit, hg, hu, hw⟩
  have hn : ¬ InRegions ([] : List (BitVec 64 × Nat)) q := fun ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
  rcases hq with (hq | hq) | hq
  · exact ⟨ProverAsm.Runtime.PoolReady.reads_mapped hR (.inl hq), (hE.shared.2.2.2.1 q (.inl hq)).2.1, hn⟩
  · exact ⟨ProverX64V3Clmul.Runtime.workerMem_mapped hR hE.rtPre.2.2.1.2.2 hE.shared.2.2.2.2.2 hq, (hE.shared.2.2.2.1 q (.inr hq)).2.1, hn⟩
  · have hu := (hE.src q (.inr (.inr (.inr (.inl hq))))).1
    exact ⟨hu.mapped, hu.off.1, hn⟩

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {Sf Si off ret t n : Nat} {cell tb : BitVec 64} {a a' : BuildArgs} {s : MachineState}

/-- The same call for other arguments of the build with the same trace, program, memory and layout. -/
theorem WarmCall.args (h : WarmCall Stp rt Sf cell tb off ret a t s) (hx : ∀ x, CallArgs a t x → CallArgs a' t x) :
    WarmCall Stp rt Sf cell tb off ret a' t s := by
  obtain ⟨v, h1, h2, h3, σ, T, p, wp, sc, x, h4, h5, h6, h7⟩ := h
  exact ⟨v, h1, h2, h3, σ, T, p, wp, sc, x, h4, h5, hx x h6, h7⟩

end

section
variable [Host] {Stp : MachineState → Prop} {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr Sp Sf : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {cd off : Nat} {m0 : MachineData}

/-- **From a table's head to a later one's**, with a pool, or to a stop. -/
theorem warm_heads (hp : Placed code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb sc.off Stp) : ∀ k j t g st, j + k = t → t < 6 →
    AtT cd m0 (cH j) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 j (freed1 a) (HeadS m0)) g st →
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', AtT cd m0 (cH t) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 t
      (freed1 a) (HeadS m0)) g' s) ∨ Stp s) st := by
  intro k
  induction k with
  | zero =>
    intro j t g st hk ht hA
    obtain rfl : j = t := hk
    exact .done _ (.inl ⟨g, hA⟩)
  | succ k ih =>
    intro j t g st hk ht hA
    refine (table_step hp h hst hSr hSf hfree hnc hSp hpad hτ hfs (by omega) hA).bind fun s hx ↦ ?_
    rcases hx with (⟨-, g', hx⟩ | ⟨h5, -⟩) | hx
    · exact ih (j + 1) t g' s (by omega) ht hx
    · omega
    · exact .done _ (.inr hx)

/-- **From table `t`'s head to the call of its fill**, with a pool. -/
theorem warm_call {t : Nat} (hp : Placed code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb sc.off Stp) (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb) (ht : t < 6)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT cd m0 (cH t) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) (HeadS m0)) g st) :
    Eventually (step1 Host.exe) (fun s ↦ WarmCall Stp rt Sf cell tb sc.off (cd + 2113) a t s ∨ Stp s) st := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨v, hv, hf⟩ := tableKinds_at ht
  refine (count_step hp h hS8 hnc ht hA).bind fun _ ⟨_, hA⟩ ↦ (pad_step hp h hst.fail hSp hpad ht hA).bind fun _ hx ↦
    hx.elim (fun ⟨g, hA⟩ ↦ fill_walk hp h hτ hS8 ht hA fun wins bP l ba σ lf s A ↦ ?_) fun hx ↦ .done _ (.inr hx)
  have hpc := A.pc
  rw [hf (·.fill)] at hpc
  have he := fill_entry h hSf ht A.sg A.row A.regs
  have hPl : PoolPlaced σ T pool wp cell { sc with lines := l } s.data.dmem :=
    hP.dispatch A.sg.past.rt (fun _ hq ↦ use_quiet h hq) (gb_same h hS8 A.sg.past)
  have hr := hfs v (kindOf t) hv σ T pool wp { sc with lines := l } (fa4 a (winsB a wins) t m0 g s.data.dmem) rfl
    ⟨hst.panic.imp_left (·.ops)⟩ s.data he
  obtain ⟨d, pc⟩ := s
  obtain ⟨h1, h2⟩ := hpc
  obtain rfl : pc = Kraken.label! v.fill := h1
  exact .done _ (.inl ⟨v, hv, rfl, h2, σ, T, pool, wp, { sc with lines := l }, fa4 a (winsB a wins) t m0 g d.dmem, htb, rfl, ⟨rfl, rfl, rfl, rfl⟩, he, hPl,
    hr.mono fun _ hx ↦ hx.imp_left fun ⟨k1, k2, hF⟩ ↦ ⟨k1, k2, fillReturn_of_post he hPl hF⟩⟩)

/-- **From 2009 with a pool the run reaches the call of each table's fill**, or a stop. -/
theorem warm_calls {st : MachineState} (hp : Placed code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout) (ho : sc.off = off)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb off Stp) (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb)
    (hL : a.LanesHeld) (hmem : 0 < a.mem.len) (hx : At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st) {t : Nat} (ht : t < 6) :
    Eventually (step1 Host.exe) (fun s ↦ WarmCall Stp rt Sf cell tb off (cd + 2113) a t s ∨ Stp s) st := by
  subst ho
  have hS8 : 8 ≤ S := by omega
  rcases start_at h hL hS8 hmem hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine (start_step hp h hSr hfree hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (f1_step hp h hL hSr hfree hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (f2_step hp h hS8 hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (warm_heads hp h hst hSr hSf hfree hnc hSp hpad hτ hfs t 0 t g s (Nat.zero_add t) ht hA).bind fun s hx ↦ ?_
  rcases hx with ⟨g, hA⟩ | hx
  · exact warm_call hp h hst hSr hSf hnc hSp hpad hτ hfs hP htb ht hA
  · exact .done _ (.inr hx)

end

/-! ## With no pool at the start -/

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt : Runtime} {S Sr Sp Sf Si off n cd : Nat} {σ0 : RtState} {tb : BitVec 64}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp0 : BitVec 64} {line0 : BitVec 64 × Nat} {m0 : MachineData}
  {Stp : MachineState → Prop} (hp : Placed code cd)
  (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0) (hst : StopOk Stp (onFoot a m0)) (hSf : Sf + 8 ≤ S)
  (hτ : TausFit a.layout) (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec) (hSp : Sp + 8 ≤ S)
  (hpad : PaddingKeptSpec rt Sp) (hmem : 0 < a.mem.len)
  (hcf : TableFill.ColdFillsSpecS rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (Disp.PlAt tb off) Stp)
  (hfs : TableFill.FillsSpecS rt Sf (tb + addrOf workerIdDtpoffLabel) tb off)
include hp C hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs

/-- **From a table's head to a later one's, from a start with no pool**: with no pool still, or from a moved start, or to a stop. -/
theorem ColdIn.heads : ∀ k j t g st, j + k = t → t < 6 →
    AtT cd m0 (cH j) (PS4 (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0)
      (onFoot a m0) cd tb m0 j (freed1 a) (HeadS m0)) g st →
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', AtT cd m0 (cH t) (PS4 (some n) Q rt S σ0 1 pool wp0
        (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb m0 t (freed1 a) (HeadS m0)) g' s) ∨
      (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps a.freeLanes n line m0 fun σn p wp sc
          m1 ↦ ∃ g', AtT cd m1 (cH t)
        (PS4 none Q rt S σn n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a.freeLanes m1) cd tb m1 t [] (HeadS m1)) g' s) ∨
      Stp s) st := by
  intro k
  induction k with
  | zero =>
    intro j t g st hk ht hA
    obtain rfl : j = t := hk
    exact .done _ (.inl ⟨g, hA⟩)
  | succ k ih =>
    intro j t g st hk ht hA
    refine (C.table_step hp ⟨hst.panic⟩ hSf hτ hSr hfree hnc hSp (.of_fail hst.fail hpad) hmem hcf (fun _ _ _ _ _ _ h ↦ h) (by omega) hA).bind fun s hx ↦ ?_
    rcases hx with ⟨-, ⟨-, g', hx⟩ | ⟨h5, -⟩⟩ | ⟨line, rt₀, σn, p, wp, sc, m1, rfl, e2, e3, K, W, ⟨-, g', hx⟩ | ⟨h5, -⟩⟩ | hx | hx
    · exact ih (j + 1) t g' s (by omega) ht hx
    · omega
    · exact (warm_heads hp W.buildPre (stopOk_freed hst) hSr hSf hfree hnc hSp hpad hτ (hfs.on _) k (j + 1) t g' s (by omega) ht hx).mono
        fun _ hx ↦ hx.elim (fun hx ↦ .inr (.inl ⟨line, rt₀, σn, p, wp, _, m1, rfl, e2, e3, K, W, hx⟩)) fun hx ↦ .inr (.inr hx)
    · omega
    · exact .done _ (.inr (.inr hx))
    · exact .done _ (.inr (.inr hx))

omit hSr hfree hmem hfs in
/-- **From table `t`'s head to the call of its fill with no pool.** -/
theorem ColdIn.call {t : Nat} (ht : t < 6) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT cd m0 (cH t) (PS4 (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0)
      (onFoot a m0) cd tb m0 t (freed1 a) (HeadS m0)) g st) :
    Eventually (step1 Host.exe) (fun s ↦ ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n s ∨ Stp s) st := by
  have h := C.start.buildPre
  have hS8 := C.start.eight
  obtain ⟨v, hv, hf⟩ := tableKinds_at ht
  refine (count_step hp h hS8 hnc ht hA).bind fun _ ⟨_, hA⟩ ↦ (pad_step hp h hst.fail hSp hpad ht hA).bind fun _ hx ↦
    hx.elim (fun ⟨g, hA⟩ ↦ fill_walk hp h hτ hS8 ht hA fun wins bP l ba σ lf s A ↦ ?_) fun hx ↦ .done _ (.inr hx)
  have hpc := A.pc
  rw [hf (·.fill)] at hpc
  have he := fill_entry h hSf ht A.sg A.row A.regs
  have hk := C.fill hSf ht A.sg A.regs A.row
  have hr := hcf v (kindOf t) hv σ 1 pool wp0 { coldScratch tb off line0 with lines := l }
    (fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g s.data.dmem) n Stp rfl ⟨hst.panic.imp_left (·.ops)⟩ s.data he hk
  obtain ⟨d, pc⟩ := s
  obtain ⟨h1, h2⟩ := hpc
  obtain rfl : pc = Kraken.label! v.fill := h1
  exact .done _ (.inl ⟨v, hv, rfl, h2, σ, pool, wp0, { coldScratch tb off line0 with lines := l }, fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g d.dmem, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, he, hk, hr.mono fun _ hx ↦ hx.imp_right (·.elim id id)⟩)

/-- **From 2009 with no pool the run reaches the call of each table's fill**, with no pool still or with the one that an earlier fill set up, or a stop. -/
theorem ColdIn.calls {st : MachineState} (hL : a.LanesHeld)
    (hx : At2009 (some n) Stp Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb m0 st) {t : Nat} (ht : t < 6) :
    Eventually (step1 Host.exe) (fun s ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n s ∨
      WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t s) ∨ Stp s) st := by
  have h := C.start.buildPre
  have hS8 := C.start.eight
  rcases start_at h hL hS8 hmem hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine (start_step hp h hSr hfree hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (f1_step hp h hL hSr hfree hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (f2_step hp h hS8 hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (C.heads hp hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs t 0 t g s (Nat.zero_add t) ht hA).bind fun s hx ↦ ?_
  rcases hx with ⟨g, hA⟩ | ⟨line, rt₀, σn, p, wp, sc, m1, rfl, e2, e3, K, W, g, hA⟩ | hx
  · exact (C.call hp hst hSf hτ hnc hSp hpad hcf ht hA).mono fun _ hx ↦ hx.imp_left .inl
  · exact (warm_call hp W.buildPre (stopOk_freed hst) hSr hSf hnc hSp hpad hτ (hfs.on _) W.placed W.tbs ht hA).mono fun _ hx ↦
      hx.imp_left fun hx ↦ .inr (hx.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩)
  · exact .done _ (.inr hx)

end

end

#guard_axioms fillReturn_of_post
#guard_axioms warm_calls
#guard_axioms ColdIn.calls

end ProverAsm.Layout.X64.Build.S4
