module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.ErrWalks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Values
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Entry
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.AtL
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Err
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the cells: the error paths

From 4756 or 4771 with the machine as at the entry (`ErrPre`): the state is `ErrKit.AtL`
(`Mid.atL`), the path's entry cut (`ErrKit.entry_at`, RSI and RDX the site's), the call of
`ExecError::new` of `OutOfMemory` (`ErrKit.err_call_at`), the niche's branch to the error exit
with `ErrOut` (`ErrKit.err_out`), or a stop entry in the call (`ErrSite`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (niche frameBytes regions_rs)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit (AtL zAt)
open LeanVM.Semantics (KeccakState KeccakFlags)

@[expose] public section

/-- **Before `ExecError::new`'s arguments** (4756, 4771): the machine as at the entry (`Mid`),
RSI the program, RDX the pc. -/
def ErrPre [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (m : MachineData) : Prop :=
  Mid c la hk c.s m ∧ reg m .rsi = BitVec.ofNat 64 c.prog ∧ reg m .rdx = BitVec.ofNat 64 c.pc

/-- **From `i` to the error exit `e`**: `ExecError::new` of `OutOfMemory` and the `Ok` niche's
test, `ErrOut` at `e` (the error at `errOff e`), or a stop entry. -/
def ErrSite [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (i e : Nat) : Prop :=
  ∀ st : MachineState, st.pc = Host.addrOf (k + i) → ErrPre c la hk st.data →
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + e) ∧
      ErrOut c (fw c) la hk ks (faultTag .outOfMemory) e st'.data) ∨ ρ.Stp st') st

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {mo : Vector Nat 4} {tail b8 cap out : Nat}
  {x : Vector Nat 2} {flags : KeccakFlags} {la : BitVec 64} {hk : VecHdr}
  {ks : Array KeccakState}

/-- The path's entry cut's registers: RSP `R`, the site's RSI and RDX. -/
theorem regs_ok (P : Pre c mo tail b8 cap out x flags la hk ks) {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {m : MachineData} (hpre : ErrPre c la hk m) :
    ∀ p ∈ ((.rsp, .ptr 0 8) :: CellsKit.siteRegs : List (Reg64 × Sym)),
      ErrKit.RegOk (zAt c σ1 h1 c.s tb1 m) p := by
  intro p hp
  have hpc : c.pc < 2 ^ 32 := by
    have := ProverX64V3Clmul.Execute.LoopEnv.lt_of_wordAt P.locals.pcW
    simpa using this
  simp only [CellsKit.siteRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr (.inl ⟨rfl, hpre.2.1⟩))
  · exact .inr (.inr (.inr ⟨rfl, hpre.2.2, hpc⟩))

/-- **The first `at` past `MAX_CELLS`** (4756 to 9604). -/
theorem site1 (hp : KOn ρ k c la) (hE : ExecErrorNewE ρ c.rt c.S)
    (P : Pre c mo tail b8 cap out x flags la hk ks) : ErrSite ρ k c la hk ks 4756 9604 := by
  rintro ⟨m, pc⟩ hpc hpre
  dsimp only at hpc hpre ⊢
  subst hpc
  have H := P.toOpPre
  obtain ⟨σ1, h1, tb1, A⟩ := hpre.1.atL P
  have HZ := A.hframe H
  have hU := A.under hp P.readsOff hp.hin.room
  have hg := CellsKit.gE_gh HZ 0
  have hA := ErrKit.entry_at (k := k) HZ (xo := 48) (x := 0) (ws := [])
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    (fun h ↦ by cases h) (fun h ↦ by cases h) (dl := dl1) (i := 4756) (ret := 4761)
    (regs_ok P hpre) (fun _ h ↦ by cases h) []
  refine hU.walk hA (hU.cut_rs rfl hg.base _) wE1_leaves ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := hl
  obtain ⟨hok, hlim, hcov, hlF, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_call1
  have hreg : (E1.envAt k (CellsKit.gE (zAt c σ1 h1 c.s tb1 m) 0) m).regions =
      [((zAt c σ1 h1 c.s tb1 m).R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hg.base]
  have ht := CellsKit.tag_at (z := zAt c σ1 h1 c.s tb1 m) hm hreg (o := 1536) (t := 6)
    (by decide) (by decide) htag
  refine (ErrKit.err_call_at (z := zAt c σ1 h1 c.s tb1 m) (Q := fun g ↦ g 17 = c.R - 8#64) hU hE
    HZ (A.errReads H P.readsOff) (A := E1) rfl rfl hA hg.base hg.prog hpre.1.df
    (fun _ _ ↦ rfl) (fun _ ↦ hg.base) hm hpc1 hok hlim hcov hlF hrsp hrdi hrcx hrsi (by decide)
    (by decide) (.inl (by decide)) (by decide) (by decide) ht).bindR fun st2 h2 ↦ ?_
  rcases h2 with hA2 | hs
  · obtain ⟨hw0, hr0, h15, hcx, hax, hdl⟩ := ok_exit1
    refine hU.walk hA2 (hU.cut_rs rfl hA2.p.1 _) wA1_leaves ⟨trivial, trivial, trivial⟩
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
    · obtain ⟨hm3, -, hpc3⟩ := hl
      exact .done _ (.inl ⟨hpc3, ErrKit.err_out (e := 9604) H P.lanes A
        (Q := fun g ↦ g 17 = c.R - 8#64) (fun h ↦ h) hdl hA2 hm3 hw0 hr0 h15 rfl (by decide)
        hcx hax (fun h ↦ h)⟩)
    · exact absurd ((FrameAddress.niche_ne hA2.p.2.2.1).symm.trans hl.2.1.1) (by decide)
  · exact .done _ (.inr hs)

/-- **The second `at` past `MAX_CELLS`** (4771 to 9616). -/
theorem site2 (hp : KOn ρ k c la) (hE : ExecErrorNewE ρ c.rt c.S)
    (P : Pre c mo tail b8 cap out x flags la hk ks) : ErrSite ρ k c la hk ks 4771 9616 := by
  rintro ⟨m, pc⟩ hpc hpre
  dsimp only at hpc hpre ⊢
  subst hpc
  have H := P.toOpPre
  obtain ⟨σ1, h1, tb1, A⟩ := hpre.1.atL P
  have HZ := A.hframe H
  have hU := A.under hp P.readsOff hp.hin.room
  have hg := CellsKit.gE_gh HZ 0
  have hA := ErrKit.entry_at (k := k) HZ (xo := 48) (x := 0) (ws := [])
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    (fun h ↦ by cases h) (fun h ↦ by cases h) (dl := dl2) (i := 4771) (ret := 4776)
    (regs_ok P hpre) (fun _ h ↦ by cases h) []
  refine hU.walk hA (hU.cut_rs rfl hg.base _) wE2_leaves ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := hl
  obtain ⟨hok, hlim, hcov, hlF, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_call2
  have hreg : (E2.envAt k (CellsKit.gE (zAt c σ1 h1 c.s tb1 m) 0) m).regions =
      [((zAt c σ1 h1 c.s tb1 m).R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hg.base]
  have ht := CellsKit.tag_at (z := zAt c σ1 h1 c.s tb1 m) hm hreg (o := 528) (t := 6)
    (by decide) (by decide) htag
  refine (ErrKit.err_call_at (z := zAt c σ1 h1 c.s tb1 m) (Q := fun g ↦ g 17 = c.R - 8#64) hU hE
    HZ (A.errReads H P.readsOff) (A := E2) rfl rfl hA hg.base hg.prog hpre.1.df
    (fun _ _ ↦ rfl) (fun _ ↦ hg.base) hm hpc1 hok hlim hcov hlF hrsp hrdi hrcx hrsi (by decide)
    (by decide) (.inr (by decide)) (by decide) (by decide) ht).bindR fun st2 h2 ↦ ?_
  rcases h2 with hA2 | hs
  · obtain ⟨hw0, hr0, h15, hax, h14, hdl⟩ := ok_exit2
    refine hU.walk hA2 (hU.cut_rs rfl hA2.p.1 _) wA2_leaves ⟨trivial, trivial, trivial⟩
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
    · have key : ∀ env : Env, (env.vars 40).toNat < 2 ^ 63 → nicheEq.eval env = true → False :=
        fun env h1 h2 ↦ by
          have hn := FrameAddress.niche_ne h1
          rw [show SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615)) =
            SBool.not nicheEq from rfl] at hn
          simp only [SBool.eval, h2] at hn
          exact absurd hn (by decide)
      exact (key (A2.envAt k _ st2.data) hA2.p.2.2.1 hl.2.1.1).elim
    · obtain ⟨hm3, -, hpc3⟩ := hl
      exact .done _ (.inl ⟨hpc3, ErrKit.err_out (e := 9616) H P.lanes A
        (Q := fun g ↦ g 17 = c.R - 8#64) (fun h ↦ h) hdl hA2 hm3 hw0 hr0 h15 rfl (by decide)
        hax h14 (fun h ↦ h)⟩)
  · exact .done _ (.inr hs)

end

#guard_axioms site1
#guard_axioms site2

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells
