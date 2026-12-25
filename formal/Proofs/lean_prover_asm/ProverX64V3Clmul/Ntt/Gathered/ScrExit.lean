module

public import ProverX64V3Clmul.Ntt.Gathered.ScrGrow
public meta import ProverX64V3Clmul.Ntt.Gathered.ScrWalks

/-!
# `GatheredPass::run`'s task closure: the new lines zeroed, the scratch taken

`c52_next`: with one line to add, to the last line's zeroing (`c71`); else `memset` on the others (`c65`) first.
`c71_c87`: the last line's two stores and the length written. `c87_c102`: the lines hold the scratch's words, so
neither slice check fails (`slice_index_fail`, `panic_fmt` are not taken), and at `c102` the frame holds the
scratch's parts (`GCtx.P102`).

**`entry_c102`**: from the entry of the closure on a claim to `c102`, or a stop (`do_reserve_and_handle`'s failed
allocation).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.RunClosure0
open ProverX64V3Clmul.Ntt (ScrCtx RtIn ScratchF)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' load_usize add_ofNat_zero ofNat_toNat' mul_ofNat)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym wordAt_of_write inLim_pair shl6_eval shl3_eval and31
  not_add_ofNat m64_add)
open ProverAsm.Statement.RawVec (ReserveSpecFor)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

namespace GCtx

section
variable [Host] {x : GCtx} {k : Nat} (hx : x.Ok)
include hx

omit [Host] hx in
/-- A byte of a line of the scratch's is one of the lines'. -/
theorem line_in {l : BitVec 64 × Nat} {o n : Nat} (h : o + n ≤ 64 * l.2) {i : Nat} (hi : i < n) :
    InRange (lineBlock l).1 (lineBlock l).2 (l.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add' (show o + i < lineBytes * l.2 by unfold lineBytes; omega)

omit hx in
/-- The aliases of `c71`, whose regions are `rsG`'s and the line. -/
theorem aliases_line {g : Nat → BitVec 64} (hg : x.Gh g) {d : MachineData} (hI : x.Inv d.dmem) :
    ∀ q ∈ c71.aliases, q.1.eval (c71.envAt k g d) = (c71.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h := aliases (k := k) (c := c87) rfl hg hI
  have hb : ∀ r < 9, (c71.envAt k g d).base r = (c87.envAt k g d).base r := fun r hr ↦ by
    show (((c71.regions g)[r]?).map (·.1)).getD 0 = (((c87.regions g)[r]?).map (·.1)).getD 0
    rw [Cut.regions_get, Cut.regions_get, show c71.rs = rsG ++ [(44, 64)] from rfl, show c87.rs = rsG from rfl,
      List.getElem?_append_left (by exact hr)]
  intro q hq
  have hq9 : q.2.1 < 9 := by
    have h9 : ∀ q ∈ c71.aliases, q.2.1 < 9 := by decide
    exact h9 q hq
  have hq1 : q ∈ aliasesG := hq
  rw [hb _ hq9, ← h q hq1]
  simp only [aliasesG, List.mem_cons, List.not_mem_nil, or_false] at hq1
  rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The last new line at `c71`**: region `9` new, born, 32-aligned. -/
theorem Ok.c71_new {g : Nat → BitVec 64} (hg : x.Gh g) {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat}
    {d : MachineData} (hrun : x.RunG D l len f d) (hnl : x.need ≤ l.2) (hn1 : 1 ≤ x.need)
    (e44 : g 44 = l.1 + BitVec.ofNat 64 (64 * (x.need - 1))) :
    Fresh2 x.m0 d x.Out c71 g 9 ∧ ∀ q ∈ c71.bounds, (q.1.eval (c71.envAt k g d)).toNat < q.2 := by
  obtain ⟨_, -, hF, -⟩ := id hrun.rtIn
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hal : l.1.toNat % 64 = 0 := hF.2.2.2.2.2.1
  have hb9 : (c71.regions g)[9]? = some (l.1 + BitVec.ofNat 64 (64 * (x.need - 1)), 64) := by
    rw [Cut.regions_get, show c71.rs[9]? = some (44, 64) from rfl, Option.map_some, e44]
  have hlb : (l.1 + BitVec.ofNat 64 (64 * (x.need - 1))).toNat = l.1.toNat + 64 * (x.need - 1) :=
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hR : x.RegAt c71 g rsG := regAt_of (by decide) hg.addr
  have hin : ∀ j < 64, _ := fun j hj ↦ hx.line_rt hrun.rtIn
    (line_in (l := l) (o := 64 * (x.need - 1)) (n := 64) (by omega) hj)
  refine ⟨fresh2_new rfl (by decide) hb9 (fun j hj ↦ (hin j hj).2.1) (by unfold NoWrap; rw [hlb]; omega)
    (fun r2 b2 n2 hne hb2 _ ↦ ?_) fun j hj ↦ .inl fun ho ↦ hx.own_rt ho (hin j hj).1, fun q hq ↦ ?_⟩
  · have h2 : r2 < rsG.length := by
      have := lt_of_regions hb2
      have h10 : c71.rs.length = 10 := rfl
      have h9 : rsG.length = 9 := rfl
      omega
    obtain ⟨hm, rfl, rfl⟩ := lay_get hR h2 hb2
    obtain ⟨h0, -, hb⟩ := hx.region hm
    exact apart_of_ne (by decide) h0 fun i hi j hj e ↦
      hx.own_rt (hb _ (inRange_add' hj)).2.1 (e ▸ (hin i hi).1)
  · rw [show c71.bounds = [alignFactAt 9 0 32] from rfl, List.mem_singleton] at hq
    subst hq
    simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [Env.base_eq (show (c71.envAt k g d).regions[9]? = _ from hb9)]
    show ((l.1 + BitVec.ofNat 64 (64 * (x.need - 1)) + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 31).toNat < 1
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, and31 (by rw [hlb]; omega)]
    decide

/-- **After `memset`** (`c65` to `c71`): the last new line. -/
theorem c65_c71 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c65 x.P65 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c71 x.P71 g' st') st := by
  obtain ⟨hgh, hkeep, l, len, hrun, hln, hnl, g41, g43, g42⟩ := hA.p
  let env := c65.envAt k g st.data
  have hR : x.RegAt c65 g rsG := regAt_of (by decide) hgh.addr
  have ht := hx.words_le
  have hn64 : x.need < 2 ^ 64 := by unfold need; omega
  refine At2.walk hp hA w65 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf σ71' env, ?_⟩, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hrun' := hx.run_frame (hR 0 (17, 568) rfl) hrun hk (hm.sameOutside_within hA.wf (wi_edge w65_0))
    (by decide) hm.df
  have hgh' : x.Gh (gOf σ71' env) := hgh.gOf (by decide) rfl
  have hs : (Sym.bin .add .W64 (.var 43) (.var 41)).eval env = BitVec.ofNat 64 x.need := by
    rw [add_eval (env := env) (a := .var 43) (b := .var 41) g43 g41, show len + (x.need - len) = x.need by omega]
  have hs' : (Sym.bin .add .W64 (.var 41) (.var 43)).eval env = BitVec.ofNat 64 x.need := by
    rw [add_eval (env := env) (a := .var 41) (b := .var 43) g41 g43, show x.need - len + len = x.need by omega]
  have e44 : gOf σ71' env 44 = l.1 + BitVec.ofNat 64 (64 * (x.need - 1)) := by
    show BitVec.ofNat 64 18446744073709551552 +
      ((Sym.bin .shl .W64 (.bin .add .W64 (.var 43) (.var 41)) (.lit 6)).eval env + g 42) = _
    rw [shl6_eval hs, g42, BitVec.add_comm _ l.1, show 64 * x.need = 64 * (x.need - 1) + 64 by omega,
      BitVec.ofNat_add]
    exact m64_add _ _
  have e45 : gOf σ71' env 45 = BitVec.ofNat 64 (x.need - 1) :=
    sub_eval hs' (b := .lit 1) (n := 1) rfl (by omega) hn64
  have hnew := hx.c71_new (k := k) (d := st'.data) hgh' hrun' hnl (by omega) e44
  exact hA.next (S := w65.S0) (B := c71) (σ := σ71') (p := 9) (lim := []) hm hpc w65_0 hnew.1
    (aliases_line hgh' (hx.runG_inv hrun')) hnew.2 (covered_cov (ex := []) (fun _ _ ↦ rfl) w65_0_cov (fun _ h ↦ h))
    ⟨hgh', hkeep.gOf (by decide) rfl, l, len, hrun', hln, hnl, e44, e45⟩

/-- **The new lines** (`c52`), to the last one's zeroing. -/
theorem c52_c71 (hp : Placed code k) (hset : MemsetSpec x.Sc) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c52 x.P52 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c71 x.P71 g' st') st := by
  obtain ⟨hgh, hkeep, l, len, hrun, hln, hnl, g40, g41, g48, g43⟩ := hA.p
  let env := c52.envAt k g st.data
  have hR : x.RegAt c52 g rsG := regAt_of (by decide) hgh.addr
  have hb0 : env.regions[0]? = some (x.fb, 568) := hR 0 (17, 568) rfl
  obtain ⟨_, -, hF, -⟩ := id hrun.rtIn
  obtain ⟨-, -, hl16, -⟩ := cell_loads (env := env) (hR 5 (21, 40) rfl) hF
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have ht := hx.words_le
  have hn64 : x.need < 2 ^ 64 := by unfold need; omega
  have h43 : (Sym.var 43).eval env = BitVec.ofNat 64 len := g43
  have hc2 : (SBool.cmp .ult .W64 (.var 41) (.lit 2)).eval env = decide (x.need - len < 2) :=
    ult_eval (env := env) (a := .var 41) (b := .lit 2) g41 rfl (by omega) (by decide)
  refine At2.walk hp hA w52 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ⟨gOf σ71 env, ?_⟩, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- one line to add
    have h1 := hc2.symm.trans hc.1
    have h1' := of_decide_eq_true h1
    have hlast : len = x.need - 1 := by omega
    have hk := hm.kept_ro hA.wf
    have hrun' := hx.run_frame hb0 hrun hk (hm.sameOutside_within hA.wf (wi_edge w52_0)) (by decide) hm.df
    have hgh' : x.Gh (gOf σ71 env) := hgh.gOf (by decide) rfl
    have e44 : gOf σ71 env 44 = l.1 + BitVec.ofNat 64 (64 * (x.need - 1)) := by
      show env.load 5 16 8 + (Sym.bin .shl .W64 (.var 43) (.lit 6)).eval env = _
      rw [hl16, shl6_eval h43, hlast]
    have e45 : gOf σ71 env 45 = BitVec.ofNat 64 (x.need - 1) := by
      show g 43 = _; rw [g43, hlast]
    have hnew := hx.c71_new (k := k) (d := st'.data) hgh' hrun' hnl (by omega) e44
    exact hA.next (S := w52.S0) (B := c71) (σ := σ71) (p := 9) (lim := []) hm hpc w52_0 hnew.1
      (aliases_line hgh' (hx.runG_inv hrun')) hnew.2
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w52_0_cov (fun _ h ↦ h))
      ⟨hgh', hkeep.gOf (by decide) rfl, l, len, hrun', hln, hnl, e44, e45⟩
  -- two lines or more: `memset` on all but the last
  have h1 := hc2.symm.trans hc.1
  have h2 : 2 ≤ x.need - len := by have := of_decide_eq_false h1; omega
  refine Eventually.bind (p := fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c65 x.P65 g' st') ?_
    fun _ ⟨_, h⟩ ↦ c65_c71 hx hp h
  obtain ⟨rsp0, rdi0, -, rdx0⟩ := w52_1_regs
  have hk := hm.kept_ro hA.wf
  have hrun1 := hx.run_frame hb0 hrun hk (hm.sameOutside_within hA.wf (wi_call w52_1)) (by decide) hm.df
  have hrsp := call_rsp hb0 hm rsp0
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hsc := hx.sc
  have hrdi : reg st1.data .rdi = l.1 + BitVec.ofNat 64 (64 * len) := (hm.regs .rdi _ rdi0).trans (by
    show env.load 5 16 8 + (Sym.bin .shl .W64 (.var 43) (.lit 6)).eval env = _
    rw [hl16, shl6_eval h43])
  have hrdx : (reg st1.data .rdx).toNat = 64 * (x.need - len - 1) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx0]
    have hv : (Sym.bin .add .W64 (.un .not .W64 (.var 40)) (.var 48)).eval env =
        BitVec.ofNat 64 (x.need - len - 1) := by
      show ~~~(g 40) + g 48 = _
      rw [g40, g48]
      exact not_add_ofNat hln hn64
    rw [shl6_eval hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨σ, hrt, -, -, hRt, -⟩ := id hrun1.rtIn
  obtain ⟨-, hpre, -⟩ := hx.pre_call hrt hRt hrun1.kept hrsp
  have hd : ∀ i < 64 * (x.need - len - 1), _ := fun i hi ↦ hx.line_rt hrun1.rtIn
    (line_in (l := l) (o := 64 * len) (n := 64 * (x.need - len - 1)) (by omega) hi)
  have hPc : MemsetPre st1.data ∧ StackOk st1.data x.Sc ∧ st1.data.df = false := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hpre.1 (Nat.zero_le _), ?_, ?_, ?_⟩, hpre.1, hrun1.df⟩
    · show Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      exact fun i hi ↦ (hd i hi).2.1
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      unfold NoWrap
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdi, hrdx]
      refine apart_of_ne (by omega) (by decide) fun i hi j hj he ↦ hx.stack_rtMem (p := _) ?_ (he ▸ (hd i hi).1)
      have e1 : (rspOf st1.data).toNat = (rspOf x.m0).toNat - 512 := by
        rw [hrsp]; exact hx.rsp_sub (n := 512) (by omega)
      rw [hx.scratchRet_iff, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), e1]
      omega
  let σ' : List (Nat × Sym) := [(42, .load 5 16 8)]
  have hgh' : x.Gh (gC σ' [] [] env st1.data) := hgh.gOf (σ := σ') (by decide) rfl
  refine (At2.call (H' := NoH) (P' := x.P65) hA hm hpc hset hPc rfl (σ := σ') (res := []) (resM := [])
    (p := 9) (lim := [(0, 48, 56)]) (clim := [(0, 0, 48)]) (cp := [])
    (Rc := fun a ↦ (x.Rt0 a ∨ scratch st1.data x.Sc a) ∧ ¬ InLim env [(0, 0, 48)] a) w52_1
    fun st2 ⟨⟨⟨dm, ⟨_, _, hso, hsaved⟩, hsm⟩, hkept⟩, hdf2⟩ ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  rw [hrdi, hrdx] at hso
  have hsame : SameOutside st1.data.dmem st2.data.dmem (fun a ↦ x.Rt0 a ∨ scratch st1.data x.Sc a ∨ False) :=
    fun a ha ↦ (hsm a fun h ↦ ha (.inr (.inl h))).trans (hso a fun h ↦ ha (.inl (by
      obtain ⟨e, hi⟩ := inRange_base h
      rw [← e]
      exact (hd _ hi).1)))
  have hline : ∀ a, InRange (l.1 + BitVec.ofNat 64 (64 * len)) (64 * (x.need - len - 1)) a →
      InRange (lineBlock l).1 (lineBlock l).2 a := fun a h ↦ by
    obtain ⟨e, hi⟩ := inRange_base h
    rw [← e]
    exact line_in (by omega) hi
  have hsc1 : ∀ p, scratch st1.data x.Sc p → scratch x.m0 x.S p := fun p hp ↦
    (hx.callee_stk (n := 512) hrsp (by omega) hp).1
  have hrun2 : x.RunG D0 l len busy st2.data := hx.runG_stack hrun1 hkept
    (W := fun a ↦ InRange (l.1 + BitVec.ofNat 64 (64 * len)) (64 * (x.need - len - 1)) a ∨ scratch st1.data x.Sc a)
    (fun a ha ↦ (hsm a fun h ↦ ha (.inr h)).trans (hso a fun h ↦ ha (.inl h)))
    (fun p hp ↦ hp.elim (fun h ↦ .inr (hline p h)) fun h ↦ .inl (hsc1 p h)) hdf2
  refine ⟨hx.callEff hR (by decide) (by decide) rfl (List.mem_singleton_self _) (S' := x.Sc) (by omega) hrsp
      (hsame.mono fun a h ↦ h.imp_right fun h ↦ h.imp_right False.elim) hkept fun r hr ↦ hsaved.1 r hr,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    aliases (c := c65) rfl hgh' (hx.runG_inv hrun2), fun q hq ↦ by simp [c65, base] at hq, fun a h ↦ ?_,
    ⟨hgh', hkeep.gOf (σ := σ') (by decide) rfl, l, len, hrun2, hln, hnl, g41, g43, hl16⟩⟩
  rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w52_1_cov (fun _ h ↦ h) a h with h | h
  · exact .inl h
  · exact h.elim

/-- **The last new line zeroed** (`c71` to `c87`), the length written. -/
theorem c71_c87 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c71 x.P71 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c87 x.P87 g' st') st := by
  obtain ⟨hgh, hkeep, l, len, hrun, hln, hnl, g44, g45⟩ := hA.p
  let env := c71.envAt k g st.data
  have hR : x.RegAt c71 g rsG := regAt_of (by decide) hgh.addr
  have hb5 : env.regions[5]? = some (x.cell0, 40) := hR 5 (21, 40) rfl
  have hb9 : env.regions[9]? = some (l.1 + BitVec.ofNat 64 (64 * (x.need - 1)), 64) := by
    show (c71.regions g)[9]? = _
    rw [Cut.regions_get, show c71.rs[9]? = some (44, 64) from rfl, Option.map_some, g44]
  obtain ⟨_, -, hF, -⟩ := id hrun.rtIn
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have ht := hx.words_le
  have hn64 : x.need < 2 ^ 64 := by unfold need; omega
  have hv : (Sym.bin .add .W64 (.var 45) (.lit 1)).eval env = BitVec.ofNat 64 x.need := by
    rw [add_eval (env := env) (a := .var 45) (b := .lit 1) g45 (n := 1) rfl,
      show x.need - 1 + 1 = x.need by omega]
  refine At2.walk hp hA w71 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf σ87' env, ?_⟩, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf (wi_edge w71_0)
  have hln9 : ∀ a, InLim env [(9, 0, 64)] a → InRange (lineBlock l).1 (lineBlock l).2 a := fun a h ↦ by
    obtain ⟨h1, h2⟩ := lim_get hb9 (e := 64) (by decide) h
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    exact line_in (n := 64) (by omega) hi
  have hlen' : WordAt st'.data.dmem (x.cell0 + 24#64) 8 x.need := by
    have h := wordAt_of_write (hm.bytesAt_write hb5 (o := 24) (n := 8) (by decide) fun i hi ↦
      beq_iff_eq.mp (List.all_eq_true.mp w71_len i (List.mem_range.mpr hi)))
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at h
    exact h
  have hF' : ScratchF st'.data.dmem x.cell0 l busy x.need :=
    hF.setLen hk hW (fun i hi hi' hRw ↦ by
      rcases inLim_pair hRw with h | h
      · exact hx.cell_rtMem (inRange_add' hi) (hx.line_rt hrun.rtIn (hln9 _ h)).1
      · have := cell_lim_off hb5 hx.cell_nw hi h
        omega) hlen' hnl
  have hWc : ∀ p, InLim env [(9, 0, 64), (5, 24, 32)] p →
      InRange (lineBlock l).1 (lineBlock l).2 p ∨ InRange x.cell0 scratchCellBytes p := fun p hp ↦
    (inLim_pair hp).imp (hln9 p) (hx.lim_cell hb5 (by decide))
  have hrun' : x.RunG D0 l x.need busy st'.data := hx.run_to hrun
    (RtIn.frame' hx.scr hrun.rtIn hk hW (fun p hp ↦ .inr (hWc p hp)) hF') hk hW
    (fun p hp ↦ (hWc p hp).elim (fun h ↦ .inr (.inr (hx.line_rt hrun.rtIn h).1)) fun h ↦ .inr (.inl h))
    (hm.df.trans hrun.df)
  have hgh' : x.Gh (gOf σ87' env) := hgh.gOf (by decide) rfl
  refine hA.next_out (S := w71.S0) (B := c87) (σ := σ87') (p := 9) (lim := [(9, 0, 64), (5, 24, 32)]) hm hpc w71_0
    (fresh2_none (by decide)) (aliases (c := c87) rfl hgh' (hx.runG_inv hrun'))
    (fun q hq ↦ by simp [c87, base] at hq) (fun a h ↦ ?_)
    ⟨hgh', hkeep.gOf (by decide) rfl, l, x.need, hrun', by unfold need; omega, shl3_eval hv⟩
  have key : InLim env (c71.dirty ++ [(5, 24, 32)]) a ∨ InLim env [(9, 0, 64)] a ∨ False := by
    rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact .inl (inLim_append.mpr (.inl h))
      · rcases inLim_pair h with h | h
        · exact .inr (.inl h)
        · exact .inl (inLim_append.mpr (.inr h))
    · exact h.elim
  rcases key with h | h | h
  · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) w71_0_cov h)
  · exact .inr (.inr fun ho ↦ hx.own_rt ho (hx.line_rt hrun.rtIn (hln9 a h)).1)
  · exact h.elim

/-- **The scratch taken** (`c87` to `c102`): the slices' checks pass, and the frame holds the scratch's parts. -/
theorem c87_c102 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c87 x.P87 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c102 x.P102 g' st') st := by
  obtain ⟨hgh, hkeep, l, len, hrun, hlen, g46⟩ := hA.p
  let env := c87.envAt k g st.data
  have hR : x.RegAt c87 g rsG := regAt_of (by decide) hgh.addr
  have hb4 : env.regions[4]? = some (x.pass, 193) := hR 4 (20, 193) rfl
  obtain ⟨_, -, hF, -⟩ := id hrun.rtIn
  obtain ⟨-, -, hl16, -⟩ := cell_loads (env := env) (hR 5 (21, 40) rfl) hF
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have ht := hx.words_le
  have htot : x.total = x.stageLen + x.scratchLen := rfl
  obtain ⟨⟨-, -, -, -, -, hws, hstr, -⟩, -⟩ := hx.runG_inv hrun
  have h160 : env.load 4 160 8 = BitVec.ofNat 64 x.stageLen := load_usize (by
    rw [Env.base_eq hb4]
    exact hws (160, x.stageLen) (List.mem_append_left _ (List.mem_of_getElem? (i := 14) rfl)))
  have h27 : (Sym.var 27).eval env = BitVec.ofNat 64 x.total := hkeep.2
  have h46 : (Sym.var 46).eval env = BitVec.ofNat 64 (8 * len) := g46
  -- the scratch's words fit in the lines
  have c1 : (SBool.and (SBool.cmp .ult .W64 (.var 27) (.var 46)).not
      (SBool.cmp .eq .W64 (.var 27) (.var 46)).not).eval env = false := by
    show (!(SBool.cmp .ult .W64 (.var 27) (.var 46)).eval env && !(SBool.cmp .eq .W64 (.var 27) (.var 46)).eval env) = _
    by_cases h64 : 8 * len < 2 ^ 64
    · rw [ult_eval h27 h46 (by omega) h64, eq_eval h27 h46 (by omega) h64]
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
      omega
    · omega
  have c2 : (SBool.cmp .ult .W64 (.var 27) (.load 4 160 8)).eval env = false := by
    rw [ult_eval h27 (b := .load 4 160 8) h160 (by omega) (by omega)]
    exact decide_eq_false (by omega)
  refine At2.walk hp hA w87 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd (c1.symm.trans hc.1) (by decide), fun _ ⟨_, hc, _⟩ ↦
      absurd (c2.symm.trans hc.1) (by decide), fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf σ102 env, ?_⟩, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hrun' := hx.run_frame (hR 0 (17, 568) rfl) hrun hk (hm.sameOutside_within hA.wf (wi_edge w87_2))
    (by decide) hm.df
  have hgh' : x.Gh (gOf σ102 env) := hgh.gOf (by decide) rfl
  have e30 : gOf σ102 env 30 = BitVec.ofNat 64 x.scratchLen := by
    refine (sub_eval h27 (b := .load 4 160 8) h160 (by omega) (by omega)).trans ?_
    rw [htot, Nat.add_sub_cancel_left]
  have e33 : gOf σ102 env 33 = Commit.off l.1 (8 * x.stageLen) := by
    show env.load 5 16 8 + (Sym.bin .mul .W64 (.load 4 160 8) (.lit 8)).eval env = _
    rw [hl16, mul8_eval (a := .load 4 160 8) h160]
  have e34 : gOf σ102 env 34 = BitVec.ofNat 64 (if x.stream then 1 else 0) := by
    have hw : wordOf st.data.dmem (x.pass + BitVec.ofNat 64 192) 1 = if x.stream then 1 else 0 := by
      have h0 := hstr 0 (by simp)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
      have h0' : st.data.dmem.get? (x.pass + BitVec.ofNat 64 192) = some (if x.stream then 1 else 0) := h0
      simp only [wordOf, List.range_one, List.map_singleton, List.sum_singleton, add_ofNat_zero, h0',
        Option.getD_some, Nat.pow_zero, Nat.mul_one]
      split <;> rfl
    have hz : (Sym.un (.zext .W8) .W32 (.load 4 192 1)).eval env = BitVec.ofNat 64 (if x.stream then 1 else 0) := by
      refine ProverX64V3Clmul.Pool.Fixups.eval_zext8 ?_ (by split <;> decide)
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb4]
      exact congrArg _ hw
    show UnOp.apply .trunc .W8 ((Sym.un (.zext .W8) .W32 (.load 4 192 1)).eval env) = _
    rw [hz]
    split <;> decide
  exact hA.next (S := w87.S2) (B := c102) (σ := σ102) (p := 9) (lim := [(0, 71, 160)]) hm hpc w87_2
    (fresh2_none (by decide)) (aliases (c := c102) rfl hgh' (hx.runG_inv hrun'))
    (fun q hq ↦ by simp [c102, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w87_2_cov (fun _ h ↦ h))
    ⟨hgh', l, ⟨hkeep.1, e30, h160, hl16, e33, e34⟩, len, hrun', hlen⟩

/-- **`with_scratch` on a claim**: from the closure's entry to `c102` with worker `0`'s scratch borrowed, its lines
holding the stage's and the scratch's words, nothing of the window written yet; or a stop. -/
theorem entry_c102 (hp : Placed code k) {tb : BitVec 64} (htls : TlsGetAddrSpec x.rt x.Sc tb)
    (hplt : PltJmp "__tls_get_addr") (htb : x.tbs 0 = tb)
    (hreg : ProverX64V3Clmul.Runtime.Register.RegisterSpec x.rt x.Sc)
    (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.Sc) (hset : MemsetSpec x.Sc) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 fsz x.Out NoH c102 x.P102 g' st') ∨ AtStop st')
      ⟨x.m0, Host.addrOf k⟩ :=
  Eventually.bind (entry_c27 hx hp htls hplt htb hreg) fun _ ⟨_, h⟩ ↦ Eventually.bind (c27_next hx hp hres h)
    fun _ h ↦ by
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ | h
      · exact (c87_c102 hx hp h).mono fun _ h ↦ .inl h
      · exact Eventually.bind (c52_c71 hx hp hset h) fun _ ⟨_, h⟩ ↦ Eventually.bind (c71_c87 hx hp h)
          fun _ ⟨_, h⟩ ↦ (c87_c102 hx hp h).mono fun _ h ↦ .inl h
      · exact .done _ (.inr h)

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
