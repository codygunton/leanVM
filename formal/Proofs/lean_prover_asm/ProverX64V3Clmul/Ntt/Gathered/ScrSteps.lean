module

public import ProverX64V3Clmul.Ntt.Gathered.ScrFrame
public import ProverX64V3Clmul.Ntt.Gathered.ScrWalks
public import ProverX64V3Clmul.Runtime.Register
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Pool.Fixups.FixValues
public import ProverAsm.Runtime.X64.GotSlots
public meta import ProverX64V3Clmul.Ntt.Gathered.ScrWalks

/-!
# `GatheredPass::run`'s task closure: from the entry to the borrow

`entry_c27`: the pass, the window and the scratch's words are read, `__tls_get_addr` gives the dispatcher's block
of thread-local storage, so `SCRATCH`'s cell is worker `0`'s (`cell_eq`); the state byte is `0` or `1`
(`panic_access_error` is not taken), with `1`, the thread's first use, `register` records the destructor and the
byte becomes `0`; the borrow flag is `0` (`panic_already_borrowed` is not taken). At the borrow (`c27`) the claim
is as at its start, its scratch free (`PFree`).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.RunClosure0
open ProverX64V3Clmul.Ntt (ScrCtx RtIn RtNow rtNow_iff ScratchF)
open ProverX64V3Clmul.Runtime (TlsGetAddrSpec.plt)
open ProverX64V3Clmul.Ntt.HandOver (inRange_add' load_usize add_ofNat_zero ofNat_toNat')

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

namespace GCtx

variable (x : GCtx)

/-- The claim before its first group, the scratch free. -/
def Free [Kraken.Labels] (d : MachineData) : Prop := ∃ l len, x.RunG D0 l len 0 d

/-- The table and the scratch's words, which `with_scratch` keeps in R12 and R13. -/
def Keep (g : Nat → BitVec 64) : Prop := g 26 = x.ntt ∧ g 27 = BitVec.ofNat 64 x.total

section
variable [Kraken.Labels]

/-- At `c13`: the pass a region, the window. -/
def P13 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ q ∈ c13.rs, g q.1 = x.addr q.1) ∧ g 23 = x.win ∧ x.Free d

/-- At `c20`, after `__tls_get_addr`: ghost `22` the dispatcher's block of thread-local storage. -/
def P20 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ q ∈ c20.rs, g q.1 = x.addr q.1) ∧ g 23 = x.win ∧ g 24 = x.basep ∧ x.Keep g ∧ g 22 = x.tbs 0 ∧ x.Free d

/-- At `c21`: the cell a region. -/
def P21 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ q ∈ c21.rs, g q.1 = x.addr q.1) ∧ x.Keep g ∧ g 22 = x.tbs 0 ∧ x.Free d

/-- **At the borrow** (`c27`), and after `register` (`c1593`): the scratch free. -/
def PFree (g : Nat → BitVec 64) (d : MachineData) : Prop := x.Gh g ∧ x.Keep g ∧ x.Free d

end

end GCtx

end

public section

theorem cxa_mem : "__cxa_thread_atexit_impl" ∈ runtimeSyms := by decide

/-- `a - 560 + 48 = a - 512`. -/
theorem fb48 (a : BitVec 64) : a - 560#64 + BitVec.ofInt 64 48 = a - 512#64 := by
  rw [eq_sub_iff_add_eq, add_assoc, show BitVec.ofInt 64 48 + 512#64 = 560#64 from rfl, sub_add_cancel]

/-- `SCRATCH`'s `tls_index`, as the code names it. -/
theorem tlsLbl_eq [Kraken.Labels] :
    (Kraken.label! (scratchLbl ++ "@TLSLD")).toBitVec = addrOf scratchTlsIndexLabel := by
  rw [show scratchLbl ++ "@TLSLD" = scratchTlsIndexLabel by decide]
  rfl

section
variable [Kraken.Labels]

/-- **The cell's words** where a scratch holds: the flag, the capacity, the buffer, the length. -/
theorem cell_loads {env : Env} {r : Nat} {c : BitVec 64} (hb : env.regions[r]? = some (c, 40))
    {l : BitVec 64 × Nat} {f len : Nat} (hF : ScratchF env.mem0 c l f len) :
    env.load r 0 8 = BitVec.ofNat 64 f ∧ env.load r 8 8 = BitVec.ofNat 64 l.2 ∧ env.load r 16 8 = l.1 ∧
      env.load r 24 8 = BitVec.ofNat 64 len := by
  have e : ∀ o, env.load r o 8 = BitVec.ofNat 64 (wordOf env.mem0 (c + BitVec.ofNat 64 o) 8) := fun o ↦ by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, add_ofNat_zero, hF.1.2]
  · rw [e]; exact congrArg _ hF.2.1.2
  · rw [e]; exact (congrArg _ hF.2.2.1.2).trans (ofNat_toNat' _)
  · rw [e]; exact congrArg _ hF.2.2.2.1.1.2

/-- The state byte, `0` or `1`, as the code extends it. -/
theorem state_load {env : Env} {r : Nat} {c : BitVec 64} (hb : env.regions[r]? = some (c, 40))
    {l : BitVec 64 × Nat} {f len : Nat} (hF : ScratchF env.mem0 c l f len) :
    ∃ s, (Sym.un (.zext .W8) .W32 (.load r 32 1)).eval env = BitVec.ofNat 64 s ∧ (s = 0 ∨ s = 1) := by
  obtain ⟨s, hs1, hs01⟩ := hF.2.2.2.2.1
  refine ⟨s, ProverX64V3Clmul.Pool.Fixups.eval_zext8 ?_ (by omega), hs01⟩
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb]
  exact congrArg _ hs1.2

/-- The state byte `0` or `1`: the test for a destroyed thread-local fails. -/
theorem state_cond {env : Env} {r s : Nat}
    (hz : (Sym.un (.zext .W8) .W32 (.load r 32 1)).eval env = BitVec.ofNat 64 s) (hs : s = 0 ∨ s = 1)
    (h1 : (SBool.cmp .eq .W32 (.un (.zext .W8) .W32 (.load r 32 1)) (.lit 1)).not.eval env = true)
    (h2 : (SBool.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W8) .W32 (.load r 32 1))
      (.un (.zext .W8) .W32 (.load r 32 1))) (.lit 0)).not.eval env = true) : False := by
  change (!CmpOp.apply .eq .W32 ((Sym.un (.zext .W8) .W32 (.load r 32 1)).eval env) (BitVec.ofNat 64 1)) = true at h1
  change (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.un (.zext .W8) .W32 (.load r 32 1)).eval env)
    ((Sym.un (.zext .W8) .W32 (.load r 32 1)).eval env)) (BitVec.ofNat 64 0)) = true at h2
  rw [hz] at h1 h2
  rcases hs with rfl | rfl
  · revert h2; decide
  · revert h1; decide

/-- The borrow flag `0`: the test for a held borrow fails. -/
theorem borrow_cond {env : Env} {r : Nat} (hz : env.load r 0 8 = 0#64) :
    (SBool.cmp .eq .W64 (.load r 0 8) (.lit 0)).eval env = true := by
  show CmpOp.apply .eq .W64 (env.load r 0 8) (BitVec.ofNat 64 0) = true
  rw [hz]
  decide

end

namespace GCtx

section
variable [Host] {x : GCtx} {k : Nat} (hx : x.Ok)
include hx

omit [Host] hx in
/-- A region's base, as an alias at offset `o` states it. -/
theorem alias_at {env : Env} {r : Nat} {b v : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    (h : v = b) : v = env.base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hb, h]
  exact (BitVec.add_zero b).symm

/-- **The words `with_scratch` starts from**, along the claim: the environment's four, the pass's stage and
scratch. -/
theorem Ok.env_loads {d : MachineData} (h : x.Free d) {env : Env} (he : env.mem0 = d.dmem) :
    (env.base 1 = x.env → env.load 1 0 8 = x.pass ∧ env.load 1 8 8 = x.win ∧ env.load 1 16 8 = x.ntt ∧
      env.load 1 24 8 = x.basep) ∧
    ∀ r, env.base r = x.pass → env.load r 160 8 = BitVec.ofNat 64 x.stageLen ∧
      env.load r 168 8 = BitVec.ofNat 64 x.scratchLen := by
  obtain ⟨l, len, hrun⟩ := h
  obtain ⟨⟨e0, e8, e16, e24, -, hws, -⟩, -⟩ := hx.runG_inv hrun
  have L : ∀ {r o : Nat} {a v : BitVec 64}, env.base r = a → UsizeAt d.dmem (a + BitVec.ofNat 64 o) v.toNat →
      env.load r o 8 = v := fun hb hu ↦
    (load_usize (by rw [hb, he]; exact hu)).trans (ofNat_toNat' _)
  refine ⟨fun hb ↦ ⟨L hb (by rw [add_ofNat_zero]; exact e0), L hb e8, L hb e16, L hb e24⟩, fun r hb ↦ ⟨?_, ?_⟩⟩
  · exact load_usize (by
      rw [hb, he]
      exact hws (160, x.stageLen) (List.mem_append_left _ (List.mem_of_getElem? (i := 14) rfl)))
  · exact load_usize (by
      rw [hb, he]
      exact hws (168, x.scratchLen) (List.mem_append_left _ (List.mem_of_getElem? (i := 15) rfl)))

/-- **`SCRATCH`'s cell**: the dispatcher's block plus `@DTPOFF`. -/
theorem Ok.cell_eq {g : BitVec 64} (hg : g = x.tbs 0) :
    g + (Kraken.label! (scratchLbl ++ "@DTPOFF")).toBitVec = x.cell0 := by
  have h : BitVec.ofNat 64 x.off = addrOf scratchDtpoffLabel := hx.dtp
  rw [hg, show scratchLbl ++ "@DTPOFF" = scratchDtpoffLabel by decide]
  show x.tbs 0 + addrOf scratchDtpoffLabel = _
  rw [← h]
  rfl

/-- **The entry to `c13`**: the pass and the window. -/
theorem entry_c13 (hp : Placed code k) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c13 x.P13 g' st')
      ⟨x.m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hx
  have hR := entry_regAt (x := x) hx.env_eq
  refine At2.walk hp hA wEntry ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := entry.envAt k x.g0 x.m0
  refine .done _ ⟨gOf σ13 env, ?_⟩
  have hk := hm.kept_ro hA.wf
  have hb : ∀ (r : Nat) (q : Nat × Nat), rsE[r]? = some q → env.regions[r]? = some (x.addr q.1, q.2) := hR
  obtain ⟨l, len, h0⟩ := hx.run_start
  have hrun := hx.run_frame (hb 0 _ rfl) h0 hk (hm.sameOutside_within hA.wf (wi_edge wEntry_0)) (by decide) hm.df
  obtain ⟨hE, -⟩ := hx.env_loads (env := env) ⟨l, len, h0⟩ rfl
  obtain ⟨e0, e8, -, -⟩ := hE (Env.base_eq (hb 1 _ rfl))
  have hv : ∀ (r : Nat) (q : Nat × Nat), rsE[r]? = some q → entry.rs[r]?.map (fun p ↦ x.g0 p.1) = some (x.addr q.1) :=
    fun r q hq ↦ by
    have := hR r q hq
    rw [Cut.regions_get] at this
    cases h : entry.rs[r]? with
    | none => rw [h] at this; cases this
    | some p =>
      rw [h] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this ⊢
      exact this.1
  have hg : ∀ q ∈ c13.rs, gOf σ13 env q.1 = x.addr q.1 := by
    intro q hq
    simp only [c13, pro, rs0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Option.some.inj (hv 0 _ rfl)
    · exact Option.some.inj (hv 1 _ rfl)
    · exact Option.some.inj (hv 2 _ rfl)
    · exact Option.some.inj (hv 3 _ rfl)
    · exact Option.some.inj (hv 4 _ rfl)
    · exact e0
  have hR' : x.RegAt c13 (gOf σ13 env) c13.rs := regAt_of (List.take_length ..) hg
  have hfree : x.Free st'.data := ⟨l, len, hrun⟩
  refine hA.next (S := wEntry.S0) (B := c13) (σ := σ13) (p := 5) (lim := [(0, 112, 560)]) hm hpc wEntry_0
    (hx.fresh hR' (by decide) le_rfl rfl (hA.kept.trans hk) 5) (fun q hq ↦ ?_)
    (fun q hq ↦ by simp [c13, pro] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) wEntry_0_cov (fun _ h ↦ h))
    ⟨hg, e8, hfree⟩
  have hb5 : (c13.envAt k (gOf σ13 env) st'.data).regions[5]? = some (x.pass, 193) := hR' 5 (20, 193) rfl
  simp only [c13, pro, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alias_at hb5 e0
  · exact alias_at hb5 ((hx.env_loads (env := c13.envAt k (gOf σ13 env) st'.data) hfree rfl).1
      (Env.base_eq (hR' 1 (5, 32) rfl))).1

omit hx in
/-- RSP at a call from the frame. -/
theorem call_rsp {env : Env} (hb : env.regions[0]? = some (x.fb, 568)) {S : SState} {d : MachineData}
    (hm : Match env S d) (hS : S.reg .rsp = some (.ptr 0 48)) : rspOf d = rspOf x.m0 - 512#64 :=
  (hm.regs .rsp _ hS).trans (by
    show env.base 0 + BitVec.ofInt 64 48 = _
    rw [Env.base_eq hb]
    exact fb48 _)

/-- **`__tls_get_addr`'s call** (`c13` to `c20`): the dispatcher's block of thread-local storage. -/
theorem c13_c20 (hp : Placed code k) {tb : BitVec 64} (htls : TlsGetAddrSpec x.rt x.Sc tb)
    (hplt : PltJmp "__tls_get_addr") (htb : x.tbs 0 = tb) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c13 x.P13 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c20 x.P20 g' st') st := by
  obtain ⟨hg, g23, l, len, hrun⟩ := hA.p
  let env := c13.envAt k g st.data
  have hR : x.RegAt c13 g c13.rs := regAt_of (List.take_length ..) hg
  have hb0 : env.regions[0]? = some (x.fb, 568) := hR 0 (17, 568) rfl
  refine At2.walk hp hA w13 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hrun1 := hx.run_frame hb0 hrun hk (hm.sameOutside_within hA.wf (wi_call w13_0)) (by decide) hm.df
  have hrsp := call_rsp hb0 hm w13_0_regs.1
  have hrdi : reg st1.data .rdi = addrOf scratchTlsIndexLabel := (hm.regs .rdi _ w13_0_regs.2).trans tlsLbl_eq
  obtain ⟨σ, -, hpre, hown, hpost'⟩ := hx.run_call hrun1 hrsp
  have htlsAt : TlsIndexAt st1.data.dmem (addrOf scratchTlsIndexLabel) := (hx.runG_inv hrun1).2.2.2.1
  refine (At2.call (H' := NoH) (P' := x.P20)
    (Rc := fun a ↦ (x.Rt0 a ∨ scratch st1.data x.Sc a) ∧ ¬ InLim env [(0, 0, 48)] a)
    hA hm hpc (TlsGetAddrSpec.plt htls hplt σ)
    ⟨hpre, by rw [hrdi]; exact htlsAt.1, by rw [hrdi]; exact htlsAt.2.1, hrun1.df⟩ rfl w13_0
    fun st2 ⟨⟨σ', hpost, hlive, hrax, hhk⟩, hdf2⟩ ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  have hfree2 : x.Free st2.data := hpost' x.Sc (Nat.le_add_right _ _) σ' _ hpost hlive hhk hdf2
  obtain ⟨hE, hW⟩ := hx.env_loads (env := env) ⟨l, len, hrun⟩ rfl
  obtain ⟨e0, e8, e16, e24⟩ := hE (Env.base_eq (hR 1 (5, 32) rfl))
  obtain ⟨e160, e168⟩ := hW 5 (Env.base_eq (hR 5 (20, 193) rfl))
  have hg' : ∀ q ∈ c20.rs, gC σ20 [(.rax, 22)] [] env st2.data q.1 = x.addr q.1 := by
    intro q hq
    simp only [c20, pro, rs0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hg _ (by decide)
  have e22 : gC σ20 [(.rax, 22)] [] env st2.data 22 = x.tbs 0 := by
    show st2.data.regs.get64 .rax = _
    rw [show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax, hrdi, htlsAt.2.2.2, htb]
    exact BitVec.add_zero _
  have e27 : gC σ20 [(.rax, 22)] [] env st2.data 27 = BitVec.ofNat 64 x.total := by
    show env.load 5 160 8 + env.load 5 168 8 = _
    rw [e160, e168, ← BitVec.ofNat_add]
    rfl
  have hR' : x.RegAt c20 (gC σ20 [(.rax, 22)] [] env st2.data) c20.rs := regAt_of (List.take_length ..) hg'
  refine ⟨hx.callEff hR (by decide) le_rfl rfl (List.mem_singleton_self _) (S' := x.Sc)
      (by have := hx.sc; omega) hrsp (post_same hpost hrun1.kept hown fun _ h ↦ h.elim) hpost.1.2 hpost.1.1,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq ↦ ?_,
    fun q hq ↦ by simp [c20, pro] at hq, fun a h ↦ ?_, ⟨hg', g23, e24, ⟨e16, e27⟩, e22, hfree2⟩⟩
  · have hb4 : (c20.envAt k (gC σ20 [(.rax, 22)] [] env st2.data) st2.data).regions[4]? = some (x.pass, 193) :=
      hR' 4 (20, 193) rfl
    simp only [c20, pro, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias_at hb4 (hg' (20, 193) (by decide))
    · exact alias_at hb4 ((hx.env_loads (env := c20.envAt k _ st2.data) hfree2 rfl).1
        (Env.base_eq (hR' 1 (5, 32) rfl))).1
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w13_0_cov (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim

/-- **`c20` to `c21`**: the cell, the window's header and `basep`'s word regions. -/
theorem c20_c21 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c20 x.P20 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c21 x.P21 g' st') st := by
  obtain ⟨hg, g23, g24, hkeep, g22, l, len, hrun⟩ := hA.p
  let env := c20.envAt k g st.data
  have hR : x.RegAt c20 g c20.rs := regAt_of (List.take_length ..) hg
  refine At2.walk hp hA w20 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf σ21 env, ?_⟩, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hrun' := hx.run_frame (hR 0 (17, 568) rfl) hrun hk (hm.sameOutside_within hA.wf (wi_edge w20_0))
    (by decide) hm.df
  have hfree : x.Free st'.data := ⟨l, len, hrun'⟩
  have e21 : gOf σ21 env 21 = x.cell0 := hx.cell_eq g22
  have hg' : ∀ q ∈ c21.rs, gOf σ21 env q.1 = x.addr q.1 := by
    intro q hq
    simp only [c21, pro, rs21, rs0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg (17, 568) (by decide)
    · exact hg (5, 32) (by decide)
    · exact hg (18, 8) (by decide)
    · exact hg (19, 8) (by decide)
    · exact hg (20, 193) (by decide)
    · exact hg (25, 16) (by decide)
    · exact e21
    · exact g23
    · exact g24
  have hR' : x.RegAt c21 (gOf σ21 env) c21.rs := regAt_of (List.take_length ..) hg'
  refine hA.next (S := w20.S0) (B := c21) (σ := σ21) (p := 6) (lim := []) hm hpc w20_0
    (hx.fresh hR' (by decide) le_rfl rfl (hA.kept.trans hk) 6) (fun q hq ↦ ?_)
    (fun q hq ↦ by simp [c21, pro] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w20_0_cov (fun _ h ↦ h))
    ⟨hg', hkeep, g22, hfree⟩
  let env' := c21.envAt k (gOf σ21 env) st'.data
  have hb4 : env'.regions[4]? = some (x.pass, 193) := hR' 4 (20, 193) rfl
  have hb6 : env'.regions[6]? = some (x.cell0, 40) := hR' 6 (21, 40) rfl
  have hb7 : env'.regions[7]? = some (x.win, 32) := hR' 7 (23, 32) rfl
  have hb8 : env'.regions[8]? = some (x.basep, 8) := hR' 8 (24, 8) rfl
  obtain ⟨e0, e8, -, e24⟩ := (hx.env_loads (env := env') hfree rfl).1 (Env.base_eq (hR' 1 (5, 32) rfl))
  simp only [c21, pro, aliases21, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact alias_at hb4 (hg (20, 193) (by decide))
  · exact alias_at hb4 e0
  · exact alias_at hb6 e21
  · show g 22 + ((Kraken.label! (scratchLbl ++ "@DTPOFF")).toBitVec + BitVec.ofNat 64 32) =
      env'.base 6 + BitVec.ofInt 64 32
    rw [Env.base_eq hb6, ← BitVec.add_assoc, hx.cell_eq g22]
    rfl
  · exact alias_at hb7 g23
  · exact alias_at hb7 e8
  · exact alias_at hb8 g24
  · exact alias_at hb8 e24

omit hx in
/-- `Gh` from the ghosts of a cut whose regions are `rsG`'s in another order. -/
theorem Gh.of_addr {g : Nat → BitVec 64} (h : ∀ q ∈ c21.rs, g q.1 = x.addr q.1) : x.Gh g :=
  ⟨h (17, 568) (by decide), h (5, 32) (by decide), h (18, 8) (by decide), h (19, 8) (by decide),
    h (20, 193) (by decide), h (21, 40) (by decide), h (23, 32) (by decide), h (24, 8) (by decide),
    h (25, 16) (by decide)⟩

/-- A frame's edge writes, with the claim's cell the only other region written. -/
theorem Ok.lim_two {env : Env} {r : Nat} (hb0 : env.regions[0]? = some (x.fb, 568))
    (hb : env.regions[r]? = some (x.cell0, 40)) {q1 q2 : Nat × Nat × Nat} (h1 : q1.1 = 0 ∧ q1.2.2 ≤ 560)
    (h2 : q2.1 = r ∧ q2.2.2 ≤ 40) {a : BitVec 64} (h : InLim env [q1, q2] a) :
    scratch x.m0 x.S a ∨ InRange x.cell0 scratchCellBytes a := by
  obtain ⟨q, hq, rest⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl (hx.lim_frame hb0 (lim := [q]) (fun q' h' ↦ by rw [List.mem_singleton.mp h']; exact h1)
      ⟨q, List.mem_singleton_self _, rest⟩)
  · exact .inr (hx.lim_cell hb (lim := [q]) (fun q' h' ↦ by rw [List.mem_singleton.mp h']; exact h2)
      ⟨q, List.mem_singleton_self _, rest⟩)

/-- **After `register`** (`c1593`): the state byte `0` (alive), to the borrow. -/
theorem c1593_c27 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c1593 x.PFree g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c27 x.PFree g' st') st := by
  obtain ⟨hgh, hkeep, l, len, hrun⟩ := hA.p
  let env := c1593.envAt k g st.data
  have hR : x.RegAt c1593 g rsG := regAt_of (by decide) hgh.addr
  have hb5 : env.regions[5]? = some (x.cell0, 40) := hR 5 (21, 40) rfl
  obtain ⟨σ, -, hF, -⟩ := id hrun.rtIn
  refine At2.walk hp hA w1593 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf [] env, ?_⟩, fun _ ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  rotate_left
  · have h := borrow_cond (cell_loads hb5 hF).1
    exact absurd (h.symm.trans hc.1) (by decide)
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf (wi_edge w1593_0)
  have h32 : ∀ a, InLim env [(5, 32, 33)] a → a = x.cell0 + 32#64 := fun a h ↦ by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb5] at hb
    cases hb
    dsimp only at h1 h2
    have := a.isLt
    have hnw := hx.cell_nw
    unfold NoWrap scratchCellBytes at hnw
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hb : st'.data.dmem.get? (x.cell0 + 32#64) = some 0 := by
    have h := hm.bytesAt_write hb5 (o := 32) (n := 1) (v := .lit 0) (by decide) fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact w1593_state
    have h0 := h 0 (by simp)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    rw [h0, show (Sym.lit 0).eval env = 0#64 from rfl]
    decide
  obtain ⟨l', len', hr⟩ := (rtNow_iff hx.scr).mp
    (((rtNow_iff hx.scr).mpr ⟨l, len, hrun.rtIn⟩).setAlive hx.scr hk (hW.mono fun a h ↦ h32 a h) hb)
  have hrun' := hx.run_to hrun hr hk hW (fun p hp ↦ .inr (.inl (hx.lim_cell hb5 (by decide) hp)))
    (hm.df.trans hrun.df)
  have hgh' : x.Gh (gOf [] env) := hgh
  exact hA.next (S := w1593.S0) (B := c27) (σ := []) (p := 9) (lim := [(5, 32, 33)]) hm hpc w1593_0
    (fresh2_none (by decide)) (aliases (c := c27) rfl hgh' (hx.runG_inv hrun'))
    (fun q hq ↦ by simp [c27, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w1593_0_cov (fun _ h ↦ h))
    ⟨hgh', hkeep, l', len', hrun'⟩

/-- **The state byte and the flag** (`c21`): to the borrow, or by `register` on the thread's first use. -/
theorem c21_c27 (hp : Placed code k) (hreg : ProverX64V3Clmul.Runtime.Register.RegisterSpec x.rt x.Sc)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c21 x.P21 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c27 x.PFree g' st') st := by
  obtain ⟨hg, hkeep, g22, l, len, hrun⟩ := hA.p
  have hgh := Gh.of_addr hg
  let env := c21.envAt k g st.data
  have hR : x.RegAt c21 g c21.rs := regAt_of (List.take_length ..) hg
  have hb0 : env.regions[0]? = some (x.fb, 568) := hR 0 (17, 568) rfl
  have hb6 : env.regions[6]? = some (x.cell0, 40) := hR 6 (21, 40) rfl
  obtain ⟨_, -, hF, -⟩ := id hrun.rtIn
  obtain ⟨s, hz, hs01⟩ := state_load (env := env) hb6 hF
  have hbo := borrow_cond (cell_loads (env := env) hb6 hF).1
  refine At2.walk hp hA w21 ⟨trivial, rfl, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ (state_cond hz hs01 hc.1 hc.2.1).elim, fun st1 ⟨hm, _, hpc⟩ ↦ ?_,
      fun _ ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf [] env, ?_⟩, trivial⟩
  · -- the thread's first use: `register`
    refine Eventually.bind (p := fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c1593 x.PFree g' st') ?_
      fun _ ⟨_, h⟩ ↦ c1593_c27 hx hp h
    have hk := hm.kept_ro hA.wf
    have hrun1 := hx.run_frame hb0 hrun hk (hm.sameOutside_within hA.wf (wi_call w21_1)) (by decide) hm.df
    have hrsp := call_rsp hb0 hm w21_1_regs
    obtain ⟨σ, hpre, -, hown, hpost'⟩ := hx.run_call hrun1 hrsp
    refine (At2.call (H' := NoH) (P' := x.PFree)
      (Rc := fun a ↦ (x.Rt0 a ∨ scratch st1.data (x.Sc + 56) a) ∧ ¬ InLim env [(0, 0, 48)] a) hA hm hpc (hreg σ)
      ⟨hpre, hrun1.df, (RtPre.gotAt hpre (List.singleton_sublist.mpr cxa_mem) (areas := [])
        fun _ h ↦ absurd h List.not_mem_nil).1, hx.cxa⟩ rfl w21_1
      fun st2 ⟨⟨σ', hpost, hlive, hhk⟩, hdf2⟩ ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
    obtain ⟨l2, len2, hrun2⟩ := hpost' _ le_rfl σ' _ hpost hlive hhk hdf2
    have hgh' : x.Gh (gC [] [] [] env st2.data) := hgh
    refine ⟨hx.callEff hR (by decide) le_rfl rfl (List.mem_singleton_self _) (S' := x.Sc + 56)
        (by have := hx.sc; omega) hrsp (post_same hpost hrun1.kept hown fun _ h ↦ h.elim) hpost.1.2 hpost.1.1,
      fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
      aliases (c := c1593) rfl hgh' (hx.runG_inv hrun2), fun q hq ↦ by simp [c1593, base] at hq, fun a h ↦ ?_,
      ⟨hgh', hkeep, l2, len2, hrun2⟩⟩
    rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w21_1_cov (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim
  · have h : (!(SBool.cmp .eq .W64 (.load 6 0 8) (.lit 0)).eval env) = true := hc.1
    rw [hbo] at h
    exact absurd h (by decide)
  · have hk := hm.kept_ro hA.wf
    have hrun' := hx.run_frame hb0 hrun hk (hm.sameOutside_within hA.wf (wi_edge w21_3)) (by decide) hm.df
    have hgh' : x.Gh (gOf [] env) := hgh
    exact hA.next (S := w21.S3) (B := c27) (σ := []) (p := 9) (lim := [(0, 200, 208)]) hm hpc w21_3
      (fresh2_none (by decide)) (aliases (c := c27) rfl hgh' (hx.runG_inv hrun'))
      (fun q hq ↦ by simp [c27, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w21_3_cov (fun _ h ↦ h))
      ⟨hgh', hkeep, l, len, hrun'⟩

/-- **From the entry to the borrow.** -/
theorem entry_c27 (hp : Placed code k) {tb : BitVec 64} (htls : TlsGetAddrSpec x.rt x.Sc tb)
    (hplt : PltJmp "__tls_get_addr") (htb : x.tbs 0 = tb)
    (hreg : ProverX64V3Clmul.Runtime.Register.RegisterSpec x.rt x.Sc) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c27 x.PFree g' st')
      ⟨x.m0, Host.addrOf k⟩ :=
  Eventually.bind (entry_c13 hx hp) fun _ ⟨_, h⟩ ↦ Eventually.bind (c13_c20 hx hp htls hplt htb h) fun _ ⟨_, h⟩ ↦
    Eventually.bind (c20_c21 hx hp h) fun _ ⟨_, h⟩ ↦ c21_c27 hx hp hreg h

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
