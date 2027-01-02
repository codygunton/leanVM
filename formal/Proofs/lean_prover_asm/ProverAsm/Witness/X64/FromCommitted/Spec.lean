module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverAsm.Witness.X64.FromCommitted.Lone
public import ProverAsm.Witness.X64.FromCommitted.Post
import ProverAsm.Heavy

/-!
# `from_committed` meets its contract

`fromCommitted_spec`: `FromCommittedSpec`, extended with the exact list of the new live blocks, from the contracts of the allocator, of
`__tls_get_addr` and of `block_lanes_into`, and two interfaces: `FcClaims`, the claims of the job's trampoline, and `DispatchSite`, the pool's
dispatch inlined between directives `213` and `331`.

The head ends before the tasks (`AtTasks`). The tasks run in the pool (`DispatchSite`) or in the function itself (`tasks_lone`); both give
`Ran`, thus the state at `331` (`AtTasks.after`). The tail ends at the return (`AtTail.back`, `Back.post`).
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Contract.KeccakGkr
open ProverAsm.Witness.X64.Tramp.Fc (FcEnv)

@[expose] public section

/-- **The interface of the job's trampoline**: its claims, with the stops `Stp`, with `S1` bytes of stack, `S2` of them for the callees. -/
def FcClaimsAt [Host] (Stp : MachineState → Prop) (rt : Runtime) (S1 S2 : Nat) : Prop :=
  ∀ (e : FcEnv) (T : Nat) (tbs : Nat → BitVec 64) (vt cell : BitVec 64), e.Ok S1 S2 → (∀ p, e.J p → GotApart p 1) →
    e.Claims rt S1 T tbs vt cell Stp

/-- **The trampoline's claims on the caller's thread, and on the pool for each cause of a refused request** (`EachCause`). -/
def FcClaims [Host] (Stp : MachineState → Prop) (rt : Runtime) (S1 S2 : Nat) : Prop :=
  FcClaimsAt Stp rt S1 S2 ∧ EachCause (fun h stop ↦ @FcClaimsAt h stop rt S1 S2) Stp

/-- **The interface of the pool's dispatch**, inlined between directives `213` and `331` of the function placed at `k`: from a state before the
tasks, with two blocks and two threads or more, the run stops in `Stp` or reaches `331`, the tasks done, with `S1` bytes of stack used. The
runtime `rt`, `WORKER_ID`'s address `cell` and the scratches' offset `off` are those of the contract of `drain`. -/
def DispatchSite [Host] (Stp : MachineState → Prop) (k : Nat) (rt : Runtime) (cell : BitVec 64) (off S1 : Nat) : Prop :=
  ∀ (c : Fn) (σ1 : RtState) (ext sv : BitVec 64) (st : MachineState), c.rt = rt → c.cell = cell → c.sc.off = off →
    c.Pre → S1 + 224 ≤ c.S → 2 ≤ c.w → 2 ≤ c.T →
    st.pc = Host.addrOf (k + 213) → AtTasks c σ1 ext sv st.data →
      Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ st'.pc = Host.addrOf (k + 331) ∧
        ∃ σ2 l2, Ran c σ1 σ2 l2 S1 ext st.data st'.data) st

end

public section

variable [Host] {c : Fn} {σ1 : RtState} {k : Nat} {g : Nat → BitVec 64} {st : MachineState} {S1 S2 : Nat}

/-- **The function without tasks**: `instances` is `0`. -/
theorem AtTasks.none {ext sv : BitVec 64} {s e : MachineData} (h : AtTasks c σ1 ext sv s) (hw : c.w = 0) (hd : e.dmem = s.dmem) (hsp : rspOf e = rspOf s)
    (h15 : e.regs.get64 .r15 = s.regs.get64 .r15) (hdf : e.df = false) : Ran c σ1 σ1 c.sc.lines S1 ext s e := by
  have q : QuietStep c.rt c.T c.pool c.wp c.cell { c.sc with lines := c.sc.lines } [] σ1 σ1 s.dmem e.dmem := by
    rw [hd]; exact .refl h.past.rt.1
  refine ⟨q.dispatchRt h.past.rt.2.2.1, fun b hb hn ↦ .inr (hn.resolve_left fun h ↦ h hb), fun p _ hp ↦ by rwa [hd], fun p _ hp ↦ by rwa [hd],
    fun p _ ↦ by rw [hd], fun _ h0 _ ↦ by omega, hsp, h15, hdf⟩

/-- **Directives `323` to `331`**: the function runs the tasks itself. -/
theorem tasks_lone {Stp : MachineState → Prop} (hp : Placed code k) (hc : c.Pre) (hS : S1 + 984 ≤ c.S) (h1 : S2 + 1500 ≤ S1) (h2 : Keccak.linearStack ≤ S2) (h3 : 680 ≤ S2)
    (hcl : FcClaims Stp c.rt S1 S2) (L : LoneLib c.rt (c.sc.tbs 0))
    (hA : At2 k c.m 224 c.head.x.Out (Head.Hx c.head) Head.h323 (Head.PEnd c.head) g st (rtRel c.head.x.own))
    (h : AtTasks c σ1 (g 33) (g 34) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ st'.pc = Host.addrOf (k + 331) ∧
      ∃ σ2 l2, Ran c σ1 σ2 l2 (S1 + 8) (g 33) st.data st'.data) st := by
  obtain ⟨⟨⟨⟨hB, h36, h30, hdf⟩, -⟩, -⟩, h42⟩ := hA.p
  obtain ⟨-, a1, a2, b0, b1, b2, b3, b4⟩ := Head.chk_323
  have hx : (Head.h323.envAt k g st.data).base 0 = c.fr :=
    (Env.base_eq (env := Head.h323.envAt k g st.data) (r := 0) (b := g 17) (n := 232) rfl).trans hB.1
  have hinst : g 2 = BitVec.ofNat 64 c.inst := by
    have e1 := hA.m.regs .rbp (.var 2) rfl
    exact e1.symm.trans h.rbp
  have hlt : c.inst < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := hc
    rw [← h7]; exact (NativeRustcX64.reg c.m .rcx).isLt
  have ht : ∀ {env : Env}, env.vars 2 = g 2 →
      (SBool.cmp .eq .W64 (.bin .and .W64 (.var 2) (.var 2)) (.lit 0)).eval env = decide (g 2 = 0) := fun he ↦ by
    rw [Head.var_test, he]
  have hz : g 2 = 0 ↔ c.inst = 0 := by
    rw [hinst, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
  refine At2.walk hp hA (cuts := Head.cuts) (jt := Tail.jt) Head.w323 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- no task
    have h0 : c.inst = 0 := hz.mp (of_decide_eq_true ((ht rfl).symm.trans hcd.1))
    refine .done _ (.inr ⟨hpc, σ1, c.sc.lines, h.none (by unfold Fn.w; omega) (hm.dmem_eq_ro hA.wf Head.chk_323c.2.2) ?_ ?_ (hm.df.trans hdf)⟩)
    · refine (hm.regs .rsp _ a1).trans (Eq.trans ?_ h.rsp.symm)
      show (Head.h323.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
      rw [hx]; rfl
    · exact (hm.regs .r15 _ a2).trans (h30.trans h.r15.symm)
  · have hne : c.inst ≠ 0 := fun h0 ↦ by
      have := (ht rfl).symm.trans hcd.1
      rw [decide_eq_true (hz.mpr h0)] at this; cases this
    have hw : 0 < c.w := by unfold Fn.w; omega
    have E : Entered c (g 33) (g 34) st.data st1.data := by
      refine ⟨?_, ?_, (hm.regs .rsi _ b3).trans rfl, (hm.regs .rdx _ b4).trans h30, ?_, hm.df.trans hdf, hm.kept_ro hA.wf, ?_⟩
      · refine (hm.regs .rsp _ b1).trans ?_
        show (Head.h323.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
        rw [hx]; exact BitVec.add_zero _
      · refine (hm.regs .rdi _ b2).trans ?_
        show (Head.h323.envAt k g st.data).base 0 + BitVec.ofInt 64 128 = _
        rw [hx]; rfl
      · exact (hm.regs .r15 _ Head.chk_323c.2.1).trans (h30.trans h.r15.symm)
      · refine (hm.sameOutside_within hA.wf Head.chk_323c.1).mono fun a ⟨x, hx, b, sz, hb, h1, h2⟩ ↦ ?_
        rw [List.mem_singleton] at hx
        subst hx
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans (show _ = some (g 17, 232) from rfl)))
        have hf := (hc.fr_nat (by omega)).1
        rw [show g 17 = c.fr from hB.1] at h1 h2
        rw [Sym.inRange_iff (by omega)]
        simp only at h1 h2
        omega
    have hok := h.env_ok hc (by omega) hw h1 h2 h3
    have hrun := hcl.1 _ 1 c.sc.tbs (addrOf fromCommittedVtableLabel) c.cell hok
      (fun p hp ↦ (h.job_byte hc (by omega) hw hp).2.2.1.2.1)
    have hpc1 : st1 = ⟨st1.data, (forEachJob fromCommittedTrampoline (c.env (g 33) (g 34)).data (addrOf fromCommittedVtableLabel) c.w).entry⟩ := by
      obtain ⟨d, pc⟩ := st1
      exact congrArg _ hpc.1
    have hret : retOf st1.data = Host.addrOf (k + 331) := hpc.2
    rw [hpc1]
    refine (h.lone_run hc hw hS h1 h2 h3 E hrun L).mono fun _ hr ↦ hr.imp_right fun hr ↦ ⟨hr.1.trans hret, hr.2⟩

/-- **`from_committed` meets its contract**, with `S'` bytes of stack for a callee, `S1` for the tasks, whose claims stop in `Stp`. -/
theorem fromCommitted_spec {Stp : MachineState → Prop} (hStp : ∀ st, Stp st → AtStop st) (hp : Placed code k) (hl : Kraken.label! fromCommittedLabel = Host.addrOf k) {rt : Runtime} {S S' Sd : Nat}
    {cell tb : BitVec 64} {off : Nat} (hS' : S' + 224 ≤ S) (hSd : Sd + 224 ≤ S) (hS : S1 + 984 ≤ S) (h1 : S2 + 1500 ≤ S1)
    (h2 : Keccak.linearStack ≤ S2) (h3 : 680 ≤ S2) (hms : MallocSpec rt S') (hfs : FreeSpec rt S') (htls : TlsGetAddrSpec rt S' tb)
    (hplt : PltJmp "__tls_get_addr") (hbl : BlockLanesSpec rt S') (L : LoneLib rt tb) (hcl : FcClaims Stp rt S1 S2)
    (hd : DispatchSite Stp k rt cell off Sd) : FromCommittedSpec rt S cell tb off := by
  rintro σ T pool wp sc sh instances col rfl rfl m hpre
  let c : Fn := ⟨rt, S, S', σ, T, pool, wp, cell, sc, sh, instances, col, m⟩
  have hc : c.Pre := hpre
  have hy := hc.headOk (c := c) hS'
  rw [hl]
  -- from the state after the tasks to the return
  have fin : ∀ {σ1 ext sv s S0} {st' : MachineState}, S0 + 224 ≤ S → AtTasks c σ1 ext sv s → st'.pc = Host.addrOf (k + 331) →
      (∃ σ2 l2, Ran c σ1 σ2 l2 S0 ext s st'.data) → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        FromCommittedPost rt S σ T pool wp cell sc sh instances col m st.data) ∨ AtStop st) st' := fun {σ1 ext sv s S0 st'} h0 h hpc ⟨σ2, l2, r⟩ ↦ by
    have ht := h.after hc h0 r
    refine (Tail.tail_run hp (ht.ok hc hy) hms hfs hbl (ht.tailAt hpc)).mono fun st'' hf ↦ hf.imp_left fun ⟨e1, e2, e3⟩ ↦ ⟨?_, e2, ?_⟩
    · refine e1.trans ?_
      rw [retOf_eq_word, retOf_eq_word]
      exact congrArg Int64.ofBitVec ht.ret
    · obtain ⟨vp, pad, σ3, B, b1, b2, b3, b4, b5, b6, b7⟩ := ht.back hc e3
      exact B.post hc b1 b2 b3 b4 ht.extOk b5 b6 b7
  refine (Head.head_run (y := c.head) hp hy hms htls hplt).bind fun st' h ↦ ?_
  rcases h with h | ⟨g, hA⟩ | ⟨g, hA⟩
  · exact .done _ (.inr h)
  · obtain ⟨σ1, ha⟩ := head_tasks hc hy hA
    refine (tasks_lone hp hc hS h1 h2 h3 hcl L hA ha).bind fun st'' h ↦ ?_
    rcases h with h | ⟨hpc, hr⟩
    · exact .done _ (.inr (hStp _ h))
    · exact fin (by omega) ha hpc hr
  · obtain ⟨σ1, ha⟩ := head_tasks (i := 213) (ret := 0) hc hy
      ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p.1⟩
    refine (hd c σ1 _ _ st' rfl rfl rfl hc hSd hA.p.2.1 hA.p.2.2 hA.pc ha).bind fun st'' h ↦ ?_
    rcases h with h | ⟨hpc, hr⟩
    · exact .done _ (.inr (hStp _ h))
    · exact fin hSd ha hpc hr

#guard_axioms fromCommitted_spec

end

end ProverAsm.Witness.X64.FromCommitted
