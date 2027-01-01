module

public import ProverX64V3Clmul.Ntt.GatheredRun.Bounds
public import ProverX64V3Clmul.Ntt.GatheredRun.Walks
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job, segment 0: from the closure's entry to `__tls_get_addr`

`seg0` is `LocalJob.walk` at boundary `0`: the prologue (`w0`), each access in the claim's bytes, then `RtCallIn` at
`__tls_get_addr`, each of whose returns is boundary `1`.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- The environment of `w0`: the frame, the job's environment and the pass. -/
def env0 {κ : SrcKind} (y : GJob κ) (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(fr d 0, 520), (y.env, 32), (y.pass, 193)] (ret := ret) with roRegions := [1, 2] }

end

public section

/-- A run of the closure's code is a run of the claim's. -/
theorem toRun [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1Acc Rd Wr Host.exe) P st) : Eventually (RunStepIn Host.exe rt.loose Rd Wr) P st :=
  Eventually.of_imp (fun _ _ h => .inl (step1Acc_iff.mp h)) h

/-- An address as an offset from another. -/
theorem fr_sub (m0 : MachineData) (o : Nat) : fr m0 o = fr m0 0 + BitVec.ofNat 64 o := by
  rw [fr_add, Nat.zero_add]

/-- A word of a region, as the walk's load gives it. -/
theorem load_usize [Kraken.Labels] {env : Env} {r o v : Nat} (h : UsizeAt env.mem0 (off (env.base r) o) v) :
    env.load r o 8 = BitVec.ofNat 64 v :=
  ProverX64V3Clmul.Trace.eval_load (ProverAsm.Bus.X64.wordAt_of_usizeAt h)

section
variable [Host] {k : Nat} {D : Disp} {κ : SrcKind} {y : GJob κ} {c : Claim} {m0 d : MachineData}

/-- **What the prologue leaves**, at the call of `__tls_get_addr`, from the entry's state `d`. -/
structure Pro (k : Nat) (D : Disp) {κ : SrcKind} (y : GJob κ) (d : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 20)
  rsp : rspOf st.data = fr d 0
  rdi : reg st.data .rdi = addrOf scratchTlsIndexLabel
  df : st.data.df = d.df
  kept : Kept d.dmem st.data.dmem
  same : SameOutside d.dmem st.data.dmem (InRange (fr d 0) 520)
  body : Body D y d st.data

/-- The prologue's regions: mapped, not wrapping, the frame apart from the two others. -/
theorem env0_wf (h : Site D y) (hs : StackOk d D.S) (hloc : ∀ q, scratchRet d D.S q → D.Local q)
    (hm : ∀ q, y.R q → (d.dmem.get? q).isSome) (hst : ∀ q, scratchRet d D.S q → (d.dmem.get? q).isSome)
    (ret : BitVec 64) : (env0 y d ret).WFRo := by
  have hN : 512 ≤ D.S := by have := h.room; omega
  have hF := fr_toNat hs hN (o := 0) (by decide)
  have hsp := hs.2.1
  have hsN := hs.1
  have hfr : ∀ i < 520, scratchRet d D.S (fr d 0 + BitVec.ofNat 64 i) := fun i hi => by
    rw [← fr_sub]
    exact fr_stk hs hN hi
  have hR1 : ∀ i < 32, y.R (y.env + BitVec.ofNat 64 i) := fun i hi =>
    .inl ⟨(y.env, 32), y.env_reads, ProverAsm.Runtime.inRange_ofLt hi⟩
  have hR2 : ∀ i < 193, y.R (y.pass + BitVec.ofNat 64 i) := fun i hi =>
    .inl ⟨(y.pass, 193), y.pass_reads, ProverAsm.Runtime.inRange_ofLt hi⟩
  have hap : ∀ {a : BitVec 64} {n : Nat}, 0 < n → (∀ i < n, y.R (a + BitVec.ofNat 64 i)) → Apart (fr d 0) 520 a n :=
    fun hn hr => ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) hn fun i hi hin => by
      have e := hfr _ hin
      rw [BarFix.at_off] at e
      exact (h.bytes _ (.inl (hr i hi))).1 (hloc _ e)
  refine Env.wf_of_ro (env := env0 y d ret) ⟨⟨fun i hi => hst _ (hfr i hi), ?_⟩, ⟨fun i hi => hm _ (hR1 i hi), h.envNw⟩,
    ⟨fun i hi => hm _ (hR2 i hi), h.passNw⟩, trivial⟩ ?_
  · unfold NoWrap
    rw [hF]
    omega
  · intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env0, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    cases h1
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
    · exact hap (by decide) hR1
    · exact hap (by decide) hR2

/-- The leaf of the prologue's walk. -/
theorem pro_of (h : Site D y) {ret : BitVec 64} (hwf : (env0 y d ret).WFRo)
    (hmem : ∀ q, y.R q → d.dmem.get? q = D.mem.get? q) {st : MachineState}
    (hm : Match (env0 y d ret) w0.S0 st.data) (hpc : st.pc = Kraken.label! "__tls_get_addr@PLT")
    (hret : retOf st.data = Host.addrOf (k + 20)) : Pro k D y d st := by
  obtain ⟨hsp, hdi, h15, h12, h13, hwi⟩ := w0_regs
  obtain ⟨hall, hfw⟩ := w0_writes
  have hb0 : (env0 y d ret).regions[0]? = some (fr d 0, 520) := rfl
  -- the environment's words
  have hE : GEnvAt D.mem y.env y.pass y.win y.ntt y.basep y.w y.gp y.src y.stream := h.inv.1
  have word : ∀ {o v : Nat}, o + 8 ≤ 32 → UsizeAt D.mem (off y.env o) v → UsizeAt d.dmem (off y.env o) v := fun ho hu =>
    ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => hmem _ (.inl ⟨(y.env, 32), y.env_reads,
      LocalJob.inRange_add (by omega) (show 32 ≤ 2 ^ 32 by decide)⟩)
  have back : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := ProverX64V3Clmul.Trace.ofNat_toNat'
  have l0 : (env0 y d ret).load 1 0 8 = y.pass := by
    rw [load_usize (env := env0 y d ret) (r := 1) (o := 0) (v := y.pass.toNat), back]
    exact word (o := 0) (by decide) (by rw [show off y.env 0 = y.env from BitVec.add_zero _]; exact hE.1)
  have l8 : (env0 y d ret).load 1 8 8 = y.win := by
    rw [load_usize (env := env0 y d ret) (r := 1) (o := 8) (word (o := 8) (by decide) hE.2.1), back]
  have l16 : (env0 y d ret).load 1 16 8 = y.ntt := by
    rw [load_usize (env := env0 y d ret) (r := 1) (o := 16) (word (o := 16) (by decide) hE.2.2.1), back]
  have l24 : (env0 y d ret).load 1 24 8 = y.basep := by
    rw [load_usize (env := env0 y d ret) (r := 1) (o := 24) (word (o := 24) (by decide) hE.2.2.2.1), back]
  have lp : ∀ o, o + 8 ≤ 193 → (env0 y d ret).load 2 o 8 = BitVec.ofNat 64 (wordOf D.mem (off y.pass o) 8) :=
    fun o ho => by
      rw [ProverX64V3Clmul.Trace.load_eq_wordOf']
      refine congrArg (BitVec.ofNat 64) (wordOf_congr fun i hi =>
        hmem _ (.inl ⟨(y.pass, 193), y.pass_reads, ?_⟩))
      exact LocalJob.inRange_add (by omega) (show 193 ≤ 2 ^ 32 by decide)
  have hw8 : ∀ {o : Nat} {x : Sym}, o + 8 ≤ 520 → ProverX64V3Clmul.Runtime.wroteAt 0 o 8 x w0.S0.mem = true →
      WordAt st.data.dmem (fr d o) 8 (x.eval (env0 y d ret)).toNat := fun {o x} ho hw => by
    rw [fr_sub]
    exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt
      (hm.bytesAt_write hb0 ho (ProverX64V3Clmul.Runtime.wroteAt_get hw))
  have hw : ∀ {o : Nat} {x : Sym}, (o, x) ∈ proSyms → o + 8 ≤ 520 →
      WordAt st.data.dmem (fr d o) 8 (x.eval (env0 y d ret)).toNat := fun hin ho =>
    hw8 ho (List.all_eq_true.mp hall _ hin)
  refine ⟨hpc, hret, ?_, hm.regs .rdi _ hdi, hm.df, hm.kept_ro hwf, fun q hq => ?_, (hm.regs .r15 _ h15).trans l0,
    (hm.regs .r12 _ h12).trans l16, (hm.regs .r13 _ h13).trans ?_, fun w hin => ?_, fun j hj => ?_⟩
  · exact (hm.regs .rsp _ hsp).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin => ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb0] at hb
    cases hb
    exact hq hin
  · show BinOp.apply .add .W64 ((env0 y d ret).load 2 160 8) ((env0 y d ret).load 2 168 8) = _
    rw [ProverX64V3Clmul.Trace.add_apply, lp 160 (by decide), lp 168 (by decide)]
  · simp only [proWords, List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw (o := 64) (x := .reg .rsi) (by simp [proSyms]) (by decide)
    · have := hw (o := 200) (x := .load 1 24 8) (by simp [proSyms]) (by decide)
      rwa [show (Sym.load 1 24 8).eval (env0 y d ret) = y.basep from l24] at this
    · exact hw (o := 216) (x := .reg .rdx) (by simp [proSyms]) (by decide)
    · have := hw (o := 224) (x := .load 1 8 8) (by simp [proSyms]) (by decide)
      rwa [show (Sym.load 1 8 8).eval (env0 y d ret) = y.win from l8] at this
    · exact hw (o := 464) (x := .reg .rbx) (by simp [proSyms]) (by decide)
    · exact hw (o := 472) (x := .reg .r12) (by simp [proSyms]) (by decide)
    · exact hw (o := 480) (x := .reg .r13) (by simp [proSyms]) (by decide)
    · exact hw (o := 488) (x := .reg .r14) (by simp [proSyms]) (by decide)
    · exact hw (o := 496) (x := .reg .r15) (by simp [proSyms]) (by decide)
    · exact hw (o := 504) (x := .reg .rbp) (by simp [proSyms]) (by decide)
  · have e : st.data.dmem.get? (fr d 0 + BitVec.ofNat 64 (512 + j)) =
        d.dmem.get? (fr d 0 + BitVec.ofNat 64 (512 + j)) := by
      have e := hm.mem 0 (fr d 0) 520 hb0 (512 + j) (by omega)
      unfold memByte at e
      rw [ProverX64V3Clmul.Runtime.keepsOff_none hfw (by omega) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        omega)] at e
      exact e
    rwa [← fr_sub, ← fr_add, fr_top] at e

/-- **The prologue**: from the entry to the call of `__tls_get_addr`, each access in `Rd` and `Wr`, which hold the
claim's stack, and `Rd` the shared bytes. -/
theorem pro_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (h : Site D y)
    (hs : StackOk d D.S) (hdi : reg d .rdi = y.env) (hloc : ∀ q, scratchRet d D.S q → D.Local q)
    (hmem : ∀ q, y.R q → d.dmem.get? q = D.mem.get? q) (hst : ∀ q, scratchRet d D.S q → (d.dmem.get? q).isSome)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, scratchRet d D.S q ∨ y.R q → Rd q)
    (hWr : ∀ q, scratchRet d D.S q → Wr q) :
    Eventually (step1Acc Rd Wr Host.exe) (Pro k D y d) ⟨d, D.job.entry⟩ := by
  have hN : 512 ≤ D.S := by have := h.room; omega
  have hwf := env0_wf h hs hloc (fun q hq => by rw [hmem q hq]; exact (h.bytes q (.inl hq)).2.1) hst
    (Host.addrOf (k + 20)).toBitVec
  have hfr : ∀ i < 520, scratchRet d D.S (fr d 0 + BitVec.ofNat 64 i) := fun i hi => by
    rw [← fr_sub]
    exact fr_stk hs hN hi
  have l0 : (env0 y d (Host.addrOf (k + 20)).toBitVec).load 1 0 8 = y.pass := by
    rw [load_usize (env := env0 y d (Host.addrOf (k + 20)).toBitVec) (r := 1) (o := 0) (v := y.pass.toNat),
      ProverX64V3Clmul.Trace.ofNat_toNat']
    show UsizeAt d.dmem (y.env + BitVec.ofNat 64 0) y.pass.toNat
    rw [BitVec.add_zero]
    refine ProverAsm.Bus.X64.UsizeAt.of_eq h.inv.1.1 fun i hi => hmem _ (.inl ⟨(y.env, 32), y.env_reads, ?_⟩)
    exact LocalJob.inRange_add0 (by omega) (show 32 ≤ 2 ^ 32 by decide)
  have hm0 : Match (env0 y d (Host.addrOf (k + 20)).toBitVec) s0 d := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg d .rsp = fr d 0 + BitVec.ofInt 64 512
      exact ((fr_sub d 512).symm.trans (fr_top d)).symm
    · show reg d .rdi = y.env + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact hdi
    · show (env0 y d (Host.addrOf (k + 20)).toBitVec).load 1 0 8 = y.pass + BitVec.ofInt 64 0
      rw [l0, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hpc : D.job.entry = Host.addrOf (k + 0) :=
    h.entry.trans (hk.label ProverX64V3Clmul.Ntt.RunClosure0.entry_at)
  refine walk_thenAcc hk w0 hwf ⟨rfl, trivial⟩ (fun r b n hb i hi => ?_) (fun r b n hb hr i hi => ?_) hpc hm0
    ⟨fun st ⟨hm, _, hpc'⟩ => .done _ (pro_of h hwf hmem hm hpc'.1 hpc'.2), trivial⟩
  · rcases r with _ | _ | _ | r
    · cases hb
      exact hRd _ (.inl (hfr i hi))
    · cases hb
      exact hRd _ (.inr (.inl ⟨(y.env, 32), y.env_reads, ProverAsm.Runtime.inRange_ofLt hi⟩))
    · cases hb
      exact hRd _ (.inr (.inl ⟨(y.pass, 193), y.pass_reads, ProverAsm.Runtime.inRange_ofLt hi⟩))
    · simp [env0, Env.ofMachine] at hb
  · rcases r with _ | _ | _ | r
    · cases hb
      exact hWr _ (hfr i hi)
    · exact absurd (List.mem_cons_self : 1 ∈ [1, 2]) hr
    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self : 2 ∈ [1, 2]) hr
    · simp [env0, Env.ofMachine] at hb

/-- **Segment 0**: `LocalJob.walk` from the closure's entry. -/
theorem seg0 (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (h : Site D y) {A : Prop} (hA : ¬ A)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {Rest : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hn : 1 ≠ n c)
    {γ : Ghost} {st : MachineState} (hco : ClaimOf D.T D.job.tasks c) (hb : Bd k D y Rest c m0 0 (γ.tok c.worker) st)
    (hg : GhostOk D.rt D.T γ st.data.dmem) (hpl : Solid D γ st.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun st₁ => RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D True (fun _ => y.R) y.W c m0 γ)
        (jWr D True y.W c m0 γ) st₁ (SegPost D True A y.W Q n (Bd k D y Rest) c m0 0 γ st fun _ => False)) st := by
  obtain ⟨r, a⟩ := hb
  obtain ⟨d, hd⟩ := a.data
  have hO := h.ok
  have hroom := h.room
  have hN : 512 ≤ D.S := by omega
  have hrsp : rspOf st.data = rspOf m0 := by
    rw [hd]
    rfl
  have hs0 : StackOk m0 D.S := r.pre.2.2.2.1
  have hloc : ∀ q, scratchRet m0 D.S q → D.Local q := fun q hq => LocalJob.scratch_local r.stk hco hq
  have hsm : ∀ q, scratchRet m0 D.S q → (st.data.dmem.get? q).isSome := fun q hq =>
    (hpl q (hO.loc q (hloc q hq)).2 fun h' => hO.loc_src (hloc q hq) (src_iff.2 h')).1
  have hsq : ∀ q, scratchRet st.data D.S q ↔ scratchRet m0 D.S q := fun q => by
    unfold scratchRet
    rw [hrsp]
  have hfr : ∀ o, fr st.data o = fr m0 o := fun o => by
    unfold fr
    rw [hrsp]
  have hs : StackOk st.data D.S :=
    ⟨by rw [hrsp]; exact hs0.1, by rw [hrsp]; exact hs0.2.1, fun i hi => hsm _ ((hsq _).mp
      (ProverAsm.Runtime.inRange_ofNat hi (by have := hs0.1; have := hs0.2.1; omega)))⟩
  have hdi : reg st.data .rdi = y.env := by
    rw [hd]
    exact r.pre.1.trans h.data
  have hrun := pro_run (k := k) hk h hs hdi (fun q hq => hloc q ((hsq q).mp hq)) (fun q hq => r.mem q (.inl hq))
    (fun q hq => hsm q ((hsq q).mp hq)) (Rd := jRd D True (fun _ => y.R) y.W c m0 γ) (Wr := jWr D True y.W c m0 γ)
    (fun q hq => hq.elim (fun hq => .inr (.inr (.inr (.inl ((hsq q).mp hq))))) .inl)
    (fun q hq => .inr (.inl ((hsq q).mp hq)))
  have est : (⟨st.data, D.job.entry⟩ : MachineState) = st := by
    show _ = (⟨st.data, st.pc⟩ : MachineState)
    rw [a.pc]
  rw [est] at hrun
  refine Eventually.monoR (toRun hrun) fun st1 hP => ?_
  have hq : QuietCall D m0 γ st.data.dmem D.rt.budget st1.data := by
    refine QuietCall.of hO hco r.stk hs0 hg hpl hP.kept (hP.same.mono fun q hq => ?_)
      (hP.df.trans (by rw [hd]; exact r.pre.2.2.2.2.2.2.2.2.2)) (j := 512)
      (hP.rsp.trans ((hfr 0).trans (fr_zero m0))) (by omega)
    have e := BarFix.at_off (fr st.data 0) q
    rw [← e, ← fr_sub, hfr]
    exact fr_stk hs0 hN hq
  -- the `tls_index` at the call is the dispatch's
  have htls : ∀ i < 16, st1.data.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) =
      D.mem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi => by
    have hin : y.R (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) :=
      .inl ⟨(addrOf scratchTlsIndexLabel, 16), y.tls_reads, ProverAsm.Runtime.inRange_ofLt hi⟩
    refine (hq.same _ fun h' => (h.bytes _ (.inl hin)).1 (hloc _ h')).trans (r.mem _ (.inl hin))
  refine hq.tls trivial hA hn (Nat.le_refl _)
    (.of_sub (n := 512) r.pre.2.2.2.2.1 (hP.rsp.trans ((hfr 0).trans (fr_zero m0))) (by decide)
      (hP.df.trans (by rw [hd]; exact r.pre.2.2.2.2.2.2.2.2.2))) hP.pc ?_ ?_ (fun q hq => ?_) fun σ' st' hp hl h1 h2 h3 h4 => ?_
  · rw [hP.rdi]
    exact fun i hi => by rw [htls i hi]; exact h.tls.1 i hi
  · rw [hP.rdi]
    exact h.tls.2.1
  · rw [hP.rdi] at hq
    exact .inl ⟨(addrOf scratchTlsIndexLabel, 16), y.tls_reads, hq⟩
  · -- the return: boundary 1
    have hrsp1 : rspOf st1.data = fr m0 0 := hP.rsp.trans (hfr 0)
    have habove : ∀ o, o < 520 → st'.data.dmem.get? (fr m0 o) = st1.data.dmem.get? (fr m0 o) := fun o ho =>
      hq.stack hO hpl hp (fr_stk hs0 hN ho) (fr_above hs0 hN (by omega) hrsp1 ho)
    have hbody : Body D y m0 st1.data := by
      obtain ⟨b1, b2, b3, b4, b5⟩ := hP.body
      refine ⟨b1, b2, b3, fun w hw => ?_, fun j hj => ?_⟩
      · have := b4 w (by rw [hd]; exact hw)
        rwa [hfr] at this
      · have := b5 j hj
        rw [hrsp] at this
        refine this.trans (a.same _ ?_)
        rw [← fr_top, fr_add]
        exact fr_stk hs0 hN (by omega)
    obtain ⟨line, hline, htok⟩ := r.line
    obtain ⟨-, hline'⟩ := hq.line hO hco hpl hp hl hline htok
    refine ⟨r.move ⟨line, hline', htok⟩ fun q hq' => ?_, h1.trans hP.ret, ?_, h3, ?_,
      hbody.move (hp.1.1 .r15 rfl) (hp.1.1 .r12 rfl) (hp.1.1 .r13 rfl) fun o _ ho _ => habove o ho⟩
    · obtain ⟨g1, g2, g3, -⟩ := h.use hq'
      exact hq.solid hpl hp g2 g3 g1
    · rw [h2, hrsp1]
      exact fr_add m0 0 8
    · rw [h4, hP.rdi]
      have e : wordOf st1.data.dmem (addrOf scratchTlsIndexLabel + 8#64) 8 = 0 := by
        refine (wordOf_congr fun i hi => ?_).trans h.tls.2.2.2
        have := htls (8 + i) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      rw [e]
      exact BitVec.add_zero _

end

end

#guard_axioms seg0

end ProverX64V3Clmul.Ntt.GatheredRun
