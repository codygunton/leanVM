module

public import ProverX64V3Clmul.Trace.Srow
public import ProverX64V3Clmul.Trace.Drow
public import ProverAsm.Heavy
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Srow

/-!
# `Rows<Srow>::append`'s trampoline, confined (x86-64)

The `SET` table's trampoline (`Trace/Srow.lean`, `TraceRowsClosure03`) as runs of `RunStepIn` steps, `Trace/Drow.lean`'s
`pro_in` … `trampoline_in` for `Srow`'s code: each step of a claim reads only the trampoline's reads (`AppendLayout.Reads .srow`),
the claim's rows and its stack and return address, and writes only the claim's rows and its stack and return address.

The walks are `Srow`'s (`wPro`, `wHead`, `wRow`, `wNext`, `wEpi`, same starts and cuts) run again here (`…In`), since an importer
cannot unfold their leaves; `wProIn` from `proR`, the environment's word read-only. What differs from `Drow`: seven pushes (RBP
saved in the frame at `48`), no spill slot (a row is 16 bytes, two words), the row's source in R14 and its end in R10, the
chunk addresses' `Vec` in R11, the offsets in RBX; directives 17 (head), 38 (row), 13 (loop's end), 63 (`ret`). The claims' loop
is `Drow.claim_loopIn` (generic in the step relation).

`trampoline_in`: `ClaimRunIn` for the `SET` dispatch's job (`appendJob .srow L.data vt L.n`), `Opening.dispatchAt`'s
`ClaimRunIn.dispatch` argument.
-/

namespace ProverX64V3Clmul.Trace.Srow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.TraceRowsClosure03
open ProverX64V3Clmul.Calib (frameEnv frame_rsp frame_noWrap load_ret)

@[expose] public section

/-- `proS` with region 1, the environment's word at RDI, read-only. -/
def proR : SState := initRo [1] [56, 8] [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)]

end

set_option Elab.async false

sym_walk wProIn := run code (jumpTable code) [17, 63] 0 proR
sym_walk wHeadIn := run code (jumpTable code) [38, 13] 17 headS
sym_walk wRowIn := run code (jumpTable code) [38, 13] 38 rowS
sym_walk wNextIn := run code (jumpTable code) [17, 63] 13 nextS
sym_walk wEpiIn := run code (jumpTable code) [] 63 epiS

public section

variable [Host] {K : Nat} {m0 : MachineData} {L : AppendLayout} {S : Nat}

/-- **The prologue, confined**: `pro_spec`'s run, each step reading only the frame, the return address and the environment's word,
and writing only the frame. -/
theorem pro_in (hp : Placed code K) (rt : Runtime) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, L.Reads .srow q → Rd q) (hScr : ∀ q, scratchRet m0 S q → Rd q ∧ Wr q)
    (hinv : AppendInv .srow L m0.dmem)
    (hJ : ∀ p, scratchRet m0 S p → ¬ L.J .srow p) (hS : 56 ≤ S) (hst : StackOk m0 S)
    {s stop : Nat} (hrdi : reg m0 .rdi = L.data) (hrsi : reg m0 .rsi = BitVec.ofNat 64 s)
    (hrdx : reg m0 .rdx = BitVec.ofNat 64 stop) (hlt : s < stop) (hstop : stop < 2 ^ 64) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (Outer K m0 L S s stop s) ⟨m0, Host.addrOf (K + 0)⟩ := by
  have hd := hinv.env
  have hst56 := stackOk_le hst hS
  let env : Env := { Env.ofMachine m0 [(stackBelow m0 56, 56), (L.data, 8)] with roRegions := [1] }
  have hap : Apart (stackBelow m0 56) 56 L.data 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi h ↦
      hJ _ (scratchRet_of_frame hst hS (by unfold InRange at h ⊢; omega))
        (.inl (AppendLayout.reads_word (.inl rfl) hi))
  have hfw : NoWrap (stackBelow m0 56) 56 := by
    have := frame_noWrap hst56
    unfold NoWrap at this ⊢
    omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨fun i hi ↦ hst56.2.2 i (by omega), hfw⟩, ⟨hd.data.1, hinv.fits.data⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ r' = 1 := by
      have : r ≠ 1 := fun e ↦ hr (by rw [e]; simp [env])
      omega
    cases h1
    cases h2
    exact hap
  have hm0 : Match env proR m0 := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg m0 .rsp = stackBelow m0 56 + BitVec.ofInt 64 56
      rw [stackBelow, show BitVec.ofInt 64 56 = 56#64 by decide, BitVec.sub_add_cancel]
      rfl
    · show reg m0 .rdi = L.data + BitVec.ofInt 64 0
      rw [hrdi, add_ofInt_zero]
  -- The step's regions: the frame, in the scratch stack, and the environment's word, read-only and a word the trampoline reads.
  have hfr : ∀ i < 56, scratchRet m0 S (stackBelow m0 56 + BitVec.ofNat 64 i) := fun i hi ↦
    scratchRet_of_frame hst hS (Cfg.inRange_base_add (by omega))
  have hRdE : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i) := by
    intro r b n hb i hi
    have : r < 2 := (List.getElem?_eq_some_iff.mp hb).1
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> cases hb
    · exact (hScr _ (hfr i hi)).1
    · exact hRd _ (AppendLayout.reads_word (.inl rfl) hi)
  have hWrE : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions →
      ∀ i < n, Wr (b + BitVec.ofNat 64 i) := by
    intro r b n hb hr i hi
    have : r < 2 := (List.getElem?_eq_some_iff.mp hb).1
    obtain rfl : r = 0 := by
      have : r ≠ 1 := fun e ↦ hr (by rw [e]; simp [env])
      omega
    cases hb
    exact (hScr _ (hfr i hi)).2
  refine Cfg.walk_thenR (fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))) hp wProIn hwf ⟨trivial, trivial, trivial⟩ hRdE hWrE rfl hm0
    ⟨?_, ?_, trivial⟩
  · rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc
    rw [show env.regs .rsi = _ from hrsi, show env.regs .rdx = _ from hrdx,
      ult_apply (by omega) hstop] at hc
    simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true] at hc
  · rintro ⟨d, pc⟩ ⟨hm, -, hpc⟩
    simp only [Stop.Ok] at hpc
    subst hpc
    have hb0 : env.regions[0]? = some (stackBelow m0 56, 56) := rfl
    have hsave : ∀ x ∈ saved, ∀ i < 8,
        findWrite 0 (x.1 + i) wProIn.S1.mem = some (.reg x.2, i) := by decide
    refine .done _ ⟨rfl, ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_, hm.kept_ro hwf, hm.df⟩, fun p hp ↦ ?_⟩
    · exact (hm.regs .rsi (.reg .rsi) rfl).trans hrsi
    · exact (hm.regs .rdx (.reg .rdx) rfl).trans hrdx
    · rw [show reg d .r9 = _ from hm.regs .r9 (.load 1 0 8) rfl]
      show env.load 1 0 8 = _
      rw [eval_load (v := L.e.toNat)
        (by rw [show env.base 1 = L.data from rfl, add_ofNat_zero]; exact hd.data),
        ofNat_toNat']
    · exact (hm.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
    · have hx8 : x.1 + 8 ≤ 56 := by
        simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact wordAt_of_bytesAt (hm.bytesAt_write hb0 hx8 (hsave x hx))
    · -- Memory: the pushes are in the frame, in the scratch stack.
      show d.dmem.get? p = (doneTo .srow L s s 0 m0.dmem).get? p
      rw [show doneTo .srow L s s 0 m0.dmem = m0.dmem by simp [doneTo]]
      refine hm.get?_mem0_ro hwf fun hw ↦ hp ?_
      obtain ⟨r, hr, b, sz, hb, hin⟩ := written_in hm (rs := [0]) (by decide) hw
      simp only [List.mem_singleton] at hr
      subst hr
      cases hb
      exact scratch_of_frame hst hS hin


/-- **A task's head, confined**: `head_spec`'s run, each step reading only the trampoline's reads. -/
theorem head_in (hp : Placed code K) (rt : Runtime) {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, L.Reads .srow q → Rd q)
    (hc : Consecutive L.pos L.len)
    (hinv : AppendInv .srow L m0.dmem) (hJ : ∀ p, scratchRet m0 S p → ¬ L.J .srow p)
    {s stop t : Nat} (hs : s ≤ t) (ht : t < L.n) {st : MachineState}
    (h : Outer K m0 L S s stop t st) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st' ↦ if L.len t = 0 then Next K m0 L S s stop t st'
      else Inner K m0 L S s stop t 0 st') st := by
  obtain ⟨hpc, hx, hm⟩ := h
  have hd := envAt_of_memAt hc hinv hJ hm
  have hf := hinv.fits
  let env : Env := { Env.ofMachine st.data [(L.e, 16), (L.tv + 8#64, 16), (L.te t, 32),
    (L.cv t + 8#64, 16)] with roRegions := [0, 1, 2, 3] }
  have e8 : ∀ a : BitVec 64, a + 8#64 + 8#64 = a + 16#64 := fun a ↦ by
    rw [BitVec.add_assoc]; rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨mapped16 hd.tasks.1 hd.dst.1, hf.e⟩,
      ⟨mapped16 hd.tasksBuf.1 (by rw [e8]; exact hd.tasksLen.1), hf.tv⟩,
      ⟨mapped32 (hd.taskChunk t ht).1 (hd.taskOffs t ht).1 (hd.taskM t ht).1
        (hd.taskPos t ht).1, hf.te t ht⟩,
      ⟨mapped16 (hd.srcBuf t ht).1 (by rw [e8]; exact (hd.srcLen t ht).1), hf.cv t ht⟩,
      trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (by simp only [env, List.mem_cons, List.not_mem_nil]; omega) hr
  have hb0 : env.base 0 = L.e := rfl
  have hb1 : env.base 1 = L.tv + 8#64 := rfl
  have hb2 : env.base 2 = L.te t := rfl
  have hb3 : env.base 3 = L.cv t + 8#64 := rfl
  have htv : env.load 0 0 8 = L.tv := by
    rw [eval_load (v := L.tv.toNat) (by rw [hb0, add_ofNat_zero]; exact hd.tasks), ofNat_toNat']
  have hdv : env.load 0 8 8 = L.dv := by
    rw [eval_load (v := L.dv.toNat) (by rw [hb0]; exact hd.dst), ofNat_toNat']
  have htp : env.load 1 0 8 = L.tp := by
    rw [eval_load (v := L.tp.toNat) (by rw [hb1, add_ofNat_zero]; exact hd.tasksBuf),
      ofNat_toNat']
  have hn : env.load 1 8 8 = BitVec.ofNat 64 L.n :=
    eval_load (by rw [hb1, show BitVec.ofNat 64 8 = 8#64 from rfl, e8]; exact hd.tasksLen)
  have hcv : env.load 2 0 8 = L.cv t := by
    rw [eval_load (v := (L.cv t).toNat) (by rw [hb2, add_ofNat_zero]; exact hd.taskChunk t ht),
      ofNat_toNat']
  have hoffs : env.load 2 8 8 = L.offs t := by
    rw [eval_load (v := (L.offs t).toNat) (by rw [hb2]; exact hd.taskOffs t ht), ofNat_toNat']
  have hmm : env.load 2 16 8 = BitVec.ofNat 64 (L.m t) :=
    eval_load (by rw [hb2]; exact hd.taskM t ht)
  have hpos : env.load 2 24 8 = BitVec.ofNat 64 (L.pos t) :=
    eval_load (by rw [hb2]; exact hd.taskPos t ht)
  have hsrc : env.load 3 0 8 = L.src t := by
    rw [eval_load (v := (L.src t).toNat) (by rw [hb3, add_ofNat_zero]; exact hd.srcBuf t ht),
      ofNat_toNat']
  have hlen : env.load 3 8 8 = BitVec.ofNat 64 (L.len t) :=
    eval_load (by rw [hb3, show BitVec.ofNat 64 8 = 8#64 from rfl, e8]; exact hd.srcLen t ht)
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt hd.tasksLen
  have hlen64 : L.len t < 2 ^ 64 := lt_of_wordAt (hd.srcLen t ht)
  have hrsi : env.regs .rsi = BitVec.ofNat 64 t := hx.rsi
  have ht64 : t < 2 ^ 64 := by omega
  have hm0 : Match env headS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .r9 = L.e + BitVec.ofInt 64 0
      rw [hx.r9, add_ofInt_zero]
    · show env.load 0 0 8 = L.tv + 8#64 + BitVec.ofInt 64 (-8)
      rw [htv, add_ofInt_neg8]
    · show teA.eval env = L.te t + BitVec.ofInt 64 0
      simp only [teA, Sym.eval]
      rw [htp, hrsi, shl_apply _ _ (by decide), add_apply, add_ofInt_zero]
      rfl
    · show env.load 2 0 8 = L.cv t + 8#64 + BitVec.ofInt 64 (-8)
      rw [hcv, add_ofInt_neg8]
  -- Each byte of the walk's regions is a word the trampoline reads (`AppendLayout.Reads`).
  have rdw : ∀ {a : BitVec 64} {i : Nat}, L.words a → i < 8 → Rd (a + BitVec.ofNat 64 i) := fun ha hi ↦
    hRd _ (AppendLayout.reads_word ha hi)
  have split : ∀ {b : BitVec 64} {i : Nat}, Rd (b + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 (i % 8)) →
      Rd (b + BitVec.ofNat 64 i) := fun {b i} h ↦ by
    rwa [add_ofNat_add_ofNat, Nat.div_add_mod] at h
  have hRdE : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i) := by
    intro r b n hb i hi
    have hr : r < 4 := (List.getElem?_eq_some_iff.mp hb).1
    have hm8 := Nat.mod_lt i (show 8 > 0 by decide)
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;> cases hb <;> apply split
    · rcases (show i / 8 = 0 ∨ i / 8 = 1 by omega) with hk | hk <;> rw [hk]
      · exact rdw (by rw [Nat.mul_zero, add_ofNat_zero]; exact .inr (.inl rfl)) hm8
      · exact rdw (.inr (.inr (.inl rfl))) hm8
    · rcases (show i / 8 = 0 ∨ i / 8 = 1 by omega) with hk | hk <;> rw [hk]
      · exact rdw (by rw [Nat.mul_zero, add_ofNat_zero]; exact .inr (.inr (.inr (.inl rfl)))) hm8
      · have e : L.tv + 8#64 + BitVec.ofNat 64 (8 * 1) = L.tv + 16#64 := by bv_omega
        have hw : L.words (L.tv + 8#64 + BitVec.ofNat 64 (8 * 1)) := by
          rw [e]; exact .inr (.inr (.inr (.inr (.inl rfl))))
        exact rdw hw hm8
    · have hw : ∀ X, (X = L.te t ∨ X = L.te t + 8#64 ∨ X = L.te t + 16#64 ∨ X = L.te t + 24#64 ∨
          X = L.cv t + 8#64 ∨ X = L.cv t + 16#64) → L.words X := fun X hX ↦
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨t, ht, hX⟩)))))))
      rcases (show i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 by omega) with hk | hk | hk | hk <;> rw [hk]
      · exact rdw (hw _ (.inl (by rw [Nat.mul_zero, add_ofNat_zero]))) hm8
      · exact rdw (hw _ (.inr (.inl rfl))) hm8
      · exact rdw (hw _ (.inr (.inr (.inl rfl)))) hm8
      · exact rdw (hw _ (.inr (.inr (.inr (.inl rfl))))) hm8
    · have hw : ∀ X, (X = L.cv t + 8#64 ∨ X = L.cv t + 16#64) → L.words X := fun X hX ↦
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨t, ht, .inr (.inr (.inr (.inr hX)))⟩)))))))
      rcases (show i / 8 = 0 ∨ i / 8 = 1 by omega) with hk | hk <;> rw [hk]
      · exact rdw (hw _ (.inl (by rw [Nat.mul_zero, add_ofNat_zero]))) hm8
      · exact rdw (hw _ (.inr (by bv_omega))) hm8
  have hWrE : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions →
      ∀ i < n, Wr (b + BitVec.ofNat 64 i) := by
    intro r b n hb hr
    have : r < 4 := (List.getElem?_eq_some_iff.mp hb).1
    exact absurd (by simp only [env, List.mem_cons, List.not_mem_nil]; omega) hr
  refine Cfg.walk_thenR (fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))) hp wHeadIn hwf ⟨trivial, trivial, trivial, trivial⟩ hRdE hWrE
    hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- `t` past the task count: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrsi, hn, ult_apply ht64 hn64, decide_eq_true ht] at hc1
    cases hc1
  · -- An empty task.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have h0 : L.len t = 0 := by
      simp only [SBool.eval, Sym.eval] at hc1
      rw [hlen] at hc1
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, CmpOp.apply, beq_iff_eq] at hc1
      have := congrArg BitVec.toNat hc1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at this
      exact this
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [h0, ↓reduceIte]
    refine ⟨rfl, ⟨(hm'.regs .rsi (.reg .rsi) rfl).trans hx.rsi,
      (hm'.regs .rdx (.reg .rdx) rfl).trans hx.rdx, ?_, (hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp,
      by rw [hdm]; exact hx.saves, by rw [hdm]; exact hx.kept, hm'.df.trans hx.df⟩, ?_⟩
    · rw [show reg d .r9 = _ from hm'.regs .r9 (.ptr 0 0) rfl]
      exact add_ofInt_zero _
    · rw [hdm, ← doneTo_next hs ht, h0]
      exact hm
  · -- A task with rows.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have h0 : L.len t ≠ 0 := by
      intro h0
      simp only [SBool.eval, Sym.eval] at hc1
      rw [hlen, h0] at hc1
      exact absurd hc1 (by decide)
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [h0, ↓reduceIte]
    refine ⟨rfl, ⟨(hm'.regs .rsi (.reg .rsi) rfl).trans hx.rsi,
      (hm'.regs .rdx (.reg .rdx) rfl).trans hx.rdx, ?_, (hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp,
      by rw [hdm]; exact hx.saves, by rw [hdm]; exact hx.kept, hm'.df.trans hx.df⟩,
      (hm'.regs .r11 (.load 0 8 8) rfl).trans hdv, (hm'.regs .rbx (.load 2 8 8) rfl).trans hoffs,
      (hm'.regs .rax (.load 2 16 8) rfl).trans hmm, ?_, ?_, ?_, by rw [hdm]; exact hm⟩
    · rw [show reg d .r9 = _ from hm'.regs .r9 (.ptr 0 0) rfl]
      exact add_ofInt_zero _
    · rw [show reg d .r14 = _ from hm'.regs .r14 (.load 3 0 8) rfl]
      show env.load 3 0 8 = _
      rw [hsrc]
      simp [AppendLayout.srcRow]
    · rw [show reg d .r10 = _ from hm'.regs .r10
        (.bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.load 3 8 8) (.lit 4))) rfl]
      simp only [Sym.eval]
      rw [hsrc, hlen, shl_apply _ _ (by decide), add_apply]
      rfl
    · rw [show reg d .r15 = _ from hm'.regs .r15 (.load 2 24 8) rfl]
      show env.load 2 24 8 = _
      rw [hpos, Nat.add_zero]


/-- **A task's end, confined**: `next_spec`'s run, with no access. -/
theorem next_in (hp : Placed code K) (rt : Runtime) (Rd Wr : BitVec 64 → Prop) {s stop t : Nat} (hstop : stop < 2 ^ 64) (ht : t < stop)
    {st : MachineState} (h : Next K m0 L S s stop t st) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st' ↦ if t + 1 = stop then Done K m0 L S s stop st'
      else Outer K m0 L S s stop (t + 1) st') st := by
  obtain ⟨hpc, hx, hm⟩ := h
  have hwf := (Env.wf_nil st.data).toWFRo
  have hrsi1 : (Sym.bin .add .W64 (.reg .rsi) (.lit 1)).eval (Env.ofMachine st.data [])
      = BitVec.ofNat 64 (t + 1) := by
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rsi = _ from hx.rsi, add_apply, BitVec.ofNat_add]
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.reg .rdx)).eval
      (Env.ofMachine st.data []) = decide (t + 1 = stop) := by
    simp only [SBool.eval]
    rw [hrsi1]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rdx = _ from hx.rdx, eq_apply (by omega) hstop]
  refine Cfg.walk_thenR (fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))) hp wNextIn hwf ⟨trivial, trivial, trivial⟩
    (fun _ _ _ hb ↦ by simp at hb) (fun _ _ _ hb ↦ by simp at hb) hpc (match_nil st.data) ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc] at hc1
    have he : t + 1 = stop := of_decide_eq_true hc1
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨rfl, (hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp,
      by rw [hdm]; exact hx.saves,
      by rw [hdm]; exact hx.kept, hm'.df.trans hx.df, by rw [hdm, ← he]; exact hm⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc] at hc1
    have he : ¬ t + 1 = stop := of_decide_eq_false hc1
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    exact ⟨rfl, ⟨(hm'.regs .rsi _ rfl).trans hrsi1, (hm'.regs .rdx (.reg .rdx) rfl).trans hx.rdx,
      (hm'.regs .r9 (.reg .r9) rfl).trans hx.r9, (hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp,
      by rw [hdm]; exact hx.saves, by rw [hdm]; exact hx.kept, hm'.df.trans hx.df⟩,
      by rw [hdm]; exact hm⟩

omit [Host] in
/-- **A row of a claim's task is the claim's**: row `pos t + j` of task `t`, `c.start ≤ t < c.stop`, is in `appendW`. -/
theorem row_appendW {L : AppendLayout} (hc : Consecutive L.pos L.len) {c : Claim} {t j : Nat} (h1 : c.start ≤ t)
    (h2 : t < c.stop) (ht : t < L.n) (hj : j < L.len t) :
    ∀ i < RowKind.size .srow, appendW .srow L.chunkPtr L.pos L.len L.n c
      (rowAddr .srow L.chunkPtr (L.pos t + j) + BitVec.ofNat 64 i) := fun i hi ↦
  ⟨t, h1, h2, ht, L.pos t + j, Nat.le_add_right _ _, by show L.pos t + j < L.pos t + L.len t; omega,
    by have := hc.le ht; omega, Cfg.inRange_base_add hi⟩

/-- **A row, confined**: `row_spec`'s run, each step reading only the reads and the row, and writing only the row. -/
theorem row_in (hp : Placed code K) (rt : Runtime) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, L.Reads .srow q → Rd q) (_hScr : ∀ q, scratchRet m0 S q → Rd q ∧ Wr q)
    (hc : Consecutive L.pos L.len)
    (hinv : AppendInv .srow L m0.dmem) (hJ : ∀ p, scratchRet m0 S p → ¬ L.J .srow p)
    (hS : 56 ≤ S) (hst : StackOk m0 S) {s stop t j : Nat}
    (hs : s ≤ t) (ht : t < L.n) (hj : j < L.len t) {st : MachineState}
    (h : Inner K m0 L S s stop t j st)
    (hRow : ∀ i < RowKind.size .srow, Rd (rowAddr .srow L.chunkPtr (L.pos t + j) + BitVec.ofNat 64 i) ∧
      Wr (rowAddr .srow L.chunkPtr (L.pos t + j) + BitVec.ofNat 64 i)) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st' ↦ if j + 1 = L.len t then Next K m0 L S s stop t st'
      else Inner K m0 L S s stop t (j + 1) st') st := by
  obtain ⟨hpc, hx, hr11, hrbx, hrax, hr14, hr10, hr15, hm⟩ := h
  have hd := envAt_of_memAt hc hinv hJ hm
  have hf := hinv.fits
  obtain ⟨pc, br, off, hpcw, hbrw, hlt, hoffw, hbytes⟩ := hd.rows t ht j hj
  have hle : L.pos t + L.len t ≤ L.pos L.n := hc.le ht
  have he : L.pos t + j < L.pos L.n := by omega
  have he0 : L.pos 0 ≤ L.pos t + j := Nat.le_trans (hc.pos_zero_le t) (Nat.le_add_right _ _)
  have he64 : L.pos t + j < 2 ^ 64 := Nat.lt_trans he hf.pos
  have hcf := hf.chunk _ he0 he
  have hm64 : L.m t < 2 ^ 64 := lt_of_wordAt (hd.taskM t ht)
  have hch64 : L.chunks < 2 ^ 64 := lt_of_wordAt hd.dstLen
  have hpc32 : pc < 2 ^ 32 := by rw [← hpcw.2]; exact wordOf_lt' _ _ 4
  have hsrcNW : (L.src t).toNat + 16 * L.len t ≤ 2 ^ 64 := hf.src t ht
  let e := L.pos t + j
  let c := e / 16384
  let env : Env := rowEnv .srow L st.data t j pc []
  have hwf : env.WFRo := rowEnv_wf (rowRegs_ok hc hinv hJ hm ht hj hoffw hlt he0 he hcf)
    (row_aparts hinv ht hj hlt he0 he hcf) (.inl rfl)
  obtain ⟨hdp, hchunks, hcp⟩ := rowEnv_loads (L := L) (pc := pc) (extra := []) hd hcf
  have hl0 : env.load 0 0 4 = BitVec.ofNat 64 pc := eval_load hpcw
  have hrbx' : env.regs .rbx = L.offs t := hrbx
  have hrax' : env.regs .rax = BitVec.ofNat 64 (L.m t) := hrax
  have hr15' : env.regs .r15 = BitVec.ofNat 64 e := hr15
  have hr10' : env.regs .r10 = L.src t + BitVec.ofNat 64 (16 * L.len t) := hr10
  have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 14) = BitVec.ofNat 64 c :=
    shr_apply he64 14 (by decide)
  have hidx : (idxS.eval env) = BitVec.ofNat 64 (e % 16384) := by
    simp only [idxS, Sym.eval]
    rw [hr15']
    exact and32_eval he64
  have hm0 : Match env rowS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .r14 = L.srcRow .srow t j + BitVec.ofInt 64 0
      rw [hr14, add_ofInt_zero]
    · show reg st.data .r11 = L.dv + 8#64 + BitVec.ofInt 64 (-8)
      rw [hr11, add_ofInt_neg8]
    · show offA.eval env = L.offs t + BitVec.ofNat 64 (4 * pc) + BitVec.ofInt 64 0
      simp only [offA, Sym.eval]
      rw [hrbx', hl0, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show dpA.eval env = L.dp + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 0
      simp only [dpA, Sym.eval]
      rw [hdp, hr15', hshr, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show rowA.eval env = rowAddr .srow L.chunkPtr e + BitVec.ofInt 64 0
      simp only [rowA, Sym.eval]
      rw [hcp, hidx, shl32_4_apply (by omega), add_apply, add_ofInt_zero]
      rfl
  -- The step's writes: the row's bytes, nothing else outside the scratch stack.
  have post : ∀ (S' : SState) (st' : MachineState), Match env S' st'.data →
      rowOk .srow S'.mem = true → writesIn [4] S' = true →
      (∀ r ∈ [Reg64.rsi, .rdx, .r9, .rsp], S'.reg r = some (.reg r)) →
      Ctx m0 L stop t st'.data ∧
        MemAt m0 S (doneTo .srow L s t (j + 1) m0.dmem) st'.data.dmem := by
    intro S' st' hm' hok hwi hkeep
    have hk : ∀ r ∈ [Reg64.rsi, .rdx, .r9, .rsp], reg st'.data r = reg st.data r :=
      fun r hr ↦ hm'.regs r (.reg r) (hkeep r hr)
    refine ⟨⟨(hk .rsi (by simp)).trans hx.rsi, (hk .rdx (by simp)).trans hx.rdx,
      (hk .r9 (by simp)).trans hx.r9, (hk .rsp (by simp)).trans hx.rsp, fun x hx' ↦ ?_,
      fun p hp ↦ hm'.kept_ro hwf p (hx.kept p hp), hm'.df.trans hx.df⟩,
      row_post hm' hwf he hm hok hwi (fun r hr h4 ↦ absurd (List.mem_singleton.mp hr) h4) hbrw
        hoffw hbytes⟩
    have hx8 : x.1 + 8 ≤ 56 := by
      simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (hx.saves x hx').of_agree fun i hi ↦ get?_of_unwritten hm' hwf hwi
      fun r hr b sz hb hin ↦ ?_
    rw [List.mem_singleton] at hr
    subst hr
    change (rowRegs .srow L t j pc ++ [])[4]? = some (b, sz) at hb
    simp only [rowRegs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine offRows_of_scratch hJ (scratch_of_frame hst hS ?_) e he0 he hin
    simp only [InRange]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat_sub _ (by omega)]
    omega
  have hsrc1 : L.srcRow .srow t j + BitVec.ofInt 64 16 = L.src t + BitVec.ofNat 64 (16 * (j + 1)) := by
    show L.src t + BitVec.ofNat 64 (16 * j) + BitVec.ofInt 64 16 = _
    rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 by decide, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_succ]
  have hend : (SBool.cmp .eq .W64 (.ptr 0 16) (.reg .r10)).eval env = decide (j + 1 = L.len t) := by
    simp only [SBool.eval, Sym.eval]
    rw [show env.base 0 = L.srcRow .srow t j from rfl, hsrc1, hr10']
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      have := (L.src t).isLt
      omega
    · intro h
      rw [h]
  -- The step's regions: 0 to 3 the trampoline's reads (`rowRegs_reads`), 4 the row.
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      (r < 4 → Rd (b + BitVec.ofNat 64 i)) ∧ (4 ≤ r → Rd (b + BitVec.ofNat 64 i) ∧ Wr (b + BitVec.ofNat 64 i)) := by
    intro r b n hb i hi
    change (rowRegs .srow L t j pc ++ [])[r]? = some (b, n) at hb
    have hr : r < 5 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simpa [rowRegs] using this
    have hrd : ∀ y ∈ (rowRegs .srow L t j pc).take 4, ∀ i < y.2, Rd (y.1 + BitVec.ofNat 64 i) :=
      fun y hy i hi ↦ hRd _ (rowRegs_reads hinv ht hj hlt hcf y hy i hi)
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp only [rowRegs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · refine ⟨fun _ ↦ hrd (_, _) ?_ i hi, by omega⟩
      simp only [rowRegs, List.take_succ_cons, List.take_zero, List.mem_cons]
      exact .inl rfl
    · refine ⟨fun _ ↦ hrd (_, _) ?_ i hi, by omega⟩
      simp only [rowRegs, List.take_succ_cons, List.take_zero, List.mem_cons]
      simp
    · refine ⟨fun _ ↦ hrd (_, _) ?_ i hi, by omega⟩
      simp only [rowRegs, List.take_succ_cons, List.take_zero, List.mem_cons]
      simp
    · refine ⟨fun _ ↦ hrd (_, _) ?_ i hi, by omega⟩
      simp only [rowRegs, List.take_succ_cons, List.take_zero, List.mem_cons]
      simp
    · exact ⟨by omega, fun _ ↦ hRow i hi⟩
  refine Cfg.walk_thenR (fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))) hp wRowIn hwf ⟨trivial, trivial, trivial, trivial, trivial⟩
    (fun r b n hb i hi ↦ by
      by_cases h4 : r < 4
      · exact (hreg r b n hb i hi).1 h4
      · exact ((hreg r b n hb i hi).2 (by omega)).1)
    (fun r b n hb hr i hi ↦ by
      have h4 : ¬ r < 4 := fun h4 ↦ hr (by change r ∈ [0, 1, 2, 3]; simp; omega)
      exact ((hreg r b n hb i hi).2 (by omega)).2)
    hpc hm0 ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- The pc past the part's offsets: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrax', hl0, ult_apply hm64 (by omega), eq_apply hm64 (by omega)] at hc1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
    omega
  · -- The row's chunk past the table's chunks: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hr15', hshr, hchunks, ult_apply (by omega) hch64, decide_eq_true hcf] at hc1
    cases hc1
  · -- The next row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 16) (.reg .r10))).eval env =
      !decide (j + 1 = L.len t) by rw [SBool.eval, hend]] at hc1
    have hne : ¬ j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [hne, ↓reduceIte]
    refine ⟨rfl, hx', (hm'.regs .r11 (.ptr 1 (-8)) rfl).trans (add_ofInt_neg8 _),
      (hm'.regs .rbx (.reg .rbx) rfl).trans hrbx, (hm'.regs .rax (.reg .rax) rfl).trans hrax, ?_,
      (hm'.regs .r10 (.reg .r10) rfl).trans hr10, ?_, hm''⟩
    · rw [show reg d .r14 = _ from hm'.regs .r14 (.ptr 0 16) rfl]
      exact hsrc1
    · rw [show reg d .r15 = _ from hm'.regs .r15 (.bin .add .W64 (.reg .r15) (.lit 1)) rfl]
      simp only [Sym.eval]
      rw [hr15', add_apply, ← BitVec.ofNat_add]
      rfl
  · -- The task's last row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 16) (.reg .r10))).eval env =
      !decide (j + 1 = L.len t) by rw [SBool.eval, hend]] at hc1
    have he1 : j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [he1, ↓reduceIte]
    refine ⟨rfl, hx', ?_⟩
    rw [← doneTo_next hs ht, ← he1]
    exact hm''

/-- **The epilogue, confined**: `epi_spec`'s run, each step accessing only the scratch stack and the return address. -/
theorem epi_in (hp : Placed code K) (rt : Runtime) {Rd Wr : BitVec 64 → Prop}
    (hScr : ∀ q, scratchRet m0 S q → Rd q ∧ Wr q) (hc : Consecutive L.pos L.len)
    (hJ : ∀ p, scratchRet m0 S p → ¬ L.J .srow p) (hS : 56 ≤ S) (hst : StackOk m0 S)
    {s stop : Nat} {st : MachineState} (h : Done K m0 L S s stop st) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st' ↦ st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.dmem = st.data.dmem ∧ st'.data.df = m0.df ∧
      ∀ r, calleeSaved r = true → reg st'.data r = reg m0 r) st := by
  obtain ⟨hpc, hrsp, hsv, hkept, hdf, hm⟩ := h
  have hst56 := stackOk_le hst hS
  let env : Env := frameEnv m0 st.data 56 []
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun i hi ↦ hkept _ (hst56.2.2 i hi), frame_noWrap hst56⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env epiS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = stackBelow m0 56 + BitVec.ofInt 64 0
    rw [hrsp, add_ofInt_zero]
  have hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := ret_scratchRet hst hj
    rw [hm _ h2, doneTo_out hc (fun i h0 hi hr ↦ hJ _ h1 (.inr ⟨i, h0, hi, hr⟩))]
  have hload : ∀ x ∈ saved, env.load 0 x.1 8 = reg m0 x.2 := fun x hx ↦ by
    rw [eval_load (hsv x hx), ofNat_toNat']
  -- The step's region: the frame and the return address, the scratch stack and the return address.
  have hfr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i) ∧ Wr (b + BitVec.ofNat 64 i) := by
    intro r b n hb i hi
    have hr : r < 1 := (List.getElem?_eq_some_iff.mp hb).1
    obtain rfl : r = 0 := by omega
    cases hb
    exact hScr _ (scratchRet_of_frame hst hS (Cfg.inRange_base_add hi))
  refine Cfg.walk_thenR (fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))) hp wEpiIn hwf.toWFRo ⟨trivial, trivial⟩
    (fun r b n hb i hi ↦ (hfr r b n hb i hi).1) (fun r b n hb _ i hi ↦ (hfr r b n hb i hi).2) hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  simp only [Stop.Ok] at hpc'
  subst hpc'
  have hr : ∀ (o : Nat) (r : Reg64), (o, r) ∈ saved → wEpiIn.S0.reg r = some (.load 0 o 8) →
      reg d r = reg m0 r := fun o r hx h ↦ (hm'.regs r _ h).trans (hload (o, r) hx)
  refine .done _ ⟨load_ret hst56 hret, ?_, hm'.dmem_eq hwf rfl, hm'.df.trans hdf, fun r hr' ↦ ?_⟩
  · exact (hm'.regs .rsp (.ptr 0 64) rfl).trans (frame_rsp (m := st.data) 56 8)
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr'
    · exact hr 8 .rbx (by simp [saved]) rfl
    · exact hr 48 .rbp (by simp [saved]) rfl
    · exact hr 16 .r12 (by simp [saved]) rfl
    · exact hr 24 .r13 (by simp [saved]) rfl
    · exact hr 32 .r14 (by simp [saved]) rfl
    · exact hr 40 .r15 (by simp [saved]) rfl

/-- **`Rows<Srow>::append`'s trampoline, confined**: placed at `K`, with a stack of `S ≥ 56` bytes, each claim of the job runs
to its return, its effect the claim's rows (`appendEff`), each step reading only the trampoline's reads, the claim's rows and its
stack and return address, and writing only the claim's rows and its stack and return address. -/
theorem trampoline_in (hp : Placed code K) (rt : Runtime) {S T : Nat} (hS : 56 ≤ S) (L : AppendLayout)
    (hc : Consecutive L.pos L.len) (vt cell : BitVec 64) :
    ClaimRunIn rt S T (appendJob .srow L.data vt L.n) cell (AppendInv .srow L) (L.J .srow)
      (appendEff .srow L.chunkPtr L.bytes L.pos L.len L.n) (appendW .srow L.chunkPtr L.pos L.len L.n)
      (fun _ ↦ L.Reads .srow) (fun _ ↦ False) := by
  intro c ⟨hc0, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩ _
  have hentry : Kraken.label! RowKind.srow.trampoline = Host.addrOf (K + 0) := hp.label rfl
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt hinv.env.tasksLen
  have hcn' : c.stop ≤ L.n := hcn
  have hrsi' : reg m .rsi = BitVec.ofNat 64 c.start := by rw [← hrsi, ofNat_toNat']
  have hrdx' : reg m .rdx = BitVec.ofNat 64 c.stop := by rw [← hrdx, ofNat_toNat']
  have hRd : ∀ q, L.Reads .srow q →
      L.Reads .srow q ∨ appendW .srow L.chunkPtr L.pos L.len L.n c q ∨ scratchRet m S q := fun _ h ↦ .inl h
  have hScr : ∀ q, scratchRet m S q →
      (L.Reads .srow q ∨ appendW .srow L.chunkPtr L.pos L.len L.n c q ∨ scratchRet m S q) ∧
        (appendW .srow L.chunkPtr L.pos L.len L.n c q ∨ scratchRet m S q) := fun _ h ↦ ⟨.inr (.inr h), .inr h⟩
  show Eventually _ _ (⟨m, Kraken.label! RowKind.srow.trampoline⟩ : MachineState)
  rw [hentry]
  refine Eventually.bindR (pro_in hp rt hRd hScr hinv hJ hS hst hrdi hrsi' hrdx' hc0 (by omega))
    fun st1 h1 ↦ ?_
  refine Eventually.bindR (Drow.claim_loopIn (len := L.len)
    (fun t hs ht st h ↦ head_in hp rt hRd hc hinv hJ hs (by omega) h)
    (fun t j hs ht hj st h ↦ row_in hp rt hRd hScr hc hinv hJ hS hst hs (by omega) hj h
      fun i hi ↦ have w := row_appendW hc hs ht (by omega) hj i hi; ⟨.inr (.inl w), .inl w⟩)
    (fun t _ ht st h ↦ next_in hp rt _ _ (by omega) ht h) c.start (Nat.le_refl _) hc0 st1 h1)
    fun st2 h2 ↦ ?_
  have hkept2 := h2.2.2.2.1
  have hm2 := h2.2.2.2.2.2
  refine eventually_weaken _ _ _ _ (fun st3 h3 ↦ ?_) (epi_in hp rt hScr hc hJ hS hst h2)
  obtain ⟨hpc3, hrsp3, hdm3, hdf3, hregs3⟩ := h3
  have hsv : Saved m st3.data := ⟨hregs3, by rw [hdm3]; exact hkept2⟩
  have hso : SameOutside (appendEff .srow L.chunkPtr L.bytes L.pos L.len L.n c m.dmem)
      st3.data.dmem (scratch m S) := fun p hp ↦ by rw [hdm3]; exact hm2 p hp
  exact .inl ⟨hpc3, hrsp3, hso, hsv, hdf3.trans hdf⟩

end

end ProverX64V3Clmul.Trace.Srow

#guard_axioms ProverX64V3Clmul.Trace.Srow.trampoline_in
#guard_axioms ProverX64V3Clmul.Trace.Srow.pro_in
#guard_axioms ProverX64V3Clmul.Trace.Srow.head_in
#guard_axioms ProverX64V3Clmul.Trace.Srow.next_in
#guard_axioms ProverX64V3Clmul.Trace.Srow.row_appendW
#guard_axioms ProverX64V3Clmul.Trace.Srow.row_in
#guard_axioms ProverX64V3Clmul.Trace.Srow.epi_in
