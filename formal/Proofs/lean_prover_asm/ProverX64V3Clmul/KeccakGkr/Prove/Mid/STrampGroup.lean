module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampCall
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampTask

/-!
# `step_sums`' sums trampoline: a task's chunk and `memset` (x86-64)

- the numbers of task `t`'s chunk as the code computes them: `quot_eval` (the task count
  `n / 512`), `chunk_eval` (its first entry `buf + 24576 t`), `blocks_eval` (`8` blocks);
- `L69`: at `memset`'s return, task `t`'s chunk in ghosts `51` and `52`;
- `edge41`: from the division's join, `memset(out, 0, 1536)` (`call_out`), at `c69`; the leaf
  past the task count is dead.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04 (code)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (gOf_keep' gOf_given' eval_add eval_sub eval_mul
  eval_var eval_lit cond_ult cond_eq cond_not toNat_ofNat_lt ofNat_inj)

@[expose] public section

/-- The task count from the division's quotient and remainder (`cmpq $1, %rdx; sbbq $-1, %rax`). -/
abbrev quotS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 60) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 61) (.lit 1)) (.lit 1) (.lit 0))

variable [Kraken.Labels]

/-- **At `memset`'s return** (`c69`): task `t`'s `8` blocks (ghost `51`) and its first entry
(`52`). -/
def L69 (x : Cx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LT x t g ∧ g 51 = 8#64 ∧ g 52 = x.y.buf + BitVec.ofNat 64 (24576 * t) ∧
    x.y.BufAt x.m0.dmem x.c.start t 0 0 d.dmem

end

/-! ## The chunk's numbers -/

public section

variable [Kraken.Labels]

theorem eval_ite (env : Env) (c : SBool) (a b : Sym) :
    (Sym.ite c a b).eval env = if c.eval env then a.eval env else b.eval env := rfl

theorem eval_shl (env : Env) (a : Sym) {s : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 s) = s) :
    (Sym.bin .shl .W64 a (.lit s)).eval env = a.eval env <<< s := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs]

theorem eval_shr (env : Env) (a : Sym) {s : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 s) = s) :
    (Sym.bin .shr .W64 a (.lit s)).eval env = a.eval env >>> s := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, BitVec.ushiftRight_eq]

omit [Kraken.Labels] in
/-- `48 a`, as the code computes it (`leaq (%rax,%rax,2)`, `shlq $4`). -/
theorem mul48 (a : Nat) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 a * 2#64) <<< (4 : Nat) = BitVec.ofNat 64 (48 * a) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 by decide,
    show (2#64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
    ← BitVec.ofNat_mul]
  congr 1; omega

omit [Kraken.Labels] in
/-- `q + 1 - 1`. -/
theorem sub_m1_sub1 (a : BitVec 64) : a - BitVec.ofNat 64 18446744073709551615 - 1#64 = a := by
  rw [show BitVec.ofNat 64 18446744073709551615 = -1#64 by decide, BitVec.sub_neg,
    BitVec.add_sub_cancel]

end

public section

variable [Kraken.Labels] {x : Cx}

namespace Cx

variable (hx : x.Ok)
include hx

/-- **The task count**: from the quotient `n / 512` and the remainder `0`. -/
theorem quot_eval {env : Env} (h60 : env.vars 60 = BitVec.ofNat 64 (x.y.n / x.y.w))
    (h61 : env.vars 61 = BitVec.ofNat 64 (x.y.n % x.y.w)) :
    quotS.eval env = BitVec.ofNat 64 (x.y.n / 512) := by
  have hw := w_eq hx
  have hm := n_mod hx
  rw [hw, hm] at h61
  rw [hw] at h60
  have hc : (SBool.cmp .ult .W64 (.var 61) (.lit 1)).eval env = true := by
    rw [cond_ult, eval_var, eval_lit, h61]; decide
  simp only [quotS, eval_sub, eval_var, eval_lit, eval_ite, hc, ↓reduceIte, h60]
  exact sub_m1_sub1 _

omit hx in
/-- `512 t` (`imulq %rsi, %rax`). -/
theorem wt_eval {env : Env} {t : Nat} (h31 : env.vars 31 = 512#64)
    (h50 : env.vars 50 = BitVec.ofNat 64 t) : wtS.eval env = BitVec.ofNat 64 (512 * t) := by
  simp only [wtS, eval_mul, eval_var, h31, h50]
  rw [show (512#64) = BitVec.ofNat 64 512 from rfl, ← BitVec.ofNat_mul]

omit hx in
/-- **Task `t`'s chunk's first entry**: `buf + 48 · 512 t`. -/
theorem chunk_eval {env : Env} {t : Nat} (h30 : env.vars 30 = x.y.buf)
    (h31 : env.vars 31 = 512#64) (h50 : env.vars 50 = BitVec.ofNat 64 t) :
    chunkS.eval env = x.y.buf + BitVec.ofNat 64 (24576 * t) := by
  have hwt := wt_eval h31 h50
  simp only [chunkS, eval_add, eval_mul, eval_var, eval_lit, h30, eval_shl _ _ (s := 4) (by decide),
    hwt]
  rw [show BitVec.ofNat 64 2 = 2#64 from rfl, mul48]
  congr 2; omega

/-- **Task `t`'s chunk is `8` blocks**: `n - 512 t ≥ 512` below the task count. -/
theorem blocks_eval {env : Env} {t : Nat} (ht : t < x.y.n / 512) (h31 : env.vars 31 = 512#64)
    (h32 : env.vars 32 = BitVec.ofNat 64 x.y.n) (h50 : env.vars 50 = BitVec.ofNat 64 t) :
    blocksS.eval env = 8#64 := by
  have hwt := wt_eval h31 h50
  have hnl := n_lt hx
  have hsub : (BitVec.ofNat 64 x.y.n - BitVec.ofNat 64 (512 * t)).toNat = x.y.n - 512 * t := by
    rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, toNat_ofNat_lt hnl, toNat_ofNat_lt (by omega)]; omega),
      toNat_ofNat_lt hnl, toNat_ofNat_lt (by omega)]
  have hc : (SBool.cmp .ult .W64 (.bin .sub .W64 (.var 32) wtS) (.var 31)).eval env = false := by
    rw [cond_ult, eval_sub, eval_var, eval_var, hwt, h32, h31, hsub]
    simp only [decide_eq_false_iff_not]
    show ¬ x.y.n - 512 * t < 512
    omega
  simp only [blocksS, eval_shr _ _ (s := 6) (by decide), eval_ite, cond_not, hc, Bool.not_false,
    ↓reduceIte, eval_var, h31]
  decide

end Cx

end

/-! ## `memset` -/

public section

variable [Host] {x : Cx} {k : Nat}

namespace Cx

variable (hx : x.Ok)
include hx

/-- **The regions of a cut over `rsB`** but the frame are none of the claim's stack. -/
theorem regsB_noScratch {c : Cut2} (hrs : c.rs = rsB) {g : Nat → BitVec 64}
    (hf : Fixed x.m0 fsz g) (hv : VG x g) {d : MachineData} :
    ∀ r b n, (c.envAt k g d).regions[r]? = some (b, n) → r ≠ 0 →
      ∀ j < n, ¬ scratchRet x.m0 x.S (b + BitVec.ofNat 64 j) := by
  intro r b n h hr j hj
  have hreg : (c.envAt k g d).regions = x.regsB := regions_rsB hrs hf hv hx.rdi
  rw [hreg] at h
  rcases regsB_get h with ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, -, hR⟩
  · exact absurd rfl hr
  · exact got_notScratch hx hj
  · exact fun hs ↦ hx.J _ hs (.inl (hR j hj))

omit [Host] hx in
/-- **`memset`'s effect** with its scratch stack: memory changed only in the destination and the
stack, the callee-saved registers and data memory kept. -/
theorem memset_frame {S' : Nat} {m m' : MachineData} (h : UpToScratch S' MemsetPost m m') :
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S' p) ∧ Saved m m' := by
  obtain ⟨⟨dd, ⟨-, -, hs, hsv⟩, hs2⟩, hk⟩ := h
  exact ⟨fun p hp ↦ (hs2 p fun h ↦ hp (.inr h)).trans (hs p fun h ↦ hp (.inl h)), hsv.1, hk⟩

/-- **`memset(out, 0, 1536)`**: from the division's join (`c41`) to `memset`'s return (`c69`),
task `t`'s chunk in ghosts `51` and `52`; the leaf past the task count is dead. -/
theorem edge41 {Stp : MachineState → Prop} (hp : Placed code k) {Sm : Nat} (hset : MemsetSpec Sm) (hSm : Sm + fsz ≤ x.S)
    {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c41 (PL x (L41 x t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g',
      At2 k x.m0 fsz x.Out x.BufH c69 (PL x (L69 x t)) g' st') ∨ Stp st') st := by
  obtain ⟨⟨hv, -, -⟩, ⟨⟨hst, htl, h50⟩, hbuf⟩, h60, h61⟩ := hA.p
  have hle := stop_le hx
  have hsl := stop_lt hx
  have hnl := n_lt hx
  have hq : (SBool.cmp .ult .W64 (.var 50) quotS).eval (c41.envAt k g st.data) = true := by
    rw [cond_ult, eval_var, quot_eval hx h60 h61]
    show decide ((g 50).toNat < _) = true
    rw [h50, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    exact decide_eq_true (by omega)
  refine At2.walk hp hA w41 ⟨rfl, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ by
      have h := hc.1
      simp only [cond_not, hq, Bool.not_true, Bool.false_eq_true] at h,
      fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨a1, a2, a3⟩ := ok_w41_args
  have hrsp1 := rsp_leaf hA rfl hm ok_w41.2.2
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hfm := frame_mapped hx hk1
  have hdi : reg st1.data .rdi = x.fb + BitVec.ofNat 64 144 := ptr_leaf hA rfl hm a1
  have hdx : (reg st1.data .rdx).toNat = 1536 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ a3]; rfl
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hS := hx.hS
  have hf144 := fb_add_toNat hx (i := 144) (by decide)
  have hfb := fb_toNat hx
  refine (call_out hx hA rfl hm hpc (S' := Sm)
    (Pc := fun m ↦ MemsetPre m ∧ StackOk m Sm ∧ m.df = false)
    (Qc := fun m m' ↦ UpToScratch Sm MemsetPost m m' ∧ m'.df = false)
    (fun m h ↦ (hset m h).mono fun _ h ↦ .inl h) ⟨?_, stack_callee hx hSm hrsp1 hk1,
      hm.df.trans hA.p.1.2.1⟩ rfl ok_w41.1 ok_w41.2.1 ok_w41.2.2 (by decide) (by decide) rfl rfl
    hSm (regsB_noScratch hx rfl hA.fixed hv) (fun m' hq ↦ ?_) (fun st2 _ hb ↦ ?_)).mono
    fun _ h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  · -- `memset`'s precondition: `out` in the frame, apart from the return address.
    show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
    rw [hdi, hdx, hrsp1]
    refine ⟨stack_callee hx (by simp only [fsz] at *; omega) hrsp1 hk1,
      VTramp.mapped_from hfm (by decide), ?_, ?_⟩
    · unfold NoWrap; rw [hf144]; simp only [fsz] at *; omega
    · unfold Apart; rw [hf144, hfb]; simp only [fsz] at *; omega
  · obtain ⟨hsame, hsv⟩ := memset_frame hq.1
    rw [hdi, hdx] at hsame
    exact ⟨hsame, hsv, hq.2⟩
  · -- `L69`: the task kept, the chunk's ghosts, the buffer as it was.
    have hg50 : gC σChunk [] [] (c41.envAt k g st.data) st2.data 50 = BitVec.ofNat 64 t :=
      (gOf_keep' (by decide)).trans h50
    refine ⟨⟨hst, htl, hg50⟩, ?_, ?_, bufAt_congr hbuf hb⟩
    · show gOf σChunk (c41.envAt k g st.data) 51 = _
      rw [gOf_given' (rfl : σChunk.lookup 51 = _)]
      exact blocks_eval hx (by rw [← tasks_eq hx]; exact lt_of_lt_of_le htl hx.claim.2.1)
        (g_w hx hv) (g_n hv) h50
    · show gOf σChunk (c41.envAt k g st.data) 52 = _
      rw [gOf_given' (rfl : σChunk.lookup 52 = _)]
      exact chunk_eval (hv 30 (by decide) (by decide) (by decide)) (g_w hx hv) h50

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
