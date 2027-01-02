import ProverX64V3Clmul.Ntt.Replicate.FnPool

/-!
# Replicate's end within its footprint (BETWEEN-ALTLIB, round 5)

`done_acc`: `FnDone.done_spec` within `doneRW` (the frame with the return address, and `IN_TASK`), each step a
`Sym.step1Acc`: from `IN_TASK`'s clear (351) to `replicate`'s return the steps write no byte of the `Pool`, its
generation and `Pool::entry` among them. Its proof is `done_spec`'s with `walk_thenAcc` for `walk_then` (a copy:
`done_spec` can become its corollary when the rebuild lands).

The steps are taken off the library's places where they are used (`AltStretch.runsRun_two`), from `TextOk lib`: a step
at a place of the library leaves the state (`Start.step_lib_stays`), so the run there only stutters.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
  LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (replStack Capture CaptureAt chunk)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add)
open ProverX64V3Clmul.Mle.FillTab (region_byte wordAt_of_bytesAt_n)
open ProverX64V3Clmul.Trace (eval_load apart_of_not_inRange get?_of_unwritten)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Calib (frame_add load_ret)

section
variable [Host] {k kt : Nat} {rt : Runtime} {X : RX}

/-- What `replicate`'s end reads and writes: the frame, `176` bytes below the entry's RSP with the return address,
and `IN_TASK`. None of the `Pool`'s bytes, its generation and `Pool::entry` among them. -/
def doneRW (X : RX) (q : BitVec 64) : Prop :=
  InRange (stackBelow X.m0 176) 184 q ∨ InRange X.it 1 q

/-- **`done_spec` within `doneRW`, each step within it**: `IN_TASK` cleared, the pops and `ret`, to `replicate`'s return. -/
theorem done_acc (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) {σ' : RtState}
    {lc : Nat → BitVec 64 × Nat} {st : MachineState} (hA : AtDone k rt X σ' lc st) (firstRow : Nat) :
    Eventually (step1Acc (doneRW X) (doneRW X) Host.exe) (Goal rt X firstRow) st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  have hst := h.stackOk
  have hinv := hA.inv
  set d := st.data.dmem with hd
  have hitR := h.it_byte.1
  have A01 : Apart X.fb 184 X.it 1 := ProverX64V3Clmul.Mle.EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ by
      obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero] at hin
      exact hitR (h.fb_scratchRet hS hin)
  have hitM : (d.get? X.it).isSome := hinv.wr_some h (.inr (.inl rfl))
  set env := ProverX64V3Clmul.Calib.frameEnv X.m0 st.data 176 [(X.it, 1)] with henv
  have hwf : env.WFRo := (Env.wf_of (env := env)
    ⟨⟨hinv.fbMapped h hS, hFnw⟩,
      ⟨fun i hi ↦ by
        obtain rfl : i = 0 := (by omega)
        show (d.get? (X.it + BitVec.ofNat 64 0)).isSome = true
        rw [BitVec.add_zero]; exact hitM, X.it.isLt⟩, trivial⟩
    (List.pairwise_cons.mpr ⟨fun b hb ↦ by
      simp only [List.mem_singleton] at hb; subst hb; exact A01, List.pairwise_singleton _ _⟩)).toWFRo
  have hm0 : Match env doneS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = X.fb + BitVec.ofInt 64 8; exact hA.rsp, trivial⟩ trivial trivial
      ⟨by
        show env.load 0 24 8 = X.it + BitVec.ofInt 64 0
        rw [Trace.add_ofInt_zero]
        exact KeccakF.load_of_wordAt hA.itSlot, trivial⟩
  obtain ⟨hmem, hsp, hbx, h12, h13, h14, h15, hbp⟩ := doneFacts
  have hRdD : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      doneRW X (b + BitVec.ofNat 64 i) := Env.rd_of_ranges fun x hx q hq ↦ by
    simp only [env, Env.ofMachine, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl hq
    · exact .inr hq
  refine walk_thenAcc hp wDone hwf (by simp [AllOf, Stop.RetOk]) hRdD
    (fun r b n hb _ i hi ↦ hRdD r b n hb i hi) hA.pc hm0 ⟨fun st' h1 ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := h1
  -- The return address, the entry's.
  have hret : ∀ j < 8, d.get? (rspOf X.m0 + BitVec.ofNat 64 j) = X.m0.dmem.get? (rspOf X.m0 + BitVec.ofNat 64 j) :=
    fun j hj ↦ hinv.same _ (h.notChg (h.ret_byte hj).1 (h.ret_byte hj).2)
  have hpc' : st'.pc = retOf X.m0 := by rw [hpc]; exact load_ret (ProverX64V3Clmul.Runtime.StackOk.mono hst hS) hret
  -- Memory: `IN_TASK` cleared, the rest kept.
  have hag : ∀ q, q ≠ X.it → st'.data.dmem.get? q = d.get? q := fun q hq ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1', h2'⟩ ↦ by
      rw [hmem] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      simp only [env, Env.ofMachine, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := X.it.isLt
      simp at h1' h2'
      exact hq (BitVec.eq_of_toNat_eq (by omega))
  have hclr : st'.data.dmem.get? X.it = some 0 := by
    have := hm.mem 1 X.it 1 rfl 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this, memByte, hmem]
    simp [findWrite, Sym.byteOf, Sym.eval]
  have hit0 : X.m0.dmem.get? X.it = some 0 := by
    have := WordAt.byte h.inTask (i := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this]; rfl
  have hk : Kept d st'.data.dmem := hm.kept_ro hwf
  have hinv' : RInv rt X σ' lc st'.data.dmem := hinv.writes h hk fun q hq ↦ hag q fun he ↦ hq (.inr (.inl he))
  -- The callee-saved registers, the pushed words.
  have hsave : ∀ (r : Reg64) (j : Nat) (sv : Sym), j < 6 → savedAt j = r → wDone.S0.reg r = some sv →
      sv = .load 0 (128 + 8 * j) 8 → reg st'.data r = reg X.m0 r := fun r j sv hj hr hs he ↦ by
    rw [show reg st'.data r = sv.eval env from hm.regs _ _ hs, he]
    rw [← hr]
    exact KeccakF.load_of_wordAt (hA.frame.saves j hj)
  have hsv : SavedOff X.Rt X.m0 st'.data := ⟨fun r hr ↦ by
      cases r <;> simp [calleeSaved] at hr
      · exact hsave .rbx 0 _ (by decide) rfl hbx rfl
      · exact hsave .rbp 5 _ (by decide) rfl hbp rfl
      · exact hsave .r12 1 _ (by decide) rfl h12 rfl
      · exact hsave .r13 2 _ (by decide) rfl h13 rfl
      · exact hsave .r14 3 _ (by decide) rfl h14 rfl
      · exact hsave .r15 4 _ (by decide) rfl h15 rfl,
    fun q hn hq ↦ hk q (hinv.kept q hn hq)⟩
  refine .done _ ⟨hpc', ?_, hinv'.post h (by rw [hclr, hit0]) ?_ ?_ hsv (hm.df.trans hA.df) firstRow⟩
  · show st'.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hsp]
    exact ProverX64V3Clmul.Calib.frame_rsp (m0 := X.m0) 176 8
  · -- The `Pool`'s words: `IN_TASK` is none of its bytes.
    exact fun hT ↦ (hA.words hT).keep fun q hq ↦ hag q fun he ↦ (h.poolPre hT).itApart (he ▸ ⟨hT, .inl hq⟩)
  · intro q hq
    rw [hag q fun he ↦ h.it_region RX.Pre.win_mem (he ▸ hq)]
    exact hA.win q hq


end

end ProverX64V3Clmul.Ntt.ReplicateFn
