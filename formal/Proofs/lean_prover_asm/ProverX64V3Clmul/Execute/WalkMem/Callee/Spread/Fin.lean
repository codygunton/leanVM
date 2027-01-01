module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Leaf
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Mem::spread` (x86-64): across a call, and the end

- `SInv.call_stack`: a byte of the call's stack at or above a callee's RSP keeps its value across
  the callee's run;
- `SInv.call_own`: a byte of `spread`'s own blocks or of the result, not given to the callee;
- `Fin c x' eb ret st`: back at the return address, RSP `8` up, `MemCallPost` with the `Mem` `x'`,
  the new blocks `eb` and the result `ret`;
- `SInv.post`: the invariant with only `eb` of `spread`'s own, the callee-saved registers the
  entry's, is `MemCallPost`;
- `fin_tail`: the tail call of `free` of one of `spread`'s own blocks ends the run.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' not_isNone_of_isSome scratchRet_iff
  scratch_iff toNat_sub_of_le toNat_add_of_lt free_call_off)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt errBytes base_off)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The end of the run**: back at the entry's return address, RSP `8` up, `MemCallPost` with the
`Mem` `x'`, the new blocks `eb`, the result `ret`. -/
def Fin [Kraken.Labels] (c : SCtx) (x' : Mem GPow) (eb : List Region)
    (ret : MemHdrs → MachineData → Prop) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    MemCallPost c.rt c.T c.σ0 c.ma c.hm0 c.x0 c.tb0 x' (InRange c.out errBytes) eb ret c.m0 st.data

end

public section

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m m' : MachineData}
  {σ' : RtState} {G : BitVec 64 → Prop}

/-- **A byte of the call's stack at or above a callee's RSP** keeps its value across the callee's
run, nothing of the stack given to it. -/
theorem SInv.call_stack (h : SInv c s tmp m) (hP : c.Pre)
    (hF : Frame c.rt s.σ σ' (scratch m c.S) G m m') (hG : ∀ q, G q → ¬ scratchRet c.m0 c.T q)
    (hS : c.S ≤ (rspOf m).toNat) {q : BitVec 64} (hq : scratchRet c.m0 c.T q)
    (hq' : (rspOf m).toNat ≤ q.toNat) : m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨hmap, ho, hB⟩ := hP.stack0 hq
  refine hF.get_eq (h.notOwn ho hmap hB) (fun hs ↦ ?_) (fun hg ↦ hG q hg hq)
    (h.step.frame.kept_at hmap ho hB)
  rw [scratch_iff hS] at hs
  omega

/-- **A byte of `spread`'s own blocks or of the result**, not given to a callee whose stack is
inside the call's, keeps its value across the callee's run. -/
theorem SInv.call_own (h : SInv c s tmp m) (hP : c.Pre)
    (hF : Frame c.rt s.σ σ' (scratch m c.S) G m m')
    (hsub : ∀ q, scratch m c.S q → scratch c.m0 c.T q) {q : BitVec 64}
    (hq : InRegions tmp q ∨ InRange c.out errBytes q) (hG : ¬ G q) :
    m'.dmem.get? q = m.dmem.get? q := by
  have hok := h.wbyte hP (hq.elim (fun h ↦ .inr (.inl h)) (fun h ↦ .inr (.inr h)))
  have hmap : (m.dmem.get? q).isSome := by
    rcases hq with ⟨b, hb, hqb⟩ | hq
    · exact isSome_of_mapped' (h.off_held hP (List.mem_append_right _ hb)).1 hqb
    · exact isSome_of_mapped' (h.off_out hP).1 hq
  refine hF.get_eq hok.2.1 (fun hs ↦ ?_) hG hmap
  have hsr := scratchRet_of_scratch (hsub q hs)
  rcases hq with ⟨b, hb, hqb⟩ | hq
  · exact src_not_stack hsr (h.src hP (List.mem_append_right _ hb) hqb)
  · obtain ⟨-, honw, -, -, hoap⟩ := hP.2.1
    exact not_inRange_of_apart' honw (Calib.frame_noWrap hP.1.rt.1) hoap hq hsr

/-- **The run's end** is `MemCallPost`: the invariant with only the new blocks `eb` of `spread`'s
own, the callee-saved registers the entry's, the result `ret`. -/
theorem SInv.post {eb : List Region} (h : SInv c s eb m) {ret : MemHdrs → MachineData → Prop}
    (hsv : ∀ r, calleeSaved r = true → reg m r = reg c.m0 r) (hret : ret s.hm m) :
    MemCallPost c.rt c.T c.σ0 c.ma c.hm0 c.x0 c.tb0 s.x (InRange c.out errBytes) eb ret c.m0 m :=
  BStep.post h.step (fun _ hp ↦ hp) ⟨hsv, fun _ h ↦ (h trivial).elim⟩ h.df h.kept h.held h.mask
    (fun b hb hbe ↦ by
      -- `TABLE`'s blocks are apart from the run's own, which are not empty.
      obtain ⟨-, x, hx, hbx⟩ := ProverX64V3Clmul.Execute.SegWalk.mem_tableNew hb
      have hap := (h.tmpTable b hbe).2 x hx b hbx
      have hpos := (h.tmpLive b hbe).2.1
      unfold Apart at hap
      omega) hret

end

public section

variable [Host] {c : SCtx} {s : St} {tmp : List Region}

/-- **The tail call of `free`** of a block of `spread`'s own, at the entry's RSP, the callee-saved
registers and the return address the entry's: `free` returns to the caller, the run's end. -/
theorem fin_tail (hP : c.Pre) (hfree : FreeSpec c.rt c.S) {st : MachineState}
    (h : SInv c s tmp st.data) (hpc : st.pc = Kraken.label! "free")
    (hrsp : rspOf st.data = rspOf c.m0) (hsv : ∀ r, calleeSaved r = true → reg st.data r = reg c.m0 r)
    (hsaved : Saved0 c st.data.dmem) {n : Nat} (hb : (reg st.data .rdi, n) ∈ tmp)
    {ret : MemHdrs → MachineData → Prop}
    (hret : ∀ m', (∀ q, InRange c.out errBytes q → m'.dmem.get? q = st.data.dmem.get? q) →
      ret s.hm m') :
    Eventually (step1 Host.exe) (Fin c s.x (tmp.erase (reg st.data .rdi, n)) ret) st := by
  have hT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  have hsub := hP.within (m := st.data) (by rw [hrsp]; omega) (by rw [hrsp])
  have hpre := h.rtPre hP (by rw [hrsp]; omega) (by rw [hrsp]) hsub.1
  obtain ⟨hbl, -, -⟩ := h.tmpLive _ hb
  refine free_call_off hfree hpc hpre (by call_rule h.df) hbl
    (fun i hi hs ↦ src_not_stack (hsub.1 _ hs) (h.src hP (List.mem_append_right _ hb) (inRange_of_lt _ hi)))
    fun st' σ' hpc' hrsp' hsv' hdf' hF hl _ ↦ ?_
  have h' := h.free hP hsub.1 hsub.2 hb ⟨⟨hsv', hF.1⟩, hF.2⟩ hl hdf'
  refine .done _ ⟨hpc'.trans (retOf_entry hrsp hsaved), by rw [hrsp', hrsp], h'.post
    (fun r hr ↦ (hsv' r hr).trans (hsv r hr)) (hret _ fun q hq ↦ ?_)⟩
  refine h.call_own hP hF hsub.2 (.inr hq) fun hqb ↦ ?_
  have hpos : 0 < n := (h.tmpLive _ hb).2.1
  have hap := h.apart hP (List.mem_append_right _ hb) hpos (by decide) hP.out_ext
  exact not_inRange_of_apart' hP.2.1.2.1 (h.off_held hP (List.mem_append_right _ hb)).2.1 hap hq hqb

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
