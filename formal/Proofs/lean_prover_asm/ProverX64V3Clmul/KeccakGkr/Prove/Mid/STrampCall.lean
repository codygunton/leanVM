module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampEdge

/-!
# `step_sums`' sums trampoline: a call into `out` (x86-64)

The trampoline's five calls (`memset` of `out`, `fold_group::<N>` for `N` in `8`, `16`, `32`,
`64`) write `out`, the frame's `1536` bytes from `144` (`climOut`), and their own stack below the
frame. `call_out` is the call rule for them all, through `At2.callS`: from a cut over the frame
whose facts hold (`PL`), with the callee's contract and precondition, its effect only on `out` and
its scratch stack (`S'` bytes below the frame, inside the claim's stack), the machine is at the
call's return cut with `PB` kept, the buffer's bytes as they were and the callee's post, or at a
stop entry.

- `CallW`: the bytes a call may write, the frame or the claim's stack; `callW_off`: none is the
  runtime's or the buffer's;
- `callee_below`: the callee's scratch stack is the claim's stack below the frame;
- `inLim_out`: `out`'s bytes are the range `climOut` of region `0`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (inLim_one writes_of_edgeOkF)

public section

variable [Host] {x : Cx}

namespace Cx

/-- The bytes a call may write: the frame, or the claim's stack. -/
def CallW (x : Cx) (p : BitVec 64) : Prop :=
  InRange x.fb (fsz + 8) p ∨ scratchRet x.m0 x.S p

variable (hx : x.Ok)
include hx

/-- **A byte a call may write** is off the runtime, was data memory, and is no byte of the
buffer. -/
theorem callW_off {p : BitVec 64} (hp : x.CallW p) :
    (¬ x.σ.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ x.T x.tbs x.off x.lines p) ∧ ¬ x.Buf p := by
  rcases hp with hp | hs
  · exact frame_off hx hp
  have hoff := hx.offRt p (.inr hs)
  refine ⟨⟨hoff.1, fun hu ↦ ?_, hoff⟩, fun hb ↦ hx.J p hs (.inr hb)⟩
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hs
  have hm := hx.st.2.2 j hj
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at hm
  cases hm

/-- **The callee's scratch stack** (`S'` bytes below the frame) is the claim's stack below the
frame. -/
theorem callee_below {S' : Nat} (hS' : S' + fsz ≤ x.S) {m : MachineData} (hrsp : rspOf m = x.fb)
    {p : BitVec 64} (hp : scratch m S' p) :
    InRange (rspOf x.m0 - BitVec.ofNat 64 x.S) (x.S - fsz) p := by
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hfb := fb_toNat hx
  unfold scratch InRange at *
  rw [hrsp] at hp
  simp only [fsz] at *
  bv_omega

/-- A byte of the frame is none of the callee's scratch stack. -/
theorem frame_not_callee {S' : Nat} (hS' : S' + fsz ≤ x.S) {m : MachineData}
    (hrsp : rspOf m = x.fb) {i : Nat} (hi : i < fsz + 8) :
    ¬ scratch m S' (x.fb + BitVec.ofNat 64 i) := fun hp ↦ by
  have h := callee_below hx hS' hrsp hp
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hfi := fb_add_toNat hx hi
  unfold InRange at h
  simp only [fsz] at *
  bv_omega

/-- **The callee's stack**: `S'` bytes below the frame's base and the return address are data
memory that kept the entry's. -/
theorem stack_callee {S' : Nat} (hS' : S' + fsz ≤ x.S) {d : MachineData} (hrsp : rspOf d = x.fb)
    (hk : Kept x.m0.dmem d.dmem) : StackOk d S' := by
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hfb := fb_toNat hx
  refine ⟨by rw [hrsp]; simp only [fsz] at *; omega, by rw [hrsp]; simp only [fsz] at *; omega,
    fun i hi ↦ hk _ ?_⟩
  have e : rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 i =
      rspOf x.m0 - BitVec.ofNat 64 x.S + BitVec.ofNat 64 (x.S - fsz - S' + i) := by
    rw [hrsp]; simp only [fsz] at *; bv_omega
  rw [e]
  exact hx.st.2.2 _ (by simp only [fsz] at *; omega)

/-- The frame is data memory wherever the entry's is kept. -/
theorem frame_mapped {d : DataMem} (hk : Kept x.m0.dmem d) : Mapped d x.fb (fsz + 8) :=
  fun i hi ↦ hk _ ((regsB_ok hx).1.1 i hi)

omit [Host] hx in
/-- `out`'s bytes are the range `climOut` of region `0`. -/
theorem inLim_out {env : Env} (h0 : env.regions[0]? = some (x.fb, fsz + 8))
    (hnw : x.fb.toNat + (fsz + 8) ≤ 2 ^ 64) {p : BitVec 64}
    (hp : InRange (x.fb + BitVec.ofNat 64 144) 1536 p) : InLim env climOut p := by
  refine ⟨(0, 144, 1680), List.mem_singleton_self _, x.fb, fsz + 8, h0, ?_⟩
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  show x.fb.toNat + 144 ≤ _ ∧ _ < x.fb.toNat + 1680
  rw [add_add, toNat_add_ofNat _ _ (by simp only [fsz] at *; omega)]
  omega

end Cx

/-! ## The call rule -/

variable {k : Nat}

namespace Cx

variable (hx : x.Ok)
include hx

omit hx in
/-- **RSP at a leaf** whose RSP is region `0`'s base: the frame's base. -/
theorem rsp_leaf {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {S0 : SState} {d : MachineData}
    (hA : At2 k x.m0 fsz x.Out x.BufH A P g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S0 d) (hrsp : S0.reg .rsp = some (.ptr 0 0)) :
    rspOf d = x.fb := by
  have h0 := region0 (k := k) hA0 hA.fixed (d := st.data)
  show d.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq h0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit hx in
/-- A frame pointer at a leaf: region `0`'s base plus `o`. -/
theorem ptr_leaf {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {S0 : SState} {d : MachineData}
    (hA : At2 k x.m0 fsz x.Out x.BufH A P g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S0 d) {r : Reg64} {o : Nat}
    (h : S0.reg r = some (.ptr 0 o)) : d.regs.get64 r = x.fb + BitVec.ofNat 64 o := by
  have h0 := region0 (k := k) hA0 hA.fixed (d := st.data)
  rw [hm.regs r _ h]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
  rw [Env.base_eq h0, BitVec.ofInt_natCast]

/-- **A call into `out`**: from a cut `A` over the frame (its facts `PL x L`), a call leaf to `l`
(back at `B`, under `σ`, its words checked by `callOk2` with the callee's ranges `climOut`), the
callee's contract `Pc`/`Qc` (or a stop), whose return changes memory only in `out` and on its
`S'` bytes of stack below the frame and keeps the callee-saved registers and data memory; the
regions of `A` but the frame off the claim's stack. Then the machine is at `B`, its facts `LB`
given the buffer's bytes as they were and the callee's post, or at a stop entry. -/
theorem call_out {A B : Cut2} {L LB : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S0 : SState} {σ : List (Nat × Sym)}
    {l : Label} {i : Nat} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    {S' : Nat} {Stp : MachineState → Prop}
    (hA : At2 k x.m0 fsz x.Out x.BufH A (PL x L) g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S0 st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    (hPc : Pc st1.data) (hi : B.i = i)
    (hok : callOk2 σ [] [] A B 11 S0 limF climOut [] = true)
    (hcov : (A.dirty ++ limF ++ climOut).all (covered σ [] A B) = true)
    (hrsp : S0.reg .rsp = some (.ptr 0 0))
    (hσ : σ.all (fun q ↦ decide (40 ≤ q.1)) = true)
    (hBrs : B.rs.length ≤ 11) (hBal : B.aliases = []) (hbd : B.bounds = [])
    (hS' : S' + fsz ≤ x.S)
    (hreg : ∀ r b n, (A.envAt k g st.data).regions[r]? = some (b, n) → r ≠ 0 →
      ∀ j < n, ¬ scratchRet x.m0 x.S (b + BitVec.ofNat 64 j))
    (hQ : ∀ m', Qc st1.data m' → SameOutside st1.data.dmem m'.dmem
      (fun p ↦ InRange (x.fb + BitVec.ofNat 64 144) 1536 p ∨ scratch st1.data S' p) ∧
      Saved st1.data m' ∧ m'.df = false)
    (hL : ∀ st2 : MachineState, Qc st1.data st2.data →
      (∀ p, x.Buf p → st2.data.dmem.get? p = st.data.dmem.get? p) →
      LB (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k x.m0 fsz x.Out x.BufH B (PL x LB) (gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨
        Stp st2) st1 := by
  obtain ⟨⟨hv, hdf, hrt⟩, -⟩ := hA.p
  have h0 := region0 (k := k) hA0 hA.fixed (d := st.data)
  have hnw : x.fb.toNat + (fsz + 8) ≤ 2 ^ 64 := (regsB_ok hx).1.2
  have hrsp1 : rspOf st1.data = x.fb := rsp_leaf hA hA0 hm hrsp
  -- The leaf's writes: the frame.
  have hwr : writesWithin S0 limF = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hs1 := hm.sameOutside_within hA.wf hwr
  have hk1 := hm.kept_ro hA.wf
  have hlimF : ∀ p, InLim (A.envAt k g st.data) limF p → InRange x.fb (fsz + 8) p := fun p h ↦
    inLim_one h0 (fun q hq ↦ by
      simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) h
  have hcal : ∀ p, scratch st1.data S' p → scratchRet x.m0 x.S p := fun p h ↦
    below_scratch (callee_below hx hS' hrsp1 h)
  have hout : ∀ p, InRange (x.fb + BitVec.ofNat 64 144) 1536 p → InRange x.fb (fsz + 8) p :=
    fun p h ↦ by
      obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange h
      rw [add_add]
      exact inRange_of_lt _ (by simp only [fsz]; omega)
  refine At2.callS (Stp := Stp) (Rc := scratch st1.data S') hA hm hpc hspec hPc hi hok fun st2 hq ↦ ?_
  obtain ⟨hs2, hsv2, hdf2⟩ := hQ _ hq
  -- Memory from the cut to the return: changed only where a call may write.
  have hs : SameOutside st.data.dmem st2.data.dmem x.CallW := fun p hp ↦
    (hs2 p fun h ↦ hp (h.elim (fun h ↦ .inl (hout p h)) fun h ↦ .inr (hcal p h))).trans
      (hs1 p fun h ↦ hp (.inl (hlimF p h)))
  have hk : Kept st.data.dmem st2.data.dmem := hk1.trans hsv2.2
  have hg : gC σ [] [] (A.envAt k g st.data) st2.data = gOf σ (A.envAt k g st.data) := rfl
  refine ⟨⟨hs2.mono fun p h ↦ h.elim (fun h ↦ .inl (inLim_out h0 hnw h)) (fun h ↦ .inr (.inl h)),
      fun p h ↦ .inl (.inr (callee_below hx hS' hrsp1 h)), fun r b n hb j hj hsc ↦ ?_,
      hsv2.2, hsv2.1⟩,
    fun c hc ↦ (by cases hc), fresh2_none hBrs, fun q hq ↦ (by rw [hBal] at hq; cases hq),
    fun q hq ↦ (by rw [hbd] at hq; cases hq),
    fun a h ↦ (covered_cov (gC_gok σ [] [] _ st2.data) hcov (H' := x.Buf) (fun a h ↦ h) a h).elim
      .inl fun h ↦ .inr (.inl h),
    ⟨⟨?_, hdf2, rtHole_frame hrt hk hs
      (fun p h ↦ (callW_off hx h).1) fun p h ↦ h.elim
        (fun h ↦ isSome_of_mapped (fun i hi ↦ hA.kept _ ((regsB_ok hx).1.1 i hi)) h)
        fun h ↦ hA.kept _ (isSome_of_mapped hx.st.2.2 h)⟩,
      hL st2 hq fun p hp ↦ hs p fun h ↦ (callW_off hx h).2 hp⟩⟩
  · -- No region of `A` is the callee's stack.
    by_cases hr : r = 0
    · subst hr
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact frame_not_callee hx hS' hrsp1 hj hsc
    · exact hreg r b n hb hr j hj (hcal _ hsc)
  · rw [hg]; exact vG_gOf hσ hv

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
