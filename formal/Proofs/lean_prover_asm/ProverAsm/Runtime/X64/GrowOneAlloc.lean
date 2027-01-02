module

public import ProverAsm.Runtime.X64.FinishGrowAlloc
public import ProverAsm.Runtime.X64.GrowOne
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `RawVec<T>::grow_one` in a claim, every copy

`GrowOne` proves each copy of `grow_one` as one call of the machine. Here it is a function that a claim calls while other claims run (`AllocFn`):
its walks read and write only its stack and the `RawVecInner`'s 16 bytes at RDI (`W`), and its `finish_grow` is called in the same form. The cuts and
the two walks that a copy checks are `GrowOne`'s.

- `GrowIn`: the entry. The claim gives the old block `cs`, none for the capacity 0.
- `GrowOut`: the return, with the new block in place of the old one. On an error the run is at `handle_error`, a stop.
- `grow_one_alloc_gen`: the contract from a copy's two walks and its `finish_grow`'s contract in any shape `PF` that the state at the call meets;
  `grow_one_alloc_fit`: for the copies that pass the alignment in R8 and the size in R9; `grow_one_alloc`: the same for a stop set with all of `handle_error`.
  For a new size in bounds the stop has an alignment in RDI, not `0`: it is no capacity overflow.
-/

namespace ProverAsm.Runtime.X64.GrowOne

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Runtime.X64.Reserve (frameR cut_regionsR bytesAt_prefix apart_of wordAt_at g0R)
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

set_option Elab.async false

@[expose] public section

/-- **`grow_one`'s entry**, for elements of `size` bytes: the 16 bytes at RDI are `W`'s, off the stack, and hold the capacity and the pointer `h`; its block
is `cs`, off the function's own bytes. -/
structure GrowIn [Host] (size S : Nat) (h : VecHdr) (R W : BitVec 64 → Prop) (cs : List (BitVec 64 × Nat)) (m : MachineData) :
    Prop where
  df : CallRule m
  stack : StackOk m S
  got : GrowGot S m
  raw : RawVecAt m.dmem (reg m .rdi) h
  noWrap : NoWrap (reg m .rdi) 16
  cell : ∀ q, InRange (reg m .rdi) 16 q → W q ∧ ¬ scratchRet m S q
  small : size * h.cap.toNat < 2 ^ 63
  blocks : cs = h.block size
  off : ∀ q, InWords cs q → ¬ AllocRd S R W m [] q

/-- **`grow_one`'s return**: twice the old capacity, at least 4, in the block `cs'`, aligned to `align`, which starts with the old block's bytes. -/
def GrowOut (size align : Nat) (h : VecHdr) (m : MachineData) (cs' : List (BitVec 64 × Nat)) (m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ h' : VecHdr, RawVecAt m'.dmem (reg m .rdi) h' ∧ h'.cap.toNat = max (2 * h.cap.toNat) 4 ∧
    size * h'.cap.toNat < 2 ^ 63 ∧ h'.ptr.toNat % align = 0 ∧ cs' = h'.block size ∧ BlocksMapped m'.dmem cs' ∧
    BytesAt m'.dmem h'.ptr (NativeRustcX64.bytesOf m.dmem h.ptr (size * h.cap.toNat))

/-- After `finish_grow`: the new capacity (ghost 20); the tag (ghost 21) is `1`, the error's first word (ghost 22) not `0` for a size
in bounds, or `0` and the pointer (ghost 22) the new block. -/
def PostA [Host] (size al S : Nat) (R W : BitVec 64 → Prop) (h : VecHdr) (m0 : MachineData) (cs' : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = max (2 * h.cap.toNat) 4 ∧
    ((g 21 = 1#64 ∧ (size * max (2 * h.cap.toNat) 4 + al ≤ 2 ^ 63 → g 22 ≠ 0 ∧ Host.refuses)) ∨ (g 21 = 0#64 ∧ size * (g 20).toNat < 2 ^ 63 ∧ (g 22).toNat % 8 = 0 ∧
      BlocksMapped d.dmem [(g 22, size * (g 20).toNat)] ∧ (∀ q, InWords [(g 22, size * (g 20).toNat)] q → ¬ AllocRd S R W m0 [] q) ∧
      BytesAt d.dmem (g 22) (NativeRustcX64.bytesOf m0.dmem h.ptr (size * h.cap.toNat)) ∧ cs' = [(g 22, size * (g 20).toNat)]))

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf size align : Nat} {R W : BitVec 64 → Prop} {cs : List (BitVec 64 × Nat)} {h : VecHdr}
  {m0 : MachineData} {tb : BitVec 64} {stop : MachineState → Prop} {code : List Directive} {jt : List (Nat × Nat)} {fgL : Label}
  {a8 : Nat} {r9 : Option Nat} {n : Nat}

/-- **The cuts' regions are the function's own.** -/
theorem GrowIn.own (I : GrowIn size S h R W cs m0) (hS : 48 ≤ S) : OwnRs S 48 R W m0 (frameR m0) [] := by
  have hst := I.stack
  have h48 := frame_nat hst hS
  have h0 := hst.1
  have h1 := hst.2.1
  have low : ∀ q, LowStack S 48 m0 q → scratchRet m0 S q := fun q hq ↦ by
    have := (lowStack_nat hst hS).mp hq
    exact (scratchRet_nat hst).mpr (by omega)
  have frame : ∀ i < 56, scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i) ∧
      ¬ LowStack S 48 m0 (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have e : (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 48 + i := by
      rw [toNat_add_ofNat _ _ (by omega), h48]
    rw [scratchRet_nat hst, lowStack_nat hst hS, e]
    omega
  have cell : ∀ i < 16, _ := fun i hi ↦ I.cell _ (inRange_base_add (b := reg m0 .rdi) hi)
  have mapped : ∀ i < 16, (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    by_cases hi8 : i < 8
    · exact I.raw.1.1 i hi8
    · have := I.raw.2.1 (i - 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
  have each : ∀ {Q : Nat → BitVec 64 → Nat → Prop}, Q 0 (rspOf m0 - BitVec.ofNat 64 48) 56 → Q 1 (reg m0 .rdi) 16 →
      ∀ (r : Nat) (b : BitVec 64) (n : Nat), (frameR m0)[r]? = some (b, n) → Q r b n := by
    intro Q q0 q1 r b n hb
    rcases r with _ | _ | r <;> simp only [frameR, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> assumption
  have ap : Apart (rspOf m0 - BitVec.ofNat 64 48) 56 (reg m0 .rdi) 16 :=
    apart_of (P := scratchRet m0 S) (Q := fun q ↦ ¬ scratchRet m0 S q) (by decide) (by decide) (fun i hi ↦ (frame i hi).1) (fun i hi ↦ (cell i hi).2) fun _ h h' ↦ h' h
  exact ⟨each (Q := fun _ b n ↦ NoWrap b n) (by unfold NoWrap; omega) I.noWrap,
    each (Q := fun _ b n ↦ ∀ i < n, _) (fun i hi ↦ ⟨.inr (.inr (.inl (frame i hi).1)), (frame i hi).2, stack_mapped hst (frame i hi).1⟩)
      fun i hi ↦ ⟨.inr (.inl (cell i hi).1), fun hq ↦ (cell i hi).2 (low _ hq), mapped i hi⟩,
    each (Q := fun r b n ↦ r ∉ [] → ∀ i < n, _) (fun _ i hi ↦ .inr (frame i hi).1) fun _ i hi ↦ .inl (cell i hi).1,
    fun r r' b b' n n' _ hne hb hb' ↦ each (Q := fun r b n ↦ r ≠ r' → Apart b n b' n')
      (each (Q := fun r' b' n' ↦ 0 ≠ r' → Apart _ 56 b' n') (fun h ↦ absurd rfl h) (fun _ ↦ ap) r' b' n' hb')
      (each (Q := fun r' b' n' ↦ 1 ≠ r' → Apart _ 16 b' n') (fun _ ↦ Or.symm ap) (fun h ↦ absurd rfl h) r' b' n' hb') r b n hb hne⟩

omit [Host] in
/-- The sizes of the regions. -/
theorem frameR_sizes : (frameR m0).map (·.2) = [56, 16] := rfl

/-- **The call of `finish_grow`**: from its entry, `finish_grow`'s walk is a part of the claim's, and the walk goes on from the cut `post`. -/
theorem call_go {al j : Nat} {PF : (BitVec 64 → Prop) → (BitVec 64 → Prop) → List (BitVec 64 × Nat) → MachineData → Prop}
    {End : List (BitVec 64 × Nat) → MachineState → Prop} (I : GrowIn size S h R W cs m0) (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hal : 0 < al)
    (hfg : AllocFn rt Sf tb stop j (Kraken.label! fgL) PF fun m ↦ FgOut size al m)
    (hbr : ∀ R W cs m, FgBase size Sf R W cs m → 8 ≤ nbOf size m → reg m .r8 = BitVec.ofNat 64 a8 →
      (∀ b, r9 = some b → reg m .r9 = BitVec.ofNat 64 b) → PF R W cs m)
    (hA : At2 k m0 48 (AllocOut S R W m0 (LowStack S 48 m0)) NoH (entry n) (fun _ d ↦ d.df = false) (g0R m0) ⟨m0, Host.addrOf k⟩
      (allocRel S R W m0))
    {st1 : MachineState} (hm : Match ((entry n).envAt k (g0R m0) m0) (callLeaf fgL a8 r9 n).S st1.data)
    (hpc : Stop.Ok ((entry n).envAt k (g0R m0) m0) k st1 (.call fgL n))
    (cont : ∀ g' st2 cs', At2 k m0 48 (AllocOut S R W m0 (LowStack S 48 m0)) NoH (post n) (PostA size al S R W h m0 cs') g' st2
      (allocRel S R W m0) → AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End 0 cs' st2) :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End j cs st1 := by
  have hst := I.stack
  have hO := I.own (by omega)
  have h48 := frame_nat (F := 48) hst (by omega)
  have h0 := hst.1
  have h1 := hst.2.1
  have hreg : ((entry n).envAt k (g0R m0) m0).regions = frameR m0 := cut_regionsR (c := entry n) rfl hA.fixed
  obtain ⟨hsp, hrdi, hrsi, hrdx, hrcx, hncap, hr8, hr9⟩ := callLeaf_regs hreg hm I.raw
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < size)) I.small)
  have hsf : SameOutside m0.dmem st1.data.dmem (scratchRet m0 S) := (hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) rfl).mono fun q hq ↦
    (scratchRet_nat hst).mpr (by have := Reserve.inLim_frame (m0 := m0) (by omega) hreg hq; omega)
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  -- the result, in the frame
  have hout : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 40 := by
    rw [hrdi, toNat_add_ofNat _ _ (by omega), h48]; omega
  have hnw : NoWrap (reg st1.data .rdi) 24 := by unfold NoWrap; omega
  have out : ∀ q, InRange (reg st1.data .rdi) 24 q → (rspOf m0).toNat - 40 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 16 := fun q hq ↦ by
    rw [inRange_nat hnw] at hq; omega
  have outS : ∀ q, InRange (reg st1.data .rdi) 24 q → scratchRet m0 S q := fun q hq ↦
    (scratchRet_nat hst).mpr (by have := out q hq; omega)
  have hstk : ∀ q, scratchRet st1.data Sf q → scratchRet m0 S q := fun q hq ↦ callee_ret hst hS hsp hq
  have hin : ProverAsm.Runtime.CallIn S R W m0 [] Sf (fun _ ↦ False) (InRange (reg st1.data .rdi) 24) st1.data :=
    ⟨fun _ hq ↦ hq.elim, fun q hq ↦ .inr (.inl (outS q hq)), hstk⟩
  have hoff : ∀ q, InWords cs q → st1.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦
    hsf q fun hw ↦ I.off q hq (.inr (.inr (.inl hw)))
  have hhdr : FinishGrow.hdr st1.data = h := by
    cases h; simp only [FinishGrow.hdr, hrsi, hrdx]
  have hnb : nbOf size st1.data = size * (ncapS.eval ((entry n).envAt k (g0R m0) m0)).toNat := by unfold nbOf; rw [hrcx]
  have h8 : 8 ≤ nbOf size st1.data := by
    rw [hnb, hncap]
    exact Nat.le_trans (by decide) (Nat.mul_le_mul hsz (Nat.le_max_right (2 * h.cap.toNat) 4))
  have hbase : FgBase size Sf (fun _ ↦ False) (InRange (reg st1.data .rdi) 24) cs st1.data := by
    refine ⟨(by call_rule hm.df.trans I.df.df), callee_stackOk hst hS hsp fun q hq ↦ hk1 q (stack_mapped hst hq), ?_, fun i hi ↦
      hk1 _ (stack_mapped hst (outS _ (inRange_base_add hi))), hnw, fun q hq ↦ ⟨hq, fun hs ↦ ?_, fun l hl hs ↦
        (I.got l hl).2.2 q hs (outS q hq)⟩, ?_, fun q hq hr ↦ I.off q hq (hin.rd_in (cs := []) hr)⟩
    · intro l hl
      obtain ⟨g1, g2, g3⟩ := I.got l hl
      refine ⟨LocalJob.wordAt_congr g1 fun i hi ↦ hsf _ fun hw ↦ ?_, g2, fun q hq hs ↦ g3 q hq (hstk q hs)⟩
      exact g3 _ (inRange_base_add hi) hw
    · have := ((callee_nat hst hS hsp).2.2.1 q).mp hs
      have := out q hq
      omega
    · unfold FinishGrow.old; rw [hhdr]; exact I.blocks
  have hgo := hfg.call (rest := []) (k₂ := 0) (End := End) hpc.1 (hbr _ _ _ _ hbase h8 hr8 hr9) hin I.off
    (S := S) (R := R) (W := W) (m := m0) fun cs' st2 hpc2 hsp2 hsv hq hf ↦ ?_
  · rwa [List.append_nil, Nat.zero_add] at hgo
  rw [List.append_nil]
  have hb0 : ((entry n).envAt k (g0R m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by rw [hreg]; rfl
  have hbase0 : ((entry n).envAt k (g0R m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 := Env.base_eq hb0
  have hg21 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] ((entry n).envAt k (g0R m0) m0) st2.data 21 =
      word st2.data.dmem (reg st1.data .rdi) := by
    show word _ (((entry n).envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 8) = _
    rw [hbase0, hrdi]
  have hg22 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] ((entry n).envAt k (g0R m0) m0) st2.data 22 =
      word st2.data.dmem (reg st1.data .rdi + 8#64) := by
    show word _ (((entry n).envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 16) = _
    rw [hbase0, hrdi, addr_add]
  refine cont (gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] ((entry n).envAt k (g0R m0) m0) st2.data) st2 cs'
    (At2.call_result (Qc := fun _ d ↦ d = st2.data) (Rc := AllocOut S R W m0 (LowStack S 48 m0)) (i := n) (p := 2) (lim := [(0, 0, 48)])
      (clim := [(0, 0, 32)]) (cp := []) hA hm rfl rfl (hpc2.trans hpc.2) hsp2 rfl fun st3 h3 ↦ ?_)
  rw [h3]
  refine ⟨hf.callEff hsv (fun q hq ↦ ?_) fun r b n hr i hi ↦ ?_, fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl 2),
    fun q hq ↦ absurd hq List.not_mem_nil, fun q hq ↦ absurd hq List.not_mem_nil,
    fun a hh ↦ .inl (covered_all (ex := exOf [] [(0, 8, 21), (0, 16, 22)]) (gC_gok _ _ _ _ _) rfl (hh.elim id False.elim)), ?_⟩
  · -- the callee's bytes: the result and the call's return address in the frame, the rest below it
    have hb : (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 16 := by
      rcases hq with hq | hq
      · have := out q hq; omega
      · have := ((callee_nat hst hS hsp).2.2.1 q).mp hq; omega
    by_cases hl : q.toNat < (rspOf m0).toNat - 48
    · exact .inr ((lowStack_nat hst (by omega)).mpr (by omega))
    · exact .inl ⟨(0, 0, 32), List.mem_singleton_self _, _, 56, hb0, by simp only; omega, by simp only; omega⟩
  · have := hO.own r b n (hreg ▸ hr) i hi
    exact ⟨this.1, this.2.1⟩
  · -- `PostA`
    obtain ⟨hdf, hres⟩ := hq
    refine ⟨hdf, hncap, ?_⟩
    rw [hg21, hg22]
    show _ ∨ (_ ∧ size * (ncapS.eval ((entry n).envAt k (g0R m0) m0)).toNat < _ ∧ _)
    rw [show gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] ((entry n).envAt k (g0R m0) m0) st2.data 20 =
      ncapS.eval ((entry n).envAt k (g0R m0) m0) from rfl, ← hnb]
    rcases hres with ⟨hw, -, hz⟩ | ⟨hw, hle, hma, hbl, hby, rfl⟩
    · exact .inl ⟨hw, fun hf ↦ hz (by rw [hnb, hncap]; exact hf)⟩
    refine .inr ⟨hw, by omega, hma 3 (by decide) h8, hbl, hf.off, ?_, rfl⟩
    refine bytesAt_prefix (K := min (size * h.cap.toNat) (nbOf size st1.data))
      (Nat.le_min.mpr ⟨Nat.le_refl _, by rw [hnb]; exact Nat.mul_le_mul_left _ (by omega)⟩) ?_
    rw [hrsi, hrdx, FinishGrow.bytesOf_congr (d := m0.dmem) fun i hi ↦ hoff _ ?_] at hby
    · exact hby
    · have hi' : i < size * h.cap.toNat := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hcap : h.cap ≠ 0 := fun h0 ↦ by rw [h0] at hi'; simp at hi'
      refine ⟨(h.ptr, size * h.cap.toNat), ?_, inRange_base_add hi'⟩
      rw [I.blocks, VecHdr.block, ite_eq_right hcap]
      exact List.mem_singleton_self _

/-- **After `finish_grow`**: its error stops at `handle_error`; else the `RawVecInner` takes the new capacity and block, and the function returns. -/
theorem post_go {al : Nat} (hp : NativeRustcX64.Placed code k) (hP : run code jt [] (post n).i (post n).S = some (postLeaves n))
    (I : GrowIn size S h R W cs m0) (hS : 48 ≤ S) (hdvd : align ∣ 8)
    (hstp : ∀ st : MachineState, st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" →
      (size * max (2 * h.cap.toNat) 4 + al ≤ 2 ^ 63 → reg st.data .rdi ≠ 0 ∧ Host.refuses) → stop st)
    {g : Nat → BitVec 64} {st : MachineState} {cs' : List (BitVec 64 × Nat)}
    (hA : At2 k m0 48 (AllocOut S R W m0 (LowStack S 48 m0)) NoH (post n) (PostA size al S R W h m0 cs') g st (allocRel S R W m0)) :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop (fun cs' st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ GrowOut size align h m0 cs' st.data) 0 cs' st := by
  have hO := I.own hS
  have hreg : (post n).regions g = frameR m0 := cut_regionsR (c := (post n)) rfl hA.fixed
  have hb1 : ((post n).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 16) := by
    show ((post n).regions g)[1]? = _
    rw [hreg]; rfl
  rw [AllocGo]
  refine At2.walkR allocRun hp hA (hO.cutIn hreg rfl _) (cuts := []) (jt := jt) hP ⟨rfl, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    refine .done _ (.inl (hstp _ hpc.1 fun hf ↦ ?_))
    rw [show reg st'.data .rdi = _ from hm.regs .rdi (.var 22) rfl]
    refine (hA.p.2.2.resolve_right fun h0 ↦ ?_).2 hf
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval ((post n).envAt k g st.data) = true := hc.1
    have hv : ((post n).envAt k g st.data).vars 21 = 0#64 := h0.1
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hdf, hn, htag⟩ := hA.p
  have h21 : g 21 ≠ 1#64 := fun h1 ↦ by
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval ((post n).envAt k g st.data) = false := hc.1
    have hv : ((post n).envAt k g st.data).vars 21 = 1#64 := h1
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  obtain ⟨-, hb, hal, hbl, hoff, hby, rfl⟩ := htag.resolve_left fun h1 ↦ h21 h1.1
  obtain ⟨⟨h1, h2, h3⟩, hso, hr⟩ := alloc_exit hO hA hreg hm hpc (lim := [(1, 0, 16)]) rfl frameR_sizes (by decide)
  have hw0 := wordAt_at hm hb1 (off := 0) (v := .var 20) (by decide) (by decide +kernel)
  have hw8 := wordAt_at hm hb1 (off := 8) (v := .var 22) (by decide) (by decide +kernel)
  rw [BitVec.add_zero] at hw0
  have h20 : g 20 ≠ 0 := fun h0 ↦ by rw [h0] at hn; simp at hn; omega
  refine .done _ (.inr ⟨hr _, h1, h2, h3, hm.df.trans hdf, ⟨g 20, g 22⟩, ⟨hw0, hw8⟩, hn, hb,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hal)), ?_, hbl.kept (hm.kept_ro hA.wf),
    bytesAt_keep (n := size * (g 20).toNat) hby ?_ fun q hq ↦ hso q fun hw ↦
      hoff q ⟨_, List.mem_singleton_self _, hq⟩ (.inr (hw.imp_right .inl))⟩)
  · rw [VecHdr.block, ite_eq_right h20]
  · rw [NativeRustcX64.bytesOf, List.length_map, List.length_range]
    exact Nat.mul_le_mul_left _ (by omega)

/-- **Every copy of `RawVec<T>::grow_one` in a claim**, for elements of `size ≥ 2` bytes aligned to a divisor of `8`: given its two walks (`hE`, `hP`), and
its `finish_grow`'s contract with 48 bytes less of stack, in any shape `PF` that the state at the call meets (`hbr`); with as many segment ends. -/
theorem grow_one_alloc_gen {sym : Label} {al j : Nat} (h : VecHdr)
    {PF : (BitVec 64 → Prop) → (BitVec 64 → Prop) → List (BitVec 64 × Nat) → MachineData → Prop} (hp : NativeRustcX64.Placed code k)
    (hsym : code[0]? = some (.label sym)) (hE : run code jt [] (entry n).i (entry n).S = some [callLeaf fgL a8 r9 n])
    (hP : run code jt [] (post n).i (post n).S = some (postLeaves n))
    (hfg : AllocFn rt Sf tb stop j (Kraken.label! fgL) PF fun m ↦ FgOut size al m)
    (hbr : ∀ R W cs m, FgBase size Sf R W cs m → 8 ≤ nbOf size m → reg m .r8 = BitVec.ofNat 64 a8 →
      (∀ b, r9 = some b → reg m .r9 = BitVec.ofNat 64 b) → PF R W cs m)
    (hstp : ∀ st : MachineState, st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" →
      (size * max (2 * h.cap.toNat) 4 + al ≤ 2 ^ 63 → reg st.data .rdi ≠ 0 ∧ Host.refuses) → stop st)
    (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hdvd : align ∣ 8) (hal : 0 < al) :
    AllocFn rt S tb stop j (Kraken.label! sym) (GrowIn size S h) (GrowOut size align h) := by
  intro R W cs m0 I
  rw [show Kraken.label! sym = Host.addrOf k from hp.label (j := 0) hsym]
  have hO := I.own (by omega)
  have hreg : ((entry n).envAt k (g0R m0) m0).regions = frameR m0 := entry_regionsR (ret := n)
  have hA : At2 k m0 48 (AllocOut S R W m0 (LowStack S 48 m0)) NoH (entry n) (fun _ d ↦ d.df = false) (g0R m0) ⟨m0, Host.addrOf k⟩
      (allocRel S R W m0) :=
    (At2.entry2 (rest := [(5, 16)]) (labs := []) (lw := []) (ret := n) (ro := []) (hO.wf hreg rfl rfl) (fun w hw ↦ by cases hw)
      (fun r b n' hr _ hi ↦ hO.out (r := r) (b := b) (n := n') (by rw [← hreg]; exact hr) hi) I.df.df).toRel
  refine .run (At2.walkR allocRun hp hA (hO.cutIn hreg rfl _) (cuts := []) (jt := jt) hE ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    .done _ (.inr ⟨(hO.ran hreg hA.wf frameR_sizes hm (L := [(0, 0, 48)]) rfl (by decide)).2 cs, ?_⟩), trivial⟩)
  exact call_go I hS hsz hal hfg hbr hA hm hpc fun _ _ _ hA' ↦ post_go hp hP I (by omega) hdvd hstp hA'

/-- **A copy that passes the alignment in R8 and the size in R9**, given `finish_grow`'s contract (`FinishGrow.fg_alloc_relabel`). -/
theorem grow_one_alloc_fit {sym : Label} (h : VecHdr) (hp : NativeRustcX64.Placed code k) (hsym : code[0]? = some (.label sym))
    (hE : run code jt [] (entry n).i (entry n).S = some [callLeaf fgL align (some size) n])
    (hP : run code jt [] (post n).i (post n).S = some (postLeaves n))
    (hfg : AllocFn rt Sf tb stop 1 (Kraken.label! fgL) (FgIn size Sf) fun m ↦ FgOut size (reg m .r8).toNat m)
    (hstp : ∀ st : MachineState, st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" →
      (size * max (2 * h.cap.toNat) 4 + align ≤ 2 ^ 63 → reg st.data .rdi ≠ 0 ∧ Host.refuses) → stop st)
    (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hsz64 : size < 2 ^ 64) (hdvd : align ∣ 8) (h0 : 0 < align) :
    AllocFn rt S tb stop 1 (Kraken.label! sym) (GrowIn size S h) (GrowOut size align h) := by
  have ha8 : align ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  refine grow_one_alloc_gen h (al := align) (PF := fun R W cs m ↦ FgIn size Sf R W cs m ∧ (reg m .r8).toNat = align) hp hsym hE hP
    (hfg.mono (fun _ _ _ _ h ↦ h.1) fun _ _ _ m _ _ h hq ↦ h.2 ▸ hq) (fun R W cs m hb hn h8 h9 ↦ ?_) hstp hS hsz hdvd h0
  have hr8 : (reg m .r8).toNat = align := by rw [h8, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨⟨hb, ⟨by omega, by omega⟩, by rw [h9 size rfl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsz64, by omega⟩, hr8⟩

/-- `grow_one_alloc_fit`, for a stop set with all of `handle_error`. -/
theorem grow_one_alloc {sym : Label} (hp : NativeRustcX64.Placed code k) (hsym : code[0]? = some (.label sym))
    (hE : run code jt [] (entry n).i (entry n).S = some [callLeaf fgL align (some size) n])
    (hP : run code jt [] (post n).i (post n).S = some (postLeaves n))
    (hfg : AllocFn rt Sf tb stop 1 (Kraken.label! fgL) (FgIn size Sf) fun m ↦ FgOut size (reg m .r8).toNat m)
    (hstp : ∀ st : MachineState, st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" → stop st)
    (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hsz64 : size < 2 ^ 64) (hdvd : align ∣ 8) (h0 : 0 < align) (h : VecHdr) :
    AllocFn rt S tb stop 1 (Kraken.label! sym) (GrowIn size S h) (GrowOut size align h) :=
  grow_one_alloc_fit h hp hsym hE hP hfg (fun _ hpc _ ↦ hstp _ hpc) hS hsz hsz64 hdvd h0

end

end

#guard_axioms grow_one_alloc_gen
#guard_axioms grow_one_alloc_fit
#guard_axioms grow_one_alloc

end ProverAsm.Runtime.X64.GrowOne
