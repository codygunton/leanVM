module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkLook

/-!
# `Mem::spread` (x86-64): the call of `Mem::conflict`

`conf_step`: from the call of `Mem::conflict(frame + 200, self, p, v)` (`ConfAt`), `p < used`,
`MemConflictSpecOf B` (its arguments `SInv.errArgs`; its `TABLE` kept by the `Once` word), the run's
invariant with the error's block `eb` (`SInv.callPost`): back at `196` (`AtConf`) with the error
(`NewErrAt`) at the frame's `200`.

`ErrSt`: what the error's path keeps: the invariant with the stack's, the moved `Vec`'s and the
error's blocks; the body's registers; `out`, the stack, the pushes and the moved `Vec` in the
frame; the error's block none of the `Mem`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open NativeRustcX64.Sym (addr_add)
open ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt errBytes NewErrAt u32Arg)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **What the error's path keeps**: see the module's doc. -/
structure ErrSt [Kraken.Labels] (c : SCtx) (s : St) (th : VecHdr) (todo : List Nat) (mh : VecHdr)
    (eb : List Region) (m : MachineData) : Prop where
  inv : SInv c s (th.block 4 ++ mh.block 4 ++ eb) m
  regs : BodyRegs c m
  out : WordAt m.dmem (c.F + 56#64) 8 c.out.toNat
  stack : TodoAt c th todo m.dmem
  saved : Saved0 c m.dmem
  cap : WordAt m.dmem (c.F + 8#64) 8 mh.cap.toNat
  ptr : WordAt m.dmem (c.F + 24#64) 8 mh.ptr.toNat
  ebM : ∀ b ∈ eb, b ∉ s.hm.blocks s.x

/-- **Back from `Mem::conflict`** (`196`): the error's path, the error at the frame's `200`. -/
def AtConf [Host] (c : SCtx) (k : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 196) ∧ ∃ s th todo mh eb f pc, ErrSt c s th todo mh eb st.data ∧
    NewErrAt st.data.dmem (c.F + 200#64) f pc eb ∧
    WordAt c.m0.dmem (c.ma + 764#64) 4 pc ∧ ∀ i < 4, f i = some 0

end

public section

variable [Host] {c : SCtx} {k : Nat}

/-- **The call of `Mem::conflict`**: back at `196` with the error at the frame's `200`, or a
stop. -/
theorem conf_step {B : DataMem → BitVec 64 → Prop} (hB : Framed B) (hP : c.Pre) (hconf : MemConflictSpecOf B c.rt c.S) {x : Mem GPow} {todo : List Nat}
    {p : Nat} {ps0 : List Nat} {st : MachineState} (h : ConfAt c k x todo p ps0 st)
    (hlt : p < x.used) :
    Eventually (step1 Host.exe) (fun st' ↦ AtConf c k st' ∨ ProverX64V3Clmul.Runtime.FailStop (¬ ProgramIs B c.m0.dmem c.ma) st') st := by
  obtain ⟨hpc, hret, s, th, mh, ps, i, m0, rfl, hrest, E, h14, I, hrsp, hr12, hr15, hA, hT, hrdi,
    hrsi, hrdx, hrcx, hkr⟩ := h
  have hF0 := hP.F_toNat
  have hTT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  have hFnw : c.F.toNat + 360 ≤ 2 ^ 64 := hP.base.frameNw
  have hp32 : p < 2 ^ 32 := by
    obtain ⟨hi, hpi, -⟩ := drop_cons hrest
    have hw := E.words i hi
    rw [hpi] at hw
    have := ProverX64V3Clmul.Execute.WalkMem.E1.wordAt_lt hw
    simpa using this
  have hu32 : u32Arg st.data .rdx = p := by
    unfold u32Arg
    rw [hrdx, BitVec.toNat_setWidth, trunc32_toNat, toNat_ofNat_of_lt (by omega)]
    omega
  have hpre : MemCallPre c.rt c.S s.σ (reg st.data .rsi) s.hm s.x s.tb st.data ∧
      ErrArgs s.σ c.S (reg st.data .rsi) s.hm s.x s.tb c.v st.data ∧ u32Arg st.data .rdx < s.x.used := by
    rw [hrsi]
    exact ⟨I.memCallPre hP hrsp, I.errArgs hP hrsp hrdi hrcx, by rw [hu32]; exact hlt⟩
  -- `TABLE`'s `Once` word, before the call.
  have hOnce : ∀ σ' (m' : MachineData) tb', DlogTableAt σ' m'.dmem tb' → TableStep s.tb tb' →
      (∀ w, WordAt st.data.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w →
        WordAt m'.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w) → tb' = s.tb := by
    intro σ' m' tb' ht hts hw
    have ht0 := I.held.table
    cases hs : s.tb with
    | some g => exact (hts (by rw [hs]; rfl)).trans hs
    | none =>
      rw [hs] at ht0
      cases tb' with
      | none => rfl
      | some g' =>
        exfalso
        have h3 := hw 3 ht0.2.2.2.2
        have h0 := ht.2.2.2.2.1
        have := wordAt_eq h3 h0
        omega
  have hst : st = { data := st.data, pc := Kraken.label! memConflictLabel } := by rw [← hpc]
  rw [hst]
  refine Eventually.bind (hconf s.σ s.hm s.x s.tb c.v st.data hpre) fun st2 h2 ↦
    h2.elim (fun ⟨hpc2, hrsp2, eb, hpost⟩ ↦ ?_) fun hs ↦ .done _ (.inr (hs.imp fun h0 hb ↦ h0 (by rw [hrsi]; exact I.programIs hB hP hb)))
  rw [hrsi, hrdi] at hpost
  have hWc : ∀ q, InRange (c.F + 200#64) errBytes q → scratch c.m0 c.T q := fun q hq ↦
    hP.frame_scratch (o := 200) (by decide) hq
  obtain ⟨σ', hm', I2, ⟨f, pc, hnew, hpcw, hf0, hebM, -⟩, hsv, hfr, hkeep⟩ :=
    I.callPost hP hrsp hWc hpost (fun hm'' ⟨f, pc, hnew, _, _, hebM, _⟩ ↦ by
      obtain ⟨cap, ptr, -, -, -, heb, -, -⟩ := hnew
      refine ⟨?_, fun b hb ↦ ?_, hebM⟩
      · rcases heb with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨_, rfl⟩
      · rcases heb with ⟨-, rfl⟩ | ⟨hc, rfl⟩
        · cases hb
        · rw [List.mem_singleton.mp hb]; exact Nat.pos_of_ne_zero hc)
      (fun _ σ' tb' ⟨_, _, _, _, _, _, hw⟩ ht hts ↦ hOnce σ' st2.data tb' ht hts hw) rfl
  -- The conflict's pc, the `Mem`'s `764`, the entry's.
  have hpc0 : WordAt c.m0.dmem (c.ma + 764#64) 4 pc := WordAt.of_agree hpcw fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (I.kept (764 + j) (.inr (.inr ⟨by omega, by omega⟩))).symm
  -- The frame but the error's bytes, from `m0`.
  have hag : ∀ o, 8 ≤ o → o < frameBytes → (o < 200 ∨ 304 ≤ o) →
      st2.data.dmem.get? (c.F + BitVec.ofNat 64 o) = m0.dmem.get? (c.F + BitVec.ofNat 64 o) := by
    intro o h8 ho hlo
    refine (hfr o h8 ho fun hq ↦ ?_).trans (hA o h8 ho)
    have hoN : (c.F + BitVec.ofNat 64 o).toNat = c.F.toNat + o :=
      KeccakGkr.toNat_add_of_lt (by unfold frameBytes at ho; omega)
    have h2N : (c.F + 200#64).toNat = c.F.toNat + 200 := KeccakGkr.toNat_add_of_lt (by omega)
    rw [Sym.inRange_iff (by rw [h2N]; unfold errBytes; omega), hoN, h2N] at hq
    unfold errBytes at hq
    omega
  have W : ∀ {o n v : Nat}, 8 ≤ o → o + n ≤ frameBytes → (o + n ≤ 200 ∨ 304 ≤ o) →
      WordAt m0.dmem (c.F + BitVec.ofNat 64 o) n v → WordAt st2.data.dmem (c.F + BitVec.ofNat 64 o) n v :=
    fun h8 hon hlo hw ↦ WordAt.of_agree hw fun j hj ↦ by
      rw [addr_add]; exact hag _ (by omega) (by omega) (by omega)
  have hTb : ∀ q, InRegions (th.block 4) q → st2.data.dmem.get? q = m0.dmem.get? q := fun q ⟨b, hb, hq⟩ ↦
    (hkeep q (.inl ⟨b, List.mem_append_left _ hb, hq⟩)).trans (hT q ⟨b, List.mem_append_left _ hb, hq⟩)
  have hsv' := hsv.1
  have hstk : TodoAt c th todo st2.data.dmem := by
    have e40 : c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
    have h40 := E.stack.1.1.2
    rw [e40] at h40
    refine ⟨⟨⟨W (o := 32) (by decide) (by decide) (by decide) E.stack.1.1.1, ?_⟩, E.stack.1.2.1,
      E.stack.1.2.2.1, fun j hj ↦ vec_word hj E.stack.1.2.1 hTb (E.stack.1.2.2.2 j hj)⟩,
      W (o := 16) (by decide) (by decide) (by decide) E.stack.2⟩
    rw [e40]
    exact W (o := 40) (by decide) (by decide) (by decide) h40
  refine .done _ (.inl ⟨hpc2.trans hret, _, th, todo, mh, eb, f, pc, ⟨I2,
    ⟨by rw [hrsp2, hrsp], (hsv' .r12 rfl).trans hr12, (hsv' .r15 rfl).trans hr15⟩,
    W (o := 56) (by decide) (by decide) (by decide) E.out,
    hstk, E.saved.agree (lo := 304) (fun o h1 h2 ↦ hag o (by omega) h2 (.inr h1)) le_rfl,
    W (o := 8) le_rfl (by decide) (by decide) E.cap, W (o := 24) (by decide) (by decide) (by decide) E.ptr,
    hebM⟩, hnew, hpc0, hf0⟩)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
