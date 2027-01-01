module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OnceNone
public import ProverX64V3Clmul.Execute.SegRun.ErrIs
import all ProverX64V3Clmul.Execute.ExecOnce.Walks8
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the return of the run to the function's return, `Err`

The run returned an error at `216(%rsp)`: `execute_once` copies its 104 bytes one word into the result, after the niche `-2`, and gives back all that the run left but the error's
blocks and the caller's `Vec`.

- `errCopy`, `copy_get`: a leaf's writes that copy the error; `ErrCopied`: the result after them;
- `err_slot`: a copied error is `OnceSlot`'s error;
- **`once_err`**: from the state that the run returned to, to the caller with the error.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.End ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.DropGlue (RowSetDropSpecH)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (MemDropSpec)
open ProverX64V3Clmul.Execute.SegRun (ErrAt ErrIs)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs RowsHdr)
open ProverAsm.Model.Execute (Mem ExecError)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The writes `ws` copy the error** at `216(%rsp)` to the result's bytes from `8`. -/
def errCopy (ws : List Write) : Bool := (List.range 104).all fun i ↦
  match findWrite 1 (8 + i) ws with
  | some (.load 0 o k, j) => decide (j < k ∧ k ≤ 8 ∧ o + j = 216 + i)
  | some (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 0 o k)), 0) => decide (0 < k ∧ k ≤ 8 ∧ o = 216 + i)
  | _ => false

/-- **The error copied**: the niche `-2`, then the bytes of the memory `d0` from `216(%rsp)`. -/
def ErrCopied (c : Call) (d0 d : DataMem) : Prop :=
  fieldOf d c.res 0 = 2 ^ 64 - 2 ∧ ∀ i < 104, (d.get? (c.res + BitVec.ofNat 64 (8 + i))).getD 0 = (d0.get? (c.fr.base + BitVec.ofNat 64 (216 + i))).getD 0

end

public section

theorem err_writes : writesWithin wv1230.S3 limRes = true ∧ writesWithin wv1230.S4 limRes = true ∧ writesWithin wv1250.S1 limRes = true ∧
    writesWithin wv1250.S2 limRes = true := by decide +kernel

theorem err_copies : errCopy wv1230.S3.mem = true ∧ errCopy wv1230.S4.mem = true ∧ errCopy wv1250.S1.mem = true ∧ errCopy wv1250.S2.mem = true := by
  decide +kernel

/-- `Err`'s niche, in the result's first word. -/
theorem err_niche : (∀ j < 8, findWrite 1 (0 + j) wv1230.S3.mem = some (.lit 18446744073709551614, j)) ∧
    (∀ j < 8, findWrite 1 (0 + j) wv1230.S4.mem = some (.lit 18446744073709551614, j)) ∧
    (∀ j < 8, findWrite 1 (0 + j) wv1250.S1.mem = some (.lit 18446744073709551614, j)) ∧
    ∀ j < 8, findWrite 1 (0 + j) wv1250.S2.mem = some (.lit 18446744073709551614, j) := by decide +kernel

/-- The low byte of a byte extended and cut again. -/
theorem byteOf_cut8 (x : BitVec 64) : Sym.byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 x)) 0 = Sym.byteOf x 0 := by
  rw [byteOf_mod, byteOf_mod x]
  congr 1
  show (((((x.setWidth 8).setWidth 32).setWidth 64).setWidth 8).setWidth 64).toNat / 2 ^ (8 * 0) % 256 = x.toNat / 2 ^ (8 * 0) % 256
  simp only [BitVec.toNat_setWidth]
  omega

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr : Others} {bl bl' : List Region} {g0 g : Nat → BitVec 64}
  {d0 d1 : MachineData} {st : MachineState}

/-- **A byte that a leaf copies.** -/
theorem copy_get {E : Env} {S : SState} (hm : Match E S d1) {r : BitVec 64} (h1 : E.regions[1]? = some (r, 296)) (hc : errCopy S.mem = true) {i : Nat} (hi : i < 104) :
    d1.dmem.get? (r + BitVec.ofNat 64 (8 + i)) = some ((E.mem0.get? (E.base 0 + BitVec.ofNat 64 (216 + i))).getD 0) := by
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [hm.mem 1 _ _ h1 (8 + i) (by omega)]
  unfold memByte
  split at h
  · rename_i o n j he
    obtain ⟨e1, e2, e3⟩ := of_decide_eq_true h
    rw [he]
    show some (Sym.byteOf (E.load 0 o n) j) = _
    rw [byteOf_load e1 e2, e3]
  · rename_i o n he
    obtain ⟨e1, e2, e3⟩ := of_decide_eq_true h
    rw [he]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (E.load 0 o n))) 0) = _
    rw [byteOf_cut8, byteOf_load e1 e2, Nat.add_zero, e3]
  · cases h

/-- **The result after a leaf that copies the error.** -/
theorem err_copied {A : Cut2} (hrs : A.rs = rs2) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtX k c X A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S d1) (hc : errCopy S.mem = true) (hf : ∀ j < 8, findWrite 1 (0 + j) S.mem = some (.lit 18446744073709551614, j)) :
    ErrCopied c st.data.dmem d1.dmem := by
  have hb : (A.envAt k g st.data).regions[1]? = some (c.res, 296) := by
    show (A.regions g)[1]? = _
    rw [Cut.regions_get, hrs]
    show some (g Reg64.rdi.idx, _) = _
    rw [hA.fixed.regs .rdi]
  have h0 : (A.envAt k g st.data).base 0 = c.fr.base :=
    (env_bases (more := []) (hrs.trans (List.append_nil _).symm) g st.data).1.trans (hA.fixed.base_eq.trans rfl)
  refine ⟨(LibcWitness.wordAt_of_byteOf (hm.bytesAt_write (o := 0) (n := 8) hb (by decide) hf)).2, fun i hi ↦ ?_⟩
  rw [copy_get hm hb hc hi, h0]
  rfl

omit [Host] in
/-- A field of the copied error. -/
theorem copied_field {d d' : DataMem} (h : ErrCopied c d d') {j : Nat} (hj : j < 13) :
    fieldOf d' c.res (j + 1) = wordOf d (c.fr.base + BitVec.ofNat 64 216 + BitVec.ofNat 64 (8 * j)) 8 := by
  unfold fieldOf wordOf
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  have hi := List.mem_range.mp hi
  have e := h.2 (8 * j + i) (by omega)
  rw [show 8 + (8 * j + i) = 8 * (j + 1) + i by omega, ← addr_add, ← addr_add, ← addr_add] at e
  rw [e]

omit [Host] in
/-- **A copied error is `OnceSlot`'s.** -/
theorem err_slot (Block : Type) {d d' : DataMem} {eb : List Region} {e : ExecError} (h : ErrCopied c d d') (ha : ErrAt d (c.fr.base + BitVec.ofNat 64 216) eb)
    (hi : ErrIs d (c.fr.base + BitVec.ofNat 64 216) e) : OnceSlot (runRepr Block) d' c.res eb (.error e) := by
  obtain ⟨cap, ptr, tag, cap', ptr', h1, h2, h3, h4, h5, -, rfl⟩ := ha
  have f0 : fieldOf d' c.res 1 = cap := by
    rw [copied_field h (j := 0) (by decide), show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    exact h1.2
  have f1 : fieldOf d' c.res 2 = ptr := (copied_field h (j := 1) (by decide)).trans h3.2
  have hf : SegWalk.faultTag e.fault = faultIdx e.fault := by cases e.fault <;> rfl
  have ht : tag = faultIdx e.fault := by
    rw [← hf, ← hi.1, WalkMem.wordOf_eight_mod]
    exact h4.2.symm
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · show fieldOf d' c.res 1 < 2 ^ 63
    rw [f0]; exact h2
  · show fieldOf d' c.res 4 % 2 ^ 32 = _
    rw [copied_field h (j := 3) (by decide), hi.1]
    exact hf
  · show fieldOf d' c.res 13 % 2 ^ 32 = _
    rw [copied_field h (j := 12) (by decide)]
    exact hi.2
  · show _ = vecBlock 1 (fieldOf d' c.res 1) (fieldOf d' c.res 2) ++
      if faultIdx e.fault = 5 then vecBlock 1 (fieldOf d' c.res 5) (fieldOf d' c.res 6) else []
    rw [f0, f1, ← ht]
    unfold vecBlock
    rw [Nat.one_mul]
    congr 1
    by_cases h50 : tag = 5
    · obtain ⟨q1, q2⟩ := h5 h50
      rw [show fieldOf d' c.res 5 = cap' from (copied_field h (j := 4) (by decide)).trans q1.2,
        show fieldOf d' c.res 6 = ptr' from (copied_field h (j := 5) (by decide)).trans q2.2, ite_eq_left h50, Nat.one_mul]
      by_cases hz : cap' = 0
      · rw [ite_eq_left hz, ite_eq_right fun hx ↦ hx.2 hz]
      · rw [ite_eq_right hz, ite_eq_left ⟨h50, hz⟩]
    · rw [ite_eq_right h50, ite_eq_right fun hx ↦ h50 hx.1]

omit [Host] in
/-- The capacity of the error's site is not `Ok`'s niche. -/
theorem tag_err [Kraken.Labels] {E : Env} {cap : Nat} (h : E.load 0 216 8 = BitVec.ofNat 64 cap) (h63 : cap < 2 ^ 63)
    (hc : (SBool.cmp .eq .W64 (.load 0 216 8) (.lit 18446744073709551615)).eval E = true) : False := by
  simp only [SBool.eval, Sym.eval, h, CmpOp.apply, low_W64] at hc
  have h1 : BitVec.ofNat 64 cap = 18446744073709551615#64 := beq_iff_eq.mp hc
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
  have h3 : (18446744073709551615#64 : BitVec 64).toNat = 18446744073709551615 := rfl
  omega

variable {hm : MemHdrs} {y : Mem GPow} {hs hc : VecHdr} {rh : List RowsHdr} {n1 n2 n3 : Nat} {eb keep : List Region}

/-- **From the return of the run, `Err`, to the caller**, which gets the error with its blocks `eb`: from `segments::run` (1230) or `walk::<Mem>` (1250). `keep`: the caller's `Vec`'s buffer. -/
theorem once_err (Block : Type) (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hfree : FreeSpec Lr.rt c.S)
    (hrows : RowSetDropSpecH Lr.rt c.S) (hmem : MemDropSpec Lr.rt c.S) (hO : LeftObjs c st.data.dmem hm y hs hc rh) {e : ExecError}
    (ha : ErrAt st.data.dmem (c.fr.base + BitVec.ofNat 64 216) eb) (hi : ErrIs st.data.dmem (c.fr.base + BitVec.ofNat 64 216) e)
    (hW : RunWds c g0 st.data.dmem) {A : Cut2} (hAc : A = c1230 ∨ A = c1250)
    (hA : AtX k c X A (PG c X Lr (KRun c R) g0 st.data (hs.block 40 ++ failBlk hm y hc rh g0 n1 n2 n3 (eb ++ keep))) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ OnceRet c X R Lr keep eb st.data st' ∧ OnceSlot (runRepr Block) st'.data.dmem c.res eb (.error e)) st := by
  obtain ⟨ns, hss⟩ := hO.streams
  rw [← capBlock_hdr (s := 40) ((endRunW hW (o := 0) (j := 180) (by decide)).eqv (by rw [BitVec.add_zero]; exact hss.1))
    ((endRunW hW (o := 8) (j := 181) (by decide)).eqv hss.2.1)] at hA
  have hcap : ∃ cap, wordOf st.data.dmem (c.fr.base + BitVec.ofNat 64 216) 8 = cap ∧ cap < 2 ^ 63 := by
    obtain ⟨cap, _, _, _, _, h1, h2, _⟩ := ha
    exact ⟨cap, h1.2, h2⟩
  obtain ⟨cap, hcap, h63⟩ := hcap
  have h3 : Eventually (step1 Host.exe) (fun st' ↦ ∃ d1, AtX k c X c1273 (PX c X R Lr g0 d1 (failBlk hm y hc rh g0 n1 n2 n3 (eb ++ keep))) g st' ∧
      (∀ a, KRun c R a ∨ InRegions (failBlk hm y hc rh g0 n1 n2 n3 (eb ++ keep)) a → d1.dmem.get? a = st.data.dmem.get? a) ∧
      ErrCopied c st.data.dmem d1.dmem) st := by
    rcases hAc with rfl | rfl
    · have hb : (c1230.envAt k g st.data).base 0 = c.fr.base :=
        (env_bases (more := []) (show c1230.rs = _ from (List.append_nil _).symm) g st.data).1.trans (hA.fixed.base_eq.trans rfl)
      have h1 : (c1230.envAt k g st.data).load 0 216 8 = BitVec.ofNat 64 cap := by
        rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, show wordOf (c1230.envAt k g st.data).mem0 _ 8 = _ from hcap]
      have a1 : DropA c1230 := ⟨rfl, rfl, rfl, rfl, rfl⟩
      have s1 := res_step he hl hX hfree a1 (dropA_run.1.to rfl) hA ⟨ok_c1230.2.2.2.1, ok_c1230.2.2.2.2⟩ ⟨err_writes.1, err_writes.2.1⟩ call_c1230_4
      refine At2.walk hp hA wv1230 ⟨trivial, rfl, trivial, trivial, rfl, trivial⟩ ⟨fun _ ⟨_, hc', _⟩ ↦ (tag_err h1 h63 hc'.2.2.1).elim,
        fun _ ⟨_, hc', _⟩ ↦ (tag_err h1 h63 hc'.2.2.1).elim, fun _ ⟨_, hc', _⟩ ↦ (tag_err h1 h63 hc'.2.1).elim, fun st' ⟨hm', hc', hpc⟩ ↦ .done _ ?_,
        fun st1 ⟨hm', hc', hpc⟩ ↦ (s1.2 st1 hm' hc'.1 hpc).mono fun _ ⟨d1, q1, q2, q3⟩ ↦ ⟨d1, q1, q2, err_copied rfl hA q3 err_copies.2.1 err_niche.2.1⟩, trivial⟩
      obtain ⟨d1, q1, q2, q3⟩ := s1.1 st' hm' hc'.1 hpc
      exact ⟨d1, q1, q2, err_copied rfl hA q3 err_copies.1 err_niche.1⟩
    · have hb : (c1250.envAt k g st.data).base 0 = c.fr.base :=
        (env_bases (more := []) (show c1250.rs = _ from (List.append_nil _).symm) g st.data).1.trans (hA.fixed.base_eq.trans rfl)
      have h1 : (c1250.envAt k g st.data).load 0 216 8 = BitVec.ofNat 64 cap := by
        rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, show wordOf (c1250.envAt k g st.data).mem0 _ 8 = _ from hcap]
      have a1 : DropA c1250 := ⟨rfl, rfl, rfl, rfl, rfl⟩
      have s1 := res_step he hl hX hfree a1 (dropA_run.1.to rfl) hA ⟨ok_c1250.2.1, ok_c1250.2.2⟩ ⟨err_writes.2.2.1, err_writes.2.2.2⟩ call_c1250_2
      refine At2.walk hp hA wv1250 ⟨trivial, trivial, rfl, trivial⟩ ⟨fun _ ⟨_, hc', _⟩ ↦ (tag_err h1 h63 hc'.1).elim, fun st' ⟨hm', hc', hpc⟩ ↦ .done _ ?_,
        fun st1 ⟨hm', hc', hpc⟩ ↦ (s1.2 st1 hm' hc'.1 hpc).mono fun _ ⟨d1, q1, q2, q3⟩ ↦ ⟨d1, q1, q2, err_copied rfl hA q3 err_copies.2.2.2 err_niche.2.2.2⟩, trivial⟩
      obtain ⟨d1, q1, q2, q3⟩ := s1.1 st' hm' hc'.1 hpc
      exact ⟨d1, q1, q2, err_copied rfl hA q3 err_copies.2.2.1 err_niche.2.2.1⟩
  refine h3.bind fun st2 ⟨d1, hA2, hs2, hn⟩ ↦ ?_
  refine (fail_run (rb := eb) hp he hl hX hfree hrows hmem hO hW hs2 hA2).mono fun st' ⟨q1, q2⟩ ↦ ⟨q1, err_slot Block ⟨?_, fun i hi' ↦ ?_⟩ ha hi⟩
  · refine (wordOf_congr fun i hi' ↦ ?_).trans hn.1
    refine q2 _ (.inl ?_)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
  · rw [q2 _ (.inl (ProverX64V3Clmul.Hints.inRange_off0 (by omega)))]
    exact hn.2 i hi'

#guard_axioms once_err

end

end ProverX64V3Clmul.Execute.ExecOnce
