module

public import ProverX64V3Clmul.KeccakGkr.OpenFolds2.Task
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure02
public meta import ProverX64V3Clmul.KeccakGkr.OpenFolds2.Walks
import ProverAsm.Heavy

/-!
# `step_sums`' folds: a claim's walk

- `entry_go`, `epilogue`: the prologue and the return.
- `claim_go`: the claim's walk, `Lay.segsN` segment ends, to its return with `FoldsAt` for its groups.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure02
open ProverX64V3Clmul.BitFold (inRange_of_lt tableBytes entryBytes)
open ProverX64V3Clmul.KeccakGkr.Prove (FoldAt AgreeOn)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (WinOk Wins RegOk wenv ldW ld at0 ptr0 add_off apart_of_off ofNat_inj)
open ProverX64V3Clmul.KeccakGkr.OpenFolds

sym_walk w0 := run code jt [17, 181] 0 s0
sym_walk w181 := run code jt [] 181 frS

public section

section
variable [Host] {k kn : Nat} {x : Ctx 2} {n : Nat} {bs : List (BitVec 64 × Nat)} {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-! ## The entry and the return -/

/-- **The return.** -/
theorem epilogue (hx : x.Ok) (hp : Placed code k) {st : MachineState} (h : At x k 181 [] st) (hf : FoldsAt x.y x.start (x.stop - x.start) bs st.data.dmem) :
    Eventually (x.w.tr bs) (Done x bs) st := by
  have W := winsFr (bs := bs) hx h.mem
  refine W.walk hp w181 (ret := 0) h.pc (frMatch h.rsp) ⟨trivial, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ⟨?_, ?_, fun g hg ↦ ?_, h1.df.trans h.df, ?_, fun i hi ↦ ?_⟩, trivial⟩
  · refine h3.trans ?_
    have eB : x.B + BitVec.ofNat 64 208 = rspOf x.m0 := BitVec.sub_add_cancel _ _
    have hm0 : Mapped x.m0.dmem (rspOf x.m0) 8 := fun i hi ↦ by
      obtain ⟨h1, h2, h3⟩ := hx.stack
      have := h3 (x.S + i) (by omega)
      rwa [← add_off, BitVec.sub_add_cancel] at this
    have hw : WordAt x.m0.dmem (rspOf x.m0) 8 (word x.m0.dmem (rspOf x.m0)).toNat := LibcWitness.wordAt_of_byteOf fun i hi ↦ by
      rw [List.getElem_map, List.getElem_range]; exact Sym.get?_of_word hm0 (by simpa using hi)
    show Int64.ofBitVec ((wenv st.data [(x.B, 216)] [] 0).load 0 208 8) = _
    rw [ldW (env := wenv st.data [(x.B, 216)] [] 0) (b := x.B) (v := word x.m0.dmem (rspOf x.m0)) rfl (by
      show WordAt st.data.dmem _ 8 _
      rw [eB]
      exact hw.of_agree fun i hi ↦ by rw [← eB, add_off]; exact h.mem.ret i hi)]
    rfl
  · refine (h1.regs .rsp (.ptr 0 216) (by decide +kernel)).trans ?_
    have e : (Sym.ptr 0 216).eval (wenv st.data [(x.B, 216)] [] 0) = rspOf x.m0 - BitVec.ofNat 64 208 + (BitVec.ofNat 64 208 + 8#64) := rfl
    rw [e, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · have key : ∀ p ∈ ([(160, .rbx), (168, .r12), (176, .r13), (184, .r14), (192, .r15), (200, .rbp)] : List (Nat × Reg64)), s.data.regs.get64 p.2 = x.m0.regs.get64 p.2 := by
      intro p hp'
      have : w181.S0.reg p.2 = some (.load 0 p.1 8) := by revert p; decide +kernel
      refine (h1.regs p.2 _ this).trans (h.mem.load (v := reg x.m0 p.2) ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ctx.base]
    have : ∃ p ∈ ([(160, .rbx), (168, .r12), (176, .r13), (184, .r14), (192, .r15), (200, .rbp)] : List (Nat × Reg64)), p.2 = g := by
      cases g <;> revert hg <;> decide
    obtain ⟨p, h1, rfl⟩ := this
    exact key p h1
  · have same := fun q ↦ Wins.byte (q := q) W h1 (lim := []) (by decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
    exact hf.agree (fun _ _ _ _ ↦ same _) fun _ _ _ _ ↦ same _
  · rw [show rspOf x.m0 = x.B + BitVec.ofNat 64 208 from (BitVec.sub_add_cancel _ _).symm, add_off]
    exact (Wins.byte W h1 (lim := []) (by decide +kernel) fun _ h ↦ absurd h List.not_mem_nil).trans (h.mem.ret i hi)

/-- **The prologue.** -/
theorem entry_go (hx : x.Ok) (hp : Placed code k) : Eventually (x.w.tr []) (fun s ↦ AtHead x k x.start s ∧ ∀ q, x.W q → s.data.dmem.get? q = x.m0.dmem.get? q)
    ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  have hstk : ∀ q, scratchRet x.m0 x.S q → (x.m0.dmem.get? q).isSome := fun q hq ↦ by
    have h1 := hx.stk_iff.1 hq
    obtain ⟨e, h2, h3, h4⟩ := hx.B_toNat
    have lo : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (a := q) (n := x.S + 8) (by omega) (by omega)
    exact hx.stack.2.2 j hj
  have R : RegOk x.w [] x.m0.dmem (x.y.e, 8) := by
    have ho : (x.y.e, 8) ∈ x.y.objs := by simp [Lay.objs]
    obtain ⟨h1, h2⟩ := hx.lay.obj _ ho
    exact ⟨Nat.succ_pos _, hx.lay.map _ ho, h1, fun i hi ↦ .inl (h2 i hi), fun i hi ↦ (hx.fix _ (.inl (h2 i hi))).1⟩
  have W : Wins x.w [] x.m0.dmem [(x.B, 216), (x.y.e, 8)] [1] := winsAt hx (fun i hi ↦ hstk _ (hx.fr_stk hi)) (by simpa using R) fun i r hi ↦ by
    cases i with
    | zero => exact .inl (by simp)
    | succ i => cases hi
  have esp : rspOf x.m0 = x.B + BitVec.ofInt 64 208 := by
    unfold Ctx.B
    rw [show BitVec.ofInt 64 208 = BitVec.ofNat 64 208 by decide, BitVec.sub_add_cancel]
  have e10 : (Sym.load 1 0 8).eval (wenv x.m0 [(x.B, 216), (x.y.e, 8)] [1] 0) = x.y.clo :=
    ldW (env := wenv x.m0 [(x.B, 216), (x.y.e, 8)] [1] 0) (b := x.y.e) rfl (hx.lay.words (x.y.e, 0, x.y.clo.toNat) (by simp [Lay.ws]))
  have esi : (Sym.reg .rsi).eval (wenv x.m0 [(x.B, 216), (x.y.e, 8)] [1] 0) = BitVec.ofNat 64 x.start := by
    show reg x.m0 .rsi = _; rw [← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have edx : (Sym.reg .rdx).eval (wenv x.m0 [(x.B, 216), (x.y.e, 8)] [1] 0) = BitVec.ofNat 64 x.stop := by
    show reg x.m0 .rdx = _; rw [← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine W.walk hp w0 (st := ⟨x.m0, Host.addrOf (k + 0)⟩) (ret := 0) rfl (match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨esp, hx.rdi.trans (ptr0 _).symm, trivial⟩
    trivial trivial trivial) ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨_, c1, _⟩ ↦ ?_, fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  · exfalso
    have h1 := c1.1
    have hlt := hx.lt
    have hb : x.stop < 2 ^ 64 := by rw [← hx.rdx]; exact BitVec.isLt _
    simp only [SBool.eval, esi, edx, CmpOp.apply, low_W64, Bool.not_eq_true', BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1
    rw [show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)] at h1
    exact h1 hlt
  have hoff : ∀ q, ¬ scratchRet x.m0 x.S q → s.data.dmem.get? q = x.m0.dmem.get? q := fun q hq ↦ Wins.off hx W h1 (by decide +kernel) hq
  refine ⟨⟨⟨h3, h1.regs .rsp (.ptr 0 8) (by decide +kernel), h1.df.trans hx.df, ⟨fun q hq ↦ h1.kept_ro W.wf q (hstk q hq), fun q hq ↦ hoff q (hx.fix q hq).1, fun i hi ↦ ?_, fun p hp ↦ ?_⟩⟩,
    (h1.regs .r15 (.reg .rsi) (by decide +kernel)).trans esi, (h1.regs .rbx (.load 1 0 8) (by decide +kernel)).trans e10,
    (h1.regs .r12 (.reg .rdx) (by decide +kernel)).trans edx⟩, fun q hq ↦ hoff q (hx.wstk q hq)⟩
  · refine Wins.byte W h1 (lim := [(0, 0, 208)]) (by decide +kernel) fun p hp b n hg j _ h2 e ↦ ?_
    cases List.mem_singleton.1 hp
    cases hg
    have h2 : j < 208 := h2
    have e1 := hx.fr_at (i := 208 + i) (by omega)
    rw [e, hx.fr_at (by omega)] at e1
    omega
  · rw [List.append_nil] at hp
    simp only [Ctx.base, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stored h1 (o := 16) (v := .ptr 0 32) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 40) (v := .load 1 0 8) (by decide) (by decide +kernel) e10
    · exact stored h1 (o := 48) (v := .reg .rdx) (by decide) (by decide +kernel) edx
    · exact stored h1 (o := 160) (v := .reg .rbx) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 168) (v := .reg .r12) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 176) (v := .reg .r13) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 184) (v := .reg .r14) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 192) (v := .reg .r15) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 200) (v := .reg .rbp) (by decide) (by decide +kernel) rfl

/-- **The claim's walk**, to its return with its groups' `BitFold`s in the output. -/
theorem claim_go (hx : x.Ok) (hp : Placed code k) (hpn : Placed Field.BitFoldNew.code kn) (hst : ∀ s, ClaimNull (foldCalls k kn) s → x.stp s) :
    x.Go (Done x) (x.y.segsN x.start (x.stop - x.start)) [] ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  exact claim_of (Head := AtHead x k) (Fin := At x k 181 []) hx (entry_go hx hp)
    (fun hs ht h hd0 hold next ↦ task_go hx hp hpn hst hs ht h hd0 hold fun T N s hD ↦ next T N s hD.toDoneT hD.next) fun _ _ h hf ↦ epilogue hx hp h hf

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds2
