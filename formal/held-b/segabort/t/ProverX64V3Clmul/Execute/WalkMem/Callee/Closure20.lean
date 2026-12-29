module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees
public import ProverX64V3Clmul.Runtime.Ghost.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Execute.WalkNext
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import Bridge.ProverX64V3Clmul.Code.Execute.MemClosure20
public import ProverAsm.Runtime.Hole
import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.Execute.MemClosure20
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>::{closure#20}` (x86-64)

`KECCAK`'s fault (`execute.rs:1427`), ingested as `ProverX64V3Clmul.Execute.MemClosure20`:
`sub $72, %rsp`; `c ≤ 16` (else `panic_bounds_check`); the fault `KeccakInput { cell: cells[c] }`
in its frame (the tag `9` at `RSP`, the cell at `RSP + 4`); `ExecError::new(out, program, pc,
&fault)`; `add $72, %rsp`; `ret`.

`keccakFault_spec`: from `ExecError::new`'s contract with `S` bytes of stack, the closure meets
`SegWalk.KeccakFaultSpec` with `S + 80` (its 72 bytes and the call's return slot). The run: the walk
`wEnt` from the entry to the call (the panic path, cut at `.LMemClosure20_2`, is refuted by
`c ≤ 16`), the callee's contract, the walk `wRet` from the return to `ret`. The hole stays as it
was: the walks write the frame, data memory, and the callee's post keeps it.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Closure20

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.MemClosure20 ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegWalk.Keccak (KeccakFaultE)
open NativeRustcX64.Sym.Cfg (call_leafSR)
open ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-- The cell's address, `cells + 4 c`, as the walk computes it. -/
def cellA : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .r8) (.lit 4))

/-- At the entry: region 0 the frame and the return address, region 1 the cell's 4 bytes,
read-only. -/
def entS : SState := initRo [1] [88, 4] [(.rsp, .ptr 0 80)] [] [] [(cellA, 1, 0)]

/-- At the call's return: the frame, RSP above the return slot. -/
def retS : SState := init [88] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) [11] 0 entS
sym_walk wRet := run code (jumpTable code) [] 9 retS

public section

/-! ## The walks' leaves -/

theorem ent_leaf : wEnt.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 8, 4, .lit 9⟩, ⟨0, 12, 4, .load 1 0 4⟩] ∧
    wEnt.S1.reg .rsp = some (.ptr 0 0) ∧ wEnt.S1.reg .rcx = some (.ptr 0 8) ∧
    wEnt.S1.reg .rdi = some (.reg .rdi) ∧ wEnt.S1.reg .rsi = some (.reg .rsi) ∧
    wEnt.S1.reg .rdx = some (.reg .rdx) := by decide +kernel
theorem ent_keeps : keeps entS wEnt.S1 = true := by decide +kernel
theorem ret_leaf : wRet.S0.mem = [] ∧ wRet.S0.reg .rsp = some (.ptr 0 88) := by decide +kernel
theorem ret_keeps : keeps retS wRet.S0 = true := by decide +kernel
theorem entry_zero : entryOffset = 0 := by decide +kernel

end

/-! ## `ExecError::new`'s read-only arguments from a callee's frame -/

/-- **`ExecError::new`'s read-only arguments from a callee's frame of `F` bytes** (`{closure#20}`'s,
`Mem::conflict`'s, `GenericShunt::next`'s): at `m` with `S + F` bytes of stack, the callee pushed
its frame (RSP `F` lower at `m'`, the call's return slot included) and wrote memory only in the
frame's `F` bytes and in `X`, which holds none of the program's sites' bytes and none of the
strings'. Then the fault at the frame's `o` (past the return slot, inside the frame) is a
`ConstArea` for the call with `S` bytes (the frame lies in the callee's stack, none of the
runtime's), and the program's sites' bytes (`SitesOff`) and the strings (`ErrConstsAt`) the caller
gave stay. -/
public theorem errNew_frame [Kraken.Labels] {S F o : Nat} {σ : RtState} {m m' : MachineData}
    {X : BitVec 64 → Prop} (hT : S + F ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hown : ∀ p, scratchRet m (S + F) p → ¬ σ.own p) (ho : 8 ≤ o) (hoF : o + faultBytes ≤ F)
    (hr : rspOf m' = rspOf m - BitVec.ofNat 64 F)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m F) F q ∨ X q))
    {p : BitVec 64} (hso : SitesOff σ m (S + F) p) (hsx : ∀ q, sitesFoot m.dmem p q → ¬ X q)
    (hec : ErrConstsAt σ m (S + F))
    (hex : ∀ pr ∈ errConsts, ∀ i < pr.2.length, ¬ X (addrOf pr.1 + BitVec.ofNat 64 i)) :
    Hints.ConstArea σ m' S (stackBelow m F + BitVec.ofNat 64 o) faultBytes ∧ SitesOff σ m' S p ∧
      ErrConstsAt σ m' S := by
  have hF : faultBytes = 72 := rfl
  have hbN : (stackBelow m F).toNat = (rspOf m).toNat - F :=
    show (rspOf m - BitVec.ofNat 64 F).toNat = _ from toNat_sub_of_le (by omega)
  have hr'N : (rspOf m').toNat = (rspOf m).toNat - F := by
    rw [hr]; exact toNat_sub_of_le (by omega)
  have hSN : (rspOf m - BitVec.ofNat 64 (S + F)).toNat = (rspOf m).toNat - (S + F) :=
    toNat_sub_of_le hT
  have hS'N : (rspOf m' - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - F - S := by
    rw [toNat_sub_of_le (by omega : S ≤ (rspOf m').toNat), hr'N]
  have hfN : (stackBelow m F + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - F + o := by
    rw [toNat_add_of_lt (by omega), hbN]
  -- The callee's stack at `m'` and its frame lie in the stack at `m`.
  have hstk : ∀ q, scratchRet m' S q → scratchRet m (S + F) q := by
    intro q hq
    unfold scratchRet at hq ⊢
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hS'N]; omega), hS'N] at hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hSN]; omega), hSN]
    omega
  have hfr : ∀ q, InRange (stackBelow m F) F q → scratchRet m (S + F) q := by
    intro q hq
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hbN]; omega), hbN] at hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hSN]; omega), hSN]
    omega
  refine ⟨⟨?_, ?_, fun i hi ↦ hown _ ?_⟩, fun q hq ↦ ?_, ⟨fun pr hpr ↦ ?_, fun r hr ↦
    Hints.ConstArea.of_stack (hec.2 r hr) hT (by omega) (by omega) (by omega)⟩⟩
  · unfold NoWrap; rw [hfN, hF]; omega
  · unfold Apart; rw [hfN, hS'N, hF]; omega
  · have hi' : (stackBelow m F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat =
        (rspOf m).toNat - F + o + i := by
      rw [toNat_add_of_lt (by rw [hfN]; omega), hfN]
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hSN]; omega), hSN, hi']
    omega
  · -- The sites' bytes are as at `m`: none of them is the frame's or in `X`.
    have hq' := sitesFoot_of_agree (fun q hq ↦ hs q fun h ↦
      h.elim (fun h ↦ (hso q hq).2 (hfr q h)) (hsx q hq)) hq
    exact ⟨(hso q hq').1, fun h ↦ (hso q hq').2 (hstk q h)⟩
  · -- The strings' bytes are as at `m`: apart from the stack, so from the frame, and not in `X`.
    obtain ⟨hnw, hap, -⟩ := hec.2 _ (List.mem_map_of_mem (f := fun p ↦ (addrOf p.1, p.2.length)) hpr)
    dsimp only at hnw hap
    refine Hints.BytesAt.of_agree (hec.1 pr hpr) fun i hi ↦ hs _ fun h ↦ ?_
    rcases h with h | h
    · have h1 := hfr _ h
      unfold NoWrap at hnw
      unfold Apart at hap
      rw [hSN] at hap
      have hi' : (addrOf pr.1 + BitVec.ofNat 64 i).toNat = (addrOf pr.1).toNat + i :=
        toNat_add_of_lt (by omega)
      unfold scratchRet at h1
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hSN]; omega), hSN, hi'] at h1
      omega
    · exact hex pr hpr i hi h

/-- **`ExecError::new`'s read-only arguments from a callee's 80-byte frame** (`{closure#20}`'s,
`Mem::conflict`'s): `errNew_frame` with the fault at the frame's `8`, nothing written outside the
frame. -/
public theorem errNew_frame80 [Kraken.Labels] {S : Nat} {σ : RtState} {m m' : MachineData}
    (hT : S + 80 ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hown : ∀ p, scratchRet m (S + 80) p → ¬ σ.own p)
    (hr : rspOf m' = rspOf m - BitVec.ofNat 64 80)
    (hs : SameOutside m.dmem m'.dmem (InRange (stackBelow m 80) 80)) {p : BitVec 64}
    (hso : SitesOff σ m (S + 80) p) (hec : ErrConstsAt σ m (S + 80)) :
    Hints.ConstArea σ m' S (stackBelow m 80 + BitVec.ofNat 64 8) faultBytes ∧ SitesOff σ m' S p ∧
      ErrConstsAt σ m' S :=
  errNew_frame (X := fun _ ↦ False) hT htop hown le_rfl (by decide) hr
    (fun q hq ↦ hs q fun h ↦ hq (.inl h)) hso (fun _ _ h ↦ h) hec fun _ _ _ _ h ↦ h

/-! ## The contract -/

section
variable [Host] {k : Nat}

/-- **`{closure#20}` meets `KeccakFaultE`** on any run `E`, from `ExecError::new`'s contract on it. -/
public theorem keccakFault_E {E : RunCfg} (hE : E.Walks) (hp : Placed code k) {S : Nat}
    (he : ExecErrorNewE E E.rt S) : KeccakFaultE E E.rt (S + 80) := by
  intro σ cell m ⟨hpre, hI⟩
  obtain ⟨hrt, hdf, hal, hout, hr8, hcw, hcnw, hcst, hsites, hsoff, hec⟩ := hpre
  change Eventually _ _ ({ data := m, pc := Kraken.label! entryLabel } : MachineState)
  rw [hp.label entry_at, entry_zero]
  set ca := reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat) with hca
  have hT : S + 80 ≤ (rspOf m).toNat := hrt.1.1
  have htop : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hrt.1.2.1
  have hst : StackOk m 80 := StackOk.mono hrt.1 (by omega)
  have hbN : (stackBelow m 80).toNat = (rspOf m).toNat - 80 := stackBelow_toNat hst.1
  have hcaN : (rspOf m).toNat + 8 ≤ ca.toNat ∨ ca.toNat + 4 ≤ (rspOf m).toNat - (S + 80) := by
    have := hcst
    unfold Apart at this
    rw [KeccakGkr.toNat_sub_of_le hT] at this
    omega
  -- The frame's bytes are the run's stack.
  have hstkI : ∀ d, ∀ i < 88, E.Rd d (stackBelow m 80 + BitVec.ofNat 64 i) ∧ E.Wr d (stackBelow m 80 + BitVec.ofNat 64 i) := fun d i hi ↦
    hE.stk d _ (hI.stk _ (by rw [scratchRet_iff hT htop, KeccakGkr.toNat_add_of_lt (by omega), hbN]; omega))
  let env : Env := { Env.ofMachine m [(stackBelow m 80, 88), (ca, 4)] (fun _ ↦ 0)
    (Host.addrOf (k + 9)).toBitVec with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hst.2.2, frame_noWrap hst⟩, ⟨hcw.1, hcnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    match r, r' with
    | 0, 0 => exact absurd rfl hne
    | 0, 1 =>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      unfold Apart
      rw [hbN]
      omega
    | 0, _ + 2 => simp [env, Env.ofMachine] at h2
    | 1, _ => simp [env] at hr
    | _ + 2, _ => simp [env, Env.ofMachine] at h1
  have hm0 : Match env entS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show rspOf m = stackBelow m 80 + BitVec.ofInt 64 ((80 + 0 : Nat) : Int)
      rw [BitVec.ofInt_natCast, frame_add, BitVec.add_zero]
    · show BinOp.apply .add .W64 (m.regs.get64 .rcx)
          (BinOp.apply .mul .W64 (m.regs.get64 .r8) (BitVec.ofNat 64 4)) = ca + BitVec.ofInt 64 0
      simp only [BinOp.apply, low_W64, ext_W64]
      have h4 : m.regs.get64 .r8 * BitVec.ofNat 64 4 =
          BitVec.ofNat 64 (4 * (m.regs.get64 .r8).toNat) := by
        apply BitVec.eq_of_toNat_eq
        have : (m.regs.get64 .r8).toNat ≤ 16 := hr8
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
        omega
      rw [Word.add_ofInt_zero', hca, h4]
  refine hE.walk hp wEnt hwf ⟨trivial, rfl, trivial⟩ (fun r b n hb i hi ↦ ?_) (fun r b n hb hr i hi ↦ ?_) rfl hm0 ⟨?_, ?_, trivial⟩
  · match r with
    | 0 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [env, Env.ofMachine] using hb
      exact (hstkI _ i hi).1
    | 1 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [env, Env.ofMachine] using hb
      exact hI.cell _ _ (ProverAsm.Runtime.inRange_at _ hi)
    | _ + 2 => simp [env, Env.ofMachine] at hb
  · match r with
    | 0 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [env, Env.ofMachine] using hb
      exact (hstkI _ i hi).2
    | 1 => simp [env] at hr
    | _ + 2 => simp [env, Env.ofMachine] at hb
  · -- `c > 16`: refuted.
    rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BitVec.ult, low, Width.bits,
      BitVec.setWidth_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at hc
    obtain ⟨h1, h2⟩ := hc
    have h1' : 16 ≤ (m.regs.get64 .r8).toNat := by
      have := h1
      norm_num at this
      exact this
    have hr8' : (m.regs.get64 .r8).toNat ≤ 16 := hr8
    exact h2 (BitVec.eq_of_toNat_eq (by show (m.regs.get64 .r8).toNat = 16; omega))
  · -- The call of `ExecError::new`.
    rintro st1 ⟨hm1, -, hpc1⟩
    obtain ⟨hmem1, hrsp1, hrcx1, hrdi1, hrsi1, hrdx1⟩ := ent_leaf
    have hnw := frame_noWrap hst
    unfold NoWrap at hnw
    have hsb : stackBelow m 80 = rspOf m - BitVec.ofNat 64 80 := rfl
    have hr1 : rspOf st1.data = rspOf m - BitVec.ofNat 64 80 := by
      show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp1]
      exact Word.add_ofInt_zero' _
    have hrdi : reg st1.data .rdi = reg m .rdi := hm1.regs .rdi _ hrdi1
    have hrsi : reg st1.data .rsi = reg m .rsi := hm1.regs .rsi _ hrsi1
    have hrdx : reg st1.data .rdx = reg m .rdx := hm1.regs .rdx _ hrdx1
    have hrcx : reg st1.data .rcx = stackBelow m 80 + BitVec.ofNat 64 8 := by
      show st1.data.regs.get64 .rcx = _
      rw [hm1.regs .rcx _ hrcx1]
      rfl
    -- The walk wrote 16 bytes of the frame.
    have hW : ∀ p, Written env wEnt.S1 p → InRange (stackBelow m 80) 80 p := by
      rintro p ⟨w, hw, b, sz, hb, h1, h2⟩
      rw [Sym.inRange_iff (by omega)]
      rw [hmem1] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
        (simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
         obtain ⟨rfl, rfl⟩ := hb
         dsimp only at h1 h2
         omega)
    -- The frame lies in the closure's stack.
    have hin : ∀ q, InRange (stackBelow m 80) 80 q →
        InRange (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 80 + 8) q := by
      intro q hq
      rw [Sym.inRange_iff (by omega)] at hq
      rw [Sym.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le hT]; omega), KeccakGkr.toNat_sub_of_le hT]
      omega
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
    have hs1 : SameOutside m.dmem st1.data.dmem (InRange (stackBelow m 80) 80) :=
      fun p hp ↦ hm1.get?_mem0_ro hwf fun h ↦ hp (hW p h)
    have hrt1 : RtPre E.rt S σ st1.data := RtPre.of_push hrt hr1 hk1 hs1
    obtain ⟨hom, honw, hoown, hogot, hoap⟩ := hout
    have hr1N : (rspOf st1.data).toNat = (rspOf m).toNat - 80 := by
      rw [hr1, KeccakGkr.toNat_sub_of_le (by omega)]
    have hoapN : (reg m .rdi).toNat + errBytes ≤ (rspOf m).toNat - (S + 80) ∨
        (rspOf m).toNat + 8 ≤ (reg m .rdi).toNat := by
      unfold Apart at hoap
      rw [KeccakGkr.toNat_sub_of_le hT] at hoap
      omega
    obtain ⟨hfc, hsoff1, hec1⟩ := errNew_frame80 hT htop hrt.2.2.2.1 hr1 hs1 hsoff hec
    have hpre1 : ErrNewPre E.rt S σ st1.data := by
      refine ⟨hrt1, hm1.df.trans hdf, by rw [hr1N]; omega, ?_, ?_, by rw [hrcx]; exact hfc, ?_,
        ?_, by rw [hrsi]; exact hsoff1, hec1⟩
      · rw [hrdi]
        refine ⟨fun i hi ↦ hk1 _ (hom i hi), honw, hoown, hogot, ?_⟩
        unfold Apart
        rw [KeccakGkr.toNat_sub_of_le (by omega : S ≤ (rspOf st1.data).toNat), hr1N]
        omega
      · rw [hrcx]
        intro i hi
        unfold faultBytes at hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hk1 _ (hst.2.2 (8 + i) (by omega))
      · rw [hrcx, hrdi]
        unfold Apart
        rw [KeccakGkr.toNat_add_of_lt (by omega), hbN]
        unfold faultBytes errBytes at *
        omega
      · rw [hrsi]
        exact hsites _ fun q hq ↦ hs1 q fun h ↦ hq (hin q h)
    have hsc : ∀ q, scratch st1.data S q → scratch m (S + 80) q := fun q hq ↦ by
      rw [scratch_iff (by omega), hr1N] at hq
      rw [scratch_iff hT]
      omega
    have hsub : ∀ q, sitesFoot st1.data.dmem (reg st1.data .rsi) q → sitesFoot m.dmem (reg m .rsi) q := fun q hq ↦ by
      rw [hrsi] at hq
      exact sitesFoot_of_agree (fun p hp ↦ hs1 p fun h ↦ (hsoff p hp).2 (hin p h)) hq
    have hErr : ErrIn E σ S st1.data :=
      { stk := fun q hq ↦ hI.stk q (by
          rw [scratchRet_iff (by omega) (by omega), hr1N] at hq
          rw [scratchRet_iff hT htop]
          omega)
        out := by rw [hrdi]; exact hI.out
        fault := fun d q hq ↦ (hE.stk d q (hI.stk q (by
          rw [hrcx, Sym.inRange_iff (by rw [KeccakGkr.toNat_add_of_lt (by omega), hbN]; unfold faultBytes; omega),
            KeccakGkr.toNat_add_of_lt (by omega), hbN] at hq
          unfold faultBytes at hq
          rw [scratchRet_iff hT htop]
          omega))).1
        sites := fun d q hq ↦ hI.sites d q (hsub q hq)
        short := hI.short.mono hsub
        consts := hI.consts
        thaw := hI.thaw.call (hs1.mono fun q hq ↦ .inr (.inl (by
          rw [Sym.inRange_iff (by omega), hbN] at hq
          rw [scratch_iff hT]
          omega))) fun q hq ↦ hq.imp_right fun h ↦ h.elim (fun h ↦ .inl (hsc q h)) fun h ↦
            .inr (h.imp_right (isNone_of_kept hk1)) }
    refine call_leafSR (env := env) (Stp := E.Stp) hpc1 (he σ) ⟨hpre1, hErr⟩
      (fun st2 hpc2 hrsp2 hQ ↦ ?_) (fun st h ↦ .done _ (.inr h))
    obtain ⟨hdf2, σ', eb, hpost, hno', hnew, hswap, hhand, hhk⟩ := hQ
    let env2 : Env := frameEnv m st2.data 80 []
    have hwf2 : env2.WF :=
      Env.wf_of ⟨⟨fun i hi ↦ hpost.1.2 _ (fun h ↦ h.elim (hrt.2.2.2.1 _ (by
        have hi' : i < 88 := hi
        show scratchRet m (S + 80) (stackBelow m 80 + BitVec.ofNat 64 i)
        rw [scratchRet_iff hT htop, KeccakGkr.toNat_add_of_lt (by omega), hbN]; omega)) id)
        (hk1 _ (hst.2.2 i hi)), frame_noWrap hst⟩, trivial⟩
        (List.pairwise_singleton _ _)
    have hm2 : Match env2 retS st2.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      show rspOf st2.data = stackBelow m 80 + BitVec.ofInt 64 8
      rw [hrsp2, hr1]
      rfl
    -- The return address at the entry's RSP survives the call.
    have hsame : ∀ j < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
        m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := by
      intro j hj
      have hpN : (rspOf m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat + j :=
        KeccakGkr.toNat_add_of_lt (by omega)
      have hmap : (m.dmem.get? (rspOf m + BitVec.ofNat 64 j)).isSome := by
        have := hst.2.2 (80 + j) (by omega)
        rwa [← hsb, frame_add] at this
      rw [hpost.2.2.2.1 _ ?_, hs1 _ ?_]
      · rw [Sym.inRange_iff (by omega), hbN, hpN]
        omega
      · rintro (h | h | h | h)
        · exact hrt.2.2.2.1 _ (by rw [scratchRet_iff hT htop, hpN]; omega) h
        · rw [scratch_iff (by omega), hpN, hr1N] at h
          omega
        · rw [hrdi, Sym.inRange_iff honw, hpN] at h
          unfold errBytes at *
          omega
        · exact not_isNone_of_isSome (hk1 _ hmap) h
    have hA2 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env2.regions[r]? = some (b, n) → ∀ i < n,
        E.Rd st2.data.dmem (b + BitVec.ofNat 64 i) ∧ E.Wr st2.data.dmem (b + BitVec.ofNat 64 i) := fun r b n hb i hi ↦ by
      match r with
      | 0 =>
        obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [env2, Env.ofMachine] using hb
        exact hstkI _ i hi
      | _ + 1 => simp [env2, Env.ofMachine] at hb
    refine hE.walk hp wRet hwf2.toWFRo ⟨trivial, trivial⟩ (fun r b n hb i hi ↦ (hA2 r b n hb i hi).1)
      (fun r b n hb _ i hi ↦ (hA2 r b n hb i hi).2) hpc2 hm2 ⟨?_, trivial⟩
    rintro st3 ⟨hm3, -, hpc3⟩
    obtain ⟨hmem3, hrsp3⟩ := ret_leaf
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
    refine .done _ (.inl ⟨?_, ?_, ?_⟩)
    · rw [hpc3]
      exact load_ret hst hsame
    · show st3.data.regs.get64 .rsp = _
      rw [hm3.regs .rsp _ hrsp3]
      exact frame_rsp 80 8
    -- The fault's first 8 bytes: the tag `9`, then the cell.
    have hcellv : (Sym.load 1 0 4).eval env = BitVec.ofNat 64 cell := by
      show env.load 1 0 4 = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
      show BitVec.ofNat 64 (wordOf m.dmem (ca + BitVec.ofNat 64 0) 4) = _
      rw [Word.add_ofNat_zero', hcw.2]
    have hcl : cell < 2 ^ 32 := hcw.2 ▸ WalkNext.wordOf4_lt m.dmem ca
    have h9 := hm1.bytesAt_write (r := 0) (o := 8) (n := 4) (b := stackBelow m 80) (sz := 88) rfl
      (by omega) (v := .lit 9) fun i hi ↦ by rw [hmem1]; interval_cases i <;> rfl
    have hc := hm1.bytesAt_write (r := 0) (o := 12) (n := 4) (b := stackBelow m 80) (sz := 88) rfl
      (by omega) (v := .load 1 0 4) fun i hi ↦ by rw [hmem1]; interval_cases i <;> rfl
    have hbytes : ∀ i < 8, st1.data.dmem.get? (reg st1.data .rcx + BitVec.ofNat 64 i) =
        keccakFaultBytes cell i := by
      intro i hi
      rw [hrcx]
      by_cases h4 : i < 4
      · rw [h9 i (by simp; omega)]
        simp only [keccakFaultBytes, h4, ↓reduceIte, List.getElem_map, List.getElem_range,
          Sym.eval]
        interval_cases i <;> rfl
      · have e : stackBelow m 80 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i =
            stackBelow m 80 + BitVec.ofNat 64 12 + BitVec.ofNat 64 (i - 4) := by
          rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          congr 2
          omega
        rw [e, hc (i - 4) (by simp; omega)]
        simp only [keccakFaultBytes, h4, ↓reduceIte, show i < 8 from hi, List.getElem_map,
          List.getElem_range, hcellv, Option.some.injEq]
        rw [Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), pow_mul]
        norm_num
    -- The run's effect: the frame's writes, then the call's.
    have hF1 : Frame E.rt σ σ (InRange (stackBelow m 80) 80) (fun _ ↦ False) m st1.data :=
      Frame.of_writes hrt hk1 hs1 hin
    have hF : Frame E.rt σ σ' (scratch m (S + 80)) (InRange (reg m .rdi) errBytes) m st3.data :=
      ((hF1.trans (Frame.of_post hpost)).congr hd3).mono
        (fun p h ↦ by
          rw [scratch_iff hT]
          rcases h with h | h
          · rw [Sym.inRange_iff (by omega), hbN] at h
            omega
          · rw [scratch_iff (by omega), hr1N] at h
            omega)
        fun p h ↦ by
          rcases h with h | h
          · exact h.elim
          · rwa [hrdi] at h
    have hsv01 := Word.saved_ro hm0 hm1 hwf rfl ent_keeps
    have hsv23 := Word.saved_ro hm2 hm3 hwf2.toWFRo rfl ret_keeps
    have hu : u32Arg st1.data .rdx = u32Arg m .rdx := by unfold u32Arg; rw [hrdx]
    refine ⟨(hm3.df).trans hdf2, σ', eb, fun i ↦ st1.data.dmem.get? (reg st1.data .rcx +
      BitVec.ofNat 64 i), ?_, by rw [← hrdi]; exact hno', ?_, hbytes, hswap, ?_, ?_⟩
    · exact ⟨⟨fun r hr ↦ (hsv23.1 r hr).trans ((hpost.1.1 r hr).trans (hsv01.1 r hr)),
        fun p hp hm ↦ by rw [hd3]; exact hpost.1.2 p hp (hk1 p hm)⟩, hF.2⟩
    · rw [hd3, ← hrdi, ← hu]
      exact hnew
    · intro b hb
      obtain ⟨h1, h2, h3⟩ := hhand b hb
      refine ⟨hd3 ▸ h1, h2, fun i hi ↦ ?_⟩
      obtain ⟨ho, hno, -⟩ := h3 i hi
      have hold : σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ False :=
        ho.imp_right (Or.imp_left (isNone_of_kept hk1))
      refine ⟨hold, hno, fun hsr ↦ ?_⟩
      rcases hold with h | h | h
      · exact hrt.2.2.2.1 _ hsr h
      · have := hrt.1.2.2 _ hsr
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
        exact not_isNone_of_isSome this h
      · exact h
    · have hhk1 : HoleKept m st1.data := HoleKept.of_sameOutside hs1 fun _ h ↦
        Mapped.isSome_of_inRange (fun i hi ↦ hst.2.2 i (by omega)) h
      exact fun p hp hn ↦ by rw [hd3]; exact hhk p hp (hhk1 p hp hn)

/-- **`{closure#20}`'s sequential contract** (`KeccakFaultSpec`): the program's own run, which stops only at an allocation failure. -/
public theorem keccakFault_spec (hp : Placed code k) {rt : Runtime} {S : Nat}
    (he : ExecErrorNewAllocSpec rt S) : KeccakFaultSpec rt (S + 80) := fun σ cell m hpre ↦
  keccakFault_E (seq_walks rt) hp (fun σ m h ↦ he σ m h.1) σ cell m ⟨hpre, fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial,
    fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h, .inl fun _ h ↦ h⟩

end

#guard_axioms keccakFault_E
#guard_axioms keccakFault_spec

end ProverX64V3Clmul.Execute.WalkMem.Closure20
