module

public import ProverAsm.Bus.X64.Table.Small.FromFn
import ProverAsm.Heavy

/-!
# `message_small`'s rows: the three closures

`v[i]`, `v[half + i]` and `eqr[i]`: each loads the scalar `i` of its row and stores it in the slot of its caller, `array::try_from_fn`.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den limb limbN)
open ProverAsm.Bus.X64.Table.Fold

@[expose] public section

/-- The scalar that the closure reads. -/
def clT0 : Tab := (List.range 3).map fun c ↦ (.mem 2 (8 * c), nmT c)
/-- The slot. -/
def clT1 : Tab := (List.range 3).map fun c ↦ (.mem 0 (8 + 8 * c), nmT c)

def clCh : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rsp]

/-- The check of a closure's walk: one leaf returns with the scalar in the slot, the other goes to the panic when `c` holds. -/
def clChk (code : List Directive) (p : Ph) (c : SBool) : Bool := match run code (jumpTable code) [] 0 (p.S []) with
  | some [⟨[(c', true)], _, .stuck _⟩, ⟨[(c'', false)], S, .ret a⟩] => decide (c' = c) && decide (c'' = c) && decide (a = .load 0 0 8) &&
      (tabAt clT0 S (clT1.map (·.1))).any (sameT · clT1) && writesWithin S p.lim && sameRegs (p.S []) S clCh && decide (S.reg .rsp = some (.ptr 0 8))
  | _ => false

/-- `7 < s` as the code tests it. -/
def gt7 (s : Sym) : SBool := .and (.not (.cmp .ult .W64 s (.lit 7))) (.not (.cmp .eq .W64 s (.lit 7)))

abbrev loP : Ph := clP (rowAt (.reg .rdx)) []
abbrev hiI : Sym := .bin .add .W64 (.load 3 0 8) (.reg .rdx)
abbrev hiP : Ph := clP (rowAt hiI) [⟨1, 8, 8, .ptr 3 0⟩]
abbrev eqC : SBool := .not (.cmp .ult .W64 (.reg .rdx) (.load 1 8 8))

end

theorem lo_ok : clChk loCode loP (gt7 (.reg .rdx)) = true := by decide +kernel
theorem hi_ok : clChk hiCode hiP (gt7 hiI) = true := by decide +kernel
theorem eq_ok : clChk eqCode loP eqC = true := by decide +kernel
theorem clS_ok : stFree none (loP.S []) = true ∧ stFree none (hiP.S []) = true := by decide +kernel

@[expose] public section

/-- The regions of a closure's run: the frame of `try_from_fn`, the closure's environment, its scalar, and the word `half`. -/
abbrev bsC (y : Cx) (C W H : BitVec 64) : List (BitVec 64 × Nat) := [(rspOf y.m0 - 288#64, 296), (C, 16), (W, 24), (H, 8)]

/-- The scalars `f` below `n` at `A`, 24 bytes each, among the bytes that the code reads. -/
structure RowAt (y : Cx) (A : BitVec 64) (n : Nat) (f : Nat → F192) : Prop where
  obj : ∀ i < n, Obj y (off A (24 * i)) 24
  val : ∀ i < n, ∀ c < 3, WAt y.m0.dmem (off A (24 * i)) (8 * c) (limb (f i) c)

end

public section

variable [Host] {y : Cx} {C H A : BitVec 64} {i kc : Nat} {v : F192} {st : MachineState}

/-- **A closure's run**, its panic excluded. -/
theorem clo_run {code : List Directive} {al : Sym} {ws : List Write} {c : SBool} {W : BitVec 64} (hp : Placed code kc) (hck : clChk code (clP al ws) c = true)
    (hst : stFree none ((clP al ws).S []) = true) (hg : Good y) (hf : y.fsz = 288) (oC : Obj y C 16) (oH : Obj y H 8) (oW : Obj y W 24)
    (vW : ∀ c < 3, WAt y.m0.dmem W (8 * c) (limb v c)) (hpc : st.pc = Host.addrOf (kc + 0)) (h : CloPre y C i st.data)
    (hal : al.eval ((clP al ws).env (bsC y C W H) st.data) = W) (hc : c.eval ((clP al ws).envR (bsC y C W H) st.data kc 0) = false)
    (hw : ∀ w ∈ ws, ∀ i < w.n, st.data.dmem.get? (((clP al ws).env (bsC y C W H) st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval ((clP al ws).env (bsC y C W H) st.data)) i)) : Eventually (step1 Host.exe) (CloPost y v st) st := by
  have hr : Rgs y (clP al ws) (bsC y C W H) := by
    refine ⟨by rw [hf]; rfl, by simp [clP], fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    · have hi : i < 4 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> cases hb <;> assumption
    · have hi : i < 4 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> exact absurd (by simp [clP]) hro
    · have hi : i < 4 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> exact absurd (by simp [clP]) hro
  have hwf := hr.wf hg h.kept
  have hS : PSt (clP al ws) (bsC y C W H) kc 0 st.data [] (limbN fun _ ↦ v) clT0 st := by
    refine hr.start hg h.kept hpc ⟨rfl, rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) ?_ hw (fun _ hm ↦ by cases hm) ?_
    · simp only [clP, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨h.rsp.trans (BitVec.add_zero _).symm, h.rdi, h.rsi.trans (BitVec.add_zero _).symm⟩
    · simp only [clP, List.mem_singleton, forall_eq]
      exact hal.trans (BitVec.add_zero _).symm
    · intro e he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      have hc := List.mem_range.1 hc
      rw [show nmT c = nmT (3 * 0 + c) by rw [Nat.mul_zero, Nat.zero_add], den_nm _ _ hc, Ph.at_mem (n := 24) (a := W) hwf rfl (by omega)]
      refine (word_congr fun j hj ↦ h.same _ fun hx ↦ ?_).trans (vW c hc).word
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact (hg.reads _ (oW.2.2 _ (by omega))).2.1 (ProverAsm.Runtime.BarFix.toRet hx)
  unfold clChk at hck
  split at hck
  · rename_i c1 S1 j c2 S a hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hck
    obtain ⟨t, h1, h1'⟩ := any_some h1
    refine hS.walkR lift1 hp in_true 0 hst hrun ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hcs, _⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc'⟩ ↦ .done _ ?_, trivial⟩
    · exact absurd (hc.symm.trans hcs.1) Bool.false_ne_true
    have hT := sameT_den h1' (v := fun g ↦ (clP al ws).at (bsC y C W H) st'.data g) (tab_eqR hS hm h1)
    have d := didR (ch := clCh) (L := [(8, 32)]) (W := fun _ ↦ False) hr hg hS hst hm h2 h3 (by simp [clP]) (by simp [clP])
    have hb := hg.rsp; have hro := hg.room
    rw [hf] at hro
    have e0 : (rspOf y.m0 - 288#64).toNat = (rspOf y.m0).toNat - 288 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 288) (by omega)
    have e8 : (rspOf y.m0 - 288#64 + 8#64).toNat = (rspOf y.m0).toNat - 288 + 8 := by
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 8) (by omega), e0]
    refine ⟨?_, ?_, fun r hr ↦ d.regs r ?_, d.df, d.kept, d.same.mono fun a ha ↦ ?_, fun c hc ↦ ?_⟩
    · rw [show st'.pc = _ from hpc']
      show Int64.ofBitVec (((clP al ws).envR (bsC y C W H) st.data kc 0).load 0 0 8) = _
      rw [load_word (env := (clP al ws).envR (bsC y C W H) st.data kc 0) (wfR hwf) (r := 0) (n := 296) rfl (by decide), ← h.rsp, BitVec.add_zero]
      rfl
    · refine (hm.regs .rsp _ h4).trans ?_
      rw [h.rsp]
      rfl
    · cases r <;> first | exact absurd hr (by decide) | simp [clCh]
    · rcases ha with ha | ⟨q, hq, h6, h7⟩
      · exact ha.elim
      · obtain rfl := List.mem_singleton.1 hq
        rw [hf] at h6 h7
        refine (NativeRustcX64.Sym.inRange_iff (by rw [e8]; omega)).2 ?_
        rw [e8]
        simp only at h6 h7
        omega
    · have h6 := hT _ (List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩)
      simp only at h6
      rw [show nmT c = nmT (3 * 0 + c) by rw [Nat.mul_zero, Nat.zero_add], den_nm _ _ hc, Ph.at_mem (wf_next hwf hm) (n := 296) (a := rspOf y.m0 - 288#64) rfl (by omega)] at h6
      exact WAt.of (fun t ht ↦ by
        have := (wf_next hwf hm).mapped 0 (rspOf y.m0 - 288#64) 296 rfl (8 + 8 * c + t) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this) h6
  · cases hck

omit [Host] in
/-- A word that the code only reads, in a closure's environment. -/
theorem clo_word (hg : Good y) (h : CloPre y C i st.data) {a w : BitVec 64} {n o : Nat} (oa : Obj y a n) (ho : o + 8 ≤ n) (hw : WAt y.m0.dmem a o w) :
    WAt st.data.dmem a o w := hw.of_agree fun t ht ↦ h.same _ fun hx ↦ (hg.reads _ (oa.2.2 _ (by omega))).2.1 (ProverAsm.Runtime.BarFix.toRet hx)

section
variable {al : Sym} {ws : List Write} {W : BitVec 64}

omit [Host] in
theorem clo_load (hg : Good y) (hf : y.fsz = 288) (oC : Obj y C 16) (oH : Obj y H 8) (oW : Obj y W 24) (h : CloPre y C i st.data) {r o n : Nat} {a w : BitVec 64}
    (hb : (bsC y C W H)[r]? = some (a, n)) (oa : Obj y a n) (ho : o + 8 ≤ n) (hw : WAt y.m0.dmem a o w) :
    ((clP al ws).env (bsC y C W H) st.data).load r o 8 = w := by
  have hr : Rgs y (clP al ws) (bsC y C W H) := by
    refine ⟨by rw [hf]; rfl, by simp [clP], fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    · have hi : i < 4 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> cases hb <;> assumption
    · have hi : i < 4 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> exact absurd (by simp [clP]) hro
    · have hi : i < 4 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> exact absurd (by simp [clP]) hro
  rw [load_word (env := (clP al ws).env (bsC y C W H) st.data) (hr.wf hg h.kept) hb ho]
  exact (clo_word hg h oa ho hw).word

omit [Host] in
theorem row_off (A : BitVec 64) (j : Nat) : BinOp.apply .add .W64 A (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) 2#64)) 8#64) =
    off A (24 * j) := by
  simp only [BinOp.apply, low_W64, ext_W64, off]
  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 2
  omega

omit [Host] in
theorem rowAt_ev [Kraken.Labels] {env : Env} {s : Sym} {j : Nat} (h1 : env.load 1 0 8 = A) (hs : s.eval env = BitVec.ofNat 64 j) : (rowAt s).eval env = off A (24 * j) := by
  simp only [rowAt, Sym.eval]
  rw [h1, hs]
  exact row_off A j

omit [Host] in
theorem gt7_ev [Kraken.Labels] {env : Env} {s : Sym} {j : Nat} (hs : s.eval env = BitVec.ofNat 64 j) (hj : j < 8) : (gt7 s).eval env = false := by
  simp only [gt7, SBool.eval, CmpOp.apply, low_W64, hs, Sym.eval]
  interval_cases j <;> rfl

/-- **`|i| v[i]`**. -/
theorem lo_clo {l : Label} {half n : Nat} {f : Nat → F192} (hp : Placed loCode kc) (hl : Kraken.label! l = Host.addrOf (kc + 0)) (hg : Good y) (hf : y.fsz = 288) (oC : Obj y C 16) (oH : Obj y H 8)
    (wA : WAt y.m0.dmem C 0 A) (hh : half ≤ 4) (hn : half ≤ n) (ho : RowAt y A n f) : Clo y l C half f := fun i hi st hpc h ↦ by
  have oW := ho.obj i (by omega)
  have e1 := clo_load (al := rowAt (.reg .rdx)) (ws := []) hg hf oC oH oW h (r := 1) rfl oC (by decide) wA
  exact clo_run hp lo_ok clS_ok.1 hg hf oC oH oW (ho.val i (by omega)) (hpc.trans hl) h (rowAt_ev e1 h.rdx) (gt7_ev (j := i) h.rdx (by omega)) (fun _ hm ↦ by cases hm)

/-- **`|i| v[half + i]`**. -/
theorem hi_clo {l : Label} {half : Nat} {f : Nat → F192} (hp : Placed hiCode kc) (hl : Kraken.label! l = Host.addrOf (kc + 0)) (hg : Good y) (hf : y.fsz = 288) (oC : Obj y C 16) (oH : Obj y H 8)
    (wA : WAt y.m0.dmem C 0 A) (wH : WAt y.m0.dmem C 8 H) (hv : WAt y.m0.dmem H 0 (BitVec.ofNat 64 half)) (hh : half ≤ 4) (ho : RowAt y A 8 f) :
    Clo y l C half (fun i ↦ f (half + i)) := fun i hi st hpc h ↦ by
  have oW := ho.obj (half + i) (by omega)
  have e1 := clo_load (al := rowAt hiI) (ws := [⟨1, 8, 8, .ptr 3 0⟩]) hg hf oC oH oW h (r := 1) rfl oC (by decide) wA
  have e3 := clo_load (al := rowAt hiI) (ws := [⟨1, 8, 8, .ptr 3 0⟩]) hg hf oC oH oW h (r := 3) rfl oH (by decide) hv
  have e2 : (hiP.env (bsC y C (off A (24 * (half + i))) H) st.data).regs .rdx = BitVec.ofNat 64 i := h.rdx
  have ei : hiI.eval (hiP.env (bsC y C (off A (24 * (half + i))) H) st.data) = BitVec.ofNat 64 (half + i) := by
    simp only [Sym.eval]
    rw [e3, e2]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  refine clo_run hp hi_ok clS_ok.2 hg hf oC oH oW (ho.val _ (by omega)) (hpc.trans hl) h (rowAt_ev e1 ei) (gt7_ev (j := half + i) ei (by omega)) ?_
  intro w hw t ht
  obtain rfl := List.mem_singleton.1 hw
  refine (clo_word hg h oC (by decide) wH t ht).trans ?_
  show some (Sym.byteOf H t) = some (Sym.byteOf (H + 0#64) t)
  rw [BitVec.add_zero]

/-- **`|i| eqr[i]`**. -/
theorem eq_clo {l : Label} {half n : Nat} {f : Nat → F192} (hp : Placed eqCode kc) (hl : Kraken.label! l = Host.addrOf (kc + 0)) (hg : Good y) (hf : y.fsz = 288) (oC : Obj y C 16) (oH : Obj y H 8)
    (wA : WAt y.m0.dmem C 0 A) (wN : WAt y.m0.dmem C 8 (BitVec.ofNat 64 n)) (hN : n < 2 ^ 64) (hn : half ≤ n) (ho : RowAt y A n f) : Clo y l C half f := fun i hi st hpc h ↦ by
  have oW := ho.obj i (by omega)
  have e1 := clo_load (al := rowAt (.reg .rdx)) (ws := []) hg hf oC oH oW h (r := 1) rfl oC (by decide) wA
  have e3 := clo_load (al := rowAt (.reg .rdx)) (ws := []) hg hf oC oH oW h (r := 1) rfl oC (by decide) wN
  have e2 : (loP.env (bsC y C (off A (24 * i)) H) st.data).regs .rdx = BitVec.ofNat 64 i := h.rdx
  refine clo_run hp eq_ok clS_ok.1 hg hf oC oH oW (ho.val i (by omega)) (hpc.trans hl) h (rowAt_ev e1 h.rdx) ?_ (fun _ hm ↦ by cases hm)
  show (!(CmpOp.apply .ult .W64 ((loP.env (bsC y C (off A (24 * i)) H) st.data).regs .rdx) ((loP.env (bsC y C (off A (24 * i)) H) st.data).load 1 8 8))) = false
  rw [e2, e3]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  simp; omega

end

end

end ProverAsm.Bus.X64.Table.Small
