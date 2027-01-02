module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.SkHeld
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Vars
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ObjWalk
import ProverAsm.Heavy

/-!
# `RowMaps::new` in `prove_layer`: the sizes, up to the call of `eq_table` (x86-64)

- `AtL.divb`: the division of a byte at a place;
- `toMA`: `3666` to the division of `24` by the depth at `3685`; `toMB`: from it to the call of `eq_table` on the skip rounds' challenges. Each walk's check.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile
open Round

set_option Elab.async false

@[expose] public section

/-- The instances' number of variables, from the byte at `1392`. -/
def nLogS : Sym := .bin .and .W32 (fL 1392) (.lit 63)

/-- The rows of a segment of the first table. -/
def mS : Sym := .bin .and .W64 (.lit 72057594037927934) (.bin .shr .W64 (.bin .shl .W64 (.lit 1) nLogS) (.lit 8))

/-- **From `3666`.** Region `1` is the witness's `88` bytes. The depth, at `352`, is `12`. -/
def sMA : SState := sS [] [] [88] [] [(fL 384, 1, 0)] [] [] [⟨0, 368, 8, .lit 12⟩] []

/-- At the division. -/
def toMA : To where
  stop := .at 3685
  regs := [(.rax, .un (.zext .W8) .W32 (.bin .merge .W8 (.load 1 80 8) (.lit 24))), (.rcx, nLogS), (.rdx, .lit 12), (.r14, mS), (.r13, .reg .r13)]
  words := [(0, 656, .load 1 80 8)]
  fr := [(656, 664)]

/-- The segments' logarithm, from the quotient in AL. -/
def segS : Sym := .bin .sub .W64 (.lit 64) (.un .clz .W64 (.bin .sub .W64 (.un (.zext .W8) .W32 (.reg .rax)) (.lit 1)))

/-- The words of the table. -/
def tabS : Sym := .bin .mul .W64 (.bin .shl .W64 (.reg .r14) segS) (.lit 4800)

/-- The code's test that the scratch has room for the table. -/
def fitS : SBool := .cmp .ult .W64 (.load 1 16 8) tabS

/-- **From `3686`.** Region `1` is the scratch's `48` bytes. -/
def sMB : SState := sS [] [] [48] [] [(.reg .r13, 1, 0)] [] [] [] []

/-- At the call of `eq_table`. -/
def toMB : To where
  stop := .call ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel 3711
  rsp := 8
  regs := [(.rdi, .ptr 0 49872), (.rsi, fL 1440), (.rdx, fL 1448), (.r14, .reg .r14)]
  words := [(0, 832, tabS), (0, 672, .bin .sub .W64 (.load 1 16 8) tabS), (0, 800, segS), (0, 1408, .reg .rcx), (0, 1056, .load 1 8 8), (0, 480, .load 1 32 8), (0, 432, .load 1 40 8)]
  fr := [(832, 840), (672, 680), (800, 808), (1408, 1416), (1056, 1064), (480, 488), (432, 440)]
  conds := [(fitS, false)]

/-- At the cold block of the test. -/
def toMBd : To where
  stop := .at 10115
  fr := [(832, 840), (672, 680)]
  conds := [(fitS, true)]

end

public section

theorem maRun : ∃ lv, run code jumpTargets [3685] 3666 sMA = some lv ∧ lv.all (fun lf ↦ [toMA].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem mbRun : ∃ lv, run code jumpTargets [10115] 3686 sMB = some lv ∧ lv.all (fun lf ↦ [toMB, toMBd].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem code_3685 : ProverProveLayer.code[3685]? = some (divbDir .rdx) := by heavy_decide

variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {i : Nat} {st : MachineState}

/-- **The division of a byte at a place**: AX by DL, the quotient in AL. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.AtL.divb {code : List Directive} (hp : Placed code k) (he : LEntry c) (H : AtL k c lines bl sp pf pv σ i st) (hc : code[i]? = some (divbDir .rdx)) {u v : Nat}
    (hax : low .W16 (reg st.data .rax) = BitVec.ofNat 16 u) (hdx : low .W8 (reg st.data .rdx) = BitVec.ofNat 8 v) (hu : u < 2 ^ 16) (hv : 0 < v ∧ v < 2 ^ 8) (hq : u / v < 256) {R : MachineState → Prop}
    (cont : ∀ st', AtL k c lines bl sp pf pv σ (i + 1) st' → (∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) → (reg st'.data .rax).setWidth 8 = BitVec.ofNat 8 (u / v) →
      (∀ r, r ≠ .rax → reg st'.data r = reg st.data r) → Reaches st st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [] (vals [])
  have hm : Match env (init []) st.data := match_ofMachine trivial trivial trivial trivial trivial
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + i) := H.pc
  subst hpc
  have h1 : d.regs.get (.low .rax .W16) = BitVec.ofNat 16 u := (get_low ..).trans hax
  have h2 : d.regs.get (.low .rdx .W8) = BitVec.ofNat 8 v := (get_low ..).trans hdx
  have n1 : (d.regs.get (.low .rax .W16)).toNat = u := by rw [h1]; exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hu)
  have n2 : (d.regs.get (.low .rdx .W8)).toNat = v := by rw [h2]; exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hv.2)
  refine (eventually_reaches (step_divb (placed_infix hp hc) hm (fun h ↦ absurd ((congrArg BitVec.toNat h).symm.trans n2) (Nat.ne_of_lt hv.1)) (by rw [n1, n2]; exact hq))).bind fun st' ⟨⟨a1, a2, a3, _, _, a6⟩, hre⟩ ↦ ?_
  have hd : ∀ q, st'.data.dmem.get? q = d.dmem.get? q := fun q ↦ by rw [a6]
  have hr : ∀ r, r ≠ .rax → reg st'.data r = reg d r := fun r n ↦ a2.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl n)
  have hR : LRun c lines bl sp pf pv σ st'.data := H.run.write he (fun q hq ↦ by rw [hd]; exact hq) (Wk := fun _ ↦ False) (fun q _ ↦ hd q) fun _ h ↦ h.elim
  refine cont st' ⟨⟨(hr .rsp (by decide)).trans H.rsp, (hr .rbp (by decide)).trans H.rbp, a2.df.trans H.df, fun p hp ↦ (H.saved p hp).of_agree fun i _ ↦ hd _, hR⟩, a1⟩ hd ?_ hr hre
  exact a3.trans (by rw [n1, n2])

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.AtL.divb
