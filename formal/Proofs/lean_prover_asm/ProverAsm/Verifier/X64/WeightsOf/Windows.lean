module

public import ProverAsm.Verifier.X64.WeightsOf.Contract
public import ProverAsm.Verifier.X64.WeightsOf.WindowsCode
public import Bridge.ProverAsm.Statement.Build.X64
import Elf.X64.Sym.LinSound
import ProverAsm.Bus.X64.Sret.Bufs
import ProverAsm.Model.KeccakGkr.Verifier.Equiv
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.DispatchRt
import ProverX64V3Clmul.Runtime.Common
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Heavy

/-!
# The window functions of `verifier::keccak`

- `outputWindows_fn`, `inputWindows_fn`: each meets `WindowFnSpec`, its table at its label.
- `outputWindows_table`, `inputWindows_table`: the tables' bytes are the model's windows. `outputWindows_fit`, `inputWindows_fit`: each window lies in the weights' bits and in a word.
-/

namespace ProverAsm.Verifier.X64

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.KeccakGkr.Stage ProverAsm.Model.KeccakGkr.Verifier

set_option Elab.async false

public section

section
variable [Host] {code : List Directive} {k S n w : Nat} {tab f : Label} {wins : Nat → List Window} {s0 s1 s2 : SState} {st1 st2 : Stop} {c0 c1 : SBool} {cs1 cs2 : List (SBool × Bool)} {m0 : MachineData}

/-- **A function with such a walk meets `WindowFnSpec`.** -/
theorem windows_fn (hp : Placed code k) (hlab : code[0]? = some (.label f)) (hn : 0 < n ∧ n < 2 ^ 32) (hS : 8 ≤ S)
    (hw : run code (jumpTable code) [] 0 (wcut tab n).S = some [⟨[(hiC n, true)], s0, .stuck 21⟩, ⟨[(lenC n, true), (hiC n, false)], s1, .stuck 17⟩, ⟨[(lenC n, false), (hiC n, false)], s2, .ret (.var 16)⟩])
    (hex : exitOk 8 (wcut tab n).toCut s2 (.var 16) [(0, 0, 8)] = true) (hax : s2.reg .rax = some (.bin .add .W64 (.bin .shl .W64 (.var 5) (.lit 6)) (.label tab))) (hdx : s2.reg .rdx = some (lenS n)) :
    WindowFnSpec S (addrOf tab) wins n f := by
  intro w hwn m0 ⟨⟨hS0, hS1, hS2⟩, hdf, hdi, ⟨hnw, ht⟩, hro⟩
  have hl : Kraken.label! f = Host.addrOf (k + 0) := hp.label (j := 0) hlab
  rw [hl, Nat.add_zero]
  have hsz : ∀ {r : Nat} {b : BitVec 64} {c : Nat}, ((wcut tab n).regions (entryG m0 8 [(tab, 72 * n)]))[r]? = some (b, c) → r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 8 ∧ c = 16 ∨ r = 1 ∧ b = addrOf tab ∧ c = 72 * n := by
    intro r b c h
    match r, h with
    | 0, h => cases h; exact .inl ⟨rfl, rfl, rfl⟩
    | 1, h => cases h; exact .inr ⟨rfl, rfl, rfl⟩
  have hlo : (rspOf m0 - BitVec.ofNat 64 8).toNat = (rspOf m0).toNat - 8 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have hloS : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have stk : ∀ i < 16, scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hloS]; omega), hloS, toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
    omega
  have hwf : ((wcut tab n).envAt k (entryG m0 8 [(tab, 72 * n)]) m0).WFRo := by
    refine ⟨fun r b c h ↦ ?_, fun r b c h i hi ↦ ?_, fun r r' b b' c c' h1 hne h h' ↦ ?_⟩
    · rcases hsz h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [hlo]; omega
      · exact hnw
    · rcases hsz h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · have h1 := stk i hi
        unfold scratchRet InRange at h1
        have := hS2 _ h1
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      · exact (hro i hi).1
    · rcases hsz h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases hsz h' with ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl hne
        · refine ProverAsm.Runtime.Fragment.apart_of_disjoint (by decide) (by omega) (by unfold NoWrap; rw [hlo]; omega) hnw fun q hq hx ↦ ?_
          have h2 := stk (q - (rspOf m0 - BitVec.ofNat 64 8)).toNat hq
          rw [eq_add_off] at h2
          have h3 := (hro (q - addrOf tab).toNat hx).2
          exact h3 (by rw [show off (addrOf tab) (q - addrOf tab).toNat = q from eq_add_off]; exact h2)
      · exact absurd (by decide : 1 ∈ [1]) h1
  have hA := At2.entry2b (k := k) (m0 := m0) (fsz := 8) (rest := []) (labs := [(tab, 72 * n)]) (lw := []) (ret := 0) (ro := [1]) (bd := [(.var 5, n)]) (Out := fun _ ↦ False) (H := fun _ _ ↦ False) (P := fun _ _ ↦ True) hwf
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ _ _ _ _ _ h ↦ h) (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      show (entryG m0 8 [(tab, 72 * n)] 5).toNat < n
      rw [entryG_low (by decide)]
      show (reg m0 .rdi).toNat < n
      rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hwn) trivial
  set V := (wcut tab n).envAt k (entryG m0 8 [(tab, 72 * n)]) m0 with hE
  have v5 : V.vars 5 = BitVec.ofNat 64 w := (entryG_low (m0 := m0) (fsz := 8) (labs := [(tab, 72 * n)]) (j := 5) (by decide)).trans ((show fixedG m0 8 5 = reg m0 .rdi from rfl).trans hdi)
  obtain ⟨h2, hlen, -⟩ := ht w hwn
  have vl : (lenS n).eval V = BitVec.ofNat 64 (wins w).length := by
    have h1 : ((Sym.var 5).eval V * BitVec.ofNat 64 8).toNat = 8 * w := by
      rw [show (Sym.var 5).eval V = BitVec.ofNat 64 w from v5, ← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    show V.load 1 (64 * n + (BinOp.apply .mul .W64 ((Sym.var 5).eval V) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [NativeRustcX64.Sym.Lin.mul_apply, h1]
    exact Bus.X64.Sret.load_usize (a := addrOf tab) rfl hlen
  have hi0 : (hiC n).eval V = false := by
    have a1 : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have a2 : (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show (!CmpOp.apply .ult .W64 ((Sym.var 5).eval V) _ && !CmpOp.apply .eq .W64 ((Sym.var 5).eval V) _) = false
    rw [show (Sym.var 5).eval V = BitVec.ofNat 64 w from v5]
    show (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 (n - 1)) && !CmpOp.apply .eq .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 (n - 1))) = false
    simp only [CmpOp.apply, low_W64, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, beq_iff_eq, BitVec.ult]
    by_cases h : w = n - 1
    · exact .inr (by rw [h])
    · exact .inl (by rw [a1, a2]; omega)
  have le0 : (lenC n).eval V = false := by
    have a1 : (BitVec.ofNat 64 (wins w).length).toNat = (wins w).length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show (!CmpOp.apply .ult .W64 ((lenS n).eval V) _) = false
    rw [vl]
    show (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (wins w).length) (BitVec.ofNat 64 3)) = false
    simp only [CmpOp.apply, low_W64, Bool.not_eq_false', decide_eq_true_eq, BitVec.ult]
    rw [a1]
    show (wins w).length < 3
    omega
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st ⟨_, hc, _⟩ ↦ ?_, fun st ⟨_, hc, _⟩ ↦ ?_, fun st ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  · exact Bool.noConfusion (hi0.symm.trans hc.1 : false = true)
  · exact Bool.noConfusion (le0.symm.trans hc.1 : false = true)
  obtain ⟨e1, e2, e3⟩ := hA.fixed.exit hm hpc hex
  refine ⟨e1, e2, ?_, ?_, e3, hm.df.trans hdf, hm.kept_ro hwf, (hm.sameOutside_within hwf (lim := [(0, 0, 8)]) (by
    simp only [exitOk, Bool.and_eq_true] at hex; exact hex.2)).mono fun q hq ↦ ?_⟩
  · rw [show reg st.data .rax = _ from hm.regs .rax _ hax]
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 ((Sym.var 5).eval V) (BitVec.ofNat 64 6)) (addrOf tab) = _
    rw [show (Sym.var 5).eval V = BitVec.ofNat 64 w from v5, NativeRustcX64.Sym.Lin.shl_apply _ (by decide), NativeRustcX64.Sym.Lin.add_apply, BitVec.add_comm]
    show addrOf tab + BitVec.ofNat 64 w <<< 6 = off (addrOf tab) (64 * w)
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]
  · rw [show reg st.data .rdx = _ from hm.regs .rdx _ hdx]
    exact vl
  · obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hq
    obtain rfl := List.mem_singleton.mp hp'
    rcases hsz hb with ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · rw [hlo] at h1 h2
      unfold scratch
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hloS]; omega), hloS]
      simp only at h1 h2
      omega
    · cases h

/-- **`output_word_windows`.** -/
theorem outputWindows_fn (hp : Placed ProverX64V3Clmul.Verifier.KeccakOutputWordWindows.code k) (hS : 8 ≤ S) : WindowFnSpec S (addrOf outputWindowsTab) wins 36 outputWindowsLabel :=
  windows_fn hp rfl (by decide) hS wOut out_exit out_rax out_rdx

/-- **`input_word_windows`.** -/
theorem inputWindows_fn (hp : Placed ProverX64V3Clmul.Verifier.KeccakInputWordWindows.code k) (hS : 8 ≤ S) : WindowFnSpec S (addrOf inputWindowsTab) wins 27 inputWindowsLabel :=
  windows_fn hp rfl (by decide) hS wIn in_exit in_rax in_rdx

end

end

/-! ## The tables -/

open ProverAsm.Statement.Build.X64 (wordWindowsBytes)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- The word `v` is at `o` of the bytes `l`. -/
def wordIs (l : List UInt8) (o v : Nat) : Bool := (l.drop o).take 8 == wordBytes v.toUInt64 && Nat.blt v (2 ^ 64)

/-- The bytes `l` are a table of the windows `wins` of `N` words. -/
def tabIs (l : List UInt8) (N : Nat) (wins : Nat → List Window) : Bool :=
  (List.range N).all fun w ↦ Nat.ble (wins w).length 2 && wordIs l (64 * N + 8 * w) (wins w).length && (List.range (wins w).length).all fun i ↦
    let x := (wins w).getD i default
    wordIs l (64 * w + 32 * i) x.slot && wordIs l (64 * w + 32 * i + 8) x.fromBit && wordIs l (64 * w + 32 * i + 16) x.len && wordIs l (64 * w + 32 * i + 24) x.toBit

end

public section

theorem word_is {d : DataMem} {T : BitVec 64} {l : List UInt8} {o v : Nat} (h : BytesAt d T l) (hw : wordIs l o v = true) : UsizeAt d (off T o) v := by
  simp only [wordIs, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hw
  refine ⟨hw.2, fun i hi ↦ ?_⟩
  have e := hw.1
  have h8 : ((l.drop o).take 8).length = (wordBytes v.toUInt64).length := congrArg List.length e
  rw [List.length_take, List.length_drop] at h8
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h (o + i) (by omega)]
  refine congrArg some ?_
  have : (wordBytes v.toUInt64)[i] = ((l.drop o).take 8)[i]'(by rw [e]; exact hi) := by simp only [e]
  rw [this, List.getElem_take, List.getElem_drop]

theorem table_is {d : DataMem} {T : BitVec 64} {l : List UInt8} {N : Nat} {wins : Nat → List Window} (h : BytesAt d T l) (hn : NoWrap T (72 * N)) (ht : tabIs l N wins = true) : WindowTableAt d T wins N := by
  refine ⟨hn, fun w hw ↦ ?_⟩
  have := List.all_eq_true.mp ht w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨h1, word_is h h2, fun i hi ↦ ?_⟩
  have := List.all_eq_true.mp h3 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  exact ⟨word_is h this.1.1.1, word_is h this.1.1.2, word_is h this.1.2, word_is h this.2⟩

theorem windows_tables : tabIs (wordWindowsBytes keccakOutputWords outputWordWindows) 36 outputWordWindows = true ∧ tabIs (wordWindowsBytes keccakInputWords inputWordWindows) 27 inputWordWindows = true ∧
    (wordWindowsBytes keccakOutputWords outputWordWindows).length = 72 * 36 ∧ (wordWindowsBytes keccakInputWords inputWordWindows).length = 72 * 27 := by decide +kernel

/-- **Each window lies in the weights' bits and in a word.** -/
theorem outputWindows_fit : WindowsFit outputWordWindows 36 1600 := by unfold WindowsFit; decide +kernel
theorem inputWindows_fit : WindowsFit inputWordWindows 27 4096 := by unfold WindowsFit; decide +kernel

end

#guard_axioms outputWindows_fn
#guard_axioms inputWindows_fn
#guard_axioms table_is
#guard_axioms windows_tables
#guard_axioms outputWindows_fit
#guard_axioms inputWindows_fit

end ProverAsm.Verifier.X64
