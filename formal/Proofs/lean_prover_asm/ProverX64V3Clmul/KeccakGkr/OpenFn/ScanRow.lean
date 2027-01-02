module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Inputs
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanModel
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Inputs
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# One slot of the scan (x86-64)

The code looks for a slot of the inputs' weights that has a nonzero weight, `64` weights for each slot, two weights at a time. It has this loop twice: at directive `79`, before the first weighted slot, and at `297`, after it.

- `RowW`: the walk of one turn of the loop, from `a`, with its ends: `z`, where the slot has no weight, and `nz`, where it has one;
- `row_scan`: the loop.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverAsm.Model.KeccakGkr (or3_eq_zero_iff)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- What the loop keeps: all registers but its counter and its scratch. -/
abbrev rowK : List Reg64 := [.rax, .rbx, .rcx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The six words of two weights. -/
def rowW : List Write := [⟨1, 0, 8, .var 2⟩, ⟨1, 8, 8, .var 3⟩, ⟨1, 16, 8, .var 4⟩, ⟨1, 24, 8, .var 5⟩, ⟨1, 32, 8, .var 6⟩, ⟨1, 40, 8, .var 7⟩]

/-- The state at the loop's head. -/
abbrev rowS : SState := gS0 [48] [1] [(.rdx, .var 1)] rowW [(.bin .add .W64 (.reg .rcx) (.var 1), 1, 40)]

/-- The test of a weight's three words. -/
def zS (a b d : Nat) : SBool := .cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.var a) (.var b)) (.var d)) (.lit 0)

/-- The ends of a turn: the loop is done; not done, the first weight is not zero; the next turn; the second weight is not zero. -/
def toDone (z : Nat) : To where
  stop := .at z
  regs := same rowK

def toNz1 (nz : Nat) : To where
  stop := .at nz
  regs := same rowK
  conds := [(.not (zS 3 2 4), true), (.cmp .eq .W64 (.var 1) (.lit 1536), false)]

def toTurn (a : Nat) : To where
  stop := .at a
  regs := (.rdx, .bin .add .W64 (.var 1) (.lit 48)) :: same rowK
  conds := [(zS 6 5 7, true), (.not (zS 3 2 4), false), (.cmp .eq .W64 (.var 1) (.lit 1536), false)]

def toNz2 (nz : Nat) : To where
  stop := .at nz
  regs := same rowK
  conds := [(zS 6 5 7, false), (.cmp .eq .W64 (.var 1) (.lit 1536), false)]

/-- The turn that is not done. -/
abbrev rowDead : List (SBool × Bool) := [(.cmp .eq .W64 (.var 1) (.lit 1536), true)]

/-- **A turn of the loop at `a`**, with the ends `z` and `nz`; and its end, with the counter at `1536`. -/
def RowW (a z nz : Nat) : Prop :=
  (∃ lv, run code jumpTargets [a, z, nz] a rowS = some lv ∧ lv.all (fun lf ↦ deadLf rowDead lf || [toNz1 nz, toTurn a, toNz2 nz].any (·.ok lf)) = true) ∧
    ∃ lv, run code jumpTargets [a, z, nz] a (gS0 [] [] [(.rdx, .lit 1536)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toDone z].any (·.ok lf)) = true

end

public section

sym_walk kRowA := run code jumpTargets [79, 93, 250] 79 rowS
sym_walk kRowA' := run code jumpTargets [79, 93, 250] 79 (gS0 [] [] [(.rdx, .lit 1536)] [])
theorem rowA : RowW 79 93 250 := ⟨⟨_, kRowA, by heavy_decide⟩, _, kRowA', by heavy_decide⟩
sym_walk kRowB := run code jumpTargets [297, 310, 317] 297 rowS
sym_walk kRowB' := run code jumpTargets [297, 310, 317] 297 (gS0 [] [] [(.rdx, .lit 1536)] [])
theorem rowB : RowW 297 310 317 := ⟨⟨_, kRowB, by heavy_decide⟩, _, kRowB', by heavy_decide⟩

/-- A weight is zero when its words are, as the code tests them. -/
theorem zS_eval [Kraken.Labels] {env : Env} {a b d : Nat} {x : E} (ha : env.vars a = (lE x).c1) (hb : env.vars b = (lE x).c0) (hd : env.vars d = (lE x).c2) : (zS a b d).eval env = decide (x = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .or .W64 (env.vars a) (env.vars b)) (env.vars d)) 0 = _
  rw [ha, hb, hd]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  refine (or3_eq_zero_iff _ _ _).trans ⟨fun ⟨h1, h2, h3⟩ ↦ ofE_inj ?_, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩
  rw [ofE_zero]
  generalize lE x = y at *
  obtain ⟨y0, y1, y2⟩ := y
  cases h1; cases h2; cases h3
  rfl

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {R : MachineState → Prop}

/-- **The loop over slot `s`**, from its turn `m` on, the first `2 m` weights zero. -/
theorem row_scan (hp : Placed code k) (he : OEntry c) {a z nz : Nat} (hw : RowW a z nz) {inP : BitVec 64} (hb : inB inP ∈ bl) {f : Nat → E} {s : Nat} (hs : s < 64) (n : Nat) : ∀ {m : Nat} {st : MachineState}, n + m = 32 →
    AtL k c lines bl sp' pf' pv σc a st → EsF st.data.dmem inP 4096 f → reg st.data .rcx = inP + BitVec.ofNat 64 (1536 * s + 40) → reg st.data .rdx = BitVec.ofNat 64 (48 * m) → (∀ i < 2 * m, f (64 * s + i) = 0) →
    (∀ st', AtL k c lines bl sp' pf' pv σc z st' → Ke c rowK [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' → (∀ i < 64, f (64 * s + i) = 0) → Eventually (step1 Host.exe) R st') →
    (∀ st', AtL k c lines bl sp' pf' pv σc nz st' → Ke c rowK [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' → (∃ i < 64, f (64 * s + i) ≠ 0) → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  induction n with
  | zero =>
    intro m st hm H hE hcx hdx hz c0 c1
    have hm : m = 32 := by omega
    subst hm
    exact H.goW hp he [] (fun _ ↦ 0) hw.2 trivial rfl trivial (ap_ro (by simp)) ⟨hdx, trivial⟩ trivial trivial trivial trivial trivial ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩
      ⟨fun st' H' W ↦ c0 st' H' (W.kf fun r hr ↦ List.mem_map_of_mem hr) hz, trivial⟩
  | succ n ih =>
    intro m st hm H hE hcx hdx hz c0 c1
    have hp0 : inP + BitVec.ofNat 64 (1536 * s + 48 * m) = inP + BitVec.ofNat 64 (24 * (64 * s + 2 * m)) := by congr 2; omega
    have hr := (H.run.block_reg he hb).sub (o := 1536 * s + 48 * m) (k := 48) (by decide) (by show 1536 * s + 48 * m + 48 ≤ 98304; omega)
    obtain ⟨a0, a1, a2⟩ := (hE (64 * s + 2 * m) (by omega)).at3
    obtain ⟨b0, b1, b2⟩ := (hE (64 * s + 2 * m + 1) (by omega)).at3
    have hw6 : ∀ (o v : Nat) (i j : Nat), 24 * i + j = 1536 * s + 48 * m + o → WordAt st.data.dmem (inP + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) 8 v → WordAt st.data.dmem (inP + BitVec.ofNat 64 (1536 * s + 48 * m) + BitVec.ofNat 64 o) 8 v :=
      fun o v i j e h ↦ by rw [Prove.add_add_ofNat] at h ⊢; rw [← e]; exact h
    have n24 : ∀ i, i < 64 → f (64 * s + i) ≠ 0 → ∃ i < 64, f (64 * s + i) ≠ 0 := fun i hi h ↦ ⟨i, hi, h⟩
    have h1536 : ¬ 48 * m = 1536 := by omega
    refine H.goW hp he [(inP + BitVec.ofNat 64 (1536 * s + 48 * m), 48)] (vals [0, BitVec.ofNat 64 (48 * m), (lE (f (64 * s + 2 * m))).c0, (lE (f (64 * s + 2 * m))).c1, (lE (f (64 * s + 2 * m))).c2,
        (lE (f (64 * s + 2 * m + 1))).c0, (lE (f (64 * s + 2 * m + 1))).c1, (lE (f (64 * s + 2 * m + 1))).c2]) hw.1 ⟨rfl, trivial⟩ rfl ⟨hr, trivial⟩ (ap_ro (by simp)) ⟨hdx, trivial⟩
      ⟨hw6 0 _ _ 0 (by omega) a0, hw6 8 _ _ 8 (by omega) a1, hw6 16 _ _ 16 (by omega) a2, hw6 24 _ _ 0 (by omega) b0, hw6 32 _ _ 8 (by omega) b1, hw6 40 _ _ 16 (by omega) b2, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
      ⟨(fun q h ↦ absurd h (heap0 rfl)), (fun q h ↦ absurd h (heap0 rfl)), (fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 (48 * m)) = inP + BitVec.ofNat 64 (1536 * s + 48 * m) + BitVec.ofInt 64 40
      rw [hcx, addp_apply, show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 by decide, Prove.add_add_ofNat]
      congr 2; omega
    · show CmpOp.apply .eq .W64 (BitVec.ofNat 64 (48 * m)) (BitVec.ofNat 64 1536) ≠ true
      simp only [CmpOp.apply, low_W64, ne_eq, beq_iff_eq]
      exact fun h ↦ by have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
    · refine c1 st' H' (W.kf fun r hr ↦ List.mem_map_of_mem hr) (n24 (2 * m) (by omega) ?_)
      have h := W.conds (.not (zS 3 2 4), true) (by simp [toNz1])
      rw [ev_not, zS_eval (x := f (64 * s + 2 * m)) rfl rfl rfl] at h
      simpa using h
    · have h1 := W.conds (zS 6 5 7, true) (by simp [toTurn])
      have h2 := W.conds (.not (zS 3 2 4), false) (by simp [toTurn])
      rw [zS_eval (x := f (64 * s + 2 * m + 1)) rfl rfl rfl] at h1
      rw [ev_not, zS_eval (x := f (64 * s + 2 * m)) rfl rfl rfl] at h2
      have K : Ke c rowK [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' := W.kf fun r hr ↦ List.mem_cons_of_mem _ (List.mem_map_of_mem hr)
      have hE' : EsF st'.data.dmem inP 4096 f := hE.same (K.blk he H.run (bl' := [inB inP]) (fun b hb' ↦ by rw [List.mem_singleton.mp hb']; exact hb) fun _ _ _ _ ↦ ⟨id, id⟩) (List.mem_singleton_self _) (show 24 * 4096 ≤ 98304 by decide)
      refine ih (m := m + 1) (by omega) H' hE' ((K.regs .rcx (by simp)).trans hcx) ?_ (fun i hi ↦ ?_) (fun st2 H2 K2 h ↦ c0 st2 H2 (K.tf K2) h) fun st2 H2 K2 h ↦ c1 st2 H2 (K.tf K2) h
      · refine (W.regs (.rdx, .bin .add .W64 (.var 1) (.lit 48)) (by simp [toTurn])).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 (48 * m)) (BitVec.ofNat 64 48) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_add]
        rfl
      · rcases (by omega : i < 2 * m ∨ i = 2 * m ∨ i = 2 * m + 1) with h | rfl | rfl
        · exact hz i h
        · simpa using h2
        · simpa [Nat.add_assoc] using h1
    · refine c1 st' H' (W.kf fun r hr ↦ List.mem_map_of_mem hr) (n24 (2 * m + 1) (by omega) ?_)
      have h := W.conds (zS 6 5 7, false) (by simp [toNz2])
      rw [zS_eval (x := f (64 * s + 2 * m + 1)) rfl rfl rfl] at h
      simpa [Nat.add_assoc] using h

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.row_scan
