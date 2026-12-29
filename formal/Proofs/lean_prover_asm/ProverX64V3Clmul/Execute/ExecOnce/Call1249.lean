module

public import ProverX64V3Clmul.Execute.ExecOnce.Call1229
public import ProverX64V3Clmul.Execute.ExecOnce.CallState
public import ProverX64V3Clmul.Execute.ExecOnce.MemPutSteps
import all ProverX64V3Clmul.Execute.ExecOnce.Walks8
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.ExecOnce.PostKit
import ProverX64V3Clmul.Runtime.Publish
import ProverX64V3Clmul.Runtime.Join
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from 1216 to the call of `walk::<Mem>` (1249)

With the flag `segments` clear, the code writes the stop `never` at `80(%rsp)` and calls `walk::<Mem>` with the
arguments that `segments::run` gets at 1229, and the stop's address at R9.

- `to_walk`: the walk to the call, with `SegIn`, R9 and the stop's word;
- `StopFree`, `stopFree_call`: the stop's 24 bytes are data memory, none of what the callee writes, off its stack.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (Cell)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem (WalkW)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)

@[expose] public section

/-- **The stop's 24 bytes at the frame's `88`**, at a call from `d` whose callee owns the blocks `bl`. -/
def StopFree [Kraken.Labels] (c : Call) (d : MachineData) (bl : List Region) : Prop :=
  Mapped d.dmem (c.fr.base + 88#64) 24 ∧ NoWrap (c.fr.base + 88#64) 24 ∧
    ∀ a, InRange (c.fr.base + 88#64) 24 a → ¬ WalkW d bl a ∧ ¬ scratchRet d c.S a

end

public section

/-- The flag is clear, so the call of `segments::run` is not reached. -/
private theorem flag_clear [Host] {E : Env} (h175 : E.vars 175 = 0#64)
    (hc : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 175) (.var 175)) (.lit 0)).eval E = false) : False := by
  simp only [SBool.eval, Sym.eval, h175] at hc
  revert hc
  decide

/-- Both ways to 1241 write nothing; the code there writes the return address and the stop's word. -/
theorem ok_walk :
    (edgeOk2 [] c1216 c1241 12 wv1216.S0 (lim0 ++ []) = true ∧ writesWithin wv1216.S0 (limF ++ []) = true) ∧
    (edgeOk2 [] c1216 c1241 12 wv1216.S1 (lim0 ++ []) = true ∧ writesWithin wv1216.S1 (limF ++ []) = true) ∧
    (writesWithin wv1216.S0 [(0, 0, 8), (0, 88, 92)] = true ∧ writesWithin wv1216.S1 [(0, 0, 8), (0, 88, 92)] = true) ∧
    (writesWithin wv1241.S0 [(0, 0, 8), (0, 88, 92)] = true ∧ writesWithin wv1241.S0 lim0 = true) ∧
    wroteAt 0 88 4 (.lit 0) wv1241.S0.mem = true := by
  decide +kernel

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {g0 g : Nat → BitVec 64} {st : MachineState}
  {bl : List Region} {M : DataMem → Prop} {u n used : Nat} {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64}
  {cells : Nat → Cell}

/-- **What a leaf keeps** that writes the return address and the stop's word only. -/
private theorem leaf_keeps (he : Entry c) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) (hw : writesWithin S [(0, 0, 8), (0, 88, 92)] = true)
    (hw0 : writesWithin S lim0 = true) :
    c.fr.Keeps d ∧ FrAbove c st.data.dmem d.dmem ∧
      ∀ σ' bl, c.fr.RtNow σ' bl st.data →
        c.fr.RtNow σ' bl d ∧ ∀ a, Held c bl a → d.dmem.get? a = st.data.dmem.get? a := by
  have hreg0 := region0 hrs hA
  refine ⟨hA.kept.trans (hm.kept_ro hA.wf), fun j h1 h2 ↦ ?_, fun σ' bl hrt ↦
    ⟨rtNow_leaf hA hrt hm hw0 (frame_writes he hrs hA hrt), fun a ha ↦
      held_leaf (st1 := ⟨d, 0⟩) he hrs hA hm hw0 hrt ha⟩⟩
  refine hm.sameOutside_within hA.wf hw _ fun ⟨q, hq, b, sz, hb, h3, h4⟩ ↦ ?_
  have hq0 : q.1 = 0 ∧ q.2.2 ≤ 92 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact ⟨rfl, by decide⟩
  rw [hq0.1] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg0.symm.trans hb))
  rw [frame_off he (o := j) (by omega)] at h3 h4
  have := hq0.2
  omega

/-- **From 1216 to the call of `walk::<Mem>`**, the flag clear (`h175`); and the state at 1241 with the walk's leaf from it to the call. -/
theorem to_walk (hp : Placed code k) (he : Entry c) (h175 : g 175 = 0#64) (hM : HeldM c bl M)
    (hA : AtD k c D c1216 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Kraken.label! ExecuteMem.entryLabel ∧
      retOf st'.data = Host.addrOf (k + 1250)) ∧ SegIn c st.data st'.data ∧
      (reg st'.data .r9 = c.fr.base + 88#64 ∧ WordAt st'.data.dmem (c.fr.base + 88#64) 4 0) ∧
      ∃ (st1 : MachineState) (g1 : Nat → BitVec 64), (∀ j, g1 j = g j) ∧
        AtD k c D c1241 (PMem c g0 bl M u h pt pg n used cells) g1 st1 ∧ SegIn c st1.data st'.data ∧
        Match (c1241.envAt k g1 st1.data) wv1241.S0 st'.data) st := by
  have hrs : c1216.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  have hrs1 : c1241.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  obtain ⟨o0, o1, ⟨w0, w1⟩, ⟨w2, w3⟩, hz⟩ := ok_walk
  -- From 1241, reached by a leaf that writes nothing.
  have next : ∀ {S : SState} {st1 : MachineState}, Match (c1216.envAt k g st.data) S st1.data →
      st1.pc = Host.addrOf (k + 1241) →
      (edgeOk2 [] c1216 c1241 12 S (lim0 ++ []) = true ∧ writesWithin S (limF ++ []) = true) →
      writesWithin S [(0, 0, 8), (0, 88, 92)] = true → Eventually (step1 Host.exe) (fun st' ↦
        (st'.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st'.data = Host.addrOf (k + 1250)) ∧
          SegIn c st.data st'.data ∧
          (reg st'.data .r9 = c.fr.base + 88#64 ∧ WordAt st'.data.dmem (c.fr.base + 88#64) 4 0) ∧
          ∃ (st1 : MachineState) (g1 : Nat → BitVec 64), (∀ j, g1 j = g j) ∧
            AtD k c D c1241 (PMem c g0 bl M u h pt pg n used cells) g1 st1 ∧ SegIn c st1.data st'.data ∧
            Match (c1241.envAt k g1 st1.data) wv1241.S0 st'.data) st1 := by
    intro S st1 hm hpc ho hw
    obtain ⟨-, f1, r1⟩ := leaf_keeps he hrs hA hm hw (edgeOk2_within ho.1)
    have hB := keep_edge he (A := c1216) (B := c1241) (mA := []) (mB := []) rfl rfl rfl rfl rfl rfl (σ := [])
      (by decide) ho hM hA hm hpc (fun _ _ ↦ fresh2_none (by decide)) fun q hq ↦ by cases hq
    refine At2.walk hp hB wv1241 ⟨rfl, trivial⟩ ⟨fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
    obtain ⟨k2, f2, r2⟩ := leaf_keeps he hrs1 hB hm' w2 w3
    have hreg0 := region0 hrs1 hB
    have at0 : ∀ {r : Reg64} {n : Nat}, wv1241.S0.reg r = some (.ptr 0 n) →
        reg st'.data r = c.fr.base + BitVec.ofNat 64 n := fun {r n} hr ↦ by
      rw [show reg st'.data r = _ from hm'.regs r _ hr]
      show (c1241.envAt k _ st1.data).base 0 + BitVec.ofInt 64 (n : Int) = _
      rw [Env.base_eq hreg0, BitVec.ofInt_natCast]
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := call_c1241_0
    have r8 : reg st'.data .r8 = c.vec := ?_
    have hS : SegIn c st1.data st'.data :=
      { rsp := (at0 (n := 0) g1).trans (BitVec.add_zero _)
        df := hm'.df
        rdi := at0 (n := 216) g2
        rsi := at0 (n := 600) g3
        rdx := at0 (n := 1496) g4
        rcx := at0 (n := 808) g5
        r8 := r8
        keeps := k2
        frame := f2
        rt := r2 }
    refine .done _ ⟨hpc',
      { hS with
        df := hS.df.trans hm.df
        frame := fun j h1 h2 ↦ (f2 j h1 h2).trans (f1 j h1 h2)
        rt := fun σ' bl hrt ↦
          let ⟨a1, a2⟩ := r1 σ' bl hrt
          let ⟨b1, b2⟩ := r2 σ' bl a1
          ⟨b1, fun a ha ↦ (b2 a ha).trans (a2 a ha)⟩ }, ⟨at0 (n := 88) g7, ?_⟩, st1, _, fun _ ↦ rfl, hB, hS, hm'⟩
    rotate_left
    · rw [show reg st'.data .r8 = _ from hm'.regs .r8 _ g6]
      show (c1241.envAt k _ st1.data).base 4 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (show (c1241.envAt k _ st1.data).regions[4]? = some (_, 24) from rfl),
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hB.fixed.regs .r9
    · have hb := hm'.bytesAt_write hreg0 (o := 88) (n := 4) (by decide) (wroteAt_get hz)
      refine wordAt_of_digits (by decide) fun i hi ↦ ?_
      have := hb i (by simpa using hi)
      rw [show c.fr.base + 88#64 = c.fr.base + BitVec.ofNat 64 88 from rfl, this, List.getElem_map, List.getElem_range,
        Nat.zero_div]
      show some (Sym.byteOf (BitVec.ofNat 64 0) i) = some 0
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
  refine At2.walk hp hA wv1216 ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ next hm hpc o0 w0,
    fun st' ⟨hm, _, hpc⟩ ↦ next hm hpc o1 w1, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  exact (flag_clear (E := c1216.envAt k g st.data) h175 hc.2.1).elim

/-- **The stop's bytes at a call**: the frame's window is apart from the objects, the blocks and the call's stack. -/
theorem stopFree_call {d0 d : MachineData} {σ' : RtState} {B F L : List Region} (he : Entry c) (hE : EntryLive c)
    (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d) (hb : CallBlks c B F L) : StopFree c d (F ++ L) := by
  have hF : frameSize = 2896 := rfl
  obtain ⟨a1, a2, -, a4⟩ := win_safe he hrt hd.rsp hd.keeps (o := 88) (n := 24) (by decide) (by decide) (by decide)
  have h88 := frame_off he (o := 88) (by omega)
  refine ⟨a2, a1, fun a ha ↦ ⟨?_, (a4 a ha).2⟩⟩
  obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr ha
  have key : ∀ {X : Region}, NoWrap X.1 X.2 → Apart (c.fr.base + 88#64) 24 X.1 X.2 →
      ¬ InRange X.1 X.2 (c.fr.base + 88#64 + BitVec.ofNat 64 i) := fun hn hap ↦ Apart.not_inRange hap a1 hn hi
  -- A window of the frame from `112` on.
  have win : ∀ {o n : Nat}, 112 ≤ o → 0 < n → o + n ≤ 2904 →
      ¬ InRange (c.fr.base + BitVec.ofNat 64 o) n (c.fr.base + 88#64 + BitVec.ofNat 64 i) := fun {o n} h1 h0 h2 ↦ by
    have ho := frame_off he (o := o) (by omega)
    have hw := frame_noWrap he
    unfold NoWrap at hw
    refine key (X := (_, n)) (by unfold NoWrap; rw [ho]; omega) ?_
    unfold Apart
    rw [show c.fr.base + 88#64 = c.fr.base + BitVec.ofNat 64 88 from rfl, h88]
    dsimp only
    rw [ho]
    omega
  rintro ⟨X, hX, hin⟩
  rcases List.mem_append.mp hX with hX | hX
  · rw [hd.rdi, hd.rdx, hd.rcx, hd.r8] at hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact win (o := 216) (n := 104) (by decide) (by decide) (by decide) hin
    · exact win (o := 1496) (n := 768) (by decide) (by decide) (by decide) hin
    · exact win (o := 808) (n := 288) (by decide) (by decide) (by decide) hin
    · refine frame_area he he.vec hin ?_
      rw [show c.fr.base + 88#64 = c.fr.base + BitVec.ofNat 64 88 from rfl, addr_add]
      exact ProverAsm.Runtime.inRange_add (by omega)
  · have hl : X ∈ σ'.live := by
      rcases List.mem_append.mp hX with h | h
      · exact (hrt.live X).mpr (.inl (hb.sub X h))
      · exact (hrt.live X).mpr (.inr (hb.lan X h))
    have hfr := live_frame he hE hrt hl
    refine key (hrt.at'.2.1.2.2 X hl).2.1 ?_ hin
    unfold Apart at hfr ⊢
    rw [show c.fr.base + 88#64 = c.fr.base + BitVec.ofNat 64 88 from rfl, h88]
    omega

#guard_axioms to_walk
#guard_axioms stopFree_call

end

end ProverX64V3Clmul.Execute.ExecOnce
