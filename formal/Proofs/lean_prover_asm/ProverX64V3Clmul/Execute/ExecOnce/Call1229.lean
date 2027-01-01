module

public import ProverX64V3Clmul.Execute.ExecOnce.To1216
public import ProverX64V3Clmul.Execute.ExecOnce.Objs1216
public import ProverX64V3Clmul.Execute.ExecOnce.Walks8
import all ProverX64V3Clmul.Execute.ExecOnce.Walks8
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.ExecOnce.PostKit
import ProverX64V3Clmul.Runtime.Join
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from 1216 to the call of `segments::run` (1229)

With the flag `segments` and no print hint, the code calls `segments::run`.

- `SegIn`: the call's state `d` against the state `d0` at 1216: the arguments, and what is the same in memory
  (`FrAbove`: the frame above the return address and the stop of the call at 1249);
- `to_call`: the walk to the call;
- `CallMem`, `callMem_1216`: the plan, the streams, the counts, the `Mem` and the `Run` at the call, as at 1216.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem (RowSetAt)
open LeanVM.Parameters (E)

@[expose] public section

/-- `segments::run`. -/
def segRunLabel : Label := "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments3run"

/-- `d'` has `d`'s bytes in the frame from offset `112` on: above the return address of a call, and above the 24 bytes
of `walk::<Mem>`'s stop (from `88`), which the code writes before the other call (1249). -/
def FrAbove (c : Call) (d d' : DataMem) : Prop :=
  ∀ j, 112 ≤ j → j < frameSize + 8 → d'.get? (c.fr.base + BitVec.ofNat 64 j) = d.get? (c.fr.base + BitVec.ofNat 64 j)

/-- **At the call**, against the state `d0` at 1216: RDI the result (`216`), RSI the plan (`600`), RDX the `Mem`, RCX
the `Run`, R8 the caller's `Vec<Lanes>`. The code writes the return address (and at 1249 the stop), so the frame above,
the function's blocks and the entry's areas have the same bytes. -/
structure SegIn [Kraken.Labels] (c : Call) (d0 d : MachineData) : Prop where
  rsp : rspOf d = c.fr.base
  df : d.df = d0.df
  rdi : reg d .rdi = c.fr.base + 216#64
  rsi : reg d .rsi = c.fr.base + 600#64
  rdx : reg d .rdx = memA c
  rcx : reg d .rcx = runA c
  r8 : reg d .r8 = c.vec
  keeps : c.fr.Keeps d
  frame : FrAbove c d0.dmem d.dmem
  rt : ∀ σ' bl, c.fr.RtNow σ' bl d0 → c.fr.RtNow σ' bl d ∧ ∀ a, Held c bl a → d.dmem.get? a = d0.dmem.get? a

/-- **The memory at the call**: what the dispatch and the parts' loop left (`mem1026`), `nc` zero counts at ghost 168,
the `Mem` with the public input, the `Run`'s words and its empty `RowSet`. -/
structure CallMem [Kraken.Labels] (c : Call) (x : PCx) (H : StrHdr) (ss : List StrE) (ps hsv : List Nat)
    (lp : BitVec 64) (L : Nat) (lq : Nat → BitVec 64) (ln fs : Nat → Nat) (G : DataMem → Prop) (mf nc : Nat) (v0 v1 : E)
    (g : Nat → BitVec 64) (h : GPowHdr) (pt : VecHdr) (pg : Nat → BitVec 64) (d : DataMem) : Prop where
  cnt : CntM (fun d ↦ mem1026 c x H ss ps hsv lp L lq ln fs G d ∧ HintB d) (g 168) nc d
  s : MemS c (max (nc + 2) mf) h pt pg ((max mf 2 - 1) / 65536 + 1) (max mf 2) (pubCells v0 v1) d
  run : RunW c g d
  rows : RowSetAt d (runA c + 48#64) noRows

end

public section

/-- The flag's tests: neither way to `walk` (1241) is open. -/
private theorem seg_flag [Host] {E : Env} (h175 : E.vars 175 = 1#64)
    (hc : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 175) (.var 175)) (.lit 0)).eval E = true) : False := by
  simp only [SBool.eval, Sym.eval, h175] at hc
  revert hc
  decide

private theorem seg_print [Host] {E : Env} (h67 : E.vars 67 = 0#64)
    (hc : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 67)) (.lit 1)) (.lit 0))).eval E =
      true) : False := by
  simp only [SBool.eval, Sym.eval, h67] at hc
  revert hc
  decide

/-- The code before the call writes the return address alone. -/
theorem ok_call : writesWithin wv1216.S2 [(0, 0, 8)] = true ∧ writesWithin wv1216.S2 lim0 = true := by
  decide +kernel

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {g0 g : Nat → BitVec 64} {st : MachineState}
  {P : (Nat → BitVec 64) → MachineData → Prop}

/-- **From 1216 to the call of `segments::run`**, the flag set (`h175`) and no print hint (`h67`), with the walk's leaf for the
return. -/
theorem to_call_leaf (hp : Placed code k) (he : Entry c) (h175 : g 175 = 1#64) (h67 : g 67 = 0#64)
    (hA : AtD k c D c1216 P g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! segRunLabel ∧ SegIn c st.data st'.data ∧
      Match (c1216.envAt k g st.data) wv1216.S2 st'.data ∧ retOf st'.data = Host.addrOf (k + 1230)) st := by
  have hrs : c1216.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  refine At2.walk hp hA wv1216 ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_,
    fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exact (seg_flag (E := c1216.envAt k g st.data) h175 hc.1).elim
  · exact (seg_print (E := c1216.envAt k g st.data) h67 hc.1).elim
  have hreg0 := region0 hrs hA
  have at0 : ∀ {r : Reg64} {n : Nat}, wv1216.S2.reg r = some (.ptr 0 n) →
      reg st'.data r = c.fr.base + BitVec.ofNat 64 n := fun {r n} hr ↦ by
    rw [show reg st'.data r = _ from hm.regs r _ hr]
    show (c1216.envAt k g st.data).base 0 + BitVec.ofInt 64 (n : Int) = _
    rw [Env.base_eq hreg0, BitVec.ofInt_natCast]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := call_c1216_2
  refine .done _ ⟨hpc.1,
    { rsp := (at0 (n := 0) r1).trans (BitVec.add_zero _)
      df := hm.df
      rdi := at0 (n := 216) r2
      rsi := at0 (n := 600) r3
      rdx := at0 (n := 1496) r4
      rcx := at0 (n := 808) r5
      r8 := ?_
      keeps := hA.kept.trans (hm.kept_ro hA.wf)
      frame := fun j h1 h2 ↦ ?_
      rt := fun σ' bl hrt ↦ ⟨rtNow_leaf hA hrt hm ok_call.2 (frame_writes he hrs hA hrt), fun a ha ↦
        held_leaf he hrs hA hm ok_call.2 hrt ha⟩ }, hm, hpc.2⟩
  · rw [show reg st'.data .r8 = _ from hm.regs .r8 _ r6]
    show (c1216.envAt k g st.data).base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (show (c1216.envAt k g st.data).regions[4]? = some (g Reg64.r9.idx, 24) from rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hA.fixed.regs .r9
  · refine hm.sameOutside_within hA.wf ok_call.1 _ fun ⟨q, hq, b, sz, hb, h3, h4⟩ ↦ ?_
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg0.symm.trans hb))
    rw [frame_off he (o := j) (by omega)] at h3 h4
    dsimp only at h3 h4
    omega

/-- **From 1216 to the call of `segments::run`**, the flag set (`h175`) and no print hint (`h67`). -/
theorem to_call (hp : Placed code k) (he : Entry c) (h175 : g 175 = 1#64) (h67 : g 67 = 0#64)
    (hA : AtD k c D c1216 P g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! segRunLabel ∧ SegIn c st.data st'.data) st :=
  (to_call_leaf hp he h175 h67 hA).mono fun _ h ↦ ⟨h.1, h.2.1⟩

#guard_axioms to_call

/-! ## The memory at the call -/

section
omit [Host]
variable {d d' : DataMem}

/-- The `Run`'s words lie in the frame from `808` on. -/
theorem RunW.same (h : RunW c g d) (hs : FrAbove c d d') : RunW c g d' := by
  have hF : frameSize = 2896 := rfl
  have key : ∀ {o n v : Nat}, 112 ≤ o → o + n ≤ 2904 → WordAt d (c.fr.base + BitVec.ofNat 64 o) n v →
      WordAt d' (c.fr.base + BitVec.ofNat 64 o) n v := fun h1 h2 hw ↦ word_same hw fun i hi ↦ by
    rw [addr_add]
    exact hs _ (by omega) (by omega)
  exact ⟨key (by decide) (by decide) h.pc, key (by decide) (by decide) h.fp, key (by decide) (by decide) h.nextFree,
    key (by decide) (by decide) h.steps, key (by decide) (by decide) h.prof, key (by decide) (by decide) h.sCap,
    key (by decide) (by decide) h.sPtr, key (by decide) (by decide) h.sLen, key (by decide) (by decide) h.cCap,
    key (by decide) (by decide) h.cPtr, key (by decide) (by decide) h.cLen⟩

/-- The empty `RowSet` lies in the frame. -/
theorem noRows_same (h : RowSetAt d (runA c + 48#64) noRows) (hs : FrAbove c d d') :
    RowSetAt d' (runA c + 48#64) noRows := by
  have hF : frameSize = 2896 := rfl
  refine ⟨h.1, fun j hj ↦ ?_⟩
  have hj' : j < 6 := hj
  obtain ⟨n, ⟨⟨a1, a2, a3, a4⟩, a5, a6, -⟩⟩ := h.2 j hj
  have e : noRows[j]'hj = ⟨⟨0, 8⟩, []⟩ := List.getElem_replicate _
  have key : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt d (runA c + 48#64 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) 8 v →
      WordAt d' (runA c + 48#64 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦
    word_same hw fun i hi ↦ by
      have ea : runA c + 48#64 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o + BitVec.ofNat 64 i =
          c.fr.base + BitVec.ofNat 64 (856 + 32 * j + o + i) := by
        show c.fr.base + BitVec.ofNat 64 808 + BitVec.ofNat 64 48 + _ + _ + _ = _
        rw [addr_add, addr_add, addr_add, addr_add]
        congr 2
        omega
      rw [ea]
      exact hs _ (by omega) (by omega)
  have a0 : ∀ {v : Nat}, WordAt d (runA c + 48#64 + BitVec.ofNat 64 (32 * j)) 8 v →
      WordAt d' (runA c + 48#64 + BitVec.ofNat 64 (32 * j)) 8 v := fun hw ↦ by
    have := key (o := 0) (by decide) (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine ⟨n, ⟨a0 a1, key (o := 8) (by decide) a2, key (o := 16) (by decide) a3, a4⟩, key (o := 24) (by decide) a5, a6,
    fun i hi ↦ ?_⟩
  rw [e] at hi
  exact absurd hi (Nat.not_lt_zero i)

end

/-- **The memory at the call is that at 1216.** -/
theorem callMem_1216 {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {lp : BitVec 64} {L : Nat}
    {lq : Nat → BitVec 64} {ln fs : Nat → Nat} {G : DataMem → Prop} {mf nc : Nat} {v0 v1 : E} {h : GPowHdr}
    {pt : VecHdr} {pg : Nat → BitVec 64} {bl : List Region} {d : MachineData}
    (hM : HeldM c bl (CntM (fun d ↦ mem1026 c x H ss ps hsv lp L lq ln fs G d ∧ HintB d) (g 168) nc))
    (hA : AtD k c D c1216 (PMem c g0 bl (CntM (fun d ↦ mem1026 c x H ss ps hsv lp L lq ln fs G d ∧ HintB d) (g 168) nc)
      (max (nc + 2) mf) h pt pg ((max mf 2 - 1) / 65536 + 1) (max mf 2) (pubCells v0 v1)) g st)
    (hd : SegIn c st.data d) :
    CallMem c x H ss ps hsv lp L lq ln fs G mf nc v0 v1 g h pt pg d.dmem := by
  have hP : PMem c g0 bl _ _ h pt pg _ _ _ g st.data := hA.p
  obtain ⟨σ', hrt⟩ := hP.rt
  obtain ⟨-, hh⟩ := hd.rt _ _ hrt
  have hF : frameSize = 2896 := rfl
  exact
    { cnt := hM _ _ (fun a ha ↦ hh a (ha.mono fun X hX ↦ List.mem_append_right _ hX)) hP.mem
      s := hP.s.same (fun j h1 h2 ↦ hd.frame j (by omega) (by omega)) fun X hX a ha ↦
        hh a (.inl ⟨X, List.mem_append_left _ hX, ha⟩)
      run := (runW_1216 hA).same hd.frame
      rows := noRows_same (rows_1216 hA) hd.frame }

#guard_axioms callMem_1216

end

end ProverX64V3Clmul.Execute.ExecOnce
