module

public import ProverAsm.Witness.X64.Tramp.Fc.Interfaces
public import ProverAsm.Witness.X64.Tramp.Round.Spec
public import ProverAsm.Witness.X64.Linear.Spec
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Witness.X64.Tramp.Fc.Interfaces
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule

/-!
# `from_committed`'s trampoline: `linear` into `u` (`FcLinearSpec`)

`fcLinear_spec`: under `linear`'s confined contract (`LinearSpecIn`), `from_committed`'s trampoline placed at
`k` meets `FcLinearSpec k`. From a round's start (directive `725`), the walk `wL` (template `lT`:
region 0 the frame from the 8 bytes below RSP, the frame's word `24` `u`, ghost 23) moves the state
(RBX) into RDI and `u` into RSI and calls `linear`, whose contract writes `linearSliced` of the
state into `u`: `linearB` of the state's words (`linear_wordBytes`). The call returns to `730`.

`fcLinear_spec_placed`: the same with `linear`'s proof (`linear_spec`) in place of its contract, so the placed code of
the
two functions is all that it needs. `FcLinearPre` has the facts of the state at directive `725`: the frame, the buffers,
the tables and the clear direction flag. The trampoline's task loop owes them.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Tramp.Round
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Statement.Keccak (LinearPre LinearPost linearStack linearTables
  positionsBytes FrameDf Frame)
open ProverAsm.Statement (stackOf)
open ProverAsm.Model.KeccakGkr.Witness (Buf linearB)
open ProverAsm.Witness.X64.Tramp (bufOf BufIs stateBytes frameWord BelowOk TableOff roundStack)

@[expose] public section

/-- The frame and the 8 bytes below it (the return address the call pushes). -/
def lFrame : Nat := 1416

/-- The call's template: region 0 the frame from 8 below RSP, its word `24` (`u`) ghost 23. -/
def lT : Tpl where
  sizes := [lFrame]
  regs := [(.rsp, .ptr 0 8)]
  known := [⟨0, 32, 8, .var 23⟩]

end

set_option Elab.async false

public section

sym_walk wL := run fcCode (jumpTable fcCode) [] 725 lT.S

theorem wL_facts : wL.S0.reg .rsp = some (.ptr 0 0) ∧ wL.S0.reg .rdi = some (.reg .rbx) ∧
    wL.S0.reg .rsi = some (.var 23) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], wL.S0.reg r = some (.reg r)) ∧
    writesWithin wL.S0 [(0, 0, 8)] = true := by
  decide +kernel

end

public section

/-- A frame word's bytes. -/
theorem fc_frame_bytes {m : MachineData} (hF : FcFrameOk m) {o : Nat} (ho : o + 8 ≤ fcFrameBytes) :
    WordBytes m.dmem (rspOf m + BitVec.ofNat 64 o) (BitVec.ofNat 64 (frameWord m o)) :=
  wordBytes_wordOf fun i hi ↦ by
    rw [addr_add]
    exact hF.2.1 _ (by omega)

/-- Two sums of an address and an offset that do not wrap are equal when their values are. -/
theorem fc_addr_eq {a b : BitVec 64} {x y : Nat} (h : a.toNat + x = b.toNat + y)
    (hlt : a.toNat + x < 2 ^ 64) : a + BitVec.ofNat 64 x = b + BitVec.ofNat 64 y := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ hlt, toNat_add_ofNat _ _ (by omega), h]

/-- A one-region environment's regions are apart: there is no second one. -/
theorem fc_one_region {regions : List (BitVec 64 × Nat)} (hl : regions.length = 1) {r r' : Nat}
    {b b' : BitVec 64} {n n' : Nat} (hne : r ≠ r') (hb : regions[r]? = some (b, n))
    (hb' : regions[r']? = some (b', n')) : False := by
  have h1 := (List.getElem?_eq_some_iff.mp hb).1
  have h2 := (List.getElem?_eq_some_iff.mp hb').1
  omega

section
variable [Host] {rt : ProverAsm.Runtime.Runtime} {k : Nat}

/-- **`linear` into `u`** (`725 → 730`), under `linear`'s contract. -/
theorem fcLinear_spec (hp : Placed fcCode k) (hlin : Linear.LinearSpecIn) : FcLinearSpec rt k := by
  intro Rd Wr m hin hpre
  have hist := hin.state; have hiu := hin.u
  simp only [FcLinearPre, StU, stateBytes] at hpre
  generalize hst : fcPtr m 40 = st at hpre
  generalize hu : fcPtr m 24 = u at hpre
  rw [hst] at hist; rw [hu] at hiu
  obtain ⟨hF, hB, hrbx, ⟨hstM, hstNw, huM, huNw, hap, hFB⟩, hlt, hdf⟩ := hpre
  have hrs : roundStack = 40992 := rfl
  have hls : linearStack = 40984 := rfl
  have hfb : fcFrameBytes = 1408 := rfl
  have hFnw : (rspOf m).toNat + 1408 ≤ 2 ^ 64 := hF.2.2
  have hFge : 40992 ≤ (rspOf m).toNat := hB.1
  have hBt : (rspOf m - BitVec.ofNat 64 roundStack).toNat = (rspOf m).toNat - 40992 :=
    toNat_sub_ofNat hB.1
  have hf8 : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := toNat_sub_ofNat (by omega)
  have hBnw : NoWrap (rspOf m - BitVec.ofNat 64 roundStack) roundStack := by
    unfold NoWrap; omega
  have hstNw' : st.toNat + 102400 ≤ 2 ^ 64 := hstNw
  have huNw' : u.toNat + 102400 ≤ 2 ^ 64 := huNw
  have hbelowFB : ∀ p, InRange (rspOf m - BitVec.ofNat 64 roundStack) roundStack p →
      FcFrameAndBelow m roundStack p := fun p hp' ↦
    inRange_mono hBnw (by unfold NoWrap; rw [hBt]; omega) (Nat.le_refl _) (by omega) hp'
  have hb8 : ∀ p, InRange (rspOf m - BitVec.ofNat 64 8) 8 p →
      InRange (rspOf m - BitVec.ofNat 64 roundStack) roundStack p := fun p hp' ↦
    inRange_mono (by unfold NoWrap; omega) hBnw (by omega) (by omega) hp'
  have hstB : Apart st 102400 (rspOf m - BitVec.ofNat 64 roundStack) roundStack :=
    apart_symm (apart_of_not_inRange (by decide) (by decide) hBnw hstNw fun i hi h ↦
      (hFB _ (hbelowFB _ (inRange_off hBnw hi))).1 h)
  have huB : Apart u 102400 (rspOf m - BitVec.ofNat 64 roundStack) roundStack :=
    apart_symm (apart_of_not_inRange (by decide) (by decide) hBnw huNw fun i hi h ↦
      (hFB _ (hbelowFB _ (inRange_off hBnw hi))).2 h)
  /- 1. To the call of `linear`. -/
  let aEnv : Env := lT.env m [(rspOf m - BitVec.ofNat 64 8, lFrame)] (fun _ ↦ u)
    (Host.addrOf (k + 730)).toBitVec
  have hmapA : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) lFrame := fun i hi ↦ by
    unfold lFrame at hi
    by_cases hi8 : i < 8
    · rw [fc_addr_eq (b := rspOf m - BitVec.ofNat 64 roundStack) (y := 40984 + i) (by omega) (by omega)]
      exact hB.2 _ (by omega)
    · rw [fc_addr_eq (b := rspOf m) (y := i - 8) (by omega) (by omega)]
      exact hF.2.1 _ (by omega)
  have hwfA : aEnv.WFRo :=
    Tpl.wf_of (fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨hmapA, show (rspOf m - BitVec.ofNat 64 8).toNat + 1416 ≤ 2 ^ 64 by omega⟩)
      fun _ _ _ _ _ _ _ hne hb hb' ↦ (fc_one_region rfl hne hb hb').elim
  have hmA : Match aEnv lT.S m := by
    refine Tpl.match_of (by simp [RegionsOk, lT, lFrame]) (fun p hp ↦ ?_) (by simp [lT]) (by simp [lT])
      (by simp [lT]) (fun w hw i hi ↦ ?_) (by simp [lT])
    · simp only [lT, List.mem_singleton] at hp
      subst hp
      show rspOf m = rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel]
    · simp only [lT, List.mem_singleton] at hw
      subst hw
      show m.dmem.get? (rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 (32 + i)) = _
      rw [show 32 + i = 8 + 24 + i by omega, Nat.add_assoc, below_addr, ← addr_add]
      exact (fc_frame_bytes hF (o := 24) (by decide) i hi).trans (by rw [← hu]; rfl)
  obtain ⟨hAsp, hAdi, hAsi, hAkeep, hAw⟩ := wL_facts
  have hiF : ∀ i < lFrame, Rd (rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 i) ∧ Wr (rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 i) :=
    fun i hi ↦ hin.frame _ (by
      unfold lFrame at hi
      unfold FcFrameAndBelow
      rw [inRange_iff (by omega), hBt, toNat_add_ofNat _ _ (by omega), hf8]
      omega)
  refine walk_thenRun hp wL hwfA (.of ⟨ProverAsm.Runtime.rwIn hiF, trivial⟩) ⟨rfl, trivial⟩ rfl hmA ⟨fun s ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hsA : SameOutside m.dmem s.data.dmem (InRange (rspOf m - BitVec.ofNat 64 8) 8) :=
    (hm.sameOutside_within hwfA hAw).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [aEnv, Tpl.env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [inRange_iff (by omega)]
      omega
  have hkA : Kept m.dmem s.data.dmem := hm.kept_ro hwfA
  have hkeepA : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg s.data r = reg m r :=
    fun r hr ↦ hm.regs r _ (hAkeep r hr)
  have hspA : rspOf s.data = rspOf m - BitVec.ofNat 64 8 := by
    refine (hm.regs .rsp _ hAsp).trans ?_
    show rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdiA : reg s.data .rdi = st := (hm.regs .rdi _ hAdi).trans hrbx
  have hsiA : reg s.data .rsi = u := hm.regs .rsi _ hAsi
  have hdfA : s.data.df = false := hm.df.trans (ProverAsm.Runtime.CallRule.df hdf)
  have hstk : stackOf s.data linearStack = rspOf m - BitVec.ofNat 64 roundStack := by
    unfold stackOf
    rw [hspA, BitVec.sub_sub, ← BitVec.ofNat_add]
    rfl
  have hpreL : LinearPre s.data := by
    simp only [LinearPre, hdiA, hsiA, show positionsBytes = 102400 from rfl]
    refine ⟨hdfA, ⟨by rw [hspA, hf8]; show 40984 ≤ _; omega, by rw [hspA, hf8]; omega, ?_⟩,
      fun t ht ↦ ?_, ⟨fun i hi ↦ hkA _ (hstM i hi), hstNw, by rw [hstk]; exact hstB⟩,
      ⟨fun i hi ↦ hkA _ (huM i hi), huNw, by rw [hstk]; exact huB⟩, apart_symm hap,
      fun t ht ↦ ?_⟩
    · rw [show rspOf s.data - BitVec.ofNat 64 linearStack = stackOf s.data linearStack from rfl, hstk]
      exact fun i hi ↦ hkA _ (hB.2 i hi)
    · obtain ⟨hby, hnw, hal, hnot⟩ := hlt t ht
      have hpos := linearTables_pos t ht
      refine ⟨⟨fun i hi ↦ (hsA _ fun h ↦ hnot i hi (.inr (.inr (hbelowFB _ (hb8 _ h))))).trans
        (hby i hi), hal⟩, fun i hi ↦ ?_, hnw, ?_⟩
      · rw [hsA _ fun h ↦ hnot i hi (.inr (.inr (hbelowFB _ (hb8 _ h)))), hby i hi]
        rfl
      · rw [hstk]
        exact apart_of_not_inRange hpos (by decide) hnw hBnw fun i hi h ↦
          hnot i hi (.inr (.inr (hbelowFB _ h)))
    · obtain ⟨-, hnw, -, hnot⟩ := hlt t ht
      exact apart_symm (apart_of_not_inRange (linearTables_pos t ht) (by decide) hnw huNw
        fun i hi h ↦ hnot i hi (.inr (.inl h)))
  /- 2. `linear`: `u` the linear map of the state. -/
  have hbufSt : ∀ j < 12800, bufOf m.dmem st j = bufOf s.data.dmem st j := fun j hj ↦ by
    unfold bufOf
    rw [ProverAsm.Runtime.wordOf_congr fun i hi ↦ (hsA _ fun h ↦ ?_).symm]
    rw [addr_add] at h
    exact (hFB _ (hbelowFB _ (hb8 _ h))).1 (inRange_off hstNw (by omega))
  have hWr : ∀ p, Linear.LinWr s.data p → Rd p ∧ Wr p := fun p hp' ↦ by
    rcases hp' with h | h
    · rw [hsiA] at h
      exact hiu p h
    · change InRange (stackOf s.data linearStack) roundStack p at h
      rw [hstk] at h
      exact hin.frame p (hbelowFB p h)
  have linRun : Eventually (ProverAsm.Runtime.RunStepIn Host.exe rt.loose Rd Wr)
      (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ LinearPost s.data st.data) s := by
    obtain ⟨ds, ps⟩ := s
    obtain rfl : ps = _ := hpc.1
    refine toRun ((hlin ds hpreL).of_imp fun _ _ hab ↦ Kraken.Effects.AllAcc.mono (fun p hp' ↦ ?_) (fun p hp' ↦ (hWr p hp').2) hab)
    rcases hp' with h | ⟨t, ht, h⟩ | h
    · rw [hdiA] at h
      exact hist p h
    · exact hin.tables t ht p h
    · exact (hWr p h).1
  refine linRun.monoR fun s2 ⟨hpc2, hsp2, hpost⟩ ↦ ⟨?_, ?_⟩
  · exact hpc2.trans hpc.2
  simp only [LinearPost, FrameDf, Frame, hdiA, hsiA, show positionsBytes = 102400 from rfl] at hpost
  obtain ⟨hby2, ⟨hs2', hsv2⟩, hdf2⟩ := hpost
  simp only [FcLinearPost, hst, hu]
  refine ⟨by rw [hsp2, hspA, BitVec.sub_add_cancel], fun r hr ↦ ?_, hdf2,
    fun j hj ↦ wordAt_of_wordBytes
      (linear_wordBytes (fun i hi ↦ hkA _ (hstM i hi)) hby2 hbufSt _ hj),
    (hsA.trans hs2').mono fun p h ↦ ?_, fun p hp' ↦ hsv2.2 _ (hkA p hp')⟩
  · refine (hsv2.1 r ?_).trans (hkeepA r hr)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases h with h | h | h
    · exact .inr (hb8 _ h)
    · exact .inl h
    · rw [hstk] at h
      exact .inr (inRange_mono (n := linearStack) (by unfold NoWrap at hBnw ⊢; omega) hBnw
        (Nat.le_refl _) (by rw [hrs]; show _ + 40984 ≤ _; omega) h)

/-- **`linear` into `u`**, from the placed code alone. -/
theorem fcLinear_spec_placed (hp : Placed fcCode k) {kl : Nat}
    (hpl : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kl) : FcLinearSpec rt k :=
  fcLinear_spec hp (Linear.linear_in hpl)

end

end

#guard_axioms fcLinear_spec
#guard_axioms fcLinear_spec_placed

end ProverAsm.Witness.X64.Tramp.Fc
