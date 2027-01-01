module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.BackRt
import all ProverX64V3Clmul.Execute.ExecOnce.Walks8
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the return of the run to the function's return, `Ok(true)`

- `okTrue_seg`, `okTrue_walk`: the branch on the run's result (1230 or 1250 to 1320);
- `endBlk_perm`: the objects' blocks and the plan's, in the drops' order;
- **`once_ok`**: from the state that the run returned to, with its objects `EndObjs`, to the caller (`OkRet`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs RowsHdr okBlocks rowSetBlocks lanesBytes)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)

@[expose] public section

/-- **The run returned `Ok(true)`**: the niche `-1` at `216(%rsp)` and the `bool` after it. -/
structure ResTrue (c : Call) (d : DataMem) : Prop where
  tag : WordAt d (c.fr.base + BitVec.ofNat 64 216) 8 (2 ^ 64 - 1)
  val : WordAt d (c.fr.base + BitVec.ofNat 64 224) 1 1

end

public section

theorem okTrue_writes : writesWithin wv1230.S2 [] = true ∧ writesWithin wv1250.S0 [] = true := by decide +kernel

theorem cutX_ret : CutX c1230 [] ∧ CutX c1250 [] ∧ CutX c1320 [] :=
  ⟨⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩, ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩⟩

variable [Host] {k : Nat} {c : Call} {X R K : BitVec 64 → Prop} {Lr : Others} {bl : List Region} {g0 g : Nat → BitVec 64}
  {d1 : MachineData} {st : MachineState}

/-- The result's niche as a cut's leaf reads it. -/
theorem tag_load (ht : WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 216) 8 (2 ^ 64 - 1)) {B : Cut2} (hrs : B.rs = rs2)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtX k c X B P g st) : (B.envAt k g st.data).load 0 216 8 = 18446744073709551615#64 := by
  have hb : (B.envAt k g st.data).base 0 = c.fr.base :=
    (env_bases (more := []) (hrs.trans (List.append_nil _).symm) g st.data).1.trans (hA.fixed.base_eq.trans rfl)
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, show wordOf (B.envAt k g st.data).mem0 _ 8 = _ from ht.2]
  decide

/-- The result's words as a cut's leaf reads them. -/
theorem res_loads (hr : ResTrue c st.data.dmem) {B : Cut2} (hrs : B.rs = rs2) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtX k c X B P g st) : (B.envAt k g st.data).load 0 216 8 = 18446744073709551615#64 ∧
      (B.envAt k g st.data).load 0 224 1 = 1#64 := by
  have hb : (B.envAt k g st.data).base 0 = c.fr.base :=
    (env_bases (more := []) (hrs.trans (List.append_nil _).symm) g st.data).1.trans (hA.fixed.base_eq.trans rfl)
  refine ⟨tag_load hr.tag hrs hA, ?_⟩
  · rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, show wordOf (B.envAt k g st.data).mem0 _ 1 = _ from hr.val.2]

/-- The `bool` is true. -/
theorem val_true {E : Env} (h : E.load 0 224 1 = 1#64)
    (hc : (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 0 224 1)) (.lit 1)) (.lit 0)).eval E = true) : False := by
  simp only [SBool.eval, Sym.eval, h] at hc
  revert hc
  decide

/-- The niche says `Ok`. -/
theorem tag_ok {E : Env} (h : E.load 0 216 8 = 18446744073709551615#64)
    (hc : (SBool.cmp .eq .W64 (.load 0 216 8) (.lit 18446744073709551615)).eval E = false) : False := by
  simp only [SBool.eval, Sym.eval, h] at hc
  revert hc
  decide

/-- **`Ok(true)` of `segments::run`** (1230 to 1320). -/
theorem okTrue_seg (hp : Placed code k) (he : Entry c) (hX : XOff c X R) (hr : ResTrue c st.data.dmem)
    (hA : AtX k c X c1230 (PG c X Lr K g0 d1 bl) g st) :
    Eventually (step1 Host.exe) (AtX k c X c1320 (PG c X Lr K g0 d1 bl) g) st := by
  obtain ⟨h1, h2⟩ := res_loads hr rfl hA
  refine At2.walk hp hA wv1230 ⟨trivial, rfl, trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ ↦ (val_true h2 hc.2.1).elim,
    fun st' ⟨_, hc, _⟩ ↦ (val_true h2 hc.2.1).elim, fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_,
    fun st' ⟨_, hc, _⟩ ↦ (tag_ok h1 hc.2.1).elim, fun st' ⟨_, hc, _⟩ ↦ (tag_ok h1 hc.2.1).elim, trivial⟩
  exact flat_edge he hX cutX_ret.1 cutX_ret.2.2 rfl rfl (σ := []) rfl hA hm hpc ok_c1230.2.2.1 okTrue_writes.1
    fun a h ↦ (no_lim h).elim

/-- **`Ok(true)` of `walk::<Mem>`** (1250 to 1320). -/
theorem okTrue_walk (hp : Placed code k) (he : Entry c) (hX : XOff c X R)
    (ht : WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 216) 8 (2 ^ 64 - 1)) (hA : AtX k c X c1250 (PG c X Lr K g0 d1 bl) g st) :
    Eventually (step1 Host.exe) (AtX k c X c1320 (PG c X Lr K g0 d1 bl) g) st := by
  have h1 := tag_load ht rfl hA
  refine At2.walk hp hA wv1250 ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_,
    fun st' ⟨_, hc, _⟩ ↦ (tag_ok h1 hc.2.1).elim, fun st' ⟨_, hc, _⟩ ↦ (tag_ok h1 hc.2.1).elim, trivial⟩
  exact flat_edge he hX cutX_ret.2.1 cutX_ret.2.2 rfl rfl (σ := []) rfl hA hm hpc ok_c1250.1 okTrue_writes.2
    fun a h ↦ (no_lim h).elim

omit [Host] in
/-- **The order of the drops.** `rest`: the plan's blocks. -/
theorem endBlk_perm {hm : MemHdrs} {y : Mem GPow} {hs hc hk : VecHdr} {rh : List RowsHdr} {rest : List Region} {n1 n2 n3 : Nat}
    (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (hg : ∀ j < 180, g0 j = g j) :
    ((hm.blocks y ++ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk.block lanesBytes) ++ rest).Perm
      (endBlk hm y hs g0 n1 n2 n3 rh hc (hk.block lanesBytes)) := by
  refine (hrest.append_left _).trans ?_
  unfold endBlk planBlk okBlocks MemHdrs.blocks
  rw [hg 31 (by decide), hg 32 (by decide), hg 34 (by decide), hg 35 (by decide), hg 69 (by decide), hg 70 (by decide),
    ← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add, Multiset.coe_nil]
  abel

variable {hm : MemHdrs} {y : Mem GPow} {hs : VecHdr} {ent : Nat → BitVec 64 × Nat}
  {hc hk : VecHdr} {pcs : Nat} {r : ProverAsm.Model.Execute.Run} {rh : List RowsHdr} {es : List Emit} {n1 n2 n3 : Nat}
  {rest : List Region} {σ1 : RtState}

/-- **From the run's return, `Ok(true)`, to the caller** (`segments::run`, 1230): `hrest`, the function's other blocks are the
plan's; the lanes' buffer is `hk`'s. -/
theorem once_ok (Block : Type) (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R)
    (hfree : FreeSpec Lr.rt c.S) (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (hg : ∀ j < 180, g0 j = g j)
    (hO : EndObjs c st.data.dmem hm y hs ent hc pcs r rh es) (ht : WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 216) 8 (2 ^ 64 - 1)) (hW : RunWds c g0 st.data.dmem)
    (hrt : RtX c X Lr σ1 ((hm.blocks y ++ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk.block lanesBytes) ++ rest) st.data)
    {B : Cut2} (hB : B = c1230 ∧ WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 224) 1 1 ∨ B = c1250) (hA : AtX k c X B (PG c X Lr (KRun c R) g0 st.data
      ((hm.blocks y ++ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk.block lanesBytes) ++ rest)) g0 st) :
    Eventually (step1 Host.exe) (OkRet Block c X R Lr (hk.block lanesBytes) hm y r pcs rh hc es st.data) st := by
  have hpm := endBlk_perm (hm := hm) (y := y) (hs := hs) (hc := hc) (hk := hk) (rh := rh) (n1 := n1) (n2 := n2) (n3 := n3)
    hrest hg
  have hA' : AtX k c X B (PG c X Lr (KRun c R) g0 st.data (endBlk hm y hs g0 n1 n2 n3 rh hc (hk.block lanesBytes))) g0 st :=
    ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born,
      ⟨hA.p.df, hA.p.rt.imp fun _ h ↦ h.perm hpm, hA.p.ghosts, fun _ _ ↦ rfl⟩⟩
  have h1 : Eventually (step1 Host.exe) (AtX k c X c1320 (PG c X Lr (KRun c R) g0 st.data
      (endBlk hm y hs g0 n1 n2 n3 rh hc (hk.block lanesBytes))) g0) st := by
    rcases hB with ⟨rfl, hv⟩ | rfl
    · exact okTrue_seg hp he hX ⟨ht, hv⟩ hA'
    · exact okTrue_walk hp he hX ht hA'
  exact h1.bind fun st2 hA2 ↦ ok_run hp he hl hX hfree hO hW (hrt.perm hpm) hA2

#guard_axioms once_ok

end

end ProverX64V3Clmul.Execute.ExecOnce
