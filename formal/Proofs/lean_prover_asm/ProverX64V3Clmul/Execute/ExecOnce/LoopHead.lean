module

import ProverAsm.Runtime.X64.AllocStop
public import ProverX64V3Clmul.Execute.ExecOnce.Steps7
public import ProverX64V3Clmul.Execute.ExecOnce.LoopKit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): the parts' loop, a part's header (492 to 514 or 861)

At the loop's head (492, `lp79`) region 12 is the part's 56-byte slot, at `a` (ghost 55). `lp79_step` loads the
part's two `Vec`s and its `printing` byte into ghosts (`PartG`) and goes

- to 861 for a part without names (`PIds0`);
- else to the return of `malloc(4 n)` (514, `PIdRet`), the global ids of the part's `n` names.

It holds for any part: `bl` are the function's blocks at 492, `M` a fact on memory that they keep and that gives the
part (`PartAt`). `g1` are the ghosts at 492: `PartG` keeps them below 72 but `printing`'s (67), so what the loop knows
of `streams`, `pops`, `stream_of` and `hint_streams` (56 to 66, 69, 70) stays.

`win_ok` is what a call into the runtime asks of the regions of a cut with one window in a block of the function's.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdrAt)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr PartAt)

@[expose] public section

/-- `printing |= b`, in the low byte of the ghost `x`. -/
def prnG (x : BitVec 64) (b : Bool) : BitVec 64 :=
  BinOp.apply .merge .W8 x (BinOp.apply .or .W8 x (BitVec.ofNat 64 b.toNat))

/-- **The part's header in ghosts**, from the ghosts `g1` at 492. -/
structure PartG (g1 : Nat → BitVec 64) (h : PartHdr) (part : List (String × Nat) × List Nat × Bool)
    (g : Nat → BitVec 64) : Prop where
  keep : ∀ j < 72, j ≠ 67 → g j = g1 j
  prnt : g 67 = prnG (g1 67) part.2.2
  nLen : g 85 = BitVec.ofNat 64 part.1.length
  nPtr : g 86 = h.names.ptr
  iCap : g 87 = h.ids.cap
  iPtr : g 88 = h.ids.ptr
  iLen : g 89 = BitVec.ofNat 64 part.2.1.length

/-- **At the loop's head** (492): the part's slot at `a` (ghost 55). -/
structure PHead [Host] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (a : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop extends PAft c g0 bl M g d where
  part : g 55 = a

/-- **At 861**: a part without names. -/
structure PIds0 [Host] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (h : PartHdr) (part : List (String × Nat) × List Nat × Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 bl M g d where
  hdr : PartG g1 h part g
  none : part.1.length = 0

/-- **After `malloc(4 n)`** (514): its result (ghost 72), a new block unless null. -/
structure PIdRet [Host] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (h : PartHdr) (part : List (String × Nat) × List Nat × Bool) (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  df : d.df = false
  ghosts : ∀ j < 53, g j = g0 j
  hdr : PartG g1 h part g
  some : part.1.length ≠ 0
  null : g 72 = 0 → Host.refuses
  rt : g 72 ≠ 0 → ∃ σ', c.fr.RtNow σ' ((g 72, 4 * part.1.length) :: bl) d
  new : g 72 ≠ 0 → (g 72, 4 * part.1.length) ∉ bl
  mem : M d.dmem

end

public section

/-- `σPart` names no ghost below 72 but `printing`'s. -/
theorem σPart_off {j : Nat} (h : j < 72) (h' : j ≠ 67) : σPart.lookup j = none :=
  List.lookup_eq_none_iff.mpr fun q hq ↦ by
    have hq1 : 72 ≤ q.1 ∨ q.1 = 67 := (by decide : ∀ q ∈ σPart, 72 ≤ q.1 ∨ q.1 = 67) q hq
    simp only [bne_iff_ne, ne_eq]
    omega

section
variable [Host] {E : Env} {d : DataMem} {a : BitVec 64}

/-- A word of the window at region 12, loaded. -/
theorem load12 (hb : E.base 12 = a) (hd : E.mem0 = d) {o n v : Nat} (hw : WordAt d (a + BitVec.ofNat 64 o) n v) :
    E.load 12 o n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, hd]
  exact congrArg _ hw.2

/-- **The part's header, loaded** (`σPart`). -/
theorem part_loads (hb : E.base 12 = a) (hd : E.mem0 = d) {h : PartHdr}
    {part : List (String × Nat) × List Nat × Bool} (hp : PartAt d a h part) :
    E.load 12 16 8 = BitVec.ofNat 64 part.1.length ∧ E.load 12 8 8 = h.names.ptr ∧
      E.load 12 24 8 = h.ids.cap ∧ E.load 12 32 8 = h.ids.ptr ∧
      E.load 12 40 8 = BitVec.ofNat 64 part.2.1.length ∧ E.load 12 48 1 = BitVec.ofNat 64 part.2.2.toNat := by
  obtain ⟨⟨-, n8, n16, -⟩, -, -, ⟨i0, i8, i16, -⟩, -, -, hpr⟩ := hp
  have back : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [BitVec.add_assoc, show (24#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl] at i8
  rw [BitVec.add_assoc, show (24#64 + 16#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl] at i16
  exact ⟨load12 hb hd n16, (load12 hb hd n8).trans (back _), (load12 hb hd i0).trans (back _),
    (load12 hb hd i8).trans (back _), load12 hb hd i16, load12 hb hd hpr⟩

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st : MachineState}

/-- **The regions at a call into the runtime from a cut with one window**, `n` bytes at offset `o` of a block of the
function's: none of the runtime's, none on the callee's stack. -/
theorem win_ok (he : Entry c) (hl : EoLabs c) {B : Cut2} {w n : Nat} (hrs : B.rs = rs2 ++ [(w, n)])
    (hlb : B.labels = labels2) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D B P g st)
    {σ' : RtState} {d1 : MachineData} (hrt : c.fr.RtNow σ' bl d1) (hrsp : rspOf d1 = c.fr.base) {X : Region}
    (hX : X ∈ bl) {o : Nat} (hw : g w = X.1 + BitVec.ofNat 64 o) (hon : o + n ≤ X.2) (r : Nat) (b : BitVec 64)
    (sz : Nat) (hr : (B.envAt k g st.data).regions[r]? = some (b, sz)) (i : Nat) (hi : i < sz) :
    ¬ σ'.own (b + BitVec.ofNat 64 i) ∧ ¬ scratch d1 c.S (b + BitVec.ofNat 64 i) ∧ ¬ False := by
  by_cases h12 : r < 12
  · have hcl := rs2_base_clean he hl hrs hlb hA h12 hr
    exact ⟨Fr.not_own_clean hrt.own hcl hi, fun h ↦ hcl.2.2 i hi (he.ok.scratch_out hrsp h), id⟩
  · have hr' : (B.regions g)[r]? = some (b, sz) := hr
    rw [Cut.regions_get, hrs] at hr'
    have hlen : r < (rs2 ++ [(w, n)]).length := by
      by_contra hc
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hr'
      cases hr'
    have h13 : (rs2 ++ [(w, n)]).length = 13 := rfl
    obtain rfl : r = 12 := by omega
    have hb : some (g w, n) = some (b, sz) := hr'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hoi : o + i < X.2 := by omega
    rw [hw, addr_add]
    exact ⟨(hrt.safe hX hoi).1, fun h ↦ he.ok.not_scratchRet_of_heapish (hrt.heapish hX _ hoi)
      (he.ok.scratch_sub hrsp (scratchRet_of_scratch' h)), id⟩

/-- **492's step**, for the part `part` in the slot at `a`: its header in ghosts; to 861 without names, else to
`malloc(4 n)`'s return. -/
theorem lp79_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hmal : MallocSpec c.rt c.S) {a : BitVec 64}
    {h : PartHdr} {part : List (String × Nat) × List Nat × Bool} {X : Region} (hX : X ∈ bl) {o : Nat}
    (ha : a = X.1 + BitVec.ofNat 64 o) (ho : o + 56 ≤ X.2) (hM : HeldM c bl M) (hpart : ∀ d, M d → PartAt d a h part)
    (hA : AtD k c D lp79 (PHead c g0 bl M a) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtD k c D c861 (PIds0 c g0 g bl M h part) g' st') ∨
      ∃ g', AtD k c D c514 (PIdRet c g0 g bl M h part) g' st') st := by
  have hP : PHead c g0 bl M a g st.data := hA.p
  have hrs : lp79.rs = baseRs ++ [(52, 32), (156, 16), (55, 56)] := rfl
  obtain ⟨hk1, hk0⟩ := ok_lp79
  obtain ⟨hrsp, hrdi⟩ := call_lp79_1
  have hb12 : (lp79.envAt k g st.data).base 12 = a :=
    (Env.base_eq (show (lp79.envAt k g st.data).regions[12]? = some (g 55, 56) from rfl)).trans hP.part
  have hPt := hpart _ hP.mem
  obtain ⟨l16, l8, l24, l32, l40, l48⟩ := part_loads (E := lp79.envAt k g st.data) hb12 rfl hPt
  have hn : 4 * part.1.length < 2 ^ 63 := by
    have h1 := hPt.1.2.2.2
    have h2 := hPt.2.1
    omega
  have hz := nzE (E := lp79.envAt k g st.data) (x := .load 12 16 8) l16 (by omega)
  have hprn : BinOp.apply .merge .W8 (g 67)
      (BinOp.apply .or .W8 (g 67) ((lp79.envAt k g st.data).load 12 48 1)) = prnG (g 67) part.2.2 := by
    rw [l48]
    rfl
  refine At2.walk hp hA wk492 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no name
    have h0 : part.1.length = 0 := of_decide_eq_true (hz.symm.trans hc.1)
    have hpc' : st'.pc = Host.addrOf (k + c861.i) := hpc
    have hg : ∀ j < 53, gOf σPart (lp79.envAt k g st.data) j = g j := fun j hj ↦
      gOf_below (n := 53) (by decide) hj
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hk0 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAl_carry (A := lp79) (B := c861) (g := g) (d := st.data)
        (mA := [(55, 56)]) (mB := []) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := lp79) (B := c861) (mA := [(52, 32), (156, 16), (55, 56)])
        (mB := [(52, 32), (156, 16)]) rfl rfl rfl rfl (by rfl))
      { toPAft := hP.toPAft.leaf he hrs hA hM hm (edgeOk2_within hk0) hg
        none := h0
        hdr :=
          { keep := fun j hj hj' ↦ by
              unfold gOf sv
              rw [σPart_off hj hj']
              rfl
            prnt := hprn
            nLen := l16
            nPtr := l8
            iCap := l24
            iPtr := l32
            iLen := l40 } }⟩)
  · -- `malloc(4 n)`
    have h0 : part.1.length ≠ 0 := of_decide_eq_false (hz.symm.trans hc.1)
    obtain ⟨σ', hrt⟩ := hP.rt
    have hW := callOk2_within hk1
    have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
    have hb0 : (lp79.envAt k g st.data).base 0 = c.fr.base := Env.base_eq (region0 hrs hA)
    have hrsp1 : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
      show (lp79.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hrt1 : c.fr.RtNow σ' bl st1.data := rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt)
    have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
    have hdf1 : st1.data.df = false := hm.df.trans hP.df
    have hdi : (reg st1.data .rdi).toNat = 4 * part.1.length := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
      show (BinOp.apply .mul .W64 ((lp79.envAt k g st.data).load 12 16 8) (BitVec.ofNat 64 4)).toNat = _
      rw [l16]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hmem1 : M st1.data.dmem := hM _ _ (fun _ hh ↦ held_leaf he hrs hA hm hW hrt hh) hP.mem
    refine (At2.call (B := c514) (P' := PIdRet c g0 g bl M h part) (H' := fun g a ↦ heap c g a ∨ D a) hA hm hpc
      (hmal σ') ⟨hpre, by rw [hdi]; omega, (by call_rule hdf1)⟩ rfl (σ := σPart) (res := [(.rax, 72)]) (resM := [])
      (p := 12) (lim := lim0) (clim := []) (cp := []) (Rc := c.fr.rtFoot σ' st1.data fun _ ↦ False)
      hk1 fun st2 hq ↦ ?_).mono fun _ h ↦ .inr ⟨_, h⟩
    obtain ⟨⟨σ'', hpost, hcase, hh⟩, hdf2⟩ := hq
    have hgk : ∀ j < 72, j ≠ 67 →
        gC σPart [(.rax, 72)] [] (lp79.envAt k g st.data) st2.data j = g j := fun j hj hj' ↦ by
      rw [gC_gok σPart [(.rax, 72)] [] (lp79.envAt k g st.data) st2.data j (by
        have : j ≠ 72 := by omega
        simpa [exOf] using this)]
      unfold sv
      rw [σPart_off hj hj']
      rfl
    have hce := Fr.callEff_rt he.ok hrt1 hrsp1 hkm (G := fun _ ↦ False) (fun _ h ↦ h.elim) hpost
      (E := lp79.envAt k g st.data) (B := c514)
      (g' := gC σPart [(.rax, 72)] [] (lp79.envAt k g st.data) st2.data) (p := 12) (clim := [])
      (fun r b n hr i hi ↦ (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
      (win_ok he hl (B := lp79) (w := 55) (n := 56) rfl rfl hA hrt1 hrsp1 hX (hP.part.trans ha) ho)
    refine ⟨hce, fun x hx ↦ (by cases hx), fresh2_none (B := c514) (p := 12) (by decide),
      fun q hq ↦ (by cases hq), ?_, fun a ha ↦ ?_, ?_⟩
    · exact frameAl_carry (A := lp79) (B := c514) (g := g) (d := st.data)
        (mA := [(55, 56)]) (mB := []) rfl rfl
        (hgk 17 (by decide) (by decide)) rfl fun q hq ↦ hA.m.bounds q.1 q.2 hq
    · rw [List.append_nil] at ha
      exact (frame_covD (A := lp79) (B := c514) (mA := [(52, 32), (156, 16), (55, 56)])
        (mB := [(52, 32), (156, 16)]) rfl rfl rfl rfl (hgk 17 (by decide) (by decide)) a ha).elim .inl
          fun h ↦ .inr (.inl h)
    · have h72 : gC σPart [(.rax, 72)] [] (lp79.envAt k g st.data) st2.data 72 = reg st2.data .rax := rfl
      refine
        { df := hdf2
          ghosts := fun j hj ↦ (hgk j (by omega) (by omega)).trans (hP.ghosts j hj)
          hdr :=
            { keep := hgk
              prnt := hprn
              nLen := l16
              nPtr := l8
              iCap := l24
              iPtr := l32
              iLen := l40 }
          some := h0
          null := fun h ↦ ProverAsm.Runtime.cause_of_null hcase h
          rt := fun hne ↦ ?_
          new := fun hne hmem ↦ ?_
          mem := hM _ _ (fun _ hh ↦ held_call he hrt1 hrsp1 hkm hpost hh) hmem1 }
      · rw [h72] at hne ⊢
        rcases hcase with ⟨h0', -⟩ | ⟨-, hH, -, hlive⟩
        · exact absurd h0' hne
        · rw [hdi] at hH hlive
          exact ⟨σ'', Fr.RtNow.alloc he.ok hrt1 hkm hpost hH hlive hh⟩
      · rw [h72] at hne hmem
        rcases hcase with ⟨h0', -⟩ | ⟨-, -, -, hlive⟩
        · exact absurd h0' hne
        · -- the live blocks are apart, and a block is not apart from itself
          rw [hdi] at hlive
          have hd : ((reg st2.data .rax, 4 * part.1.length) :: σ'.live).Pairwise fun b b' ↦
              Apart b.1 b.2 b'.1 b'.2 := by
            rw [← hlive]
            exact hpost.2.2.1.2.1
          have := (List.pairwise_cons.mp hd).1 _ ((hrt1.live _).mpr (.inl hmem))
          unfold Apart at this
          dsimp only at this
          omega

#guard_axioms lp79_step

end

end ProverX64V3Clmul.Execute.ExecOnce
