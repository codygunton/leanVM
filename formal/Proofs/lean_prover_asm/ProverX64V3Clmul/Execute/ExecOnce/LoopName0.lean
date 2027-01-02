module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopFree
import all ProverX64V3Clmul.Execute.ExecOnce.Walks5
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): into a part's names (514 to 595)

`c514_step`: after `malloc(4 n)` for the global ids of a part's `n > 0` names: null, `handle_error`'s stop; a block, to
the first name (595, `nm82`), with region 12 the name's 24-byte entry, in the names' buffer.

`PNm` is the state at 595 before name `i`: the entry at ghost 73, `i` at 74, the end of the names at 120.

`limP_off`: a walk from a cut without a window writes only the frame, though its check allows windows (`limP`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr PartAt)

@[expose] public section

/-- Into a part's first name. -/
def σ514 : List (Nat × Sym) :=
  [(73, .var 86), (74, .lit 0), (120, .bin .add .W64 (.var 86) (.bin .mul .W64
    (.bin .add .W64 (.var 85) (.bin .mul .W64 (.var 85) (.lit 2))) (.lit 8)))]

/-- **At 595, before name `i`** of the part's `n`: the global ids' buffer (ghost 72) one of the function's blocks. -/
structure PNm [Host] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (h : PartHdr) (part : List (String × Nat) × List Nat × Bool) (i : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop extends PAft c g0 (hsBlk part.1.length (g 72) ++ bl) M g d where
  hdr : PartG g1 h part g
  lt : i < part.1.length
  name : g 73 = h.names.ptr + BitVec.ofNat 64 (24 * i)
  idx : g 74 = BitVec.ofNat 64 i
  fin : g 120 = h.names.ptr + BitVec.ofNat 64 (24 * part.1.length)
  new : (g 72, 4 * part.1.length) ∉ bl

end

public section

theorem mul24 (n : Nat) : (BitVec.ofNat 64 n + BitVec.ofNat 64 n * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 =
    BitVec.ofNat 64 (24 * n) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

/-- **`limP` at a cut without a window** is the frame. -/
theorem limP_off [Host] {k : Nat} {A : Cut2} (hrs : A.rs = rs2) {g : Nat → BitVec 64} {d : MachineData}
    {a : BitVec 64} (h : InLim (A.envAt k g d) limP a) : InLim (A.envAt k g d) lim0 a := by
  obtain ⟨q, hq, b, sz, hb, h1⟩ := h
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  rw [Cut.regions_get, hrs] at hb'
  simp only [limP, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self, b, sz, hb, h1⟩
  all_goals
    have hn : (none : Option (BitVec 64 × Nat)) = some (b, sz) := hb'
    cases hn

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st : MachineState}

/-- **514's step**: null, `handle_error`'s stop; a block, to the part's first name (595). -/
theorem c514_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) {a : BitVec 64} {h : PartHdr}
    {part : List (String × Nat) × List Nat × Bool} (hblk : ∀ b ∈ h.names.block 24, b ∈ bl) (hM : HeldM c bl M)
    (hpart : ∀ d, M d → PartAt d a h part) (hA : AtD k c D c514 (PIdRet c g0 g1 bl M h part) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtD k c D nm82 (PNm c g0 g1 bl M h part 0) g' st') ∨
      AllocAbort st') st := by
  have hP : PIdRet c g0 g1 bl M h part g st.data := hA.p
  have hrs : c514.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  have hk : edgeOk2 σ514 c514 nm82 12 wk514.S1 limP = true := ok_c514
  refine At2.walk hp hA wk514 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.of_raw hpc.1 (by rw [show reg st'.data .rdi = 4#64 from hm.regs .rdi (.lit 4) (by decide +kernel)]; decide)
        (hP.null (of_decide_eq_true (zE.symm.trans hc.1))))), fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h72 : g 72 ≠ 0 := fun h0 ↦ by
    have := zE.symm.trans hc.1
    exact absurd h0 (of_decide_eq_false this)
  have hpc' : st'.pc = Host.addrOf (k + nm82.i) := hpc
  have hlow : ∀ j < 73, gOf σ514 (c514.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 73) (by decide) hj
  have hQ : PAft c g0 ((g 72, 4 * part.1.length) :: bl) M g st.data :=
    { df := hP.df
      ghosts := hP.ghosts
      rt := hP.rt h72
      mem := hP.mem }
  have hL := hQ.leaf he hrs hA (hM.mono fun _ hX ↦ List.mem_cons_of_mem _ hX) hm w514
    (g' := gOf σ514 (c514.envAt k g st.data)) fun j hj ↦ hlow j (by omega)
  -- the names' buffer is a block of the function's
  have hcap : part.1.length ≤ h.names.cap.toNat := (hpart _ hP.mem).1.2.2.2
  have hn0 : part.1.length ≠ 0 := hP.some
  have hc0 : h.names.cap ≠ 0 := fun h0 ↦ by
    rw [h0] at hcap
    exact hn0 (Nat.le_zero.mp hcap)
  have hX : (h.names.ptr, 24 * h.names.cap.toNat) ∈ bl := hblk _ (by
    unfold VecHdr.block
    rw [ite_eq_right hc0]
    exact List.mem_singleton_self _)
  obtain ⟨σ', hrt⟩ := hL.rt
  obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt (List.mem_cons_of_mem _ hX) (o := 0) (n := 24)
    (show 0 + 24 ≤ 24 * h.names.cap.toNat by omega) (by decide)
  have h73 : gOf σ514 (c514.envAt k g st.data) 73 = h.names.ptr + BitVec.ofNat 64 0 :=
    (show gOf σ514 (c514.envAt k g st.data) 73 = g 86 from rfl).trans (hP.hdr.nPtr.trans (BitVec.add_zero _).symm)
  have w1' : NoWrap (gOf σ514 (c514.envAt k g st.data) 73) 24 := by
    rw [h73]
    exact w1
  have w2' : Mapped st'.data.dmem (gOf σ514 (c514.envAt k g st.data) 73) 24 := by
    rw [h73]
    exact w2
  have w3' : ∀ i < 24, c.fr.Heapish (gOf σ514 (c514.envAt k g st.data) 73 + BitVec.ofNat 64 i) := by
    rw [h73]
    exact w3
  have hB : hsBlk part.1.length (gOf σ514 (c514.envAt k g st.data) 72) ++ bl = (g 72, 4 * part.1.length) :: bl := by
    rw [hlow 72 (by decide), hsBlk_pos hn0]
    rfl
  refine .done _ (.inl ⟨_, At2.next hA hm hpc' hk
    (fresh_blk he hl (A := c514) (B := nm82) (more := []) rfl rfl hA (w := 73) (n := 24) rfl rfl
      (rs2_gOf (by decide)) (by decide) w1' w2' w3')
    (fun q hq ↦ ?_)
    (frameAl_carry (A := c514) (B := nm82) (g := g) (d := st.data)
      (mA := []) (mB := [(73, 24)]) rfl rfl (by rfl) (by rfl)
      fun q hq ↦ hA.m.bounds q.1 q.2 hq)
    (fun a ha ↦ frame_covD (A := c514) (B := nm82) (mA := [(52, 32), (156, 16)])
      (mB := [(52, 32), (156, 16), (73, 24)]) rfl rfl rfl rfl (by rfl) a
      (ha.imp_left fun h ↦ inLim_append.mpr ((inLim_append.mp h).imp_right (limP_off rfl))))
    { toPAft := by
        rw [hB]
        exact hL
      hdr := hP.hdr.of_keep (fun j hj ↦ hlow j (by omega)) rfl rfl rfl rfl rfl
      lt := Nat.pos_of_ne_zero hn0
      name := h73
      idx := rfl
      fin := ?_
      new := by
        rw [hlow 72 (by decide)]
        exact hP.new h72 }⟩)
  · obtain rfl : q = (.var 73, 12, 0) := List.mem_singleton.mp hq
    exact (BitVec.add_zero _).symm
  · show Sym.eval (c514.envAt k g st.data) (.bin .add .W64 (.var 86) (.bin .mul .W64
      (.bin .add .W64 (.var 85) (.bin .mul .W64 (.var 85) (.lit 2))) (.lit 8))) = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (c514.envAt k g st.data).vars 86 = h.names.ptr from hP.hdr.nPtr,
      show (c514.envAt k g st.data).vars 85 = BitVec.ofNat 64 part.1.length from hP.hdr.nLen, mul24]

#guard_axioms c514_step

end

end ProverX64V3Clmul.Execute.ExecOnce
