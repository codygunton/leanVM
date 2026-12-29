module

public import ProverX64V3Clmul.Pool.Fixups.Probe
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldEnv
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldWalks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsStep

/-!
# `merge`'s check of the next segment's first frame in `segments::run` (x86-64): the probes' exits

The facts at the scan's cuts, and the two edges every probe ends with: to the arguments' probe with
the overlay's cell known (`HX.to_arg`) and to the comparison with both cells known (`HX.to_cmp`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Cell)

open ProverAsm.Model.Segments (foldHash)

open ProverAsm.Model.Segments.RawTable (foldHash_lt)

open ProverX64V3Clmul.Execute.SegRun (CellAt)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)

open ProverX64V3Clmul.Execute.SegWalk.GLog (BitInv HasEmpty bitInv_start)

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL zeroOf eval_zeroOf)

open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_lt toNat_ofNat_toNat)

@[expose] public section

namespace HX

/-- The overlay's probe's facts: cell `k` in RDX, R8 zero, the probe at `pos`, the stride (ghost
`93`), the key's `h2` (ghost `94`). -/
def OvB [Kraken.Labels] (x : HX) (k F n pos stride : Nat) : (Nat → BitVec 64) → MachineData → Prop
    := fun g m ↦
  x.In k g ∧ x.OT.mask ≠ 0 ∧ m.regs.get64 .rdx = BitVec.ofNat 64 k ∧
    m.regs.get64 .r8 = BitVec.ofNat 64 0 ∧ Pr x.OT k F n pos stride ∧
    (g 93).toNat = stride % 2 ^ 64 ∧ H2W (g 94) k

/-- At `cOvProbe0`: the position (ghost `92`) not yet masked. -/
def Ov0Q [Kraken.Labels] (x : HX) (k F n pos stride : Nat) : (Nat → BitVec 64) → MachineData → Prop
    := fun g m ↦
  x.OvB k F n pos stride g m ∧ (g 92).toNat &&& x.OT.mask = pos

/-- At `cOvProbe`: the group's window (ghost `46`). -/
def OvQ [Kraken.Labels] (x : HX) (k F n pos stride : Nat) : (Nat → BitVec 64) → MachineData → Prop
    := fun g m ↦
  x.OvB k F n pos stride g m ∧ g 92 = BitVec.ofNat 64 pos ∧ g 46 = x.oc + BitVec.ofNat 64 pos

/-- At `cOvCand`: the matches `R` (ghost `99`), the lowest's bucket, the group (ghosts `106`,
`107`). -/
def OvCQ [Kraken.Labels] (x : HX) (k F n pos stride R j0 : Nat) : (Nat → BitVec 64) → MachineData →
    Prop :=
  fun g m ↦ x.OvB k F n pos stride g m ∧ g 92 = BitVec.ofNat 64 pos ∧ Cd x.OT k pos R j0 ∧
    g 99 = BitVec.ofNat 64 R ∧ Ln2 x.OT pos (g 106) (g 107) ∧
    g 46 = x.oc - BitVec.ofNat 64 (48 * (idxN x.OT pos R + 1)) ∧
    g 95 = 0 - BitVec.ofNat 64 (48 * idxN x.OT pos R)

/-- The arguments' probe's facts: the overlay's cell (ghosts `100` to `104`), the stride (`97`), the
key's `h2` (`105`). -/
def ArB [Kraken.Labels] (x : HX) (k F n pos stride : Nat) (g : Nat → BitVec 64) : Prop :=
  x.In k g ∧ x.T.mask ≠ 0 ∧ CellVals (x.ov k) (g 100) (g 101) (g 102) (g 103) (g 104) ∧
    Pr x.T k F n pos stride ∧ (g 97).toNat = stride % 2 ^ 64 ∧ H2W (g 105) k

/-- At `cArgProbe0`: the position (ghost `96`) not yet masked. -/
def Ar0Q [Kraken.Labels] (x : HX) (k F n pos stride : Nat) : (Nat → BitVec 64) → MachineData → Prop
    := fun g _ ↦
  x.ArB k F n pos stride g ∧ (g 96).toNat &&& x.T.mask = pos

/-- At `cArgProbe`: the group's window (ghost `46`). -/
def ArQ [Kraken.Labels] (x : HX) (k F n pos stride : Nat) : (Nat → BitVec 64) → MachineData → Prop
    := fun g _ ↦
  x.ArB k F n pos stride g ∧ g 96 = BitVec.ofNat 64 pos ∧ g 46 = x.ac + BitVec.ofNat 64 pos

/-- At `cArgCand`: the matches `R` (ghost `99`), the lowest's bucket (ghost `98`), the group. -/
def ArCQ [Kraken.Labels] (x : HX) (k F n pos stride R j0 : Nat) : (Nat → BitVec 64) → MachineData →
    Prop :=
  fun g _ ↦ x.ArB k F n pos stride g ∧ g 96 = BitVec.ofNat 64 pos ∧ Cd x.T k pos R j0 ∧
    g 99 = BitVec.ofNat 64 R ∧ Ln2 x.T pos (g 106) (g 107) ∧
    g 46 = x.ac - BitVec.ofNat 64 (40 * (idxN x.T pos R + 1)) ∧
    g 98 = -(BitVec.ofNat 64 (idxN x.T pos R) * 5#64)

/-- At `cCmpCells`: both cells. -/
def CmpQ [Kraken.Labels] (x : HX) (k : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  x.In k g ∧ CellVals (x.ov k) (g 100) (g 101) (g 102) (g 103) (g 104) ∧
    CellVals (x.ar k) (g 110) (g 111) (g 112) (g 113) (g 114)

end HX

end

public section

variable [Host]

namespace HX

variable {x : HX} {k : Nat} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The arguments' `items` tested** (`test; je`). -/
theorem items_cond [ObPin] (HE : x.E) (hA : x.At A Q g st) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 69) (.var 69)) (.lit 0)).eval
      (A.envAt x.c.k g st.data) = b) : x.T.items = 0 ↔ b = true := by
  obtain ⟨-, -, -, -, -, -, -, e69, -⟩ := hA.2.p
  have h1 := cond_nz h
  rw [show (A.envAt x.c.k g st.data).vars 69 = BitVec.ofNat 64 x.T.items from e69] at h1
  refine ⟨fun h0 ↦ h1.mp (by rw [h0]), fun hb ↦ ofNat64_inj HE.itemsLt (by norm_num) (h1.mpr hb)⟩

/-- **To the comparison**, both cells in the ghosts. -/
theorem to_cmp [ObPin] (hL : Layout x.c) (hA : x.At A Q g st) {S : SState}
    (hm : Match (A.envAt x.c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hpc : st'.pc = Host.addrOf (x.c.k + cCmpCells.i)) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 45 ≤ q.1) (hok : edgeOk2 σ A cCmpCells 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A cCmpCells) = true)
    (hk : gOf σ (A.envAt x.c.k g st.data) 45 = g 45 ∧ gOf σ (A.envAt x.c.k g st.data) 50 = g 50 ∧
      gOf σ (A.envAt x.c.k g st.data) 54 = g 54 ∧ gOf σ (A.envAt x.c.k g st.data) 55 = g 55 ∧
      gOf σ (A.envAt x.c.k g st.data) 67 = g 67 ∧ gOf σ (A.envAt x.c.k g st.data) 68 = g 68 ∧
      gOf σ (A.envAt x.c.k g st.data) 69 = g 69)
    (hQ : x.CmpQ k (gOf σ (A.envAt x.c.k g st.data)) st'.data) :
    x.At cCmpCells (x.CmpQ k) (gOf σ (A.envAt x.c.k g st.data)) st' :=
  HX.next hL hA hm hmem (rest := []) (ro := []) (al := []) rfl rfl rfl rfl (by decide) (by decide)
    hpc hσ hok hcov hk (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) hQ

/-- **To the arguments' probe**, the overlay's cell in the ghosts, the key the term `s`. -/
theorem to_arg [ObPin] (hL : Layout x.c) (HE : x.E) (hA : x.At A Q g st) {S : SState}
    (hm : Match (A.envAt x.c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hpc : st'.pc = Host.addrOf (x.c.k + cArgProbe0.i)) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 45 ≤ q.1) (hok : edgeOk2 σ A cArgProbe0 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A cArgProbe0) = true)
    (hk : gOf σ (A.envAt x.c.k g st.data) 45 = g 45 ∧ gOf σ (A.envAt x.c.k g st.data) 50 = g 50 ∧
      gOf σ (A.envAt x.c.k g st.data) 54 = g 54 ∧ gOf σ (A.envAt x.c.k g st.data) 55 = g 55 ∧
      gOf σ (A.envAt x.c.k g st.data) 67 = g 67 ∧ gOf σ (A.envAt x.c.k g st.data) 68 = g 68 ∧
      gOf σ (A.envAt x.c.k g st.data) 69 = g 69)
    {s : Sym} (hs : s.eval (A.envAt x.c.k g st.data) = BitVec.ofNat 64 k)
    (e96 : gOf σ (A.envAt x.c.k g st.data) 96 = (foldS s).eval (A.envAt x.c.k g st.data))
    (e97 : gOf σ (A.envAt x.c.k g st.data) 97 = BitVec.ofNat 64 0)
    (e105 : gOf σ (A.envAt x.c.k g st.data) 105 = (h2S s).eval (A.envAt x.c.k g st.data))
    (hI : x.In k (gOf σ (A.envAt x.c.k g st.data))) (hi : x.T.items ≠ 0)
    (hv : CellVals (x.ov k) (gOf σ (A.envAt x.c.k g st.data) 100)
      (gOf σ (A.envAt x.c.k g st.data) 101) (gOf σ (A.envAt x.c.k g st.data) 102)
      (gOf σ (A.envAt x.c.k g st.data) 103) (gOf σ (A.envAt x.c.k g st.data) 104)) :
    ∃ n, x.At cArgProbe0 (x.Ar0Q k (x.T.mask + 1) n (foldHash k &&& x.T.mask) 0)
      (gOf σ (A.envAt x.c.k g st.data)) st' := by
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hI.2 HE.fin_lt
  obtain ⟨n, hP⟩ := Pr.start HE.args.ends k
  refine ⟨n, HX.next hL hA hm hmem (rest := []) (ro := []) (al := []) rfl rfl rfl rfl (by decide)
    (by decide) hpc hσ hok hcov hk (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) ⟨⟨hI, HE.argNe hi, hv, hP, ?_, ?_⟩, ?_⟩⟩
  · rw [e97]
    rfl
  · rw [e105]
    exact h2S_bytes hs hk32
  · rw [e96, eval_foldS hs hk32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (foldHash_lt k)]

end HX

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
