module

public import ProverX64V3Clmul.Ntt.Transpose.OutFacts
public import ProverX64V3Clmul.Ntt.Transpose.LaneIn
public import ProverAsm.Runtime.X64.ClaimConf
import all ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the copy out's bytes

`CopyWr x`: the copy out writes the tile `x.t` in the output and the call's stack (the return address of a `memcpy`, and
`memcpy`'s own stack). `CopyRd x b`: it reads these, and what the lane loop reads (`LaneRd`), the buffer at `b` among
them. `CopyIn C x b`: the step relation `C` has these bytes. `copy_cut_in`: the cuts of the copy out are confined; their
walks store to the frame only (`w306Ro`, `w23Ro`, `w322Ro`, `w354Ro`), and the blocks' loop to its block (`w334Ro`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **What the copy out writes**: the call's stack and the tile in the output. -/
def CopyWr (x : Ctx) (q : BitVec 64) : Prop := scratchRet x.m0 x.n q ∨ OutTile x x.t q

/-- **What the copy out reads**, the buffer at `b`: what the lane loop reads, and what it writes. -/
def CopyRd [Kraken.Labels] (x : Ctx) (b q : BitVec 64) : Prop := LaneRd x b q ∨ CopyWr x q

/-- **The step relation `C` has the copy out's bytes.** -/
structure CopyIn [Host] (C : X64.Conf) (x : Ctx) (b : BitVec 64) : Prop where
  rd : ∀ q, CopyRd x b q → C.Rd q
  wr : ∀ q, CopyWr x q → C.Wr q

/-- The regions that the copy out's walks do not store to: all of `.L…_13`'s but the frame. -/
def cpRo : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

end

public section

/-- The copy out's walks with all regions but the frame read-only, and but the block in the output, have the same
leaves: they store to no other. -/
theorem w306Ro : runRo code (jumpTable code) cuts c306.i c306.S cpRo =
    run code (jumpTable code) cuts c306.i c306.S := by
  rw [w306]; decide +kernel
theorem w23Ro : runRo code (jumpTable code) cuts c23.i c23.S cpRo = run code (jumpTable code) cuts c23.i c23.S := by
  rw [w23]; decide +kernel
theorem w322Ro : runRo code (jumpTable code) cuts c322.i c322.S cpRo =
    run code (jumpTable code) cuts c322.i c322.S := by
  rw [w322]; decide +kernel
theorem w334Ro : runRo code (jumpTable code) cuts c334.i c334.S (cpRo ++ [15]) =
    run code (jumpTable code) cuts c334.i c334.S := by
  rw [w334]; decide +kernel
theorem w354Ro : runRo code (jumpTable code) cuts c354.i c354.S cpRo =
    run code (jumpTable code) cuts c354.i c354.S := by
  rw [w354]; decide +kernel

/-- **A callee's stack and return address**, at a call from the frame's base, are the call's stack. -/
theorem Ok.calleeSR [Kraken.Labels] {x : Ctx} (hx : Ok x) {d : MachineData} (hrsp : rspOf d = x.fb) {p : BitVec 64}
    (h : scratchRet d x.S p) : scratchRet x.m0 x.n p := by
  obtain ⟨h1, -, -⟩ := hx.n_toNat
  have hfb := hx.fb_toNat
  have hS : x.S + 56 ≤ (rspOf d).toNat := by
    rw [hrsp, hfb]; simp only [Ctx.n, tlmStack, tlmFrame] at h1; omega
  exact hx.calleeRet hrsp (scratchRet_mono hS (S' := x.S) (by omega) h)

variable [Host] {k : Nat} {x : Ctx}

/-- **A region of `.L…_13`'s is confined** at a cut of the copy out: it is read, and the frame alone is written. -/
theorem copy_reg_in {c : Cut2} (hx : Ok x) (hc : c.rs.take 14 = rsV) (hl : c.labels = labs)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out H c P g st (rtRel x.Rel)) (hTS : TS x g st.data) {C : X64.Conf}
    (hin : CopyIn C x (g 54)) {r : Nat} (hr : r < 14) {a : BitVec 64} {n : Nat}
    (ha : (c.regions g)[r]? = some (a, n)) :
    ∀ i < n, C.Rd (a + BitVec.ofNat 64 i) ∧ (r ∉ cpRo → C.Wr (a + BitVec.ofNat 64 i)) := by
  have hreg : ∀ r < 14, (c.envAt k g st.data).regions[r]? = (rsV[r]?).map fun p ↦ (g p.1, p.2) := fun r hr ↦ by
    show (c.regions g)[r]? = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc]
  have hlab : c.S.labels = labs := hl
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (hreg 2 (by decide))).symm.trans
      (hA.m.labels _ 2 ((congrArg (List.lookup ("memcpy" ++ "@GOTPCREL")) hlab).trans rfl))
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (hreg 3 (by decide))).symm.trans
      (hA.m.labels _ 3 ((congrArg (List.lookup ("memset" ++ "@GOTPCREL")) hlab).trans rfl))
  have e17 := g17_eq hA
  intro i hi
  refine ⟨hin.rd _ (.inl (regV_read hTS.1 hTS.2.1 hc e17 (hA.fixed.regs .rdi) e18 e19 (g 54) hr ha i hi)),
    fun hro ↦ hin.wr _ (.inl ?_)⟩
  -- the frame
  obtain rfl : r = 0 := by
    have h : ∀ r < 14, r ∉ cpRo → r = 0 := by decide
    exact h r hr hro
  have h0 : (c.regions g)[0]? = some (g 17, 184) := hreg 0 (by decide)
  rw [h0, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rw [e17]
  exact (hx.frameByte hi).2.1

/-- **A cut of the copy out is confined**, its regions `.L…_13`'s. -/
theorem copy_cut_in {c : Cut2} (hx : Ok x) (hc : c.rs = rsV) (hl : c.labels = labs)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out H c P g st (rtRel x.Rel)) (hTS : TS x g st.data) {C : X64.Conf}
    (hin : CopyIn C x (g 54)) : Cut.In C.Rd C.Wr { c.toCut with ro := cpRo } g := by
  intro r a n ha
  have ha' : (c.regions g)[r]? = some (a, n) := ha
  have hr : r < 14 := by
    have := regions_lt ha'
    rw [hc] at this
    exact this
  exact copy_reg_in hx (by rw [hc]; rfl) hl hA hTS hin hr ha'

end

end ProverX64V3Clmul.Ntt.Transpose
