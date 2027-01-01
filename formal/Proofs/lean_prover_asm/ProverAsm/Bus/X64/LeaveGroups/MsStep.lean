module

public import ProverAsm.Bus.X64.LeaveGroups.PmStep
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeaveGroups.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.QuaternaryLayerStateLeaveGroups

/-!
# `leave_groups`: after `memset`

`ms_step`: the block's last 24 bytes and the loop's words, to the first group's head `h`.
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups
open ProverAsm.Bus.X64.LayoutTables.Tables (Safe RtOk.write safe_live)

set_option Elab.async false

@[expose] public section

sym_walk wMs := run code (jumpTable code) cuts ms.i ms.S

theorem ms_edge : edgeOk2 σH ms h 6 wMs.S0 [(0, 0, 256), (6, 0, 24)] = true := by decide +kernel

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {ly : Layer} {b : LayerBufs} {m0 d : MachineData}
  {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- **From `ms`**: the block's last 24 bytes and the loop's words, to the first group's head. -/
theorem Inp.ms_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtL k S σ0 m0 ms (PMs rt σ0 m0 ly b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtL k S σ0 m0 h (PH rt σ0 m0 ly b) g' st') st := by
  obtain ⟨hdf, ⟨hpos, h23, h24, h25, h28, h29⟩, h30, ⟨σ1, hrt, hl, hB, hn0, hal⟩, hgrp⟩ := hA.p
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  have hBnw : (g 26).toNat + 1536 * nG ly ≤ 2 ^ 64 := hB.2.1
  have hstd : StdL ms = true := by decide
  set E := ms.envAt k g st.data with hE
  have hb6 : E.regions[6]? = some (g 30, 24) := rfl
  -- a byte of region 6 is the block's
  have h6 : ∀ a, InLim E [(6, 0, 24)] a → ∃ i < 1536 * nG ly, a = g 26 + BitVec.ofNat 64 i := fun a ha ↦ by
    have hnw : NoWrap (g 30) 24 := by unfold NoWrap; rw [h30, toNat_add_ofNat _ _ (by omega)]; omega
    have h' := inLim_single hb6 hnw ha
    rw [inRange_iff hnw] at h'
    obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
    exact ⟨1536 * nG ly - 24 + i, by omega, by rw [h30, addr_add]⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMs ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf (edgeOk2_within ms_edge)
  have hL : ∀ q ∈ ms.dirty ++ [(0, 0, 256), (6, 0, 24)], q = (0, 0, 256) ∨ q = (6, 0, 24) := by decide
  have hL' : ∀ q ∈ [(0, 0, 256), (6, 0, 24)], q = ((0, 0, 256) : Nat × Nat × Nat) ∨ q = (6, 0, 24) := by decide
  refine .done _ ⟨_, hA.next_out (B := h) hm hpc (σ := σH) (p := 6) (lim := [(0, 0, 256), (6, 0, 24)]) ms_edge
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) (fun a ha ↦ ?_)
    ⟨⟨hm.df.trans hdf, ⟨hpos, h23, h24, h25, h28, h29⟩, ?_, ⟨σ1, ?_, hl, hB.kept hk, hn0, hal⟩, ?_⟩,
      0, hpos, ⟨rfl, ?_, ?_, rfl, ?_⟩, fun i hi ↦ absurd hi (by omega)⟩⟩
  · -- the frame's bytes stay dirty; the block's are the heap's
    rcases ha with ha | ha
    · rcases inLim_two hL ha with ha | ha
      · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, 256)]) (by decide +kernel) ha)
      · obtain ⟨i, hi, rfl⟩ := h6 _ ha
        exact .inr (.inl (hB.2.2 i hi).1)
    · exact .inr (.inl ha)
  · show (Sym.bin .add .W64 (.var 23) (.var 28)).eval E = _
    rw [add_eval]
    show g 23 + g 28 = _
    rw [h23, h28]
  · -- the runtime, across the frame's and the block's bytes
    refine RtOk.write hrt hs hk (holeKept_of_match hm hA.wf rfl) fun a ha ↦ ?_
    rcases inLim_two hL' ha with ha | ha
    · exact I.safe_stack hrt (I.frame_lim hS hA hstd ha)
    · obtain ⟨i, hi, rfl⟩ := h6 _ ha
      exact safe_live (x := (g 26, 1536 * nG ly)) hrt (by rw [hl]; exact List.mem_cons_self) (LayoutTables.inRange_add hi)
  · refine I.grp_frame hgrp hs fun a ha ↦ ?_
    rcases inLim_two hL' ha with ha | ha
    · exact .inr (.inr (I.frame_lim hS hA hstd ha))
    · obtain ⟨i, hi, rfl⟩ := h6 _ ha
      exact (hB.2.2 i hi).1.imp_right .inl
  · show g 23 = _
    rw [h23, Nat.mul_zero, BitVec.add_zero]
  · show (Sym.bin .add .W64 (.lit 1360) (.var 26)).eval E = _
    rw [add_eval]
    show BitVec.ofNat 64 1360 + g 26 = g 26 + BitVec.ofNat 64 (1360 + 1536 * 0)
    rw [BitVec.add_comm]
  · show g 26 = g 26 + BitVec.ofNat 64 (1536 * 0)
    rw [Nat.mul_zero, BitVec.add_zero]

end

end

end ProverAsm.Bus.X64.LeaveGroups
