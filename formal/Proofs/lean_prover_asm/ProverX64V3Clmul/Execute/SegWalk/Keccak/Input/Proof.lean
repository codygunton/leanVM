module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Grow

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: `InputSpec`

`input_spec`: from the reads done (5683), `keccak_input` (`input_call`); its `Err` on to the
error exit 10485 (`input_err`); its `Ok` pushed on `keccak_steps`, after `grow_one` when full
(`input_grow`), to the rounds (5769, `push_rounds`). The callees' contracts are hypotheses:
`KeccakInputE`, `KeccakFaultE` and `grow_one<Lanes>`'s (`SegKeccakCallees`' `keccakInput`,
`keccakFault`, `lanesGrowOne`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOneSpecFor)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Execute (keccakFill)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- An old element's byte lies in `keccak_steps`' block. -/
theorem old_mem (P : LanesPre c la hk ks) {i : Nat} (hi : i < lanesBytes * ks.size) :
    InRegions (hk.block lanesBytes) (hk.ptr + BitVec.ofNat 64 i) := by
  have hle : ks.size ≤ hk.cap.toNat := P.hdr.2.2.2
  have hi' : i < lanesBytes * hk.cap.toNat :=
    Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle)
  have hcap0 : hk.cap ≠ 0 := cap_ne_of_toNat fun h0 ↦ by rw [h0] at hi'; omega
  have hmem : (hk.ptr, lanesBytes * hk.cap.toNat) ∈ hk.block lanesBytes := by
    rw [block_of_ne hcap0]; exact List.mem_singleton_self _
  have hinR : InRange hk.ptr (lanesBytes * hk.cap.toNat) (hk.ptr + BitVec.ofNat 64 i) :=
    inRange_off0 hi'
  exact ⟨(hk.ptr, lanesBytes * hk.cap.toNat), hmem, hinR⟩

/-- **The input through its call** (5683 over 5696 to 5769, or the error exit 10485): at the call of `keccak_input` the memory is that of the reads' end and RSI holds the flags; then
`InputSpec`'s end. -/
theorem input_via (hpl : KOn ρ k c la) (hIn : KeccakInputE ρ c.rt c.S)
    (hlanes : AnyStop ρ ∨ ks.size ≤ ProverAsm.Model.Execute.maxSteps) (hF20 : KeccakFaultE ρ c.rt c.S) (hGrow : GrowOneE ρ lanesGrowOneSym 200 8 c.rt c.S)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : LeanVM.Semantics.KeccakFlags} {reads : List (LeanVM.Parameters.K × LeanVM.Parameters.K)} {cs : List Nat}
    {s : SegMem GPow} {m : MachineData} (Pr : Pre c mo tail b8 cap out x flags la hk ks) (M : ReadsDone c la hk out reads cs s m) (hrm : Room ρ s 1 1) :
    Runtime.Via ρ.tr ρ.Stp (AtIn k flags m.dmem) (fun st ↦
        (st.pc = Host.addrOf (k + 5769) ∧ ∃ lanes, ProverAsm.Model.Execute.keccakInputOf flags reads = some lanes ∧
          Rounds c la hk ks lanes out (cs, (keccakFill flags reads).lane) s lanes st.data) ∨
        (ProverAsm.Model.Execute.keccakInputOf flags reads = none ∧ ErrAtExit k c la hk ks [10485] .keccakInput st) ∨
        ρ.Stp st) ⟨m, Host.addrOf (k + 5683)⟩ := by
  have H : OpPre c := Pr.toOpPre
  have P : LanesPre c la hk ks := Pr.lanes
  obtain ⟨σ1, h1, tb1, hSt⟩ := M.step
  have hS : StepAt c hk s m σ1 h1 tb1 := hSt
  obtain ⟨hs0, -, -, -, -, -, hbl, -⟩ := hSt
  refine input_call hpl H P Pr.op Pr.frameW.laW hIn M hS (fun st h ↦ .done _ (.inr (.inr h)))
    (fun st ci hpc hki hci A hcw ↦ ?_) fun st lanes hki hcase A hrbx hw hfill ↦ ?_
  · exact (input_err hpl H P Pr.frameW.progW hF20 M.toMid hS hrm hpc A hci hcw).monoR fun st' h ↦
      h.elim (fun h ↦ .inr (.inl ⟨hki, h⟩)) fun h ↦ .inr (.inr h)
  have fin : ∀ st', (st'.pc = Host.addrOf (k + 5749) ∧
      ∃ σ2 hk2, AtPush c σ1 m la hk ks lanes (keccakFill flags reads).lane.toNat σ2 hk2 st'.data) ∨ ρ.Stp st' →
      Eventually ρ.tr (fun st ↦
        (st.pc = Host.addrOf (k + 5769) ∧ ∃ lanes, ProverAsm.Model.Execute.keccakInputOf flags reads =
          some lanes ∧ Rounds c la hk ks lanes out (cs, (keccakFill flags reads).lane) s
            lanes st.data) ∨
        (ProverAsm.Model.Execute.keccakInputOf flags reads = none ∧
          ErrAtExit k c la hk ks [10485] .keccakInput st) ∨ ρ.Stp st) st' := by
    rintro st' (⟨hpc, σ2, hk2, AP⟩ | h)
    · exact (push_rounds hpl H P M hS hrm Pr.frameW.laW hpc AP).monoR fun st'' h ↦
        .inl ⟨h.1, lanes, hki, h.2⟩
    · exact .done _ (.inr (.inr h))
  rcases hcase with ⟨hpc, hne⟩ | ⟨hpc, heq⟩
  · -- Room: the push at once, the block as it was.
    have hkeep : ∀ p, InRange la 24 p ∨ InRegions (hk.block lanesBytes) p →
        st.data.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦
      (lanes_kept H P M.toMid hs0 lOk_ok A.frame hp).trans (M.lanes p hp)
    refine fin st (.inl ⟨hpc, σ1, hk, ?_⟩)
    exact
      { kept := A.kept
        frame := A.frame.mono (fun _ h ↦ .inl h) fun _ h ↦ h.elim
        rsp := A.rsp
        df := A.df
        r15 := A.r15
        rbx := hrbx
        hdr := ProverX64V3Clmul.Hints.VecHdrAt.of_agree P.hdr fun p hp ↦ hkeep p (.inl hp)
        room := by have := P.hdr.2.2.2; omega
        cap63 := P.cap
        live := fun b hb ↦ ⟨(hbl b hb).1, fun i hi ↦ A.kept _ ((hbl b hb).2.1 i hi),
          (hbl b hb).2.2⟩
        old := fun i hi ↦ (lanes_kept H P M.toMid hs0 lOk_ok A.frame (.inr (old_mem P hi)))
        swap := fun y ↦ ⟨fun h ↦ (em (y ∈ hk.block lanesBytes)).elim .inr fun hn ↦ .inl ⟨h, hn⟩,
          fun h ↦ h.elim And.left fun hy ↦ (hbl y hy).1⟩
        handed := .inl rfl
        lanesW := hw
        fillW := hfill
        hole := A.hole }
  · -- Full: `grow_one`, then the push.
    exact (input_grow hpl H P M.toMid hS hrm hlanes Pr.frameW.laW hGrow hpc A hrbx heq hw hfill).bindR fin

/-- **`InputSpec`** (5683 to 5769, or the error exit 10485): the lanes of `keccakInputOf` pushed on
`keccak_steps` at the rounds, its `none` at the exit, or a stop. -/
theorem input_spec (hpl : KOn ρ k c la) (hIn : KeccakInputE ρ c.rt c.S)
    (hlanes : AnyStop ρ ∨ ks.size ≤ ProverAsm.Model.Execute.maxSteps) (hF20 : KeccakFaultE ρ c.rt c.S) (hGrow : GrowOneE ρ lanesGrowOneSym 200 8 c.rt c.S) :
    InputSpec ρ k c la hk ks :=
  fun _ _ _ _ _ _ _ _ _ _ _ Pr _ M hrm ↦ (input_via hpl hIn hlanes hF20 hGrow Pr M hrm).run fun _ h ↦ .inr (.inr h)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.input_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
