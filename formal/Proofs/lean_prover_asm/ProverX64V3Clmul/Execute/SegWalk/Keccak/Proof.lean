module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.WriteUses
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Model
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Emit
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): its contract from its pieces

`spec`: `Spec` from the pieces' obligations (`Pieces`, `Cuts.lean`), chained in the code's order
along the model's step (`keccak_step`): the cells (`cellsE`), the reads (`keccakReadsS`), the input
(`keccakInputOf`), the rounds (`keccakF1600`), the base (`cellAt fp out`), the unplaced or the
placed write (`keccakWriteS`, by `flags.place`), the row. Each piece's fault ends at one of its
error exits, all among `errExits` (`ErrAtExit.mono`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (runOpS runOpE Plan Run Fault cellAt keccakOffsets keccakInputOf
  keccakReadsS keccakWriteS keccakWriteE keccakWriteE_fst keccakFill
  MachineM)
open ProverAsm.Model.Execute.Except (ok_bind' error_bind')
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (Emit readCountsN)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host]

/-- **The pieces' obligations**, at the handler's context `c`, `keccak_steps` at `la` with header
`hk` and the steps `ks`. -/
structure Pieces (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop where
  cells : CellsSpec ρ k c la hk ks
  reads : ReadsSpec ρ k c la hk ks
  input : InputSpec ρ k c la hk ks
  rounds : RoundsSpec ρ k c la hk ks
  base : BaseSpec ρ k c la hk ks
  unplaced : UnplacedSpec ρ k c la hk ks
  placed : PlacedSpec ρ k c la hk ks
  row : RowSpec ρ k c la hk ks

/-- **`Spec`'s end** for the model's result `E` from the run `r`, `F` the result with its emit: at the
back edge with `Next` and `E` a step (the pc advanced, one row recorded, the pending counts
drained), the row's words `v` its emit's, at an error exit with
`ErrOut` and `E` its fault, or a stop. -/
def KOut (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) (r : Run)
    (F : LeanIsaProgram → Except Fault (((Run × Array KeccakState) × Emit) × SegMem GPow))
    (E : Except Fault ((Run × Array KeccakState) × SegMem GPow)) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 9534) ∧ ∃ r' ks' s' v, E = .ok ((r', ks'), s') ∧
      Next c (fw c) la hk ks ks' s' r'.pc r'.fp (kFields c.pc c.fp c.cnt v) st.data ∧ r' = { r with pc := r.pc + 1 } ∧
      (∀ t, s'.seg.rows t ≤ c.s.seg.rows t + 1) ∧ s'.seg.pending = #[] ∧ s'.seg.nbump = 0 ∧
      ∀ prog, ∃ e, F prog = .ok (((r', ks'), e), s') ∧ readCountsN e.cells (segCnt c.s) = v.cs ∧
        e.fill = v.fill ∧ e.placed = v.pl) ∨
    (∃ e ∈ errExits, st.pc = Host.addrOf (k + e) ∧ ∃ f, E = .error f ∧
      ErrOut c (fw c) la hk ks (faultTag f) e st.data) ∨ ρ.Stp st

section
variable {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- `ErrAtExit` among more exits. -/
theorem ErrAtExit.mono {l l' : List Nat} {f : Fault} {st : MachineState}
    (h : ErrAtExit k c la hk ks l f st) (hsub : ∀ e ∈ l, e ∈ l') : ErrAtExit k c la hk ks l' f st :=
  let ⟨e, he, hpc, hO⟩ := h
  ⟨e, hsub e he, hpc, hO⟩

/-- A piece's fault at one of `errExits`: `KOut`'s error branch. -/
theorem kout_err {r : Run}
    {F : LeanIsaProgram → Except Fault (((Run × Array KeccakState) × Emit) × SegMem GPow)}
    {E : Except Fault ((Run × Array KeccakState) × SegMem GPow)}
    {f : Fault} {st : MachineState} (hE : E = .error f) (h : ErrAtExit k c la hk ks errExits f st) :
    KOut ρ k c la hk ks r F E st :=
  let ⟨e, he, hpc, hO⟩ := h
  .inr (.inl ⟨e, he, hpc, f, hE, hO⟩)

/-- A write's obligation with its exits among `errExits`. -/
theorem WriteSpec.mono {place : Bool} {exits : List Nat}
    (h : WriteSpec ρ k c la hk ks place exits) (hsub : ∀ e ∈ exits, e ∈ errExits) :
    WriteSpec ρ k c la hk ks place errExits :=
  fun mo tail b8 cap out x flags lanes w s base m hpl P sd hB hrm ↦
    (h mo tail b8 cap out x flags lanes w s base m hpl P sd hB hrm).monoR fun _ h ↦
      h.imp_right (Or.imp_left fun ⟨f, hf, hE⟩ ↦ ⟨f, hf, hE.mono hsub⟩)

/-- **The write for the op's flags**: the unplaced or the placed one. -/
theorem Pieces.write (Pc : Pieces ρ k c la hk ks) (flags : KeccakFlags) :
    WriteSpec ρ k c la hk ks flags.place.isSome errExits := by
  cases flags.place with
  | none => exact Pc.unplaced.mono (by decide)
  | some _ => exact Pc.placed.mono (by decide)

omit [Host] in
/-- `tailE` where `keccak_input` fails. -/
theorem tailE_none {r : Run} {flags : KeccakFlags} {fp out : Nat} {reads : List (K × K)}
    {s : SegMem GPow} (h : keccakInputOf flags reads = none) :
    tailE r ks flags fp out reads s = .error .keccakInput := by
  unfold tailE
  rw [h]

omit [Host] in
/-- `tailE` where `keccak_input` gives the lanes. -/
theorem tailE_some {r : Run} {flags : KeccakFlags} {fp out : Nat} {reads : List (K × K)}
    {s : SegMem GPow} {lanes : KeccakState} (h : keccakInputOf flags reads = some lanes) :
    tailE r ks flags fp out reads s = (cellAt fp out).bind fun base ↦
      (keccakWriteS base flags (keccakF1600 lanes) s).bind fun p ↦
        .ok (({ r with pc := r.pc + 1 }, ks.push lanes), p.2.row 5) := by
  unfold tailE
  rw [h]

omit [Host] in
/-- `Machine::row(t)` records one row of table `t`. -/
theorem row_rows (s : SegMem GPow) (t u : Nat) : (s.row t).seg.rows u ≤ s.seg.rows u + 1 := by
  by_cases h : u = t <;> simp [SegMem.row, ProverAsm.Model.Segments.setAt, h]

/-- **`KECCAK`'s end from its pieces** (`KOut`), at the model's run `r` (its `fp` and pc the
context's). -/
theorem spec_out (Pc : Pieces ρ k c la hk ks) {plan : Plan} {r : Run} {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    (P : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) (hfp : r.fp = c.fp)
    (hpc : r.pc = c.pc) (hrm : Room ρ c.s 6 64) :
    Eventually ρ.tr (KOut ρ k c la hk ks r
      (fun prog ↦ runOpE (M := SegMem GPow) plan prog ks r (.keccak mo tail b8 cap out x flags) c.s)
      (runOpS (M := SegMem GPow) plan ks r (.keccak mo tail b8 cap out x flags) c.s))
      ⟨c.m0, Host.addrOf (k + entry)⟩ := by
  show Eventually ρ.tr (KOut ρ k c la hk ks r
    (fun prog ↦ runOpE (M := SegMem GPow) plan prog ks r (.keccak mo tail b8 cap out x flags) c.s)
    (runOpS (M := SegMem GPow) plan ks r (.keccak mo tail b8 cap out x flags) c.s)) _
  rw [keccak_step, hfp]
  refine (Pc.cells mo tail b8 cap out x flags P).bindR fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpc1, cells, hce, hC⟩ | ⟨f, hce, hE⟩ | hs
  rotate_left
  · exact .done _ (kout_err (by rw [hce, error_bind']) (hE.mono (by decide)))
  · exact .done _ (.inr (.inr hs))
  rw [hce, ok_bind']
  obtain ⟨d1, a1⟩ := st1
  obtain rfl : a1 = _ := hpc1
  refine (Pc.reads mo tail b8 cap out x flags cells d1 P sd hce hC (hrm.mono (by decide) (by decide))).bindR fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, reads, s, hrd, hR⟩ | ⟨f, hrd, hE⟩ | hs
  rotate_left
  · exact .done _ (kout_err (by rw [hrd, error_bind']) (hE.mono (by decide)))
  · exact .done _ (.inr (.inr hs))
  rw [hrd, ok_bind']
  have hrs : Room ρ s 6 47 := hrm.uses (n := 6) (k := 0) (r := 47) (j := 17) (reads_uses hce hrd)
  obtain ⟨d2, a2⟩ := st2
  obtain rfl : a2 = _ := hpc2
  refine (Pc.input mo tail b8 cap out x flags reads _ s d2 P sd hR (hrs.mono (by decide) (by decide))).bindR fun st3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, lanes, hin, hL⟩ | ⟨hin, hE⟩ | hs
  rotate_left
  · exact .done _ (kout_err (tailE_none hin) (hE.mono (by decide)))
  · exact .done _ (.inr (.inr hs))
  rw [tailE_some hin]
  obtain ⟨d3, a3⟩ := st3
  obtain rfl : a3 = _ := hpc3
  refine (Pc.rounds mo tail b8 cap out x flags lanes _ s d3 P hL).bindR fun st4 h4 ↦ ?_
  obtain ⟨hpc4, hF⟩ := h4
  obtain ⟨d4, a4⟩ := st4
  obtain rfl : a4 = _ := hpc4
  refine (Pc.base mo tail b8 cap out x flags lanes _ s d4 P sd hF (hrs.mono (by decide) (by decide))).bindR fun st5 h5 ↦ ?_
  rcases h5 with ⟨hpc5, base, hb, hB⟩ | ⟨f, hb, hE⟩ | hs
  rotate_left
  · exact .done _ (kout_err (by rw [hb, error_bind']) (hE.mono (by decide)))
  · exact .done _ (.inr (.inr hs))
  rw [hb, ok_bind']
  obtain ⟨d5, a5⟩ := st5
  obtain rfl : a5 = _ := hpc5
  refine (Pc.write flags mo tail b8 cap out x flags lanes _ s base d5 rfl P sd hB (hrs.mono (by decide) (by decide))).bindR
    fun st6 h6 ↦ ?_
  rcases h6 with ⟨hpc6, pl, s', hw, hRP⟩ | ⟨f, hw, hE⟩ | hs
  rotate_left
  · exact .done _ (kout_err (by rw [hw, error_bind']) hE)
  · exact .done _ (.inr (.inr hs))
  have hwS : keccakWriteS base flags (keccakF1600 lanes) s = .ok ((), s') := by
    rw [← keccakWriteE_fst, MachineM.map_apply, hw]
    rfl
  rw [hwS, ok_bind']
  obtain ⟨d6, a6⟩ := st6
  obtain rfl : a6 = _ := hpc6
  refine (Pc.row mo tail b8 cap out x flags lanes _ s' d6 P sd hRP
    ((hrs.uses (n := 3) (k := 3) (r := 34) (j := 13) (write_uses hB.baseLt hwS)).mono (by decide) (by decide))).monoR fun st7 h7 ↦ ?_
  rcases h7 with ⟨hpc7, hN⟩ | hs
  · refine .inl ⟨hpc7, { r with pc := r.pc + 1 }, ks.push lanes, s'.row 5,
      ⟨readCountsN cells (segCnt c.s) ++ readCountsN (outsOf base flags) (segCnt s),
        (keccakFill flags reads).lane, pl⟩, rfl, ?_⟩
    refine ⟨?_, rfl, fun t ↦ ?_, rfl, rfl, keccak_emit hfp hce hrd hin hb hw⟩
    · show Next c (fw c) la hk ks (ks.push lanes) (s'.row 5) (r.pc + 1) r.fp _ st7.data
      rw [hpc, hfp]
      exact hN
    · rw [← hRP.rowsEq]
      exact row_rows s' 5 t
  · exact .inr (.inr hs)

/-- **`KECCAK`'s contract from its pieces**, at the model's run `r` (its `fp` and pc the
context's). -/
theorem spec (Pc : Pieces ρ k c la hk ks) {plan : Plan} {r : Run} {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    (P : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) (hfp : r.fp = c.fp)
    (hpc : r.pc = c.pc) (hrm : Room ρ c.s 6 64) :
    Spec ρ k c la hk plan ks r mo tail b8 cap out x flags :=
  (spec_out Pc P sd hfp hpc hrm).monoR fun _ h ↦
    h.imp_left fun ⟨hpc', r', ks', s', _, hE, hN, _⟩ ↦ ⟨hpc', r', ks', s', _, hE, hN⟩

end

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.spec_out
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak
