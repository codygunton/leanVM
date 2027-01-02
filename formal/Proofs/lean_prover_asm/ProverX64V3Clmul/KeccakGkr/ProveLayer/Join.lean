module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Libs
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.FirstTable
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Row
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Elems
import ProverAsm.Heavy

/-!
# `prove_layer`'s stretches, joined (x86-64)

`layer_tables_of`: the row C9.14 (`Rows.LayerTablesAndPass`) from the stretches of this file and a premise for the last one: `LastStretch`, from the table's last row in the standard basis (`8263`) to the return, which `Rows/Last.lean` proves. It has only the premises of the row at the call (`RowCall`) and the state at its start.

- `RoundCut.reach`: from a round's challenge to any later round's.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Join

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut (Held)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Contract.Bus.Rows (BusCalls)
open ProverAsm.Model.KeccakGkr.Stage
open ProverAsm.Model.KeccakGkr.Callees (WRow TailStateW)
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverX64V3Clmul.KeccakGkr.Layer.TablePass (tableFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass (foldFrame)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor levelBytes)
open ProverX64V3Clmul.Mle.EvalPar (claimStack calleeStack)
open ProverX64V3Clmul.KeccakGkr.Prove (drive proveLayerSym ProveLayerPost)
open ProverX64V3Clmul.KeccakGkr.Rows
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ToSkip ToRound Round

set_option Elab.async false

@[expose] public section

/-- **The premises of the rows at one call** of `prove_layer`, entered at `m0`. -/
structure RowCall [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off k S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) : Prop where
  calls : BusCalls rt S0 Sw tb cell off
  hole : HoleOff rt
  placed : NativeRustcX64.Placed layerCode k
  stack : layerStack S0 ≤ S
  budget : rt.budget = S0
  entry : LayerEntry rt S tb cell off a d m0

/-- **The table at a cut of the rounds over it**, `x` the specification's state there. The table's rows are in the power basis of `x.s`, the first `live` ones of each segment (`TableOk`, `TailRep`). Each later row of a
segment is the padding row that the scratch holds for it, so no row is read that no one wrote. With these, the table stands for all rows of the packs `base` (`TableRepr`), which the last challenges, one or two, fold
into the packs of `x`: the code folds the table only before its next pass. -/
def TableHeld (a : LayerArgs) (m0 : MachineData) (x : LayerState) (m : MachineData) : Prop :=
  ∃ (h : Bool) (tw : TailStateW) (ts : TailState) (padsW : Array WRow) (pads : Array ProverAsm.Model.KeccakGkr.Layer.Row) (base : PackState) (cs : List E), TableOk a m0 h tw padsW m ∧
    ProverAsm.Model.KeccakGkr.Callees.TailRep x.s tw ts ∧ ProverAsm.Model.KeccakGkr.Callees.RepArr x.s padsW pads ∧ ProverAsm.Model.KeccakGkr.Layer.TableRepr base.get ts.layout ts.src pads ∧
    1 ≤ cs.length ∧ cs.length ≤ 2 ∧ x.st = cs.foldl packFold base

/-- **The claim on the last row** (`8263` to the return), or a refused allocation. The state at the start is `RowCut`, with the next point's buffer aligned; the end is the postcondition for the specification's layer. -/
def LastStretch [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  ∀ {k S : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {row : BitVec 64} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState},
    RowCall rt S0 Sw tb cell off k S a d m0 → RowCut rt S a d m0 lines P row x sp pf pv σ st.data → P.point.toNat % 8 = 0 → st.pc = Host.addrOf (k + 8263) →
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      ProveLayerPost rt S a.σ a.X a.lines (fun _ ↦ layerProve a.word (packLog a.steps)) a.witness a.claim a.table a.pads a.sponge a.proof a.openings a.heap m0 st'.data) st

end

public section

variable [Host] {rt : Runtime} {S0 Sw off k S d : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 : MachineData}

/-- The claim's point has a segment's coordinate and five or more others. -/
theorem RowCall.long (R : RowCall rt S0 Sw tb cell off k S a d m0) : 4 < a.claim.point.length := by
  have := R.entry.point
  have := R.entry.nums.low
  omega

/-- **The premises of the rounds over the table**, from the row's. -/
theorem RowCall.round (R : RowCall rt S0 Sw tb cell off k S a d m0) : ∃ Sj, RoundCtx rt S a m0 k S0 S0 (calleeStack S0) (S0 + 80) S0 Sj :=
  roundCtx R.calls R.hole R.placed R.stack R.budget R.entry

/-- **From the skip rounds to the sizes of the first table** (`3418` to `3711`), or a refused allocation. -/
theorem RowCall.sizes (R : RowCall rt S0 Sw tb cell off k S a d m0) {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}
    (H : SkipCut rt S a d m0 lines P x sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 3418)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ B V C, SizesAt k rt S a d m0 lines P x sp pf pv B V C st') st := by
  have h := R.entry
  have he := h.entry R.stack
  have hS' : 108664 + S0 ≤ S := R.stack
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, -⟩ := contracts_up R.calls.contracts.1 (Nat.le_refl S0)
  obtain ⟨_, q1⟩ := placed_in R.calls.list 6 26 rfl rfl
  obtain ⟨_, q2⟩ := placed_in R.calls.list 3 4 rfl rfl
  have hlen := R.long
  have hx : x.rs.length = 4 := layerAt_length (by omega) H.drive
  have L : Lib (a.call rt S m0) S0 := ⟨by show S0 + 74552 ≤ S; omega, h5, h6, h8, h9, h3, h1⟩
  exact ((new_round (M := fun st' ↦ ∃ B V C, SizesAt k rt S a d m0 lines P x sp pf pv B V C st') R.placed he L (polyEval_hole q1 q2 h5 h3 h2 h9) (by show S0 + 6752 + 74552 ≤ S; omega) h.weights hpc H (by omega)
    fun _ _ _ _ H1 ↦ H1.sizes R.placed he h.nums ⟨h.scratch.1, h.scratch.2.1⟩ fun _ H2 ↦ .done ⟨_, _, _, H2⟩) (.refl _)).mono fun _ h ↦ h.2

/-- **From the sizes to the first table's dispatch** (`3711` to `5188`): the table's matrices, its padding rows and the slots; or a refused allocation. -/
theorem RowCall.table (R : RowCall rt S0 Sw tb cell off k S a d m0) {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {B V C : BitVec 64} {st : MachineState}
    (hd : drive (a.at_ d 4) a.sponge a.proof = some (x, sp, pf)) (H : SizesAt k rt S a d m0 lines P x sp pf pv B V C st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 5188) ∧ ∃ lines' padsW σ' cw eb sl, FirstCut rt S a d m0 lines' (p3 P B V C) x padsW sp pf pv σ' cw eb sl st'.data) st := by
  have h := R.entry
  have he := h.entry R.stack
  have N := h.nums
  have hS' : 108664 + S0 ≤ S := R.stack
  obtain ⟨t1, t2, t3⟩ := h.thread
  have hT := entry_threads h
  obtain ⟨h1, -, h3, -, h5, h6, -, h8, h9, -⟩ := contracts_up R.calls.contracts.1 (Nat.le_refl S0)
  obtain ⟨_, hpw⟩ := placed_in R.calls.list 6 57 rfl rfl
  have hx : x.rs.length = 4 := layerAt_length (by have := R.long; omega) hd
  have hl : a.claim.point.length = packLog a.steps + 1 := h.point
  have hhi := N.high
  have e6 : calleeStack S0 = max S0 24 + 280 := rfl
  have e7 : claimStack S0 = max S0 24 + 152 := rfl
  have L : Lib (a.call rt S m0) S0 := ⟨by show S0 + 74552 ≤ S; omega, h5, h6, h8, h9, h3, h1⟩
  have heq : EqTableAbort rt (calleeStack S0) a.X := eqTable_at R.calls.list R.calls.contracts (by have := R.calls.worker; omega) (entry_block h) t2 t3 (by omega)
  have fit : ∀ n ≤ 58, Fits (a.call rt S m0) (frameSize + stackFor n (calleeStack S0)) := fun n hn ↦ by
    show frameSize + stackFor n (calleeStack S0) + 74552 ≤ S
    have e : frameSize = 64 := rfl
    have e' : levelBytes = 240 := rfl
    unfold stackFor
    have : n / 10 + 1 ≤ 6 := by omega
    have := Nat.mul_le_mul_left levelBytes this
    omega
  have hpt : (firstPt a).length ≤ 58 := by
    unfold firstPt
    split <;> simp only [List.length_drop] <;> omega
  obtain ⟨_, W⟩ := h.witM
  have hp : Placed ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code k := R.placed
  exact ((H.fold (M := fun st' ↦ st'.pc = Host.addrOf (k + 5188) ∧ ∃ lines' padsW σ' cw eb sl, FirstCut rt S a d m0 lines' (p3 P B V C) x padsW sp pf pv σ' cw eb sl st'.data) hp he L heq (by omega) (fit 4 (by decide)) hx hhi
    fun _ _ _ H1 ↦ H1.images hp he L hhi N.written fun _ _ _ H2 ↦ H2.mats hp he fun _ H3 ↦ H3.maps hp he L fun _ H4 ↦
      H4.pads hp he L N h.scratch.2.1 hpw W.at_ W.rd (fun hw r hr ↦ W.has r hr _ hw) fun _ H5 ↦
      H5.point hp he N h.scratch.2.1 heq (by omega) (fit _ hpt) fun _ _ _ _ _ A6 H6 b6 r6 ↦
      H6.tasks hp he N.low h.scratch.2.1 A6 b6 r6 fun _ b A7 H7 c1 c2 c3 c4 ↦
      H7.slots L hp he N h.scratch.2.1 hT b A7 c1 c2 c3 c4 fun _ _ _ g B8 H8 K8 e v j r ↦
      .done ⟨g, _, _, _, _, _, _, H8.cut N.low hl hx ⟨h.scratch.1, h.scratch.2.1⟩ K8 B8 e v j r hd⟩) (.refl _)).mono fun _ h ↦ h.2

/-- **From the entry to the first table's dispatch** (`5188`). -/
theorem RowCall.first (R : RowCall rt S0 Sw tb cell off k S a d m0) {s0 : MachineState} (h0 : s0.data = m0) (hpc : s0.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k s0 fun st ↦ st.pc = Host.addrOf (k + 5188) ∧ ∃ lines P x padsW sp pf pv σ cw eb sl, FirstCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl st.data ∧ P.point.toNat % 8 = 0) s0 :=
  bindR (layer_to_skip R.calls R.hole R.placed R.stack R.budget R.entry h0 hpc) fun _ ⟨g1, _, _, _, _, _, _, _, H, hal⟩ _ ↦ bindR (R.sizes H g1) fun _ ⟨_, _, _, Z⟩ _ ↦
    (R.table H.drive Z).mono fun _ h ↦ h.imp_left fun ⟨g3, l, pads, σ, cw, eb, sl, H⟩ ↦ ⟨g3, l, _, _, pads, _, _, _, σ, cw, eb, sl, H, hal⟩

section
variable {Sl Si Sc Sb S' Sj i : Nat} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState} {padsW : Array WRow}
  {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}

/-- **From a round's challenge to any later round's.** -/
theorem RoundCut.reach (C : RoundCtx rt S a m0 k Sl Si Sc Sb S' Sj) {r : Nat} (hr : r < a.claim.point.length) : ∀ (N : Nat) {i : Nat} {lines : Nat → BitVec 64 × Nat} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState}
      {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}, i + N = r → RoundCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data → st.pc = Host.addrOf (k + 6709) →
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6709) ∧ ∃ lines' h' x' ch' base' tw' ts' sp' pf' pv' σ', RoundCut rt S a d r m0 lines' P h' x' ch' base' tw' ts' padsW pads sp' pf' pv' σ' st'.data) st := by
  intro N
  induction N with
  | zero =>
    intro i _ _ _ _ _ _ _ _ _ _ _ _ hi H hpc
    obtain rfl : i = r := hi
    exact .done _ (.inl ⟨hpc, _, _, _, _, _, _, _, _, _, _, _, H⟩)
  | succ N ih =>
    intro i _ _ x ch _ _ _ _ _ _ _ _ hi H hpc
    refine bindR (RoundCut.turn C H hpc) fun _ h1 _ ↦ ?_
    rcases h1 with ⟨g1, _, _, _, _, _, _, _, _, _, _, H1⟩ | ⟨-, _, _, _, _, _, _, H1⟩
    · exact ih (by omega) H1 g1
    · have h1 : (x.rs ++ [ch]).length = a.claim.point.length := layerAt_length (Nat.le_refl _) H1.drive
      rw [List.length_append, H.before.1] at h1
      have : [ch].length = 1 := rfl
      omega

/-- **From the first table's dispatch to round `4`'s challenge** (`5188` to `6709`). -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstCut.round (R : RowCall rt S0 Sw tb cell off k S a d m0) {cw eb sl : BitVec 64} (H : FirstCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl st.data)
    (hpc : st.pc = Host.addrOf (k + 5188)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6709) ∧ ∃ lines' b ch ts pads sp' pf' pv' σ',
      RoundCut rt S a d 4 m0 lines' { P with bound := b } false x ch x.st (firstTW a d x padsW) ts padsW pads sp' pf' pv' σ' st'.data) st := by
  obtain ⟨_, C⟩ := R.round
  obtain ⟨k1, h1⟩ := C.part; obtain ⟨k2, h2⟩ := C.skip; obtain ⟨k3, h3⟩ := C.first; obtain ⟨kF, h4⟩ := C.fold; obtain ⟨kA, hA⟩ := C.addCode
  refine bindR ((Round.LayerEntry.dispatch R.entry R.stack R.placed h1 h2 h3 h4 hA C.file C.site (by have h1 := C.room; have h2 : tableFrame ≤ foldFrame := (by decide); omega) C.budget H hpc (s0 := st)).mono fun _ h ↦ h.symm) fun _ ⟨g1, _, _, _, _, T⟩ _ ↦ T.round R.entry C g1

end

/-- **From the entry to round `r`'s challenge** (`6709`), or a refused allocation. -/
theorem RowCall.atRound (R : RowCall rt S0 Sw tb cell off k S a d m0) {r : Nat} (h4 : 4 ≤ r) (hr : r < a.claim.point.length) {s0 : MachineState} (h0 : s0.data = m0) (hpc : s0.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k s0 fun st ↦ st.pc = Host.addrOf (k + 6709) ∧ ∃ lines P h x ch base tw ts padsW pads sp pf pv σ, RoundCut rt S a d r m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data ∧ P.point.toNat % 8 = 0) s0 :=
  bindR (R.first h0 hpc) fun _ ⟨g1, _, _, _, _, _, _, _, _, _, _, _, H, hal⟩ _ ↦ bindR (H.round R g1) fun _ ⟨g2, _, _, _, _, _, _, _, _, _, H2⟩ _ ↦
    have ⟨_, C⟩ := R.round
    (RoundCut.reach C hr (r - 4) (by omega) H2 g2).mono fun _ h ↦ h.imp_left fun ⟨g3, _, _, _, _, _, _, _, _, _, _, _, H3⟩ ↦ ⟨g3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H3, hal⟩

/-- **From the entry to the last row** in the standard basis (`8263`), or a refused allocation. -/
theorem RowCall.atRow (R : RowCall rt S0 Sw tb cell off k S a d m0) {s0 : MachineState} (h0 : s0.data = m0) (hpc : s0.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k s0 fun st ↦ st.pc = Host.addrOf (k + 8263) ∧ ∃ lines P row x sp pf pv σ, RowCut rt S a d m0 lines P row x sp pf pv σ st.data ∧ P.point.toNat % 8 = 0) s0 :=
  bindR (R.first h0 hpc) fun _ ⟨g1, _, _, _, _, _, _, _, _, _, _, _, H, hal⟩ _ ↦
    (first_to_last R.calls R.hole R.placed R.stack R.budget R.entry H g1).mono fun _ h ↦ h.imp_left fun ⟨g2, _, _, _, _, _, _, _, _, H2⟩ ↦ ⟨g2, _, _, _, _, _, _, _, _, H2, hal⟩

/-- **Each round over the table**, with the table. -/
theorem rounds_tables {r : Nat} (h4 : 4 ≤ r) : FromLayer rt S0 Sw tb cell off fun k S a d m0 st ↦ r < a.claim.point.length → st.pc = Host.addrOf (k + tableBound) ∧ ∃ σ' lines own x sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.at_ d (r + 1)) a.sponge a.proof = some (x, sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data ∧ RoundHeld own a m0 x st.data ∧ TableHeld a m0 x st.data := by
  intro hB hO k hp S a d m0 hS hb h
  have R : RowCall rt S0 Sw tb cell off k S a d m0 := ⟨hB, hO, hp, hS, hb, h⟩
  have he := h.entry hS
  obtain ⟨_, hj⟩ := jobs_placed hB.list
  have hpc : Kraken.label! proveLayerSym = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  by_cases hr : r < a.claim.point.length
  · refine (eventually_reaches (R.atRound h4 hr (s0 := ⟨m0, Kraken.label! proveLayerSym⟩) rfl hpc)).mono fun st ⟨hst, hre⟩ ↦ hst.imp (fun ⟨g, lines, P, _, x, ch, _, _, ts, _, _, sp, pf, pv, σ, H, hal⟩ _ ↦ ?_) (·.row hj rfl hre)
    have hb : (P.point, 24 * a.claim.point.length) ∈ P.blocks a.claim.point.length := List.mem_append_left _ (List.mem_append_right _ (by simp))
    exact ⟨by rw [g, tableBound_isCall.1], σ, lines, _, _, sp, pf, H.body.kept h hS, H.drive, H.body.transcript,
      ⟨point_held H.body.run H.words3 ((layerAt_length (show r + 1 ≤ _ from hr) H.drive).le.trans hr) hb (List.mem_append_right _ hb) hal, value_held he H.value⟩,
      _, _, ts, _, _, _, ts.bound ++ [ch], H.table, H.rep.1, H.rep.2, H.inv.table, by simp, by have := H.inv.bound; simpa using this, by rw [List.foldl_append, ← H.inv.fold]; rfl⟩
  · exact .done _ (.inl fun h ↦ absurd h hr)

/-- **The row C9.14 from its last stretch**, for each call. -/
theorem layer_tables_of (L : LastStretch rt S0 Sw tb cell off) : LayerTablesAndPass rt S0 Sw tb cell off := by
  refine ⟨fun r h4 hB hO k hp S a d m0 hS hb h ↦ (rounds_tables h4 hB hO k hp S a d m0 hS hb h).mono fun _ h ↦ h.imp_left fun h hr ↦ ?_, fun hB hO k hp S a d m0 hS hb h ↦ ?_, fun hB hO k hp S a d m0 hS hb h ↦ ?_⟩
  · obtain ⟨g, σ', lines, own, x, sp, pf, h1, h2, h3, h4, -⟩ := h hr
    exact ⟨g, σ', lines, own, x, sp, pf, h1, h2, h3, h4⟩
  all_goals
    have R : RowCall rt S0 Sw tb cell off k S a d m0 := ⟨hB, hO, hp, hS, hb, h⟩
    have he := h.entry hS
    obtain ⟨_, hj⟩ := jobs_placed hB.list
    have hpc : Kraken.label! proveLayerSym = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  · have h783 : Kraken.label! ".LProverProveLayer_783" = Host.addrOf (k + 8263) := hp.label (j := 8263) (by decide +kernel)
    refine (eventually_reaches (R.atRow (s0 := ⟨m0, Kraken.label! proveLayerSym⟩) rfl hpc)).mono fun st ⟨hst, hre⟩ ↦ hst.imp (fun ⟨g, lines, P, row, x, sp, pf, pv, σ, H, hal⟩ ↦ ?_) (·.row hj rfl hre)
    have hb : (P.point, 24 * a.claim.point.length) ∈ P.blocks a.claim.point.length ++ [(row, 38400)] := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    have hr : (row, 38400) ∈ P.blocks a.claim.point.length ++ [(row, 38400)] := List.mem_append_right _ (List.mem_singleton_self _)
    have hx : x.row.length = 1600 := by simp [LayerState.row]; rfl
    refine ⟨g.trans h783.symm, σ, lines, _, x, sp, pf, H.body.kept h hS, H.drive, H.body.transcript, point_held H.body.run H.words3 (layerAt_length (Nat.le_refl _) H.drive).le hb (List.mem_append_right _ hb) hal,
      row, H.rowPtr, .inr ⟨_, List.mem_append_right _ hr, rfl, Nat.le_refl _⟩, ?_, elemsAt_bytes.mp (by rw [hx]; exact H.rowIs)⟩
    rw [hx]
    exact (H.body.run.frame.2.2.1.2.2 _ (H.body.run.blocks _ hr).1).2.1
  · refine (eventually_reaches (bindR (R.atRow (s0 := ⟨m0, Kraken.label! proveLayerSym⟩) rfl hpc) fun _ ⟨g, _, _, _, _, _, _, _, _, H, hal⟩ _ ↦ L R H hal g)).mono fun st ⟨hst, hre⟩ ↦ hst.imp_right (·.row hj rfl hre)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Join

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Join.RowCall.table
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Join.layer_tables_of
