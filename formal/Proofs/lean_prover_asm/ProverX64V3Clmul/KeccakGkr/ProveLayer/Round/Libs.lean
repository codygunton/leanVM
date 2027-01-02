module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstRound
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Libs
import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Spec
import ProverAsm.Heavy

/-!
# The premises of the rounds over the table, from the program and the C library (x86-64)

- `RoundLinked`: what the linked file has at the call besides `LinkedAt`: the vtables of the two jobs do not wrap around;
- `roundCtx`: `RoundCtx` at each call that meets the row's entry, with the row's premises: the placed code, the contracts of the C library (`BusCalls`), the stack `layerStack`, a library whose states have no data in the hole;
- `first_to_last`: with these premises alone, the run from the first table's dispatch (`5188`) to the last row (`8263`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (VecHdr addScalarStack duplexStack)
open ProverAsm.Statement.Bus ProverAsm.Statement.Commit.X64
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack calleeStack closed_budget)
open ProverX64V3Clmul.Mle.FillTab (stackFor levelBytes)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass (foldFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.Bind (bindStack)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ToSkip (LinkedAt placed_in eqTable_at bind_at)
open Row (LayerArgs LayerEntry BusCalls layerStack)

set_option Elab.async false

@[expose] public section

/-- **What the linked file has at the call** besides `LinkedAt`: the vtables of the fold's job and of the first table's do not wrap around. -/
structure RoundLinked [Kraken.Labels] : Prop where
  fold : NoWrap (addrOf ProveLayer.foldK.vt) (vtableCall + 8)
  table : NoWrap (addrOf ProveLayer.tabK.vt) (vtableCall + 8)

end

public section

variable [Host] {rt : Runtime} {S S0 Sw off d k : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 : MachineData}

/-- **The premises of the rounds, with the row's.** -/
theorem roundCtx (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hp : Placed Row.layerCode k) (hS : layerStack S0 ≤ S) (hb : rt.budget = S0) (h : LayerEntry rt S tb cell off a d m0) (hI : LinkedAt rt S tb a m0) (hR : RoundLinked)
    (hT : 640 * a.X.T < 2 ^ 63) : ∃ Sj, RoundCtx rt S a m0 k S0 S0 (calleeStack S0) (S0 + 80) S0 Sj := by
  have hL := hB.list
  have hC := hB.contracts
  have hw := hB.worker
  have he := h.entry hS
  have N := h.nums
  obtain ⟨t1, t2, t3⟩ := h.thread
  have hT' : a.X.T < 2 ^ 56 := by omega
  have hS' : 108664 + S0 ≤ S := hS
  have fits : ∀ {n}, n ≤ 34112 + S0 → Fits (a.call rt S m0) n := fun {n} hn ↦ by
    show n + 74552 ≤ S
    omega
  have e4 : addFrame ≤ 8000 := by decide
  have e5 : foldFrame = 1520 := rfl
  have e6 : calleeStack S0 = max S0 24 + 280 := rfl
  have e7 : claimStack S0 = max S0 24 + 152 := rfl
  have e8 : drainFrame ≤ 20000 := by decide
  have heqS : ∀ n ≤ 58, frameSize + stackFor n (calleeStack S0) ≤ 34112 + S0 := fun n hn ↦ by
    have e : frameSize = 64 := rfl
    have e' : levelBytes = 240 := rfl
    unfold stackFor
    have : n / 10 + 1 ≤ 6 := by omega
    have := Nat.mul_le_mul_left levelBytes this
    omega
  have hbind : bindStack (S0 + 80) ≤ 34112 + S0 := by
    have : addScalarStack (S0 + 80) ≤ 34112 + S0 - 48 := by
      unfold addScalarStack
      have : duplexStack ≤ 30000 := by decide
      omega
    have e : bindStack (S0 + 80) = 48 + addScalarStack (S0 + 80) := rfl
    omega
  obtain ⟨h1, -, h3, -, h5, h6, -, h8, h9, -⟩ := contracts_up hC.1 (Nat.le_refl S0)
  have hlone : LoneLib rt tb := by
    subst hb
    exact ProverAsm.Contract.Prove.EntryImage.loneLib_of_contracts hC.1 hB.df.bcmp
  have hole : ∀ σ m, RtAt rt σ m → HoleUnmapped m := fun σ m hm ↦ hO σ m hm.1
  obtain ⟨_, q1⟩ := placed_in hL 3 3 rfl rfl
  obtain ⟨_, q2⟩ := placed_in hL 3 8 rfl rfl
  obtain ⟨_, q3⟩ := placed_in hL 6 30 rfl rfl
  obtain ⟨_, q4⟩ := placed_in hL 6 46 rfl rfl
  obtain ⟨_, q5⟩ := placed_in hL 6 36 rfl rfl
  obtain ⟨_, q6⟩ := placed_in hL 6 37 rfl rfl
  obtain ⟨_, q7⟩ := placed_in hL 6 42 rfl rfl
  obtain ⟨_, q8⟩ := hB.more _ (List.mem_of_getElem? (i := 18) rfl)
  have hd : foldFrame + addFrame + S0 + drainFrame + 8 ≤ (a.call rt S m0).dc.S := he.fits (fits (by omega))
  refine ⟨foldFrame + addFrame + S0, RoundCtx.of h hS ?_ hp q3 q4 q5 q6 q7 q8 ⟨hI.file.free, hI.file.idx, hR.fold, hR.table⟩ ?_ (Nat.le_refl _) (Nat.le_of_eq hb) hT⟩
  · exact {
      lib := ⟨fits (by omega), h5, h6, h8, h9, h3, h1⟩
      inv := ProverAsm.Contract.Layout.F64Inv.inv_tables_spec q1 q2
      add := Layer.RoundAdd.add_spec q7 h3
      addFits := fits (by omega)
      eq := eqTable_at hL hC (by omega) hI.block t2 t3 hT'
      eqStack := by omega
      eqFits := fun j hj ↦ fits (heqS j (by omega))
      bind := bind_at hL hC hO
      bindFits := fits hbind
      short := ⟨h.ground, h.proof, by have h1 : a.claim.point.length = _ + 1 := N.point; have := N.high; omega⟩ }
  · exact {
      free := hI.file.free
      cellNw := hI.file.cellNw
      hole := hole
      budget := by show rt.budget ≤ _; omega
      stack := hd
      drain := by
        show DrainSpecMachine rt _ a.X.cell a.X.off
        rw [t2, t3]
        exact hC.2.1 _ (by omega) (by omega)
      lone := by
        show LoneLib rt (a.X.tbs 0)
        rw [t1]
        exact hlone }

/-- **From the first table's dispatch to the last row, with the row's premises**: `RowCut` at `8263`, or an allocation was refused. -/
theorem first_to_last {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {cw eb sl : BitVec 64} {st : MachineState}
    (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hp : Placed Row.layerCode k) (hS : layerStack S0 ≤ S) (hb : rt.budget = S0) (h : LayerEntry rt S tb cell off a d m0) (hI : LinkedAt rt S tb a m0) (hR : RoundLinked)
    (hT : 640 * a.X.T < 2 ^ 63) (H : FirstCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl st.data) (hpc : st.pc = Host.addrOf (k + 5188)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 8263) ∧ ∃ lines' b x' sp' pf' pv' σ' row, RowCut rt S a d m0 lines' { P with bound := b } row x' sp' pf' pv' σ' st'.data) st := by
  obtain ⟨_, C⟩ := roundCtx hB hO hp hS hb h hI hR hT
  exact FirstCut.rows h C H hpc

end

#guard_axioms roundCtx
#guard_axioms first_to_last

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
