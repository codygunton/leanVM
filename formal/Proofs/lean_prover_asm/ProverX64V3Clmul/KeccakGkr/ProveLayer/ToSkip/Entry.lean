module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.PhasePre
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.ToGroups
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToCut
public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Hole
import ProverAsm.Heavy

/-!
# `prove_layer` from its entry to the dispatch of `skip_sums` (x86-64)

- `SkipLib`: what the code from `1239` on uses of the program and the C library, besides `ProductLib`;
- `entry_groups`: from the entry to the groups' weights (`GroupsCut`, `2425`), or a refused allocation;
- `groups_head`: from there to the head of the dispatch of `skip_sums` (`2557`), with the workers' empty slots (`AtStart`), or a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr DuplexSpec)
open ProverAsm.Bus.X64.LayoutTables (ESquareSpec EMulSpec)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat
open ProverX64V3Clmul.Field.Powers (powersFrame)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open Layer.MuAt (muFrame)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs LayerEntry lf)

set_option Elab.async false

@[expose] public section

/-- **What the code from `1239` on uses of the program and the C library**, besides `ProductLib`: the placed callees, their contracts, and the stacks that fit below the frame. -/
structure SkipLib [Host] (c : LCall) (P ku kn kp S Sc Sq Sm : Nat) : Prop where
  muAt : Placed ProtocolMuAt.code ku
  polyEval : Placed PolyEvalNew.code kn
  powers : Placed ProverX64V3Clmul.Field.FieldPowers.code kp
  memmove : MemmoveSpec c.rt S
  duplex : DuplexSpec
  square : ESquareSpec Sq
  squareFits : Fits c Sq
  mul : EMulSpec Sm
  mulFits : Fits c Sm
  muFits : Fits c (S + muFrame + powersFrame)
  evalFits : Fits c (S + PolyEval.frameBytes + powersFrame)
  eqFits : Fits c (frameSize + stackFor (P - 3) Sc)
  /-- The vtable of the skip phase's job does not wrap around. -/
  vt : NoWrap (addrOf skipK.vt) (vtableCall + 8)

end

public section

variable [Host] {rt : Runtime} {S off d k kf kJ kL ku kn kp S0 Sc Si Sa Sj Sj' Sq Sm : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 : MachineData}

/-- **From the entry to the groups' weights**: `GroupsCut` at `2425`, or an allocation was refused. -/
theorem entry_groups (hp : Placed Rows.layerCode k) (h : LayerEntry rt S tb cell off a d m0) (he : LEntry (a.call rt S m0)) (L : ProductLib (a.call rt S m0) (packLog a.steps) kf kJ kL S0 Sc Si Sa Sj Sj')
    (L' : SkipLib (a.call rt S m0) (packLog a.steps) ku kn kp S0 Sc Sq Sm) (hT : 640 * a.X.T < 2 ^ 63) {s0 : MachineState} (h0 : s0.data = m0) (hpc : s0.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k s0 fun st ↦ st.pc = Host.addrOf (k + 2425) ∧ ∃ lines P Q e p g x sp pf pv σ', GroupsCut rt S a d m0 lines P Q e p g x sp pf pv σ' st.data) s0 := by
  refine bindR (entry_productCut hp h he L hT h0 hpc) fun s1 ⟨p1, lines, P, sp, pf, pv, σ1, C⟩ _ ↦ ?_
  refine (product_to_groups hp L.lib he h.nums L'.duplex L'.square L'.squareFits L'.mul L'.mulFits (fun σ s ↦ Layer.MuAt.muAt_hole L'.muAt L'.powers L.lib.malloc L.lib.memcpy L.lib.free σ s) L'.muFits h.ground h.point
    h.masks (polyEval_hole L'.polyEval L'.powers L.lib.malloc L.lib.memset L'.memmove L.lib.free) L'.evalFits L.eq L.eqS L'.eqFits p1 C).mono fun s2 h2 ↦ h2.imp_left fun ⟨p2, x, sp', Q, e, p, g, lines', σ', H⟩ ↦
      ⟨p2, lines', P, Q, e, p, g, x, sp', pf, pv, σ', H⟩

/-- **From the groups' weights to the head of the dispatch of `skip_sums`**, `2557`: the workers' slots are made and empty, and the job's invariant holds; or the slots' allocation was refused. -/
theorem groups_head {P : Nat} {lines : Nat → BitVec 64 × Nat} {Q : Ptrs1} {t e p g : BitVec 64} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {V : WitLayer.WitV} {st : MachineState}
    (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) S0) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) P d) (J : JobFile (a.call rt S m0)) (hvt : NoWrap (addrOf skipK.vt) (vtableCall + 8))
    (W : WitM (a.call rt S m0) P V) (hT : a.X.T < 2 ^ 56) (hpc : st.pc = Host.addrOf (k + 2425)) (H : GroupsCut rt S a d m0 lines Q t e p g x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ q σ', AtStart k (a.call rt S m0).dc (Plain (a.call rt S m0).dc σc st.data) (skipM a d V x.s) (WitLayer.WitAt (a.call rt S m0).wit V) (WitLayer.WitFp (a.call rt S m0).wit V) p Q.rounds
      (a.call rt S m0).wit g σc lines st.data q σ' st') st :=
  (start_run hp (he.fits L.fits) L.memalign (WitLayer.witFrame _ V) (H.start he N J hvt W hT) hpc).mono fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) .inl

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.entry_groups
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.groups_head
