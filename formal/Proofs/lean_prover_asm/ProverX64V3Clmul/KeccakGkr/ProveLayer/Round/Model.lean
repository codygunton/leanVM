module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutState
public import ProverX64V3Clmul.KeccakGkr.Prove.TailModel
import ProverAsm.Model.KeccakGkr.Layer.Pack
import ProverAsm.Model.KeccakGkr.Callees.BasisNew
import ProverAsm.Script.Basic

/-!
# A round over the table of `prove_layer`, on the specification's state

What a round of the loop over the table does to the state that the cuts hold, without the machine.

- `RdCore`, `RdModel`: before round `i`, the specification's state after `i` rounds, the code's model of the loop's state on words, and the facts that tie them;
- `RdModel.coefs`: the coefficients that the code sends are the specification's round polynomial;
- `RdModel.bound`: after `bind` on them the transcript has one round more, and the claim's value is the next state's;
- `RdCore.quad`, `RdCore.fold`: the loop's state before the next round, when the quad gives its values and when a fold and a pass do;
- `RdCore.last`: after all rounds the table's first row is the specification's last row.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open ProverAsm.Statement.Bus
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerAt packRounds layerSent packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Layer (TailState TailInv RoundData roundCoefficients bindRound Quad)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs)

@[expose] public section

/-- The state after one round more, at the challenge `ch`. -/
abbrev nextSt (x : LayerState) (ch : E) : LayerState := ⟨x.s, x.rs ++ [ch], packFold x.st ch⟩

/-- **Before round `i`**: `x` is the specification's state, `tw` the code's model of the loop's state on words, `ts` the same over the field. The table has the rows of `base`. -/
structure RdCore (a : LayerArgs) (i : Nat) (x : LayerState) (base : PackState) (tw : TailStateW) (ts : TailState) (padsW : Array WRow)
    (pads : Array ProverAsm.Model.KeccakGkr.Layer.Row) : Prop where
  le : i ≤ a.claim.point.length
  len : x.rs.length = i
  rest : x.st.rest = a.claim.point.drop i
  rep : TailRep x.s tw ts ∧ RepArr x.s padsW pads
  inv : TailInv (roundData a x.s) pads x.st ts base
  /-- A quad comes only from a pass with two rounds to go. -/
  quadLt : tw.quad.isSome = true → i + 1 < a.claim.point.length

/-- **The state before round `i` with the transcript of `i` rounds.** -/
structure RdModel (a : LayerArgs) (d i : Nat) (x : LayerState) (base : PackState) (tw : TailStateW) (ts : TailState) (padsW : Array WRow)
    (pads : Array ProverAsm.Model.KeccakGkr.Layer.Row) (sp : Sponge) (pf : List UInt8) : Prop extends RdCore a i x base tw ts padsW pads where
  drive : drive (a.at_ d i) a.sponge a.proof = some (x, sp, pf)

/-- The coefficients that the code sends in round `i`, from the model of its state. -/
def coefsW (a : LayerArgs) (i : Nat) (s : E) (tw : TailStateW) (padsW : Array WRow) (value : E) : List E :=
  let r := a.claim.point.getD i 0
  let c := roundCoefficients tw.values.1 tw.values.2 value r
  if r = 0 then [c.getD 0 0, tw.values.1 + tw.values.2 + valueAtOneW (basisAt s) s (roundData a s) tw.src tw.layout padsW (a.claim.point.drop (i + 1)), c.getD 2 0] else c

/-- The loop's state after a round that the quad `q` goes on from. -/
def quadW (tw : TailStateW) (q : Quad) (ch v : E) : TailStateW := ⟨q.at ch, none, v, tw.point ++ [ch], tw.bound ++ [ch], tw.layout, tw.src⟩

/-- A fold of the table by the challenges that it does not have yet, and the pass over what it writes, before round `i + 1`. -/
def foldW (a : LayerArgs) (i : Nat) (s : E) (tw : TailStateW) (padsW : Array WRow) (ch v : E) : TailStateW :=
  let f := foldPassW (basisAt s) s (roundData a s) tw.src tw.layout padsW (tw.bound ++ [ch]) (a.claim.point.drop (i + 2))
  ⟨f.2.1.1, f.2.1.2, v, tw.point ++ [ch], [], f.2.2, f.1⟩

end

public section

variable {a : LayerArgs} {d i : Nat} {x : LayerState} {base : PackState} {tw : TailStateW} {ts : TailState} {padsW : Array WRow}
  {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp sp' : Sponge} {pf pf' : List UInt8}

theorem drop_getD {α : Type} {l : List α} {i : Nat} (h : i < l.length) (z : α) : l.drop i = l.getD i z :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The layer's point generates the field, so its power basis is there. -/
theorem at_basis {r : Nat} (h : drive (a.at_ d r) a.sponge a.proof = some (x, sp, pf)) : PowerBasis.new (toF x.s) = some (basisAt x.s) := by
  simp only [LayerArgs.at_, layerAt, drive_bind] at h
  obtain ⟨⟨_, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, sp2, pf2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨y, sp3, pf3⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact basisAt_spec (layerPointsHaveBasis t)

/-- **One round more**: the script of `i + 1` rounds is that of `i` rounds and then one. -/
theorem at_succ (hi : i < a.claim.point.length) (h : drive (a.at_ d i) a.sponge a.proof = some (x, sp, pf)) {ch v : E}
    (hb : drive (bindRound (packRound (kappaOf x.s) a.claim.weights.toArray x.st)) sp pf = some ((ch, v), sp', pf')) :
    drive (a.at_ d (i + 1)) a.sponge a.proof = some (nextSt x ch, sp', pf') ∧ v = (nextSt x ch).value a.claim := by
  simp only [LayerArgs.at_, layerAt, drive_bind] at h ⊢
  obtain ⟨⟨_, sp1, pf1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, sp2, pf2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨y, sp3, pf3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  simp only [bindRound, drive_bind] at hb
  obtain ⟨⟨_, sp4, pf4⟩, h4, hb⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨⟨c, sp5, pf5⟩, h5, hb⟩ := Option.bind_eq_some_iff.1 hb
  cases hb
  have ht : (a.claim.point.take (i + 1)).map some = (a.claim.point.take i).map some ++ [some (a.claim.point.getD i 0)] := by
    rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  refine ⟨?_, (ProverAsm.Model.KeccakGkr.Layer.polyEval_packRound _ _ _ _)⟩
  refine Option.bind_eq_some_iff.2 ⟨_, h1, Option.bind_eq_some_iff.2 ⟨_, h2, Option.bind_eq_some_iff.2 ⟨((y.1 ++ [_], packFold y.2 _), _, _), ?_, rfl⟩⟩⟩
  simp only [packRounds] at h3 ⊢
  rw [ht, ProverAsm.Model.KeccakGkr.Layer.sumcheckBy_append, drive_bind]
  refine Option.bind_eq_some_iff.2 ⟨_, h3, ?_⟩
  simp only [sumcheckBy, wire, drive_bind, ProverAsm.Script.ret_bind, ProverAsm.Script.bind_assoc]
  refine Option.bind_eq_some_iff.2 ⟨_, h4, Option.bind_eq_some_iff.2 ⟨_, h5, rfl⟩⟩

namespace RdModel

variable (h : RdModel a d i x base tw ts padsW pads sp pf)
include h

theorem basis : PowerBasis.new (toF x.s) = some (basisAt x.s) := at_basis h.drive

/-- **The code's coefficients are the specification's round polynomial.** -/
theorem coefs (hi : i < a.claim.point.length) :
    coefsW a i x.s tw padsW (x.value a.claim) = packRound (kappaOf x.s) a.claim.weights.toArray x.st := by
  have hst : x.st.rest = a.claim.point.getD i 0 :: a.claim.point.drop (i + 1) := h.rest.trans (drop_getD hi 0)
  have hne : x.st.rest ≠ [] := by rw [hst]; exact List.cons_ne_nil _ _
  have hval : tw.values = ts.values := h.rep.1.values
  have := ProverAsm.Model.KeccakGkr.Layer.tail_coeffs (roundData a x.s) hst (h.inv.values hne).1 (value := x.value a.claim) rfl
    (one := valueAtOneW (basisAt x.s) x.s (roundData a x.s) tw.src tw.layout padsW (a.claim.point.drop (i + 1))) fun hr ↦ by
      have hb : ts.bound = [] := by
        by_contra hb
        exact (h.inv.pending hb).2 (by rw [hst]; exact hr)
      have hbase : x.st = base := by rw [h.inv.fold, hb]; rfl
      rw [valueAtOneW_eq h.basis _ h.rep.1.src h.rep.2, h.rep.1.layout]
      have hL := h.inv.layout
      rw [← hbase, hst, List.length_cons] at hL
      have h2 := hL.two_le
      obtain ⟨b, hm⟩ := hL.pow
      have hT := h.inv.table
      rw [← hbase] at hT
      refine ProverAsm.Model.KeccakGkr.Layer.valueAtOne_eq _ x.st.get hT h2 ?_ _ ?_
      · rcases b with _ | b
        · simp at hm; omega
        · rw [hm, pow_succ]; omega
      · have ht := hL.total
        rw [pow_succ] at ht
        rcases b with _ | b
        · simp at hm; omega
        · rw [hm, pow_succ] at ht ⊢
          rw [Nat.mul_div_cancel _ (by decide)]
          rw [Nat.mul_comm, ← Nat.mul_assoc, Nat.mul_comm] at ht
          omega
  rw [← hval] at this
  exact this

/-- **After `bind`**: the transcript has one round more, and the value is the next state's. -/
theorem bound (hi : i < a.claim.point.length) {ch v : E}
    (hb : Prove.drive (bindRound (coefsW a i x.s tw padsW (x.value a.claim))) sp pf = some ((ch, v), sp', pf')) :
    Prove.drive (a.at_ d (i + 1)) a.sponge a.proof = some (nextSt x ch, sp', pf') ∧ v = (nextSt x ch).value a.claim := by
  rw [h.coefs hi] at hb
  exact at_succ hi h.drive hb

omit h in
theorem length_ne {α : Type} {l : List α} {i : Nat} (h : i < l.length) : l.drop i ≠ [] := by simpa using h

end RdModel

namespace RdCore

variable (h : RdCore a i x base tw ts padsW pads)
include h

/-- **The quad gives the next round's values**, if the next coordinate is not zero. -/
theorem quad (hi : i < a.claim.point.length) {q : Quad} (hq : tw.quad = some q) (h0 : a.claim.point.getD (i + 1) 0 ≠ 0) {ch : E}
    (hd : Prove.drive (a.at_ d (i + 1)) a.sponge a.proof = some (nextSt x ch, sp', pf')) :
    RdModel a d (i + 1) (nextSt x ch) base (quadW tw q ch ((nextSt x ch).value a.claim))
      ⟨q.at ch, none, (nextSt x ch).value a.claim, ts.point ++ [ch], ts.bound ++ [ch], ts.layout, ts.src⟩ padsW pads sp' pf' := by
  have hst : x.st.rest = a.claim.point.getD i 0 :: a.claim.point.drop (i + 1) := h.rest.trans (drop_getD hi 0)
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, hp⟩ := h.rep
  refine ⟨⟨hi, by simp [h.len], ?_, ⟨⟨rfl, rfl, rfl, congrArg (· ++ [ch]) r4, congrArg (· ++ [ch]) r5, r6, r7⟩, hp⟩, ?_, fun h ↦ (by cases h)⟩, hd⟩
  · show x.st.rest.tail = _
    rw [hst, List.tail_cons]
  · refine ProverAsm.Model.KeccakGkr.Layer.tailInv_quad (roundData a x.s) h.inv hst (r2 ▸ hq) ?_ ch _
    rwa [List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD]

/-- **A fold and a pass give the next round's values** and its table. -/
theorem fold (hi : i < a.claim.point.length) {ch : E}
    (hd : Prove.drive (a.at_ d (i + 1)) a.sponge a.proof = some (nextSt x ch, sp', pf')) :
    ∃ ts', RdModel a d (i + 1) (nextSt x ch) (packFold x.st ch) (foldW a i x.s tw padsW ch ((nextSt x ch).value a.claim)) ts' padsW pads sp' pf' := by
  have hst : x.st.rest = a.claim.point.getD i 0 :: a.claim.point.drop (i + 1) := h.rest.trans (drop_getD hi 0)
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, hp⟩ := h.rep
  have hdd : (a.claim.point.drop (i + 1)).drop 1 = a.claim.point.drop (i + 2) := by rw [List.drop_drop]
  have hinv := ProverAsm.Model.KeccakGkr.Layer.tailInv_fold (roundData a x.s) h.inv hst ch (ts.point ++ [ch])
  rw [hdd] at hinv
  have hf := foldPassW_eq (at_basis hd) (roundData a x.s) r7 hp tw.layout (tw.bound ++ [ch]) (a.claim.point.drop (i + 2))
  have e : ProverAsm.Model.KeccakGkr.Layer.foldPass (roundData a x.s) ts.src tw.layout pads (tw.bound ++ [ch]) (a.claim.point.drop (i + 2)) =
      ProverAsm.Model.KeccakGkr.Layer.foldPass (roundData a x.s) ts.src ts.layout pads (ts.bound ++ [ch]) (a.claim.point.drop (i + 2)) := by rw [r5, r6]
  rw [e] at hf
  set f := ProverAsm.Model.KeccakGkr.Layer.foldPass (roundData a x.s) ts.src ts.layout pads (ts.bound ++ [ch]) (a.claim.point.drop (i + 2)) with hfd
  refine ⟨⟨f.2.1.1, f.2.1.2, (nextSt x ch).value a.claim, ts.point ++ [ch], [], f.2.2, f.1⟩, ⟨hi, by simp [h.len], ?_,
    ⟨⟨?_, ?_, rfl, congrArg (· ++ [ch]) r4, rfl, ?_, hf.2⟩, hp⟩, hinv, fun hq ↦ ?_⟩, hd⟩
  · show x.st.rest.tail = _
    rw [hst, List.tail_cons]
  · exact congrArg (·.1.1) hf.1
  · exact congrArg (·.1.2) hf.1
  · exact congrArg (·.2) hf.1
  · have hm : ¬min f.2.2.m 4 < 4 := fun hlt ↦ by
      have h1 : f.2.2 = (tw.bound ++ [ch]).foldl (fun layout _ ↦ layout.next) tw.layout := (congrArg (·.2) hf.1).symm
      rw [h1] at hlt
      have hq : (passW (basisAt x.s) x.s (roundData a x.s) ((tw.bound ++ [ch]).foldl (fun layout _ ↦ layout.next) tw.layout) padsW (a.claim.point.drop (i + 2))
        (foldWriteW (basisAt x.s) x.s tw.src tw.layout padsW (tw.bound ++ [ch]))).2.2.isSome = true := hq
      unfold passW at hq
      rw [ite_eq_left hlt] at hq
      cases hq
    have ht := hinv.layout.total
    have hr : (packFold x.st ch).rest.length = a.claim.point.length - (i + 1) := by
      show x.st.rest.tail.length = _
      rw [hst, List.tail_cons, List.length_drop]
    rw [hr] at ht
    have hs : 1 ≤ f.2.2.segments := by
      rcases hinv.layout.segs with h | h
      · rw [show f.2.2.segments = _ from h]
      · rw [show f.2.2.segments = _ from h]; decide
    have h4 : 4 ≤ 2 ^ (a.claim.point.length - (i + 1)) := by
      rw [← ht]
      calc 4 = 4 * 1 := rfl
        _ ≤ f.2.2.m * f.2.2.segments := Nat.mul_le_mul (by omega) hs
    by_contra hc
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a.claim.point.length - (i + 1) ≤ 1 by omega)
    omega

/-- **After all rounds** the table's first row stands for the specification's last row, and no challenge is left. -/
theorem last (hi : i = a.claim.point.length) {j : Nat} (hj : j < keccakBits) :
    ProverAsm.Model.KeccakGkr.Power.entryAt (tw.src.getD 0 zeroRow) keccakBits j x.s = x.row.getD j 0 := by
  have hst : x.st.rest = [] := by rw [h.rest, hi, List.drop_length]
  rw [(h.rep.1.src 0).get j hj, ProverAsm.Model.KeccakGkr.Layer.tailInv_last h.inv hst hj]
  simp [LayerState.row, hj]

end RdCore

end

#guard_axioms RdModel.coefs
#guard_axioms RdModel.bound
#guard_axioms RdCore.quad
#guard_axioms RdCore.fold
#guard_axioms RdCore.last

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
