module

public import ProverX64V3Clmul.Runtime.RealRun.Disp
public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaim
public import ProverX64V3Clmul.Runtime.RealRun.BuildState
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Cb
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Contract

/-!
# `SwPre` at the entry of `slot_weights`

`swParts`: **`SwPre rt S Sc σ X lines D sh c pp wp first count m`** by its fields (`swPre_of`), but the runtime's invariant. The ghosts:

- `σ`, `X`, `lines`: `Stop.σP`, `Stop.disp`, `Stop.scratches.lines`; `D`: the bytes that the dispatch may write, `X.W lines m.dmem`.
- `sh`: RSI and RDX; `first`, `count`: R8 and R9.
- `c`: the claim at RCX, its point and weights the scalars that are in memory there; its value and its `mu`, which the function does not read, are chosen: zero and none. `pp`, `wp`: the buffers' addresses.
- `S + frameBytes`: all of the thread's mapped stack below RSP, `Sc`: 2208 bytes for the callees of the dispatch.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverX64V3Clmul.KeccakGkr.SlotWeights
open ProverX64V3Clmul.Mle.EqEval (spillWord)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverAsm.Statement.Commit.X64 (InRegions)

@[expose] public section

/-- The claim's words: the buffer's address at `8 + o`, the length at `16 + o`. -/
def swBuf (s : Stop) (o : Nat) : BitVec 64 := BitVec.ofNat 64 (wordVal s (s.reg .rcx + BitVec.ofNat 64 (o + 8)) 8)
def swLen (s : Stop) (o : Nat) : Nat := wordVal s (s.reg .rcx + BitVec.ofNat 64 (o + 16)) 8

/-- The claim at RCX. -/
def swClaim (s : Stop) : LeanVM.Protocol.Verifier.KeccakClaim := ⟨0, [], eqEsOf s (swBuf s 0) (swLen s 0), eqEsOf s (swBuf s 24) (swLen s 24)⟩

def swShape (s : Stop) : ProverAsm.Model.KeccakGkr.Shape := ⟨(s.reg .rsi).toNat, (s.reg .rdx).toNat⟩

/-- The stack of the callees of the dispatch. -/
def swSc : Nat := 2208

/-- `eq_table` on `n` variables has room in `S` bytes. -/
def swRoomB (n S : Nat) : Bool := decide (ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor n swSc ≤ S)

section
variable [Kraken.Labels]

/-- `Apart`, or one of the two is empty. -/
def apartOrB (a b : BitVec 64 × Nat) : Bool := apartB a.1 a.2 b.1 b.2 || a.2 == 0 || b.2 == 0

def pairsApartB (rs : List (BitVec 64 × Nat)) : Bool := decide (rs.Pairwise fun a b ↦ apartOrB a b = true)

/-- `ClaimAt` of `swClaim`. -/
def swClaimB (s : Stop) : Bool :=
  let w := fun o ↦ s.reg .rcx + BitVec.ofNat 64 o
  wordAtB s (w 8) 8 (swBuf s 0).toNat && wordAtB s (w 16) 8 (swLen s 0) && wordAtB s (w 32) 8 (swBuf s 24).toNat && wordAtB s (w 40) 8 (swLen s 24) && eqEsAtB s (swBuf s 0) (swLen s 0) &&
    eqEsAtB s (swBuf s 24) (swLen s 24)

/-- The constant at a label. -/
def constB (s : Stop) (l : Label) (n v : Nat) : Bool := wordAtB s (addrOf l) n v

/-- The label's address is a multiple of `n`. -/
def alignedB (l : Label) (n : Nat) : Bool := decide ((addrOf l).toNat % n = 0)

/-- **`SwPre`** by its fields, `S + frameBytes` the stack. -/
def swParts (R : Rec) (s : Stop) (S : Nat) : Parts :=
  let S' := S + frameBytes; let pp := swBuf s 0; let np := swLen s 0; let wp := swBuf s 24; let nw := swLen s 24; let t := addrOf tableLabel
  [("rt", fun _ ↦ rtPreB R s S'), ("df", fun _ ↦ dfB s), ("rsp16", fun _ ↦ decide ((s.reg .rsp).toNat % 16 = 8)), ("depth0", fun _ ↦ decide (0 < (s.reg .rdx).toNat)),
    ("eqLen", fun _ ↦ decide (np - (swShape s).packVars < 59)), ("small", fun _ ↦ decide ((s.reg .r8).toNat + (s.reg .r9).toNat < 2 ^ 40)),
    ("claim", fun _ ↦ swClaimB s),
    ("claimA", fun _ ↦ areaRoB R s S' (s.reg .rcx) 48), ("pointA", fun _ ↦ areaRoB R s S' pp (24 * np)), ("weightsA", fun _ ↦ areaRoB R s S' wp (24 * nw)), ("out", fun _ ↦ areaRoB R s S' (s.reg .rdi) 24),
    ("outS", fun _ ↦ regionsApartB [(s.reg .rdi, 24)] (dSh R s)), ("table", fun _ ↦ constB s tableLabel 16 spillWord), ("table16", fun _ ↦ alignedB tableLabel 16), ("tableA", fun _ ↦ areaRoB R s S' t 16),
    ("apart", fun _ ↦ pairsApartB [(s.reg .rdi, 24), (s.reg .rcx, 48), (pp, 24 * np), (wp, 24 * nw), (t, 16)]),
    ("dNotStack", fun _ ↦ offStackB s S' (dW R s)), ("dNotGot", fun _ ↦ regionsApartB (dW R s) runtimeGotRanges),
    ("eqStack", fun _ ↦ swRoomB (np - (swShape s).packVars) S),
    ("pointS", fun _ ↦ decide (24 * np < 2 ^ 64) && regionsApartB [(pp, 24 * np)] (dSh R s)), ("one", fun _ ↦ constB s oneConst 16 1), ("oneA", fun _ ↦ areaRoB R s S' (addrOf oneConst) 16),
    ("s32", fun _ ↦ constB s spill32 32 spill32Word), ("s32Al", fun _ ↦ alignedB spill32 32), ("s32A", fun _ ↦ areaRoB R s S' (addrOf spill32) 32),
    ("s16", fun _ ↦ constB s spill16 16 spillWord), ("s16Al", fun _ ↦ alignedB spill16 16), ("s16A", fun _ ↦ areaRoB R s S' (addrOf spill16) 16),
    ("disp", fun _ ↦ dispAtB R s), ("stackX", fun _ ↦ stackDB R s S'), ("there", fun _ ↦ thereB R s)]

omit [Kraken.Labels] in
/-- `SwFits` of the shape, the claim, `first` and `count` at the entry. -/
def swFitsB (s : Stop) : Bool :=
  let sh := swShape s; let c := swClaim s; let count := (s.reg .r9).toNat
  decide (4 ≤ sh.nLog ∧ sh.packVars ≤ c.point.length ∧ count ≤ nOf sh c ∧ 1600 ≤ c.weights.length ∧ 1600 * ((s.reg .r8).toNat + count) ≤ 64 * 2 ^ sh.slotLog)

/-- For the ghosts and for a failure. -/
def swText (R : Rec) (s : Stop) : String :=
  s!"S = {buildStack s - frameBytes}, Sc = {swSc}, sh = ({(s.reg .rsi).toNat}, {(s.reg .rdx).toNat}), first = {(s.reg .r8).toNat}, count = {(s.reg .r9).toNat}, {swLen s 0} scalars of the point, {swLen s 24} weights; {s.poolText R}"

end

/-- The fields that need each worker's record. -/
def swNeedsRecords : List String := ["disp", "there", "stackX"]

/-- **The field `p` of `SwPre`** at the stop `id`. -/
def swPremise (key id p : String) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      if swNeedsRecords.contains p && decide (2 ≤ s.threadCount) && !s.startedB then (.notChecked "a worker has not started: its record is not known", swText c.rcd s)
      else (verdictOf (((swParts c.rcd s (buildStack s - frameBytes)).lookup p).any (· ())) s!"rsp {s.reg .rsp}; {swText c.rcd s}", swText c.rcd s) }

end

public section

section
variable [Kraken.Labels] {R : Rec} {s : Stop} {S : Nat} {a : BitVec 64} {n : Nat}

/-- `Area` with the dispatch's own bytes as `D`. -/
theorem swArea_of (hf : fits s.dataRegions = true) (h : areaRoB R s (S + frameBytes) a n = true) :
    Area S (s.σP R) ((s.disp R).W s.scratches.lines s.data.dmem) s.data a n := by
  have h' := areaRo_of hf h
  simp only [areaRoB, Bool.and_eq_true] at h
  have hs := h.1.1.1.2
  simp only [offStackB, regionsApartB, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hs
  refine ⟨h'.1, h'.2.1, ?_, h'.2.2.2.1, h'.2.2.2.2⟩
  rw [Stop.rsp_data]
  exact Or.symm (apart_of hs.2)

theorem swAreaX_of (hf : fits s.dataRegions = true) (h : areaDB R s (S + frameBytes) a n = true) :
    AreaX S (s.σP R) (s.disp R) s.scratches.lines ((s.disp R).W s.scratches.lines s.data.dmem) s.data a n := by
  have h' := areaD_of hf h
  simp only [areaDB, Bool.and_eq_true] at h
  have hs := h.1.1.1.2
  simp only [offStackB, regionsApartB, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hs
  refine ⟨⟨h'.1, h'.2.1, ?_, h'.2.2.2.1, fun i hi ↦ ⟨(h'.2.2.2.2 i hi).1, fun hw ↦ (h'.2.2.2.2 i hi).2 (.inl hw)⟩⟩, fun i hi ↦ (h'.2.2.2.2 i hi).2⟩
  rw [Stop.rsp_data]
  exact Or.symm (apart_of hs.2)

omit [Kraken.Labels] in
theorem pairsApart_of {rs : List (BitVec 64 × Nat)} (h : pairsApartB rs = true) : rs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 ∨ a.2 = 0 ∨ b.2 = 0 := by
  have h : rs.Pairwise fun a b ↦ apartOrB a b = true := of_decide_eq_true h
  refine h.imp fun h ↦ ?_
  simp only [apartOrB, Bool.or_eq_true, beq_iff_eq] at h
  exact h.elim (fun h ↦ h.elim (fun h ↦ .inl (apart_of h)) fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)

omit [Kraken.Labels] in
theorem swFits_of (h : swFitsB s = true) : SwFits (swShape s) (swClaim s) (s.reg .r8).toNat (s.reg .r9).toNat := by
  unfold SwFits; simpa only [swFitsB, decide_eq_true_eq] using h

/-- **The parts give `SwPre`**, for a runtime whose invariant holds. -/
theorem swPre_of {rt : Runtime} (h : (swParts R s S).all (·.2 ()) = true) (hinv : rt.Inv (s.σP R) s.data.dmem) :
    SwPre rt S swSc (s.σP R) (s.disp R) s.scratches.lines ((s.disp R).W s.scratches.lines s.data.dmem) (swShape s) (swClaim s) (swBuf s 0) (swBuf s 24) (s.reg .r8).toNat (s.reg .r9).toNat s.data := by
  simp only [swParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, c0, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, ⟨d0, d1⟩, d2, d3, d4, d5, d6, d7, d8, d9, e1, e2, e3⟩ := h
  have hf := fits_of_mapped (n := 16) (a := addrOf tableLabel) (by rw [constB, wordAtB, Bool.and_eq_true] at b3; exact b3.1)
  have hl : (swClaim s).point.length = swLen s 0 := eqEsOf_length ..
  have hw : (swClaim s).weights.length = swLen s 24 := eqEsOf_length ..
  have hr (r : Reg64) : reg s.data r = BitVec.ofNat 64 (s.reg r).toNat := by rw [Stop.reg_data, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨rtPreP_of a1 hinv, df_of a2, by rw [Stop.rsp_data]; exact a3, hr .rsi, hr .rdx, a4, (s.reg .rdx).isLt, (s.reg .rsi).isLt, by rw [hl]; exact a5, hr .r8, hr .r9, a6, ?_, ?_, ?_, ?_, ?_, ?_, wordAt_of b3, of_decide_eq_true b4,
    swArea_of hf b5, ?_, ?_, ?_, by rw [hl]; exact of_decide_eq_true b9, (by decide : 160 ≤ 2208), ?_, wordAt_of d2, swAreaX_of hf d3, wordAt_of d4, of_decide_eq_true d5, swArea_of hf d6, wordAt_of d7, of_decide_eq_true d8, swAreaX_of hf d9, dispAt_of hf e1, stackD_of hf e2,
    fun hT ↦ there_of e3 hT, fun _ hq ↦ hq⟩
  · rw [Stop.reg_data]
    simp only [swClaimB, Bool.and_eq_true] at c0
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := c0
    exact ⟨wordAt_of c1, by rw [hl]; exact wordAt_of c2, wordAt_of c3, by rw [hw]; exact wordAt_of c4, eqEsAt_of c5, eqEsAt_of c6⟩
  · rw [Stop.reg_data]; exact swArea_of hf a7
  · rw [hl]; exact swArea_of hf a8
  · rw [hw]; exact swArea_of hf a9
  · rw [Stop.reg_data]; exact swArea_of hf b1
  · intro i hi hs
    rw [Stop.reg_data] at hs
    exact regionsApart_of b2 _ ⟨_, List.mem_singleton_self _, inRange_add (by decide : 24 < 2 ^ 64) hi⟩ (shared_in hf hs)
  · rw [Stop.reg_data, Stop.reg_data, hl, hw]
    exact pairsApart_of b6
  · exact fun p hp ↦ offStack_of b7 p (w_in hf hp)
  · intro l hl' i hi hp
    exact regionsApart_of b8 _ (w_in hf hp) ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl', rfl⟩, inRange_add (by decide : 8 < 2 ^ 64) hi⟩
  · intro i hi hs
    rw [hl] at hi
    exact regionsApart_of d1 _ ⟨_, List.mem_singleton_self _, inRange_add d0 hi⟩ (shared_in hf hs)

end

#guard_axioms swPre_of

end

end ProverX64V3Clmul.Runtime.RealRun
