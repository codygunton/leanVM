import ProverX64V3Clmul.Runtime.Witness.Joint.States.TablesBack
import ProverX64V3Clmul.Shim.ProveJoin.Rows.ToOpening
import ProverAsm.Model.KeccakGkr.Stage.ProveRet
import ProverAsm.Heavy

/-!
# The bytes at the call of `Witness::from_committed`, for the cut's state

- `RVals`, `rvals_exist`: the run up to there: the tables' sumcheck, then the eight draws. The opening has 212 claims at most (`open_few`), each at a point of 15 coordinates at most and an offset in the stack (`open_ok`);
- `newO`: the blocks of the claims, of their points and of the output claim. The bus's blocks and the tables' inputs are still there: no clause of the cut says that they were freed;
- `partsO`: the blocks and the bytes;
- `slots_in`, `output_in`: what the bytes say.
-/

namespace ProverAsm.Witness.RebuildCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverAsm.Contract.Bus.Callees (fieldOf_of_usizeAt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.DropGlue (vecFree ptrOf arrayFree)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.BusEntry (hdr HdrOk length_hdr length_w vecAt_of holdsAt_append es)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of noWrap_of)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open ProverAsm.Statement.Whir (StackPoint StackClaimsAt pointOf)
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## The values -/

/-- The values of the run up to the tables' end, for the witness `W`. -/
abbrev lateV (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (s : BusState) (xi : E) (chi : List E) : LateVals := ⟨W, z, ps, sp, argsE W ps sp, s, xi, chi, tablesOf (argsE W ps sp) s xi⟩

/-- **The values at the cut**: the bus's, the table sumcheck's run, and the draws after it. -/
structure RVals (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp4 : Sponge) (bytes : List UInt8) : Prop where
  base : Vals W z ps sp q
  point : s.point.length = busD
  chiLen : chi.length = 9
  run : DrawsRun sInput (lateV W z ps sp s xi chi) r o sp4 bytes
  out : ∃ zs, o = outputAt zs (lateV W z ps sp s xi chi).evals
  good : Good sp4
  len : (ps.proof ++ bytes).length ≤ 0x100000
  short : (ps.proof ++ bytes).length ≤ 0x80000

theorem rvals_exist : ∃ W z ps sp q s xi chi r o sp4 bytes, RVals W z ps sp q s xi chi r o sp4 bytes := by
  obtain ⟨W, z, ps, sp, q, s, xi, sp1, b1, V⟩ := tvals_exist
  have h := V.base.honest
  have hc := colsA_E W ps sp
  obtain ⟨chi, sp2, b2, h1, h2, h3, h4⟩ := table_run (a := argsE W ps sp) (xi := xi) h rfl hc V.point V.good
  obtain ⟨r, zs, sp4, -, hr⟩ := draws_exist (lateV W z ps sp s xi chi).evals sp2
  have B : BusValues W (argsE W ps sp) s := ⟨⟨_, _, _, h.witness⟩, rfl, hc, (colsP_ok h).1.trans (places_len h).symm, V.point.trans (depth_eq h).symm, h.bounded⟩
  have hs : (ps.proof ++ (b1 ++ (b2 ++ []))).length ≤ 0x80000 := by
    rw [List.length_append, List.length_append, V.base.proof, V.len, List.append_nil, h2]
    decide +kernel
  refine ⟨W, z, ps, sp, q, s, xi, chi, r, _, sp4, b1 ++ (b2 ++ []), V.base, V.point, h3, ⟨sp2, ⟨V.base.start, V.base.holds, ⟨rfl, hc⟩, ?_, ?_⟩, hr⟩, ⟨zs, rfl⟩, good_run _ h4 hr, hs.trans (by decide), hs⟩
  · have e := callArgs_inputs B xi (⟨0, 0, [], [], [], L1⟩ : LiveBlocks) gP (psT sp1 (ps.proof ++ b1))
    have e1 : (callArgs (argsE W ps sp) s xi ⟨0, 0, [], [], [], L1⟩ gP (psT sp1 (ps.proof ++ b1))).ts = tablesOf (argsE W ps sp) s xi := List.map_congr_left fun t _ ↦ call_tab _ t
    rw [e1] at e
    exact e
  · show transcriptRun ((tableStart W.layout (argsE W ps sp).colsA).bind _) sp = _
    rw [hc, ProverAsm.Contract.Bus.transcriptRun_bind, V.run, Option.bind_some, ProverAsm.Contract.Bus.transcriptRun_bind, h1]
    rfl

/-- The opening's claims, as points on the stack. -/
def openP (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (s : BusState) (xi : E) (chi : List E) (r : E) : List StackPoint := (openingClaims sInput (lateV W z ps sp s xi chi) r).map (pointOf W.layout.stackLog)

section
variable {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim} {sp4 : Sponge} {bytes : List UInt8}

theorem open_few : (openP W z ps sp s xi chi r).length ≤ 212 := by
  have h2 : (tableColumnClaims (lateV W z ps sp s xi chi).evals).length ≤ 204 := by
    refine (length_flatMap_zip _ (fun e ↦ e.2.length) (fun p ↦ by obtain ⟨b, p, vs⟩ := p; simp) globalColumnBases _).trans ?_
    have hs : ∀ l : List Nat, (((l.map (tabP (argsE W ps sp) s xi)).map (tableClaim chi)).map fun e ↦ e.2.length).sum ≤ (l.map widthOf).sum := fun l ↦ by
      induction l with
      | nil => exact Nat.le_refl _
      | cons t l ih =>
        simp only [List.map_cons, List.sum_cons]
        refine Nat.add_le_add ?_ ih
        show (List.map _ (List.map Array.toList _)).length ≤ _
        rw [List.length_map, List.length_map]
        exact List.length_take_le _ _
    exact (hs (List.range 6)).trans (by decide +kernel)
  unfold openP openingClaims
  rw [List.length_map, List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_append, List.length_append]
  exact Nat.add_le_add_right (Nat.add_le_add_left h2 5) 3

theorem kaps_mem : kaps.getD memory0 0 = 2 ∧ kaps.getD qkeccak 0 = 15 ∧ qkeccak < 116 ∧ memory0 < 210 := by decide +kernel

/-- **Each claim's point is short, and its offset is in the stack.** -/
theorem open_ok (V : RVals W z ps sp q s xi chi r o sp4 bytes) : ∀ p ∈ openP W z ps sp s xi chi r, p.lowPoint.length ≤ 15 ∧ p.offset < 2 ^ 64 := by
  have h := V.base.honest
  intro p hp
  obtain ⟨_, hd, rfl⟩ := List.mem_map.1 hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
  constructor
  · show c.point.length ≤ 15
    rcases List.mem_append.1 (List.mem_filter.1 hc).1 with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have := claims_len (a := argsE W ps sp) i V.point
        have e : claimP (argsE W ps sp) s i = (busProofOf (argsE W ps sp) s).claims[i]'hi := List.getD_eq_getElem _ _ hi
        rw [e] at this
        exact this
      · obtain ⟨⟨b, pt, vs⟩, hz, hc⟩ := List.mem_flatMap.1 hc
        obtain ⟨⟨v, j⟩, -, rfl⟩ := List.mem_map.1 hc
        obtain ⟨t, -, ht⟩ := List.mem_map.1 (List.of_mem_zip hz).2
        have : pt = (tableClaim chi t).1 := (congrArg Prod.fst ht).symm
        show pt.length ≤ 15
        rw [this]
        have hx := V.chiLen
        exact (List.length_take_le' _ _).trans (by omega)
    · have hv : (W.layout.placement memory0).variableCount ≤ 2 := by
        unfold Layout.placement
        rcases hp : W.layout.placements.getD memory0 none with _ | p
        · exact Nat.zero_le _
        · exact Nat.le_of_eq ((place_size h hp).2.trans kaps_mem.1)
      have hl : ∀ c ∈ ProverAsm.Model.Orch.publicClaimsAt W.layout (LeanVM.publicInputDigest sInput.input) r, c.point = r :: List.replicate ((W.layout.placement memory0).variableCount - 1) 0 := fun c hc ↦ by
        unfold ProverAsm.Model.Orch.publicClaimsAt at hc
        simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> rfl
      rw [hl c hc, List.length_cons, List.length_replicate]
      omega
  · show LeanVM.Prover.blockOff _ _ _ < _
    have hi : (W.layout.placement c.column).index ≤ 51200 := by
      unfold Layout.placement
      rcases hp : W.layout.placements.getD c.column none with _ | p
      · exact Nat.zero_le _
      · exact (Nat.le_add_right _ _).trans (placed_col V.base hp).1
    unfold LeanVM.Prover.blockOff
    refine Nat.lt_of_le_of_lt ((Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)) ?_
    exact Nat.lt_of_le_of_lt hi (by decide)

theorem output_sizes (zs : List E) (ev : List (List E × List E)) : (outputAt zs ev).inst = (ev.getD opKeccak default).1 ∧ (outputAt zs ev).weights.length = 1600 ∧ (outputAt zs ev).blockWeights.size = 4096 := by
  unfold outputAt
  dsimp only
  exact ⟨rfl, by rw [ProverAsm.Model.KeccakGkr.Stage.keccakOutputWeights_length], by rw [ProverAsm.Model.KeccakGkr.Stage.size_inputWeights]⟩

/-- The output claim's sizes. -/
theorem out_ok (V : RVals W z ps sp q s xi chi r o sp4 bytes) : o.inst.length ≤ 9 ∧ o.weights.length = 1600 ∧ o.blockWeights.size = 4096 := by
  obtain ⟨zs, rfl⟩ := V.out
  obtain ⟨h1, h2, h3⟩ := output_sizes zs (lateV W z ps sp s xi chi).evals
  refine ⟨?_, h2, h3⟩
  rw [h1, List.getD_eq_getElem?_getD]
  rcases he : (lateV W z ps sp s xi chi).evals[opKeccak]? with _ | e
  · exact Nat.zero_le _
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? he)
    exact (List.length_take_le' _ _).trans (Nat.le_of_eq V.chiLen)

end

/-! ## The blocks -/

/-- The claims' array, their points, and the output claim's three buffers. -/
def aS : BitVec 64 := 0x11684ed0#64
def sP (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x11687ee0 + 0x410 * i)
def aI : BitVec 64 := 0x116bdc20#64
def aW : BitVec 64 := 0x116be030#64
def aB : BitVec 64 := 0x116c7640#64
def sizesO : List Nat := 0x3000 :: (List.replicate 212 0x400 ++ [0x400, 38400, 98304])
def newO : List (BitVec 64 × Nat) := (aS, 0x3000) :: ((List.range 212).map (fun i ↦ (sP i, 0x400)) ++ [(aI, 0x400), (aW, 38400), (aB, 98304)])

theorem newO_eq : blocksAt 0x11684ec0 sizesO = newO ∧ nexts 0x11684ec0 sizesO ≤ 0x1c000000 ∧ (∀ n ∈ sizesO, 0 < n) ∧ LayOk newO ∧ ∀ r ∈ newO, 0 < r.2 := by decide +kernel

theorem sP_ok : ∀ i < 212, sP i ≠ 0 ∧ (sP i).toNat % 8 = 0 ∧ (sP i).toNat ≤ 0x12000000 ∧ (sP i, 0x400) ∈ newO := by decide +kernel

/-! ## The bytes -/

/-- A claim's 56 bytes. -/
def slotB (p : BitVec 64) (c : StackPoint) : List UInt8 := hdr 42 p c.lowPoint.length ++ w c.offset ++ c.value.toBytes

/-- **The words that the code drops from**: the output claim's buffers a second time (88, 136, 232, 464, 472); nothing at the bus's point and forms (344 to 440) and at the tables' claims (816 to 840). -/
def dropW : List (Nat × Nat) := [(88, 1600), (136, aI.toNat), (232, aW.toNat), (464, aB.toNat), (472, 4096)] ++ ((List.range 12).map (fun i ↦ (344 + 8 * i, 0)) ++ (List.range 3).map fun i ↦ (816 + 8 * i, 0))

/-- **The claims, the output claim and the words of `dropW`.** -/
def newE (cs : List StackPoint) (o : ProverAsm.Model.Orch.OutputClaim) : List Ent :=
  [(fA 296, 24, hdr 212 aS cs.length), (fA 1712, 96, hdr 42 aI o.inst.length ++ hdr 1600 aW 1600 ++ hdr 4096 aB 4096 ++ o.value.toBytes), (aS, 0x3000, pad 0x3000 (chunks cs.length fun i ↦ slotB (sP i) (cs.getD i ⟨0, [], 0⟩))),
    (aI, 0x400, pad 0x400 (es o.inst)), (aW, 38400, es o.weights), (aB, 98304, es o.blockWeights.toList)] ++ (List.range 212).map (fun i ↦ (sP i, 0x400, pad 0x400 (es (cs.getD i ⟨0, [], 0⟩).lowPoint))) ++
  dropW.map fun p ↦ (fA p.1, 8, w p.2)

/-- Their places in the frame. -/
def frameO : List (BitVec 64 × Nat) := [(fA 296, 24), (fA 1712, 96)] ++ dropW.map fun p ↦ (fA p.1, 8)

def regsO : List (BitVec 64 × Nat) := [(fA 296, 24), (fA 1712, 96), (aS, 0x3000), (aI, 0x400), (aW, 38400), (aB, 98304)] ++ (List.range 212).map (fun i ↦ (sP i, 0x400)) ++ dropW.map fun p ↦ (fA p.1, 8)

theorem regsO_ok : LayOk regsO ∧ (∀ r ∈ regsO, r ∈ frameO ∨ r ∈ newO) ∧ LayOk (frameO ++ regsN) := by decide +kernel

theorem length_slotB (p : BitVec 64) (c : StackPoint) : (slotB p c).length = 56 := by
  unfold slotB
  rw [List.length_append, List.length_append, length_hdr, length_w, length_E]

theorem slots_len (n : Nat) (f : Nat → StackPoint) : (chunks n fun i ↦ slotB (sP i) (f i)).length = 56 * n := chunks_len (s := 56) n fun _ _ ↦ length_slotB _ _

section
variable {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {q : List K} {a : BalanceArgs} {s : BusState} {xi : E} {sp sp4 : Sponge} {pf : List UInt8} {ret : Nat} {own : List (BitVec 64 × Nat)} {cs : List StackPoint} {o : ProverAsm.Model.Orch.OutputClaim}

theorem places_new : (newE cs o).map (fun e ↦ (e.1, e.2.1)) = regsO := by
  unfold newE regsO
  rw [List.map_append, List.map_append, List.map_map, List.map_map]
  rfl

theorem get_short (hc : ∀ p ∈ cs, p.lowPoint.length ≤ 15 ∧ p.offset < 2 ^ 64) (i : Nat) : (cs.getD i ⟨0, [], 0⟩).lowPoint.length ≤ 15 ∧ (cs.getD i ⟨0, [], 0⟩).offset < 2 ^ 64 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : cs[i]? with _ | c
  · exact ⟨Nat.zero_le _, by show 0 < 2 ^ 64; decide⟩
  · exact hc c (List.mem_of_getElem? h)

theorem new_len (hn : cs.length ≤ 212) (hc : ∀ p ∈ cs, p.lowPoint.length ≤ 15 ∧ p.offset < 2 ^ 64) (ho : o.inst.length ≤ 9 ∧ o.weights.length = 1600 ∧ o.blockWeights.size = 4096) : ∀ e ∈ newE cs o, e.2.2.length = e.2.1 := by
  obtain ⟨o1, o2, o3⟩ := ho
  intro e he
  rcases List.mem_append.1 he with he | he
  swap
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
    exact length_w _
  rcases List.mem_append.1 he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact length_hdr _ _ _
    · dsimp only
      rw [List.length_append, List.length_append, List.length_append, length_hdr, length_hdr, length_hdr, length_E]
    · exact pad_len ((slots_len _ _).le.trans (by omega))
    · exact pad_len (by rw [length_es]; omega)
    · exact (length_es _).trans (by rw [o2])
    · exact (length_es _).trans (by rw [Array.length_toList, o3])
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact pad_len (by rw [length_es]; have := (get_short hc i).1; omega)

/-- **The blocks and the bytes of the cut.** -/
theorem partsO (V : Vals W z ps sp q) (hL : a.L = W.layout) (hs : s.point.length = busD) (hg : Good sp4) (hp : pf.length ≤ 0x100000) (hn : cs.length ≤ 212) (hc : ∀ p ∈ cs, p.lowPoint.length ≤ 15 ∧ p.offset < 2 ^ 64)
    (ho : o.inst.length ≤ 9 ∧ o.weights.length = 1600 ∧ o.blockWeights.size = 4096) : Parts W (sizesT ++ sizesO) (ownT ++ newO) (restT W z ps q a s xi ret sp4 pf ++ newE cs o) := by
  refine (partsT (ret := ret) V hL hs hg hp).grow nextT newO_eq.1 newO_eq.2.1 newO_eq.2.2.1 ⟨newO_eq.2.2.2.1, newO_eq.2.2.2.2⟩ (new_len hn hc ho) (by rw [places_new]; exact regsO_ok.1) fun e he ↦ ?_
  have h : (e.1, e.2.1) ∈ regsO := by rw [← places_new (cs := cs) (o := o)]; exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
  refine (regsO_ok.2.1 _ h).imp (fun h ↦ ?_) id
  refine ⟨(show ∀ r ∈ frameO, 0x3FE480 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FF008 by decide +kernel) _ h, fun e' he' ↦ ?_⟩
  have off1 : ∀ r ∈ regsN, Apart r.1 r.2 e.1 e.2.1 := fun r hr ↦ Or.symm ((List.pairwise_append.1 regsO_ok.2.2.2).2.2 _ h r hr)
  have h' : (e'.1, e'.2.1) ∈ regsFix ++ (ownC ++ (regsLive ++ (regsCall ++ (regsBus ++ regsIn)))) := by
    rw [← places_rest (W := W) (z := z) (ps := ps) (q := q) (a := a) (s := s) (xi := xi) (ret := ret) (sp1 := sp4) (pf := pf)]
    exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he'
  rcases List.mem_append.1 h' with h' | h'
  · exact .inr (off1 _ (List.mem_append_right _ (List.mem_append_left _ h')))
  rcases List.mem_append.1 h' with h' | h'
  · exact .inl ((ownT_iff _).2 (.inl (List.mem_append_left _ h')))
  · exact .inr (off1 _ (List.mem_append_right _ (List.mem_append_right _ h')))

/-! ## What they say -/

section
variable (H : ∀ e ∈ newE cs o, HoldsAt d e.1 e.2.2)
include H

theorem new_at {e : Ent} (i : Nat) (he : (newE cs o)[i]? = some e) : HoldsAt d e.1 e.2.2 := H _ (List.mem_of_getElem? he)

/-- **The opening's claims.** -/
theorem slots_in (hn : cs.length ≤ 212) (hc : ∀ p ∈ cs, p.lowPoint.length ≤ 15 ∧ p.offset < 2 ^ 64) (ho : ∀ b ∈ newO, b ∈ own) :
    VecAt d (fA 296) aS cs.length ∧ ProverAsm.Contract.Prove.Cut.Held own aS (56 * cs.length) ∧ StackClaimsAt d aS ((List.range cs.length).map sP) cs ∧
      ∀ i < cs.length, ProverAsm.Contract.Prove.Cut.Held own (((List.range cs.length).map sP).getD i 0) (24 * (cs.getD i ⟨0, [], 0⟩).lowPoint.length) := by
  have aN : aS.toNat = 0x11684ed0 := rfl
  have gp : ∀ i < cs.length, ((List.range cs.length).map sP).getD i 0 = sP i := fun i hi ↦ by rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  refine ⟨(vecAt_of (new_at H (e := (fA 296, 24, hdr 212 aS cs.length)) 0 rfl) ⟨hn, by decide, by decide, by decide⟩).1, .inr ⟨_, ho _ List.mem_cons_self, rfl, by show 56 * cs.length ≤ 0x3000; omega⟩, ⟨noWrap_of (by show aS.toNat + 56 * cs.length ≤ _; omega), by simp, fun i hi hi' ↦ ?_⟩, fun i hi ↦ ?_⟩
  · obtain ⟨k1, k2, k3, k4⟩ := sP_ok i (by omega)
    obtain ⟨c1, c2⟩ := get_short hc i
    have g := chunks_at (s := 56) cs.length (fun _ _ ↦ length_slotB _ _) (pad_at (new_at H (e := (aS, 0x3000, pad 0x3000 (chunks cs.length fun i ↦ slotB (sP i) (cs.getD i ⟨0, [], 0⟩)))) 2 rfl)) i hi
    obtain ⟨g12, g3⟩ := holdsAt_append g
    obtain ⟨g1, g2⟩ := holdsAt_append g12
    rw [length_hdr] at g2
    rw [List.length_append, length_hdr, length_w] at g3
    have hp := H _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 (show i < 212 by omega), rfl⟩)))
    have e1 : ((List.range cs.length).map sP)[i] = sP i := by rw [List.getElem_map, List.getElem_range]
    have e2 : cs[i] = cs.getD i ⟨0, [], 0⟩ := (List.getD_eq_getElem _ _ hi).symm
    rw [e1, e2]
    exact ⟨⟨(vecAt_of g1 ⟨by omega, by decide, k1, k2⟩).1, es_in hp (by omega)⟩, usizeAt_of g2 c2, g3⟩
  · rw [gp i hi]
    have := (get_short hc i).1
    exact .inr ⟨_, ho _ (sP_ok i (by omega)).2.2.2, rfl, by show _ ≤ 0x400; omega⟩

/-- **The output claim.** -/
theorem output_in (hs : o.inst.length ≤ 9 ∧ o.weights.length = 1600 ∧ o.blockWeights.size = 4096) (ho : ∀ b ∈ newO, b ∈ own) : OutputHeld own d (fA 1712) o := by
  obtain ⟨o1, o2, o3⟩ := hs
  have mem : ∀ r ∈ [(aI, 0x400), (aW, 38400), (aB, 98304)], r ∈ newO := fun r hr ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hr)
  have g := new_at H (e := (fA 1712, 96, hdr 42 aI o.inst.length ++ hdr 1600 aW 1600 ++ hdr 4096 aB 4096 ++ o.value.toBytes)) 1 rfl
  obtain ⟨g123, g4⟩ := holdsAt_append g
  obtain ⟨g12, g3⟩ := holdsAt_append g123
  obtain ⟨g1, g2⟩ := holdsAt_append g12
  rw [length_hdr] at g2
  rw [List.length_append, length_hdr, length_hdr] at g3
  rw [List.length_append, List.length_append, length_hdr, length_hdr, length_hdr] at g4
  have e1 : aI.toNat = 0x116bdc20 := rfl
  have e2 : aW.toNat = 0x116be030 := rfl
  have e3 : aB.toNat = 0x116c7640 := rfl
  refine ⟨⟨aI, ⟨(vecAt_of g1 ⟨by omega, by decide, by decide, by decide⟩).1, es_in (new_at H (e := (aI, 0x400, pad 0x400 (es o.inst))) 3 rfl) (by omega)⟩, .inr ⟨(aI, 0x400), ho _ (mem _ (by decide)), rfl, by show _ ≤ 0x400; omega⟩⟩,
    ⟨aW, ⟨?_, noWrap_of (by omega), new_at H (e := (aW, 38400, es o.weights)) 4 rfl⟩, .inr ⟨(aW, 38400), ho _ (mem _ (by decide)), rfl, by show _ ≤ 38400; omega⟩⟩,
    ⟨aB, ⟨?_, noWrap_of (by rw [Array.length_toList]; omega), new_at H (e := (aB, 98304, es o.blockWeights.toList)) 5 rfl⟩, .inr ⟨(aB, 98304), ho _ (mem _ (by decide)), rfl, by rw [Array.length_toList]; show _ ≤ 98304; omega⟩⟩, g4⟩
  · rw [o2]; exact (vecAt_of g2 ⟨by decide, by decide, by decide, by decide⟩).1
  · rw [Array.length_toList, o3]; exact (vecAt_of g3 ⟨by decide, by decide, by decide, by decide⟩).1

end

end

#guard_axioms rvals_exist
#guard_axioms partsO
#guard_axioms slots_in
#guard_axioms output_in

end ProverAsm.Witness.RebuildCut
