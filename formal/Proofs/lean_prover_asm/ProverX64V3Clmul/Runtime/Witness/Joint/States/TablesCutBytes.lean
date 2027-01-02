import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCut
import ProverX64V3Clmul.Runtime.Witness.Joint.States.TablesValues
import ProverAsm.Heavy

/-!
# The bytes of `prove_execution`'s state at its call of the table sumcheck

After the state of `BusCut.lean`: the bus's result at 480 with its blocks, the six inputs with theirs, and the proof, which the bus moved to a larger block (`newB`). The blocks have fixed sizes, and a `Vec` of them has room
that it does not use, so no address depends on a draw.

`inputs_in`, `claims_in`, `point_in`, `forms_in`: each memory with the bytes holds the inputs, and the bus's claims, point and forms. `free_in`: the blocks that the bus's result frees, each once.
-/

namespace ProverAsm.Witness.TablesCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Bus ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Prove.Cut (Held VecHeld)
open ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverAsm.Contract.Bus.Callees (fieldOf_of_usizeAt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.DropGlue (vecFree ptrOf arrayFree)
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.BusTwo ProverAsm.Witness.BusCut ProverAsm.Witness.SmallInput
open ProverAsm.Witness.BusEntry (hdr HdrOk length_hdr length_w vecAt_of holdsAt_append es)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of noWrap_of)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## The blocks -/

abbrev aIn : BitVec 64 := 0x11245990
abbrev aPf : BitVec 64 := 0x11245be0
/-- Block `i` of those of one size. -/
def uP (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x11345bf0 + 0x10010 * i)
/-- Their size. -/
abbrev uN : Nat := 0x10000

/-- The new blocks, in the order of their allocation: the inputs' array, the proof, and 58 of one size. -/
def newB : List (BitVec 64 × Nat) := (aIn, 576) :: (aPf, 0x100000) :: (List.range 58).map fun i ↦ (uP i, uN)
def sizesT : List Nat := sizesD ++ 576 :: 0x100000 :: List.replicate 58 uN

/-- The blocks of the six inputs, of the bus's result with the proof, and those that are not the inputs'. -/
def inputsB : List (BitVec 64 × Nat) := (List.range 12).map fun i ↦ (uP i, uN)
def busB : List (BitVec 64 × Nat) := (aPf, 0x100000) :: (List.range 46).map fun i ↦ (uP (12 + i), uN)
def restB : List (BitVec 64 × Nat) := ownD ++ busB
/-- **The held blocks.** -/
def ownT : List (BitVec 64 × Nat) := (aIn, 576) :: (inputsB ++ restB)

theorem nextD_eq : nexts hp0 sizesD = 0x11245980 := by
  unfold sizesD
  rw [(blocksAt_append _ _ _).2, next_eq]
  decide +kernel

theorem newB_eq : blocksAt 0x11245980 (576 :: 0x100000 :: List.replicate 58 uN) = newB ∧ nexts 0x11245980 (576 :: 0x100000 :: List.replicate 58 uN) ≤ 0x12000000 ∧
    ∀ n ∈ 576 :: 0x100000 :: List.replicate 58 uN, 0 < n := by decide +kernel

theorem newB_ok : (∀ r ∈ newB, 0x11245990 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x12000000 ∧ 0 < r.2) ∧ (∀ b ∈ newB, b ∈ (aIn, 576) :: (inputsB ++ busB)) ∧ (∀ b ∈ (aIn, 576) :: (inputsB ++ busB), b ∈ newB) ∧
    LayOk ((aIn, 576) :: (inputsB ++ busB)) := by decide +kernel

theorem ownT_mem (b : BitVec 64 × Nat) : b ∈ blocksAt hp0 sizesT ↔ b ∈ ownT := by
  have e : blocksAt hp0 sizesT = ownD ++ newB := by unfold sizesT; rw [(blocksAt_append _ _ _).1, ownD_eq, nextD_eq, newB_eq.1]
  have h1 := newB_ok.2.1 b
  have h2 := newB_ok.2.2.1 b
  rw [e]
  unfold ownT restB
  simp only [List.mem_append, List.mem_cons] at *
  tauto

theorem ownD_le : ∀ r ∈ ownD, 0x10100760 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x11245980 := by
  intro r hr
  rcases List.mem_append.1 hr with h | h
  · have := ownC_le r h
    have := own_at h
    omega
  · exact (show ∀ r ∈ moreB, 0x10100760 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x11245980 by decide +kernel) r h

theorem ownT_lay : LayOk ownT := by
  have h := newB_ok.2.2.2
  have new : ∀ {a b : BitVec 64 × Nat}, a ∈ ownD → b ∈ (aIn, 576) :: (inputsB ++ busB) → a.1.toNat + a.2 ≤ b.1.toNat := fun {a b} ha hb ↦ by
    have := (ownD_le a ha).2
    have := (newB_ok.1 b (newB_ok.2.2.1 b hb)).1
    omega
  have hp := List.pairwise_cons.1 h.2
  have hq := List.pairwise_append.1 hp.2
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.2 ⟨fun r hr ↦ ?_, List.pairwise_append.2 ⟨hq.1, List.pairwise_append.2 ⟨ownD_lay.2, hq.2.1, fun a ha b hb ↦ .inl (new ha (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))⟩, fun a ha b hb ↦ ?_⟩⟩⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact h.1 _ List.mem_cons_self
    rcases List.mem_append.1 hr with hr | hr
    · exact h.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
    · exact (List.mem_append.1 hr).elim (ownD_lay.1 r) fun hr ↦ h.1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
  · rcases List.mem_append.1 hr with hr | hr
    · exact hp.1 r (List.mem_append_left _ hr)
    · exact (List.mem_append.1 hr).elim (fun hr ↦ .inr (new hr List.mem_cons_self)) fun hr ↦ hp.1 r (List.mem_append_right _ hr)
  · exact (List.mem_append.1 hb).elim (fun hb ↦ .inr (new hb (List.mem_cons_of_mem _ (List.mem_append_left _ ha)))) fun hb ↦ hq.2.2 a ha b hb

theorem uP_at {i : Nat} (hi : i < 58) : (uP i).toNat = 0x11345bf0 + 0x10010 * i := by unfold uP; rw [BitVec.toNat_ofNat]; omega

theorem uP_ok {i : Nat} (hi : i < 58) : uP i ≠ 0 ∧ (uP i).toNat % 8 = 0 := by
  have := uP_at hi
  exact ⟨fun h0 ↦ by rw [h0] at this; simp at this; omega, by omega⟩

/-! ## The bytes -/

/-- Products. -/
def prodB (ps : List (Nat × Nat × E)) : List UInt8 := chunks ps.length fun i ↦ w (ps.getD i default).1 ++ w (ps.getD i default).2.1 ++ (ps.getD i default).2.2.toBytes
/-- A claim of the bus, its point at `p`. -/
def claimB (p : BitVec 64) (c : ColumnClaim) : List UInt8 := hdr 2730 p c.point.length ++ w c.column ++ c.value.toBytes
/-- A form, its coefficients at `p`, its products at `p'`. -/
def formB (p p' : BitVec 64) (f : BusForm) : List UInt8 := hdr 2730 p f.coeffs.size ++ hdr 1638 p' f.prods.length ++ f.constant.toBytes
/-- An input of the sumcheck. -/
def inputB (p p' sl : BitVec 64) (t : TableInputData) : List UInt8 := hdr 2730 p t.coeffs.length ++ hdr 1638 p' t.prods.length ++ t.constant.toBytes ++ w sl.toNat ++ w t.cols.length ++ w t.tau

/-- The slice of table `t`'s columns. -/
def sliceP (t : Nat) : BitVec 64 := off aSlices (16 * globalColumnBases.getD t 0)

section
variable (a : BalanceArgs) (s : BusState) (xi : E)

/-- The bus's claim `i`. -/
def claimP (i : Nat) : ColumnClaim := (busProofOf a s).claims.getD i default

/-- **The six inputs.** -/
def inputE : List Ent := (aIn, 576, chunks 6 fun t ↦ inputB (uP (2 * t)) (uP (2 * t + 1)) (sliceP t) (tabP a s xi t)) ::
  (List.range 6).flatMap fun t ↦ [(uP (2 * t), uN, pad uN (es (tabP a s xi t).coeffs)), (uP (2 * t + 1), uN, pad uN (prodB (tabP a s xi t).prods))]

/-- **The bus's result.** -/
def busE : List Ent := [(fA 480, 24, hdr 1170 (uP 12) 5), (fA 504, 24, hdr 2730 (uP 18) busD), (uP 12, uN, pad uN (chunks 5 fun i ↦ claimB (uP (13 + i)) (claimP a s i))), (uP 18, uN, pad uN (es s.point))] ++
  ((List.range 5).map (fun i ↦ (uP (13 + i), uN, pad uN (es (claimP a s i).point))) ++
    (List.range 3).flatMap fun l ↦ (fA (528 + 24 * l), 24, hdr 910 (uP (19 + 13 * l)) 6) :: (uP (19 + 13 * l), uN, pad uN (chunks 6 fun t ↦ formB (uP (20 + 13 * l + 2 * t)) (uP (21 + 13 * l + 2 * t)) (sideForm a s l t))) ::
      (List.range 6).flatMap fun t ↦ [(uP (20 + 13 * l + 2 * t), uN, pad uN (es (sideForm a s l t).coeffs.toList)), (uP (21 + 13 * l + 2 * t), uN, pad uN (prodB (sideForm a s l t).prods))])

end

/-- The return address, the transcript and the proof `pf`. -/
def callE (ret : Nat) (sp1 : Sponge) (pf : List UInt8) : List Ent := (0x3FE488#64, 8, w ret) :: (aPf, 0x100000, pad 0x100000 pf) :: trE sp1 0x100000 aPf pf.length

/-- **All bytes written since the entry.** -/
def restT (W : Witness) (z : List E × E) (ps : ProverState) (q : List K) (a : BalanceArgs) (s : BusState) (xi : E) (ret : Nat) (sp1 : Sponge) (pf : List UInt8) : List Ent :=
  fixE W z ps q ++ (liveF W ++ (callE ret sp1 pf ++ (busE a s ++ inputE a s xi)))

/-- The values of the cut: those of the commitment, and the bus's run. -/
structure TVals (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (sp1 : Sponge) (bytes : List UInt8) : Prop where
  base : Vals W z ps sp q
  run : transcriptRun (tableStart W.layout W.cols) sp = some ((s, xi), sp1, bytes)
  len : bytes.length = busN
  point : s.point.length = busD
  good : Good sp1

theorem tvals_exist : ∃ W z ps sp q s xi sp1 bytes, TVals W z ps sp q s xi sp1 bytes := by
  obtain ⟨W, z, ps, sp, q, V⟩ := vals_exist
  obtain ⟨s, xi, sp1, b, h1, h2, h3, h4⟩ := bus_run V.honest (sp := sp) ⟨V.ground, V.holds.bound⟩
  exact ⟨W, z, ps, sp, q, s, xi, sp1, b, V, h1, h2, h3, h4⟩

/-! ## The lengths -/

section
variable {W : Witness} {z : List E × E} {ps : ProverState} {sp sp1 : Sponge} {q : List K} {ret : Nat} {d : DataMem} {a : BalanceArgs} {s : BusState} {xi : E} {pf : List UInt8}

theorem length_prodB (l : List (Nat × Nat × E)) : (prodB l).length = 40 * l.length := chunks_len (s := 40) _ fun _ _ ↦ by rw [List.length_append, List.length_append, length_w, length_w]; rfl

theorem length_claimB (p : BitVec 64) (c : ColumnClaim) : (claimB p c).length = 56 := by unfold claimB; simp only [List.length_append, length_hdr, length_w]; rfl
theorem length_formB (p p' : BitVec 64) (f : BusForm) : (formB p p' f).length = 72 := by unfold formB; simp only [List.length_append, length_hdr]; rfl
theorem length_inputB (p p' sl : BitVec 64) (t : TableInputData) : (inputB p p' sl t).length = 96 := by unfold inputB; simp only [List.length_append, length_hdr, length_w]; rfl

theorem length_inputs (f g h : Nat → BitVec 64) (T : Nat → TableInputData) : (chunks 6 fun t ↦ inputB (f t) (g t) (h t) (T t)).length = 576 := chunks_len (s := 96) 6 fun _ _ ↦ length_inputB _ _ _ _

theorem claims_len (i : Nat) (hs : s.point.length = busD) : (claimP a s i).point.length ≤ busD := by
  have : ∀ c ∈ (busProofOf a s).claims, c.point.length ≤ busD := fun c hc ↦ by
    have hc : c ∈ [(⟨memory0, s.point.take a.L.logMemory, mleK (a.colsA.getD memory0 #[]) (s.point.take a.L.logMemory)⟩ : ColumnClaim), ⟨memory1, s.point.take a.L.logMemory, _⟩, ⟨memory2, s.point.take a.L.logMemory, _⟩,
      ⟨memoryFinalCounters, s.point.take a.L.logMemory, _⟩, ⟨bytecodeFinalCounters, s.point.take a.L.logBytecode, _⟩] := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact (List.length_take_le' _ _).trans (Nat.le_of_eq hs)
  unfold claimP
  rw [List.getD_eq_getElem?_getD]
  rcases h : (busProofOf a s).claims[i]? with _ | c
  · exact Nat.zero_le _
  · exact this c (List.mem_of_getElem? h)

/-- The sizes of a table's form and of a side's. -/
theorem sizes_ok' (h : Honest W) (hL : a.L = W.layout) (hs : s.point.length = busD) {t : Nat} (ht : t < 6) : ((tabP a s xi t).coeffs.length = widthOf t ∧ (tabP a s xi t).prods.length ≤ 750) ∧
    ∀ l < 3, (sideForm a s l t).coeffs.size = widthOf t ∧ (sideForm a s l t).prods.length ≤ 250 :=
  ⟨⟨(Array.length_toList).trans (input_ok (xi := xi) h hL hs ht).1.1, (input_ok (xi := xi) h hL hs ht).2⟩, fun _ hl ↦ ⟨(form_ok h hL hs hl ht).2.1.1, (form_ok h hL hs hl ht).2.2⟩⟩

theorem input_len (h : Honest W) (hL : a.L = W.layout) (hs : s.point.length = busD) : ∀ e ∈ inputE a s xi, e.2.2.length = e.2.1 := by
  intro e he
  have hN : uN = 65536 := rfl
  have hD : busD = 15 := rfl
  rcases List.mem_cons.1 he with rfl | he
  · exact length_inputs (fun t ↦ uP (2 * t)) (fun t ↦ uP (2 * t + 1)) sliceP (tabP a s xi)
  obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
  have ht := List.mem_range.1 ht
  obtain ⟨⟨h1, h2⟩, -⟩ := sizes_ok' (xi := xi) h hL hs ht
  have h3 := (widths_ok t ht).2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact pad_len (by rw [length_es, h1]; omega)
  · exact pad_len (by rw [length_prodB]; omega)

theorem bus_len (h : Honest W) (hL : a.L = W.layout) (hs : s.point.length = busD) : ∀ e ∈ busE a s, e.2.2.length = e.2.1 := by
  intro e he
  have hN : uN = 65536 := rfl
  have hD : busD = 15 := rfl
  rcases List.mem_append.1 he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact length_hdr _ _ _
    · exact length_hdr _ _ _
    · exact pad_len (by rw [chunks_len (s := 56) 5 fun _ _ ↦ length_claimB _ _]; decide)
    · exact pad_len (by rw [length_es, hs]; decide)
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact pad_len (by rw [length_es]; have := claims_len (a := a) i hs; omega)
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.1 he
  have hl := List.mem_range.1 hl
  rcases List.mem_cons.1 he with rfl | he
  · exact length_hdr _ _ _
  rcases List.mem_cons.1 he with rfl | he
  · exact pad_len (by rw [chunks_len (s := 72) 6 fun _ _ ↦ length_formB _ _ _]; decide)
  obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
  have ht := List.mem_range.1 ht
  obtain ⟨-, h4⟩ := sizes_ok' (xi := 0) h hL hs ht
  obtain ⟨h1, h2⟩ := h4 l hl
  have h3 := (widths_ok t ht).2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact pad_len (by rw [length_es, Array.length_toList, h1]; omega)
  · exact pad_len (by rw [length_prodB]; omega)

theorem call_len (hb : sp1.pending.length ≤ rateScalars) (hg : sp1.ground = none) (hp : pf.length ≤ 0x100000) : ∀ e ∈ callE ret sp1 pf, e.2.2.length = e.2.1 := by
  intro e he
  simp only [callE, trE, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact length_w _
  · exact pad_len hp
  · exact NativeProver.Transcript.length_stateBytes (spB_state hb hg)
  · exact length_w _
  · exact length_w _
  · exact length_w _

/-! ## The regions -/

def regsLive : List (BitVec 64 × Nat) := [(fA 96, 8), (fA 120, 8), (fA 144, 8), (fA 1264, 72)] ++ moreB
def regsCall : List (BitVec 64 × Nat) := [(0x3FE488#64, 8), (aPf, 0x100000), (fA 960, 240), (fA 1200, 8), (fA 1208, 8), (fA 1216, 8)]
def regsBus : List (BitVec 64 × Nat) := [(fA 480, 24), (fA 504, 24), (uP 12, uN), (uP 18, uN)] ++ ((List.range 5).map (fun i ↦ (uP (13 + i), uN)) ++
  (List.range 3).flatMap fun l ↦ (fA (528 + 24 * l), 24) :: (uP (19 + 13 * l), uN) :: (List.range 6).flatMap fun t ↦ [(uP (20 + 13 * l + 2 * t), uN), (uP (21 + 13 * l + 2 * t), uN)])
def regsIn : List (BitVec 64 × Nat) := (aIn, 576) :: (List.range 6).flatMap fun t ↦ [(uP (2 * t), uN), (uP (2 * t + 1), uN)]
def regsFix : List (BitVec 64 × Nat) := CommitTwo.fw.map (fun p ↦ (fA p.1, 8)) ++ [(fA 1896, 208), (fA 2392, 24)]

theorem places_rest : (restT W z ps q a s xi ret sp1 pf).map (fun e ↦ (e.1, e.2.1)) = regsFix ++ (ownC ++ (regsLive ++ (regsCall ++ (regsBus ++ regsIn)))) := by
  have e1 : (fixE W z ps q).map (fun e ↦ (e.1, e.2.1)) = regsFix ++ ownC := by
    unfold fixE regsFix heapE ownC
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.append_assoc]
    rfl
  unfold restT
  rw [List.map_append, List.map_append, List.map_append, List.map_append, e1, List.append_assoc]
  rfl

/-- The regions that are none of the commitment's blocks. -/
def regsN : List (BitVec 64 × Nat) := [(0x100088#64, 16), (0x101000#64, 256)] ++ (regsFix ++ (regsLive ++ (regsCall ++ (regsBus ++ regsIn))))

theorem regsN_ok : LayOk regsN ∧ ∀ r ∈ regsN, ((0x100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x102000) ∨ (0x3FE480 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FF008)) ∨ r ∈ moreB ++ newB := by decide +kernel

/-- Off the commitment's blocks. -/
theorem regsN_off {r b : BitVec 64 × Nat} (hr : r ∈ regsN) (hb : b ∈ ownC) : Apart r.1 r.2 b.1 b.2 := by
  have h1 := own_at hb
  have h2 := ownC_le b hb
  rcases regsN_ok.2 r hr with h | h
  · exact .inl (by omega)
  · refine .inr ?_
    rcases List.mem_append.1 h with h | h
    · have := (moreB_ok.2.1 r h).1; omega
    · have := (newB_ok.1 r h).1; omega

theorem regsN_split : LayOk ([(0x100088#64, 16), (0x101000#64, 256)] ++ (regsFix ++ (ownC ++ (regsLive ++ (regsCall ++ (regsBus ++ regsIn)))))) := by
  have h := regsN_ok.1
  generalize hX : regsLive ++ (regsCall ++ (regsBus ++ regsIn)) = X
  have e : regsN = ([(0x100088#64, 16), (0x101000#64, 256)] ++ regsFix) ++ X := by rw [← hX]; unfold regsN; rw [List.append_assoc]
  have off' : ∀ {r b : BitVec 64 × Nat}, r ∈ regsN → b ∈ ownC → Apart r.1 r.2 b.1 b.2 := regsN_off
  rw [← List.append_assoc]
  rw [e] at h off'
  generalize ([(0x100088#64, 16), (0x101000#64, 256)] ++ regsFix) = Y at *
  have hp := List.pairwise_append.1 h.2
  refine ⟨fun r hr ↦ ?_, List.pairwise_append.2 ⟨hp.1, List.pairwise_append.2 ⟨own_lay.2, hp.2.1, fun a ha b hb ↦ Or.symm (off' (List.mem_append_right _ hb) ha)⟩, fun a ha b hb ↦ ?_⟩⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact h.1 r (List.mem_append_left _ hr)
    · exact (List.mem_append.1 hr).elim (own_lay.1 r) fun hr ↦ h.1 r (List.mem_append_right _ hr)
  · exact (List.mem_append.1 hb).elim (off' (List.mem_append_left _ ha)) fun hb ↦ hp.2.2 a ha b hb

theorem rest_place {e : Ent} (he : e ∈ restT W z ps q a s xi ret sp1 pf) : (0x3FE480 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x3FF008) ∨ (e.1, e.2.1) ∈ ownT := by
  have h : (e.1, e.2.1) ∈ regsFix ++ (ownC ++ (regsLive ++ (regsCall ++ (regsBus ++ regsIn)))) := by rw [← places_rest (W := W) (z := z) (ps := ps) (q := q) (a := a) (s := s) (xi := xi) (ret := ret) (sp1 := sp1) (pf := pf)]; exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
  have own : ∀ {b : BitVec 64 × Nat}, b ∈ ownD → b ∈ ownT := fun h ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h))
  have key : (e.1, e.2.1) ∈ regsFix ++ (regsLive ++ (regsCall ++ (regsBus ++ regsIn))) → _ := fun h ↦
    (show ∀ r ∈ regsFix ++ (regsLive ++ (regsCall ++ (regsBus ++ regsIn))), (0x3FE480 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FF008) ∨ r ∈ moreB ++ newB by decide +kernel) _ h
  have done : (e.1, e.2.1) ∈ regsFix ++ (regsLive ++ (regsCall ++ (regsBus ++ regsIn))) → (0x3FE480 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x3FF008) ∨ (e.1, e.2.1) ∈ ownT := fun h ↦ (key h).imp_right fun h ↦ by
    rcases List.mem_append.1 h with h | h
    · exact own (List.mem_append_right _ h)
    · rcases List.mem_cons.1 (newB_ok.2.1 _ h) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((List.mem_append.1 h).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h))
  rcases List.mem_append.1 h with h | h
  · exact done (List.mem_append_left _ h)
  · exact (List.mem_append.1 h).elim (fun h ↦ .inr (own (List.mem_append_left _ h))) fun h ↦ done (List.mem_append_right _ h)

/-- **The blocks and the bytes of the cut.** -/
theorem partsT (V : Vals W z ps sp q) (hL : a.L = W.layout) (hs : s.point.length = busD) (hg : Good sp1) (hp : pf.length ≤ 0x100000) : Parts W sizesT ownT (restT W z ps q a s xi ret sp1 pf) where
  honest := V.honest
  args :=
    { pos := fun n hn ↦ (List.mem_append.1 hn).elim ((argsD_ok (ret := 0) V).pos n) (newB_eq.2.2 n)
      room := by unfold sizesT; rw [(blocksAt_append _ _ _).2, nextD_eq]; exact Nat.le_trans newB_eq.2.1 (by decide)
      len := fun e he ↦ by
        rcases List.mem_append.1 he with he | he
        · exact es_len V e (List.mem_append_left _ he)
        rcases List.mem_append.1 he with he | he
        · exact es_len V e (List.mem_append_right _ (List.mem_append_right _ he))
        rcases List.mem_append.1 he with he | he
        · exact more_len (ret := 0) V.honest e (List.mem_cons_of_mem _ he)
        rcases List.mem_append.1 he with he | he
        · exact call_len hg.2 hg.1 hp e he
        · exact (List.mem_append.1 he).elim (bus_len V.honest hL hs e) (input_len V.honest hL hs e)
      lay := by rw [List.map_append, places_rest]; exact regsN_split
      place := fun e he ↦ by
        rcases List.mem_append.1 he with he | he
        · have h : (e.1, e.2.1) ∈ [(0x100088#64, 16), (0x101000#64, 256)] := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
          exact .inl ((show ∀ r ∈ [(0x100088#64, 16), (0x101000#64, 256)], 0x100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x400000 by decide) _ h)
        · exact (rest_place he).imp (fun h ↦ by omega) fun h ↦ ⟨_, (ownT_mem _).2 h, rfl, Nat.le_refl _⟩ }
  blocks := ownT_mem
  lay := ownT_lay
  at' r hr := by
    rcases List.mem_append.1 (by rw [← ownT_mem] at hr; unfold sizesT at hr; rwa [show blocksAt hp0 (sizesD ++ 576 :: 0x100000 :: List.replicate 58 uN) = ownD ++ newB by rw [(blocksAt_append _ _ _).1, ownD_eq, nextD_eq, newB_eq.1]] at hr : r ∈ ownD ++ newB) with h | h
    · have := ownD_le r h; omega
    · have := newB_ok.1 r h; omega
  pos r hr := by
    rcases List.mem_append.1 (by rw [← ownT_mem] at hr; unfold sizesT at hr; rwa [show blocksAt hp0 (sizesD ++ 576 :: 0x100000 :: List.replicate 58 uN) = ownD ++ newB by rw [(blocksAt_append _ _ _).1, ownD_eq, nextD_eq, newB_eq.1]] at hr : r ∈ ownD ++ newB) with h | h
    · exact (partsD (ret := 0) V).pos r h
    · exact (newB_ok.1 r h).2.2
  rest _ he := rest_place he
  saved o ho := by
    have h : ∀ o ∈ [2888, 2896, 2904, 2912, 2920, 2928], (o, 0) ∈ CommitTwo.fw := by decide +kernel
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, h o ho, rfl⟩))

end

#guard_axioms partsT
#guard_axioms tvals_exist

end ProverAsm.Witness.TablesCut
