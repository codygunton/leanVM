import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.AtEntry
import ProverAsm.Contract.Prove.Handoff.FromEntry
import ProverAsm.Model.End.WitnessFits
import ProverX64V3Clmul.Shim.ProgramNew.Fin.Step
import ProverAsm.Heavy

/-!
# The program at 3748 (x86-64)

`prove_execution` only reads its `Program`: the structure of the caller, and the stacked bytecode in one of its heap blocks. `AtPacket.still`: such a byte is as at the entry, and no code of the call writes it or shares it with the pool.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Commit.X64.Keep (live_not_own live_mapped OffLines)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

/-! ## The stacked bytecode -/

section
open ProverAsm.Model.End ProverAsm.Model.End.Repr

/-- **The stacked bytecode of a `Program`**: its `Vec` at 128, in one of the program's blocks. -/
theorem bytecode_at {d : DataMem} {pa : BitVec 64} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ws : List K} (h : shimRepr.programAt d pa p bl) (hs : p.stacked.map ProverAsm.Model.Shim.kOf = ws.toArray) (h0 : 0 < ws.length)
    (hw : ∀ b ∈ bl, NoWrap b.1 b.2) :
    ∃ (b : BitVec 64) (cap : Nat), ProverAsm.Runtime.WordAt d (off pa 136) 8 b.toNat ∧ ProverAsm.Runtime.WordAt d (off pa 144) 8 ws.length ∧ KsAt d b ws ∧ b ≠ 0 ∧ b.toNat % 8 = 0 ∧ (b, 8 * cap) ∈ bl ∧ ws.length ≤ cap := by
  obtain ⟨⟨bs, hl, hb, hbl, -, -, h1, ⟨h2, h3, h4, h5, h6⟩, -⟩, -, -⟩ := h
  have hn : p.stacked.size = ws.length := by rw [← Array.size_map (f := ProverAsm.Model.Shim.kOf), hs, List.size_toArray]
  have word : ∀ o, o + 8 ≤ 216 → ProverAsm.Runtime.WordAt d (off pa o) 8 (bsWord bs o 8) := fun o ho ↦ by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · show (d.get? (off pa o + BitVec.ofNat 64 i)).isSome
      rw [show off pa o + BitVec.ofNat 64 i = pa + BitVec.ofNat 64 (o + i) by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add], hb (o + i) (by omega)]
      rfl
    · exact ProverX64V3Clmul.Shim.ProgramNew.Fin.wordOf_bsWord hb (by omega)
  have w1 := word 136 (by decide)
  have hlt : bsWord bs 136 8 < 2 ^ 64 := by rw [← w1.2]; exact ProverAsm.Runtime.wordOf_lt_pow _ _ 8
  have hp : (BitVec.ofNat 64 (bsWord bs 136 8)).toNat = bsWord bs 136 8 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  rw [Array.length_toList] at h2
  have hmem : (BitVec.ofNat 64 (bsWord bs 136 8), 8 * bsWord bs 128 8) ∈ bl := by
    rw [hbl]
    unfold progBlocks stackedBlocks ProverAsm.Model.End.vecBlock
    rw [ite_eq_right (by omega)]
    exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
  refine ⟨BitVec.ofNat 64 (bsWord bs 136 8), bsWord bs 128 8, by rw [hp]; exact w1, by rw [← hn, ← h1]; exact word 144 (by decide), ⟨?_, ?_⟩, fun h ↦ h4 (by rw [← hp, h]; rfl), by rw [hp]; exact h5, hmem, by omega⟩
  · have := hw _ hmem
    unfold NoWrap at this ⊢
    dsimp only at this
    omega
  · refine ProverAsm.Keccak.X64.HashMany.bytesAt_flatMap (c := 8) (fun x ↦ by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]) ws _ fun j hj ↦ ?_
    obtain ⟨g1, g2⟩ := h6 j (by rw [Array.length_toList]; omega)
    have e : elemAddr (bsWord bs 136 8) 8 j = BitVec.ofNat 64 (bsWord bs 136 8) + BitVec.ofNat 64 (8 * j) := by
      unfold elemAddr
      rw [← BitVec.ofNat_add]
    have e2 : ws[j] = ProverAsm.Model.Shim.kOf (p.stacked.toList[j]'(by rw [Array.length_toList]; omega)) := by
      have : (ws.toArray)[j]'(by simpa using hj) = ws[j] := rfl
      rw [← this]
      simp only [← hs, Array.getElem_map, Array.getElem_toList]
    have hr : ∀ i < 8, d.get? (elemAddr (bsWord bs 136 8) 8 j + BitVec.ofNat 64 i) = (restrict d bl).get? (elemAddr (bsWord bs 136 8) 8 j + BitVec.ofNat 64 i) := fun i hi ↦ by
      have := g1 i hi
      rw [restrict_get?] at this ⊢
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 this
      rw [hv]
      exact (Option.filter_eq_some_iff.1 hv).1
    have hv : ProverAsm.Runtime.WordAt (restrict d bl) (elemAddr (bsWord bs 136 8) 8 j) 8 (p.stacked.toList[j]'(by rw [Array.length_toList]; omega)) := ⟨g1, by
      have := g2
      unfold ProverX64V3Clmul.Shim.DecodeOp.u64At at this
      rwa [show elemAddr (bsWord bs 136 8) 8 j + BitVec.ofNat 64 0 = elemAddr (bsWord bs 136 8) 8 j from BitVec.add_zero _] at this⟩
    have hv := hv.of_agree hr
    have hv2 := (ProverAsm.Bus.X64.usizeAt_of_wordAt hv (by rw [← hv.2]; exact ProverAsm.Runtime.wordOf_lt_pow _ _ 8)).2
    rw [← e, e2]
    exact hv2

end

/-- The structure of the program is off the statics that the calls share. -/
theorem struct_off [CallShape] [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {tb cell q : BitVec 64} {off : Nat} {σs σ0 σ : RtState} {ms m0 mx : MachineData} {Z H : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks} {ρ : Nat}
    (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 S σ H x program bl e ks ebl kbl ρ mx) (hq : InRange (reg mx .rsi) 216 q) : ¬ StatByte tb q ∧ ¬ InRange (addrOf dlogTableLabel) 664 q := by
  obtain ⟨-, ⟨⟨H₁, H₂, ⟨⟨M, -, hH₁⟩, -⟩, ⟨t, -, hH₂, -⟩, -, hH⟩, ho⟩, -⟩ := h
  have off := fun hp : H q ↦ (ho q (.inl hp)).2 (reg mx .rsi, 216) (by simp) hq
  exact ⟨fun hs ↦ off ((hH q).mpr (.inl ((hH₁ q).mpr (.inr hs)))), fun hs ↦ off ((hH q).mpr (.inr ((hH₂ q).mpr (.inl hs))))⟩

/-! ## Bytes that the call only reads -/

/-- **A byte that the call only reads**: it was not loose at the entry, none that a call may change of the linked file and of the pool, off the call's stack, and none that a dispatch or a thread reads. -/
def StillByte [Host] (σ : RtState) (old freed : List (BitVec 64 × Nat)) (P : PoolSt) (tb : BitVec 64) (N : Nat) (mx : MachineData) (q : BitVec 64) : Prop :=
  ¬ Loose σ old freed mx.dmem q ∧ ¬ ReturnW σ tb P mx.dmem q ∧ ¬ scratchRet mx N q ∧ ¬ UsedStat tb q ∧ q ≠ tb + addrOf inTaskDtpoffLabel ∧ GotApart q 1 ∧ ¬ InRegions proveImageAll.fixed q

namespace AtPacket
variable [CallShape] [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {S : Nat} {σ σ1 σ' σe : RtState} {T T' : Nat} {pool wp pool' wp' cell tb q : BitVec 64} {off : Nat} {sc sc' : Scratches} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {mx d m1 m2 m' : MachineData} {a : BuildArgs}
  {W : ProverAsm.Model.Witness.Columns.StackWitness} {Q : BitVec 64 × BitVec 64} {iv pi : LeanVM.Protocol.Digest256} {lines : Nat → BitVec 64 × Nat}
  (Z : AtPacket cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx d σ1 m1 σ' T' pool' wp' sc' a W Q iv pi m2 σe lines m')
include Z

local notation "scE" => withLines sc' lines
local notation "Still" => StillByte σ (sc.blocks T) (buildFreed a m1) (startPool cold T pool wp sc) tb (S + hF.P + 8) mx

/-- **Such a byte is as at the entry, and no code of the call writes it.** -/
theorem still {own : List (BitVec 64 × Nat)} (ho : ∀ b ∈ own, HeldMine σ (sc.blocks T) (buildFreed a m1) mx σe T' pool' wp' scE m' b) (h : Still q) :
    m'.dmem.get? q = mx.dmem.get? q ∧ BusTables.Free (S + hF.P + 8) mx σe T' pool' wp' tb scE own m'.dmem q ∧ GotApart q 1 ∧ ¬ InRegions proveImageAll.fixed q ∧
      ¬ (DispatchReads pool' wp' T' cell m'.dmem q ∨ WorkerMem σe wp' T' (scE).tbs m'.dmem q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hp : ¬ ((PoolMem pool' wp' T' m'.dmem q ∨ 2 ≤ T' ∧ LateMem σe T' sc'.tbs q) ∨ InRegions ((scE).regions T') q) := fun hx ↦ (Z.step.shared q hx).elim h1 h2
  have hs := Z.step.same q fun hx ↦ hx.elim h1 fun hx ↦ hx.elim h2 h3
  refine ⟨hs, ⟨?_, h3, fun hx ↦ h1 (Z.step.back q (.inl hx)), fun hx ↦ hp (.inr hx), fun ⟨b, hb, hx⟩ ↦ h1 ((ho b hb).2 q hx).2, fun hx ↦ hp (.inl (.inl hx)), fun h2 hx ↦ hp (.inl (.inr ⟨h2, hx⟩)), h5⟩, h6, h7, fun hx ↦ (Z.user_stat (.inl hx)).elim hp h4⟩
  by_contra hn
  exact h1 (Z.step.back q (.inr (.inl (by simpa using hn))))

theorem base_pos : 0 < T := by
  have h := Z.entry.base.poolReady
  cases cold with
  | none => obtain ⟨_, _, -, -, -, -, h1⟩ := h.1.1; exact h1
  | some n => obtain rfl : T = 1 := h.1; exact Nat.one_pos

/-- **The bytes of the program's structure.** -/
theorem struct_still (hg : GotApart (reg mx .rsi) 216) (hso : ∀ q, InRange (reg mx .rsi) 216 q → ¬ StatByte tb q ∧ ¬ InRange (addrOf dlogTableLabel) 664 q) (hl : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ InRange (reg mx .rsi) 216 q)
    (hq : InRange (reg mx .rsi) 216 q) : Still q := by
  have hW := Z.entry.base
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, hc⟩, -⟩ := id Z.entry.pre.1
  obtain ⟨c1, c2, c3⟩ := hc (reg mx .rsi, 216) (by simp)
  have hF := Z.entry.pre.2.2.1 (reg mx .rsi, 216) (by simp)
  obtain ⟨i, hi, rfl⟩ := range_offset hq
  replace hF := hF i hi
  obtain ⟨s1, s2⟩ := hso _ hq
  have h0 := Z.base_pos
  have flat : ∀ {q}, WarmFlat tb T sc q → (warmHold σ tb T pool wp sc mx.dmem).F q := fun h ↦ .inr (.inl h)
  have hws : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)], l ∈ warmStatics := by decide +kernel
  have ws : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)], ¬ InRange (addrOf l.1) l.2 (reg mx .rsi + BitVec.ofNat 64 i) := fun l hl hx ↦
    hF (flat (.inr (.inl ⟨_, List.mem_map.mpr ⟨l, hws l hl, rfl⟩, hx⟩)))
  have tls : ¬ TlsByte sc 0 (reg mx .rsi + BitVec.ofNat 64 i) := fun hx ↦ hF (flat (.inr (.inr (.inr ⟨0, h0, hx⟩))))
  refine ⟨?_, ?_, (c3 i hi).2, ?_, fun hx ↦ hF (flat (.inr (.inr (.inl (by rw [hx]; exact inRange_self Nat.one_pos))))), fun l hl j hj hx ↦ hg l hl j hj ?_, fun hx ↦ hF (flat (.inl hx))⟩
  · exact Z.not_loose (c1 i hi) (c3 i hi).1 fun b hb hx ↦ hl b hb _ hx hq
  · rintro (⟨r, hr, hx⟩ | ⟨r, hr, hx⟩ | hx)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      rcases List.mem_append.1 hl with hl | hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact s1 (stat_ready (by simp [readyStatics]) hx)
        · exact s1 (stat_ready (by simp [readyStatics]) hx)
        · exact s1 (stat_ready (by simp [readyStatics]) hx)
        · exact s2 hx
        · exact s1 (stat_ready (by simp [readyStatics]) hx)
        · exact s1 (stat_ready (by simp [readyStatics]) hx)
        · exact s1 (stat_ready (by simp [readyStatics]) hx)
        · exact s1 (.inr (.inr (.inl ⟨_, by unfold topoStatics; exact List.mem_cons_of_mem _ List.mem_cons_self, hx⟩)))
        · exact s1 (.inr (.inr (.inl ⟨(addrOf hrkOsFunctions, 8), by unfold topoStatics; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hx⟩)))
        · exact s1 (stat_ready (by simp [readyStatics]) hx)
        · exact s1 (stat_ready (by simp [readyStatics]) hx)
        · exact s1 (stat_ready (by simp [readyStatics]) hx)
      · exact s1 (.inr (.inl ⟨l, hl, hx⟩))
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      simp only [returnLocals, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · refine tls (.inl ?_)
        rw [hW.tbs, hW.offEq]
        unfold scratchCell
        rw [hW.image.loader.scratch]
        exact hx
      · exact s1 (.inr (.inr (.inl ⟨(tb + addrOf keysDtpoffLabel, 24), by unfold topoStatics; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hx⟩)))
      · exact s1 (.inr (.inr (.inr ⟨(spawnHooksCell tb, 16), by unfold spawnStatics; simp, hx⟩)))
    · exact hF (Z.entry.pool_held hx)
  · rintro (hx | hx | hx | hx)
    · exact ws (topologyLabel, 24) (by simp) hx
    · exact ws (poolLabel, 16) (by simp) hx
    · exact ws (globalPanicCountLabel, 8) (by simp) hx
    · refine tls (.inr (.inl ?_))
      rw [hW.tbs]
      exact hx
  · obtain ⟨k, hk, e⟩ := range_offset hx
    obtain rfl : k = 0 := by omega
    rw [e, BitVec.add_zero]
    exact hq

open Classical in
/-- **The bytes of the program's blocks.** -/
theorem block_still {b : HeapBlock} (hb : b ∈ bl) (hn : b ∉ ebl ++ kbl) (hq : InRange b.1 b.2 q) : Still q := by
  have hp := Z.entry.pre
  have hv : b ∈ σ.live := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hp.1.1
    exact h b (List.mem_append_left _ (List.mem_append_left _ hb))
  have hL := hp.2.2.2 b (List.mem_append_left _ (List.mem_append_left _ hb))
  have himg : ∀ r ∈ imageList tb, ¬ InRange r.1 r.2 q := fun r hr hx ↦ ((image_stack Z.entry.base rfl r hr).2 q hx).2.1 b hv hq
  have hla := Z.live0
  have hwb : ¬ WarmBlock σ T pool wp sc mx.dmem b := fun h ↦ hL (List.mem_filter.mpr ⟨hv, decide_eq_true h⟩)
  have hln : b ∉ sc.blocks T := fun hx ↦ by
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
    exact hwb (.inr (.inl ⟨i, List.mem_range.mp hi, he.symm⟩))
  refine ⟨?_, fun hx ↦ (return_image hx).elim (fun ⟨r, hr, hx⟩ ↦ himg r hr hx) fun hx ↦ ?_, Z.entry.stk b hv q hq, fun hx ↦ let ⟨r, hr, hx⟩ := used_image hx; himg r hr hx, fun hx ↦ let ⟨r, hr, h⟩ := task_image (tb := tb); himg r hr (hx ▸ h), fun l hl j hj hx ↦ ?_,
    fun ⟨r, hr, hx⟩ ↦ himg r (List.mem_append_left _ (List.mem_append_left _ hr)) hx⟩
  · rintro (h | h | ⟨c, hx, h⟩ | ⟨c, hx, h⟩)
    · exact live_not_own hla hv hq h
    · exact isNone_not_some h (live_mapped hla hv hq)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hln (live_eq hla hv (line_live Z.entry.base.poolReady (List.mem_range.mp hi) h) hq h ▸ hx)
    · exact hn (live_eq hla hv (Z.entry.freed_live (Z.freed c hx)) hq h ▸ Z.freed c hx)
  · rcases Z.entry.pool_held hx with h | h | ⟨c, hc, hw, h⟩
    · exact isNone_not_some (Z.entry.base.hole q h) (live_mapped hla hv hq)
    · rcases h with ⟨r, hr, h⟩ | ⟨r, hr, h⟩ | h | ⟨i, hi, h⟩
      · exact himg r (List.mem_append_left _ (List.mem_append_left _ hr)) h
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        exact himg _ (static_image ((by decide +kernel : ∀ l ∈ warmStatics, l ∈ proveImageAll.statics) l hl)) h
      · obtain ⟨r, hr, h'⟩ := task_image (tb := tb)
        obtain ⟨k, hk, e⟩ := range_offset h
        obtain rfl : k = 0 := by omega
        rw [BitVec.add_zero] at e
        exact himg r hr (e ▸ h')
      · exact (Z.entry.base.poolReady.tls i hi).2.2.2.2.2.2 q h b hv hq
    · exact hwb (live_eq hla hc hv h hq ▸ hw)
  · obtain ⟨k, hk, e⟩ := range_offset hx
    obtain rfl : k = 0 := by omega
    rw [BitVec.add_zero] at e
    exact Z.entry.pre.1.1.1.2.2.2.2.1.2.1 b hv l hl j hj (e ▸ hq)

end AtPacket

#guard_axioms bytecode_at
#guard_axioms struct_off

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
