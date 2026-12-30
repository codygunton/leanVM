module

public import ProverX64V3Clmul.Shim.ProgramNew.Iv.Inv

/-!
# `Program::new`'s IV phase: calls that keep the live blocks

`RtB.same`: a runtime call that hands out and takes back nothing (`keccak_hash`, a failed
allocation), given a gift on the call's stack. `rt_callEffIn`: such a call writing the frame is a
`CallEff`. For `keccak_hash`'s precondition: the callees' constants for a call from the function
(`consts_call`), two ranges apart (`apart_of_bytes`), the IV's words from its bytes (`word_bsWord`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-- **Two ranges apart**, when no byte is in both. -/
theorem apart_of_bytes {x y : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (h : ∀ i < n, ∀ j < m, x + BitVec.ofNat 64 i ≠ y + BitVec.ofNat 64 j) : Apart x n y m := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hm hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact h i hi j hj hj'

/-- **A word of bytes in memory**: the 8 bytes from offset `o`. -/
theorem word_bsWord {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) {o : Nat}
    (ho : o + 8 ≤ bs.length) :
    word d (a + BitVec.ofNat 64 o) = BitVec.ofNat 64 (bsWord bs o 8) := by
  have hw : wordOf d (a + BitVec.ofNat 64 o) 8 = bsWord bs o 8 := by
    unfold wordOf bsWord
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [ProverAsm.Model.End.Repr.addr_add, h (o + i) (by omega), Option.getD_some,
      List.getD_eq_getElem _ _ (by omega)]
  have hm : Mapped d (a + BitVec.ofNat 64 o) 8 := fun i hi => by
    rw [ProverAsm.Model.End.Repr.addr_add, h (o + i) (by omega)]
    rfl
  have hlt : bsWord bs o 8 < 2 ^ 64 := hw ▸ wordOf8_lt d _
  exact ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt ⟨hm, hw⟩ hlt)

/-- Bytes in memory read back. -/
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    NativeRustcX64.bytesOf d a bs.length = bs := by
  apply List.ext_getElem (by simp [NativeRustcX64.bytesOf])
  intro i h1 h2
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- **A runtime call that hands out and takes back nothing**, the caller's gift on the call's
stack. -/
theorem RtB.same (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    {nb : List HeapBlock} {σ1 σ2 : RtState} {G : BitVec 64 → Prop} {d1 d2 : MachineData}
    (h : RtB Tb rt σ0 m0 nb σ1 d1) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hpost : RtPost rt Sc σ1 σ2 G d1 d2)
    (hG : ∀ a, G a → scratchRet m0 S a) (hown : ∀ a, σ2.own a → σ1.own a ∨ (d1.dmem.get? a).isNone)
    (hl : ∀ b, b ∈ σ2.live ↔ b ∈ σ1.live) (hh : HoleKept d1 d2) : RtB Tb rt σ0 m0 nb σ2 d2 := by
  obtain ⟨hrt, htab, hkl, hnl, how, hnf, hnt, htf, hhk⟩ := h
  have hown' : ∀ a, σ2.own a → Fresh σ0 m0 a := fun a ho =>
    (hown a ho).elim (hrt.2.2 a) fun h => hk0.isNoneRt h
  obtain ⟨hrt2, htab2, hgT⟩ := rt_after hpre hS hrt htab hnf hk0 hrsp hpost hown'
    (fun i hi h => (tables_safe hpre hi).1.2.2 (hG _ h))
    (fun t ht i hi h => live_off_stack hpre hnf (gPowBlocks_live htab ht) hi (hG _ h))
    (fun b hb => (hl b).mpr (gPowBlocks_live htab hb))
  have hgb := gPowBlocks_frame hgT
  refine ⟨hrt2, htab2, fun b hb => (hl b).mpr (hkl b hb), fun b hb hb0 => ?_,
    ⟨how.1, fun b hb => ⟨(how.2 b hb).1, (hl b).mpr (how.2 b hb).2.1, (how.2 b hb).2.2⟩⟩,
    fun b hb => hnf b ((hl b).mp hb), fun b hb => by rw [hgb]; exact hnt b hb,
    htf.same hgT, hhk.trans hh⟩
  rw [hgb]
  exact hnl b ((hl b).mp hb) hb0

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **A runtime call from a `mk` cut of the base regions alone** writing the cut's ranges `clim`
(the gift `G` within them) is a `CallEff`. -/
theorem rt_callEffIn (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true)
    (hlen : c.rs.length = 11) {Sy : SState} {d1 d2 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    {σ1 σ2 : RtState} {G : BitVec 64 → Prop} (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ1 d1)
    (hpost : RtPost rt Sc σ1 σ2 G d1 d2) {clim : List (Nat × Nat × Nat)}
    (hG : ∀ a, G a → InLim (c.envAt k g st.data) clim a) {B : Cut2} {g' : Nat → BitVec 64}
    {p : Nat} :
    CallEff (c.envAt k g st.data) (Out σ0 S m0) m0 B g' p clim
      (fun a => σ1.own a ∨ scratch d1 Sc a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel σ0.own) :=
  CallEff.of_rt_in hpost (hA.kept.trans (hm.kept_ro hA.wf)) hrt.2.2 (fun a h => Fresh.out (.inl h))
    (fun a h => .inl (scratch_out hpre hS hrsp h)) hG
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
    (fun r b n hr i hi h => by
      have hr11 : r < 11 := hlen ▸ regions_lt (B := c.toCut) hr
      obtain ⟨hf, hs⟩ := base_byte hpre hS hA hc hrsp hr11 hr hi
      rcases h with h | h
      · exact hf (hrt.2.2 _ h)
      · exact hs h)

end

/-! ## The callees' constants -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- The callees' constants' precondition. -/
theorem pre_consts (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    ConstsOk σ0 m0 S (tablesRegion :: ([(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl)) :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A table's byte: the function's to read, none of `TABLES`'. -/
theorem table_mine (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0)
    {ts : List (Label × List UInt8)} (hts : ts ∈ [ProverAsm.Statement.Bus.clmulRodata,
      ProverAsm.Statement.Keccak.keccakFTables]) {t : Label × List UInt8} (ht : t ∈ ts) {i : Nat}
    (hi : i < t.2.length) :
    Mine σ0 S m0 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) ∧
      ¬InRange tablesRegion.1 56 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨htab, hap, hown⟩ := (pre_consts hpre) ts hts
  obtain ⟨⟨hby, -⟩, hmap, hnw, hst⟩ := htab t ht
  refine ⟨⟨hmap i hi, hown t ht i hi, not_scratch_of_offStack hS0 hS1 ⟨hnw, by
    unfold ProverAsm.Statement.stackOf at hst; exact hst⟩ hi⟩, fun h => ?_⟩
  exact hap _ ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, inRange_self hnw hi⟩ ⟨tablesRegion, List.mem_cons_self, h⟩

/-- **The callees' constants for a call from the function** (RSP `fsz` below the entry's), its
table bytes as at the entry, the objects `rs` each byte on the call's stack or handed out. -/
theorem consts_call (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    {σ : RtState} {d : MachineData} (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz)
    (he : ∀ a, Mine σ0 S m0 a → ¬InRange tablesRegion.1 56 a → d.dmem.get? a = m0.dmem.get? a)
    {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ a, InRegions rs a → scratchRet m0 S a ∨ Fresh σ0 m0 a) : ConstsOk σ d Sc rs := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  intro ts hts
  obtain ⟨htab, -, -⟩ := (pre_consts hpre) ts hts
  refine ⟨?_, fun p hp hp' => ?_, fun t ht i hi ho => ?_⟩
  · intro t ht
    obtain ⟨⟨hby, hal⟩, hmap, hnw, hap⟩ := htab t ht
    have hb : ∀ i < t.2.length, d.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
        m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun i hi =>
      he _ (table_mine hpre hts ht hi).1 (table_mine hpre hts ht hi).2
    refine ⟨⟨fun i hi => (hb i hi).trans (hby i hi), hal⟩, fun i hi => ?_, hnw, ?_⟩
    · rw [hb i hi]; exact hmap i hi
    · have h1 : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz :=
        toNat_sub_ofNat (by omega)
      unfold Apart ProverAsm.Statement.stackOf at hap ⊢
      rw [toNat_sub_ofNat hS0] at hap
      rw [hrsp, toNat_sub_ofNat (by omega), h1]
      omega
  · obtain ⟨q, hq, hin⟩ := hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    obtain ⟨-, -, hnw, -⟩ := htab t ht
    obtain ⟨i, hi, rfl⟩ := inRange_cases hnw hin
    have hm := (table_mine hpre hts ht hi).1
    rcases hrs _ hp' with h | h
    · exact hm.2.2 h
    · exact Fresh.not_mine h hm
  · exact Fresh.not_mine (hrt.2.2 _ ho) (table_mine hpre hts ht hi).1

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv
