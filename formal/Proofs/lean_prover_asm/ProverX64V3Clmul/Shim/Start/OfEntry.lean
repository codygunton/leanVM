module

public import ProverX64V3Clmul.Execute.ExecOnce.EntrySetup
public import ProverX64V3Clmul.Shim.Pool
public import ProverX64V3Clmul.Shim.Start.EntryStatics
public import ProverX64V3Clmul.Shim.Start.WalkD
import ProverAsm.Heavy

/-!
# `start`'s precondition at the entry's call, from the end statements' premises

`StartSpecK` asks of a call what `StartPre` does not say of the statics memory `SW` that `start` writes (`StartPreK`):
`KEYS`, `getrandom`'s statics and `TABLES` (`startWrites`) in it, and apart from the data `start` reads.
`startPreK_of_call` gives it at the entry's call (`StartCallPre`), and `start_call` the contract there, for any `SW`
that holds `startWrites` within the entry's `c.SM`; `start_call_writes` is the case `SW = startWrites`:

- `keysPre_of_entry`, `tailPre_of_entry`: from `EntryImg`, at a state inside the entry (`Inner`). The statics lie apart by
  `ImageSectionsApart`, `KEYS` off the live blocks by `EntryImg`'s last conjunct;
- two facts are hypotheses: `TlsOffStatics` (`KEYS`' `tls_index` off the statics, a fact of the link), and the
  index's offset word `0`, the loader's (`LoaderTls`).
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.TranscriptTier (stackRegion InRegions)
open ProverAsm.Model.End (ProgramRepr)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverX64V3Clmul.Execute.ExecOnce (InImage InRo EntryCtx image_place quiet_ro quiet_tls keysTls_mem
  hrkWrites_data hrkWrites_pos data_region apart_of_disjoint entryStack_noWrap TlsOffStatics)

@[expose] public section

/-- **A state `m` inside the call entered at `m0`**: the stack of `S` bytes a callee gets lies in the call's, and memory
is the entry's outside the call's stack. -/
structure Inner (m0 m : MachineData) (stackSize S : Nat) : Prop where
  stack : ∀ p, scratchRet m S p → scratchRet m0 stackSize p
  mem : ∀ p, ¬ scratchRet m0 stackSize p → m.dmem.get? p = m0.dmem.get? p

/-- **The statics `start` writes**: `TABLES`, the thread's `KEYS`, and what `hashmap_random_keys` writes. None is a byte
of the thread pool. -/
def startWrites [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  ProgramNew.tablesRegion :: keysRegions tb

section
variable [Kraken.Labels] {σ : RtState} {m0 m : MachineData} {stackSize unit S : Nat} {R M Lv SW : BitVec 64 → Prop}
  {L : ScratchList} {buf tb cell : BitVec 64} {cap off : Nat}

omit [Kraken.Labels] in
/-- A byte off the call's objects holds what it held at the entry, and is off the callee's stack. -/
theorem Inner.byte (hI : Inner m0 m stackSize S) {p : BitVec 64}
    (h : ¬ CallObjects m0 stackSize unit R buf cap p) :
    m.dmem.get? p = m0.dmem.get? p ∧ ¬ scratchRet m S p :=
  ⟨hI.mem p fun hs ↦ h (.inr (.inr (.inr hs))), fun hs ↦ h (.inr (.inr (.inr (hI.stack p hs))))⟩

/-- **A region of the image at `m`**: data memory with the entry's bytes, not wrapping around, off the GOT slots, the
callee's stack and the runtime's memory. -/
theorem image_at (hA : ImageApart σ m0 stackSize unit R buf cap) (hI : Inner m0 m stackSize S)
    {r : BitVec 64 × Nat} (hr : InImage r) :
    Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ i < r.2,
      m.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hm, hn, hg, h⟩ := image_place hA hr
  have hb : ∀ i < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ by
    obtain ⟨-, hc, ho, -⟩ := h _ (inRange_ofs _ hi)
    exact ⟨(hI.byte hc).1, (hI.byte hc).2, ho⟩
  exact ⟨fun i hi ↦ by rw [(hb i hi).1]; exact hm i hi, hn, hg, hb⟩

/-- A static is one of the image's regions. -/
theorem inImage_data {r : BitVec 64 × Nat} (hr : r ∈ relroRegions proverData) (h0 : 0 < r.2) : InImage r :=
  ⟨h0, r, List.mem_append_right _ hr, 0, Nat.le_of_eq (Nat.zero_add _), (BitVec.add_zero _).symm⟩

/-- `TABLES`' 56 bytes are a static. -/
theorem tablesRegion_data : ProgramNew.tablesRegion ∈ relroRegions proverData :=
  data_region (l := gPowTablesLabel) (n := 56) gPowTables_data

/-- What `hashmap_random_keys` writes is apart from `TABLES`. -/
theorem hrkWrites_tables (hS : ImageSectionsApart) {w : BitVec 64 × Nat} (hw : w ∈ hrkWrites) :
    Apart w.1 w.2 ProgramNew.tablesRegion.1 56 := by
  have hG := gPowTables_data
  have hD : ∃ t ∈ proverData, t.1 = hrkDevice ∧ (t.2.map BinaryBridge.RelroItem.size).sum = 8 := by decide +kernel
  have hV : ∃ t ∈ proverData, t.1 = hrkAvail ∧ (t.2.map BinaryBridge.RelroItem.size).sum = 1 := by decide +kernel
  have hN : ∃ t ∈ proverData, t.1 = hrkInsecure ∧ (t.2.map BinaryBridge.RelroItem.size).sum = 1 := by
    decide +kernel
  have hF : ∃ t ∈ proverData, t.1 = hrkOsFunctions ∧ (t.2.map BinaryBridge.RelroItem.size).sum = 8 := by
    decide +kernel
  simp only [hrkWrites, getrandomStatics, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact statics_apart hS hD hG (by decide +kernel)
  · exact statics_apart hS hV hG (by decide +kernel)
  · exact statics_apart hS hN hG (by decide +kernel)
  · exact statics_apart hS hF hG (by decide +kernel)

omit [Kraken.Labels] in
/-- Regions apart share no byte. -/
theorem apart_byte {a b p : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n p) (h2 : InRange b k p) : False := by
  have a1 := (NativeRustcX64.Sym.inRange_iff ha).mp h1
  have a2 := (NativeRustcX64.Sym.inRange_iff hb).mp h2
  unfold Apart at h
  omega

/-- **`KEYS` at `m`**: data memory of the statics' memory `M`, off the GOT slots, the callee's stack and the runtime's
memory. -/
theorem keys_at (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m0) (hI : Inner m0 m stackSize S) :
    Mapped m.dmem (keysCell tb) 24 ∧ NoWrap (keysCell tb) 24 ∧ GotApart (keysCell tb) 24 ∧ ∀ i < 24,
      M (keysCell tb + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (keysCell tb + BitVec.ofNat 64 i) ∧
        ¬ σ.own (keysCell tb + BitVec.ofNat 64 i) := by
  obtain ⟨-, hS, hO, hMS, -⟩ := hE
  obtain ⟨-, -, -, -, -, -, -, -, -, hm, hn, hT⟩ := hS
  have hM : ∀ p, InRange (keysCell tb) 24 p → M p := fun p hp ↦ hT p (.inr (.inr (.inr (.inl hp))))
  have hb : ∀ i < 24, M (keysCell tb + BitVec.ofNat 64 i) ∧
      m.dmem.get? (keysCell tb + BitVec.ofNat 64 i) = m0.dmem.get? (keysCell tb + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m S (keysCell tb + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h := hM _ (inRange_ofs _ hi)
    exact ⟨h, hI.byte fun hc ↦ hO _ hc h⟩
  refine ⟨fun i hi ↦ ?_, hn, fun l hl i hi hin ↦ (hMS _ (hM _ hin)).2.1 l hl i hi ?_, fun i hi ↦
    ⟨(hb i hi).1, (hb i hi).2.2, (hMS _ (hb i hi).1).1⟩⟩
  · rw [(hb i hi).2.1]
    exact hm i hi
  · unfold InRange
    rw [BitVec.sub_self]
    exact Nat.one_pos

/-- **What `RandomState::new`'s keys write is none of the data `start` reads.** -/
theorem keysRegions_off (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m0) (hT : TlsOffStatics)
    {p : BitVec 64} (hp : InRegions (keysRegions tb) p) : ¬ InRegions (staticsIn m0.dmem) p := by
  have hE' := hE
  obtain ⟨hA, hS, -, hMS, hLv, -, hLT⟩ := hE
  obtain ⟨-, -, hG, ⟨hB, -⟩, -, -, -, -, -, -, -, hTM⟩ := hS
  rintro ⟨r, hr, hrp⟩
  obtain ⟨w, hw, hwp⟩ := hp
  rcases List.mem_cons.mp hw with rfl | hw
  · have ht : TlsCells tb cell off p := .inr (.inr (.inr (.inl hwp)))
    rcases List.mem_append.mp hr with hr | hr
    · exact (hMS p (hTM p ht)).2.2 ((image_place hA (staticRegions_image r hr)).2.2.2 p hrp).1
    · exact hLT p ht (hLv r (ProverAsm.Contract.Layout.gPowBlocks_live hG.2 r hr) p hrp)
  · have hd := hrkWrites_data hw
    rcases List.mem_append.mp hr with hr | hr
    · rcases staticRegions_ro hr with hr | rfl | rfl
      · exact ((quiet_ro hE' hr).off p hrp).2.2.2 ⟨w, hd, hwp⟩
      · exact apart_byte (hrkWrites_tables hA.1.2 hw) (image_place hA (inImage_data hd (hrkWrites_pos hw))).2.1
          (image_place hA tablesRegion_image).2.1 hwp hrp
      · exact ((quiet_tls hE' hT keysTls_mem).off p hrp).2.2.2 ⟨w, hd, hwp⟩
    · exact (hMS p (hB p ⟨r, hr, hrp⟩)).2.2 ⟨w, List.mem_append_right _ hd, hwp⟩

/-- **What `Program::new` needs of the statics, at a state inside the entry.** -/
theorem tailPre_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m0)
    (hI : Inner m0 m stackSize S) (hSW : ∀ p, InRegions (startWrites tb) p → SW p) (hal : (rspOf m).toNat % 16 = 8)
    (hL : LiveApart σ m0.dmem) (hs : StackOk m0 stackSize) (hsm : StackOk m S) : TailPre SW σ m S := by
  have hC : EntryCtx σ m0 stackSize unit R buf cap [] := ⟨hE.1, hL, hs, fun _ hq ↦ (List.not_mem_nil hq).elim⟩
  have hTd := tablesRegion_data
  have hTp := hC.place tablesRegion_image
  have hro : ∀ {r : BitVec 64 × Nat}, InRo r → ∀ p, InRange r.1 r.2 p →
      ¬ InRange ProgramNew.tablesRegion.1 ProgramNew.tablesRegion.2 p := fun hr p hp ht ↦
    ((quiet_ro hE hr).off p hp).2.2.2 ⟨_, hTd, ht⟩
  refine ⟨hal, fun b hb ↦ ?_, fun b hb ↦ Or.symm (hTp.offLive b hb), ?_, ?_,
    fun i hi ↦ hSW _ ⟨_, List.mem_cons_self, inRange_ofs _ hi⟩⟩
  · obtain ⟨-, hbn, -, -, hbp, -⟩ := hL.2.2 b hb
    exact apart_of_disjoint hbn (entryStack_noWrap hsm) hbp (Nat.succ_pos _) fun i hi hx ↦
      hE.2.2.2.2.2.1 _ (hI.stack _ hx) (hE.2.2.2.2.1 b hb _ (inRange_ofs _ hi))
  · rintro p ⟨r, hr, hrp⟩ ⟨q, hq, hqp⟩
    obtain rfl := List.mem_singleton.mp hr
    refine hro ?_ p hqp hrp
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact startTable_inRo List.mem_cons_self hq
      · exact startTable_inRo (List.mem_cons_of_mem _ List.mem_cons_self) hq
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      rcases List.mem_append.mp ht with ht | ht
      · exact startRo_inRo (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun t : Label × List Label ↦
            ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) ht)))
      · obtain rfl := List.mem_singleton.mp ht
        exact startRo_inRo (by simp [startRo])
  · have h := quiet_ro hE gPowInitSlot_inRo
    exact apart_of_disjoint h.noWrap hTp.noWrap (Nat.succ_pos 7) (Nat.succ_pos 55) fun i hi hx ↦
      hro gPowInitSlot_inRo _ (inRange_ofs _ hi) hx

end

section
variable [Host] {σ : RtState} {m0 m : MachineData} {stackSize unit S : Nat} {R M Lv SW : BitVec 64 → Prop}
  {L : ScratchList} {buf tb cell : BitVec 64} {cap off : Nat} {objs : List (BitVec 64 × Nat)}

/-- **What `RandomState::new`'s keys need of the statics, at a state inside the entry.** -/
theorem keysPre_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m0)
    (hI : Inner m0 m stackSize S) (hSW : ∀ p, InRegions (startWrites tb) p → SW p) (hT : TlsOffStatics)
    (hW : WordAt m0.dmem (addrOf keysTlsIndexLabel + 8#64) 8 0)
    (hSS : StartStatics σ m.dmem (stackRegion m S) objs) : KeysPre SW tb σ m S := by
  have hst : staticsIn m.dmem = staticsIn m0.dmem := by
    unfold staticsIn
    rw [gPowBlocks_congr fun i hi ↦ ((image_at hE.1 hI tablesRegion_image).2.2.2 i hi).1]
  obtain ⟨hkm, hkn, hkg, hkb⟩ := keys_at hE hI
  obtain ⟨him, hin, -, hib⟩ := image_at hE.1 hI keysIdx_image
  refine ⟨⟨him, ProverAsm.Runtime.WordAt.of_agree hW fun i hi ↦ ?_, hkm, hkn⟩, hin, fun i hi ↦ (hib i hi).2.1,
    fun r hr ↦ ?_, ?_, fun p hp ↦ by rw [hst]; exact keysRegions_off hE hT hp⟩
  · rw [ProverAsm.Runtime.add_ofNat_add]
    exact (hib (8 + i) (Nat.add_lt_add_left hi 8)).1
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hkm, hkn, hkg, fun i hi ↦
        ⟨hSW _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, inRange_ofs _ hi⟩, (hkb i hi).2⟩⟩
    · have hd := hrkWrites_data hr
      obtain ⟨h1, h2, h3, h4⟩ := image_at hE.1 hI (inImage_data hd (hrkWrites_pos hr))
      exact ⟨h1, h2, h3, fun i hi ↦
        ⟨hSW _ ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), inRange_ofs _ hi⟩, (h4 i hi).2⟩⟩
  · intro σs stk objs' hS d' hd'
    refine StartStatics.congr hS fun r hr i hi ↦ hd' _ fun hx ↦ ?_
    obtain ⟨-, -, hr1, hr2⟩ := hSS
    rcases hx with hx | hx | hx | hx
    · exact keysRegions_off hE hT hx (by rw [← hst]; exact ⟨r, hr, inRange_ofs _ hi⟩)
    · exact (hr2 r hr).2 i hi hx
    · exact ((hr1 r hr).2.2 i hi).1 (Nat.lt_of_lt_of_le hx (Nat.le_add_right S 8))
    · have h := (hr2 r hr).1 i hi
      rw [Option.isNone_iff_eq_none.mp hx] at h
      cases h

/-- **The entry's call of `start` meets `StartPreK`**, for a set `SW` that holds the statics `start` writes, within the
entry's `c.SM`. -/
theorem startPreK_of_call {c : Ctx} {x : Input} (he : EntryHyp c x R)
    (hE : EntryImg tb cell off L M Lv (frameSize + c.S) 1 R c.buf c.cap c.σ₀ c.m0)
    (hSW : ∀ p, InRegions (startWrites tb) p → SW p) (hSM : ∀ p, SW p → c.SM p) (hT : TlsOffStatics)
    (hW : WordAt c.m0.dmem (addrOf keysTlsIndexLabel + 8#64) 8 0) (h : StartCallPre c x R m) :
    StartPreK c.rt c.S SW tb c.σ₀ x R c.buf c.cap m := by
  obtain ⟨hpre, -, hrsp, hmem⟩ := h
  have hsr : ∀ p, scratchRet c.m0 (frameSize + c.S) p ↔
      InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p := fun p ↦ by
    show InRange (stackRegion c.m0 (frameSize + c.S)).1 (stackRegion c.m0 (frameSize + c.S)).2 p ↔ _
    rw [stackRegion_eq c]
  have hI : Inner c.m0 m (frameSize + c.S) c.S :=
    { stack := fun p hp ↦ (hsr p).mpr (by
        unfold scratchRet at hp
        rw [hrsp] at hp
        exact inRange_mono hp (by omega))
      mem := fun p hp ↦ hmem p fun h ↦ hp ((hsr p).mpr h) }
  obtain ⟨hrt, h1, h2, h3, h4, h5, h6, h7, h8, hSS, hap⟩ := hpre
  have hal : (rspOf m).toNat % 16 = 8 := by
    have hr := he.rsp
    have hb := Ctx.base_toNat he
    have ha := he.align
    have hfs : frameSize = 912 := rfl
    rw [hrsp]
    omega
  exact ⟨⟨hrt, h1, h2, h3, h4, h5, h6, h7, h8, hSS, fun p hp ↦ hap p (hSM p hp)⟩, keysPre_of_entry hE hI hSW hT hW hSS,
    tailPre_of_entry hE hI hSW hal he.rt.2.2.1 he.stack hrt.1⟩

/-- **`start`'s contract at the entry's call**, from the end statements' premises there. -/
theorem start_call {PR : ProgramRepr} {c : Ctx} {x : Input} (hs : StartSpecK PR c.rt c.S SW tb)
    (he : EntryHyp c x R)
    (hE : EntryImg tb cell off L M Lv (frameSize + c.S) 1 R c.buf c.cap c.σ₀ c.m0)
    (hSW : ∀ p, InRegions (startWrites tb) p → SW p) (hSM : ∀ p, SW p → c.SM p) (hT : TlsOffStatics)
    (hW : WordAt c.m0.dmem (addrOf keysTlsIndexLabel + 8#64) 8 0) :
    SpecOrAlloc (Kraken.label! startLabel) (StartCallPre c x R) (StartPostK PR c.rt c.S SW c.σ₀ x) := fun m h ↦
  hs _ _ _ _ _ m (startPreK_of_call he hE hSW hSM hT hW h)

/-- The statics `start` writes are the statics' memory (`StaticsMem M`). -/
theorem startWrites_statics (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m0) {p : BitVec 64}
    (hp : InRegions (startWrites tb) p) : StaticsMem M p := by
  obtain ⟨r, hr, hrp⟩ := hp
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inr ⟨_, tablesRegion_data, hrp⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · obtain ⟨-, hS, -⟩ := hE
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hT⟩ := hS
    exact .inl (hT p (.inr (.inr (.inr (.inl hrp)))))
  · exact .inr ⟨r, hrkWrites_data hr, hrp⟩

/-- **`start`'s contract at the entry's call, for the statics it writes and no other**, the entry's `c.SM` holding the
statics' memory. -/
theorem start_call_writes {PR : ProgramRepr} {c : Ctx} {x : Input}
    (hs : StartSpecK PR c.rt c.S (InRegions (startWrites tb)) tb) (he : EntryHyp c x R)
    (hE : EntryImg tb cell off L M Lv (frameSize + c.S) 1 R c.buf c.cap c.σ₀ c.m0)
    (hSM : ∀ p, StaticsMem M p → c.SM p) (hT : TlsOffStatics)
    (hW : WordAt c.m0.dmem (addrOf keysTlsIndexLabel + 8#64) 8 0) :
    SpecOrAlloc (Kraken.label! startLabel) (StartCallPre c x R)
      (StartPostK PR c.rt c.S (InRegions (startWrites tb)) c.σ₀ x) :=
  start_call hs he hE (fun _ h ↦ h) (fun p h ↦ hSM p (startWrites_statics hE h)) hT hW

end

#guard_axioms startPreK_of_call
#guard_axioms start_call
#guard_axioms start_call_writes

end

end ProverX64V3Clmul.Shim.Start
