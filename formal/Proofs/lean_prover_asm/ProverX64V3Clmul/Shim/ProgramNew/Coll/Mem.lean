module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Facts
public import ProverAsm.Bus.X64.BTree.Live

/-!
# `Program::new`'s collect, sort and push: the phases' facts across memory that agrees

The facts of a phase (`PhaseG`, `VecG`) read memory only in the blocks the function holds: the
stacked words (`WordsAt`), `bytecode.blocks`' shape and blocks (`BlocksShape`, `bytecodeBlocks`:
the outer buffer's slots, each inner buffer's entries) and the `Vec`'s entries (`ElemsAt`). Memory
that agrees with it on those blocks (`AgreeOn`) has the same facts (`blocks_congr`,
`words_congr`, `elems_congr`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64

set_option Elab.async false

@[expose] public section

/-- `d'` agrees with `d` on the bytes of the blocks `nb`. -/
def AgreeOn (nb : List HeapBlock) (d d' : DataMem) : Prop :=
  ∀ b ∈ nb, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)

theorem AgreeOn.mono {nb nb' : List HeapBlock} {d d' : DataMem} (h : AgreeOn nb d d')
    (hs : ∀ b ∈ nb', b ∈ nb) : AgreeOn nb' d d' := fun b hb => h b (hs b hb)

/-- A byte of the `j`th element (of `size` bytes, `j < cap`) of the block of `cap` elements at
`ptr`. -/
theorem agree_elem {nb : List HeapBlock} {d d' : DataMem} (h : AgreeOn nb d d') {size cap ptr j : Nat}
    (hb : (BitVec.ofNat 64 ptr, size * cap) ∈ nb) (hj : j < cap) {t : Nat} (ht : t < size) :
    d'.get? (elemAddr ptr size j + BitVec.ofNat 64 t) = d.get? (elemAddr ptr size j + BitVec.ofNat 64 t) := by
  unfold elemAddr
  rw [Repr.addr_add]
  refine h _ hb _ ?_
  have : size * j + size ≤ size * cap := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  omega

/-- A word of bytes that agree. -/
theorem u64At_congr {d d' : DataMem} {p : BitVec 64} {o : Nat}
    (h : ∀ t < o + 8, d'.get? (p + BitVec.ofNat 64 t) = d.get? (p + BitVec.ofNat 64 t)) :
    u64At d' p o = u64At d p o := by
  unfold u64At
  exact wordOf_eq fun i hi => by rw [Repr.addr_add]; exact h (o + i) (by omega)

/-- Mapped bytes that agree. -/
theorem mapped_congr {d d' : DataMem} {p : BitVec 64} {n : Nat} (hm : Mapped d p n)
    (h : ∀ t < n, d'.get? (p + BitVec.ofNat 64 t) = d.get? (p + BitVec.ofNat 64 t)) :
    Mapped d' p n := fun t ht => by rw [h t ht]; exact hm t ht

/-- A `usize` of bytes that agree. -/
theorem usize_congr {d d' : DataMem} {p : BitVec 64} {o v : Nat} (hu : UsizeAt d (off p o) v)
    (h : ∀ t < o + 8, d'.get? (p + BitVec.ofNat 64 t) = d.get? (p + BitVec.ofNat 64 t)) :
    UsizeAt d' (off p o) v :=
  ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => by
    simp only [off]; rw [Repr.addr_add]; exact h (o + i) (by omega)

theorem mem_vecBlock {size cap ptr : Nat} (hc : cap ≠ 0) :
    (BitVec.ofNat 64 ptr, size * cap) ∈ vecBlock size cap ptr := by
  simp [vecBlock, hc]

theorem mem_arrayBlocks {size ptr n : Nat} {f : BitVec 64 → List HeapBlock} {j : Nat} (hj : j < n)
    {b : HeapBlock} (hb : b ∈ f (elemAddr ptr size j)) : b ∈ arrayBlocks size ptr n f :=
  List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hb⟩

theorem arrayBlocks_congr {size ptr n : Nat} {f f' : BitVec 64 → List HeapBlock}
    (h : ∀ j < n, f' (elemAddr ptr size j) = f (elemAddr ptr size j)) :
    arrayBlocks size ptr n f' = arrayBlocks size ptr n f := by
  unfold arrayBlocks
  simp only [List.flatMap]
  congr 1
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-- **`bytecode.blocks` in memory that agrees on its blocks**: the same shape and blocks. -/
theorem blocks_congr {d d' : DataMem} {cap ptr len : Nat} (hs : BlocksShape d cap ptr len)
    (ha : AgreeOn (bytecodeBlocks d cap ptr len) d d') :
    BlocksShape d' cap ptr len ∧ bytecodeBlocks d' cap ptr len = bytecodeBlocks d cap ptr len := by
  unfold BlocksShape at hs ⊢
  obtain ⟨hlc, hcap, hJ⟩ := hs
  have hout : ∀ j < len, (BitVec.ofNat 64 ptr, 24 * cap) ∈ bytecodeBlocks d cap ptr len :=
    fun j hj => List.mem_append_right _ (mem_vecBlock (by omega))
  have hslot : ∀ j < len, ∀ t < 24, d'.get? (elemAddr ptr 24 j + BitVec.ofNat 64 t) =
      d.get? (elemAddr ptr 24 j + BitVec.ofNat 64 t) := fun j hj t ht =>
    agree_elem ha (hout j hj) (by omega) ht
  have hw : ∀ j < len, ∀ o, o + 8 ≤ 24 → u64At d' (elemAddr ptr 24 j) o = u64At d (elemAddr ptr 24 j) o :=
    fun j hj o ho => u64At_congr fun t ht => hslot j hj t (by omega)
  have helem : ∀ j < len, ∀ k < u64At d (elemAddr ptr 24 j) 16, ∀ t < 32,
      d'.get? (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k + BitVec.ofNat 64 t) =
        d.get? (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k + BitVec.ofNat 64 t) := by
    intro j hj k hk t ht
    have hle := (hJ j hj).2.1
    refine agree_elem ha (cap := u64At d (elemAddr ptr 24 j) 0) ?_ (by omega) ht
    refine List.mem_append_left _ (mem_arrayBlocks hj (List.mem_append_right _ ?_))
    exact mem_vecBlock (by omega)
  have hew : ∀ j < len, ∀ k < u64At d (elemAddr ptr 24 j) 16, ∀ o, o + 8 ≤ 32 →
      u64At d' (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k) o =
        u64At d (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k) o :=
    fun j hj k hk o ho => u64At_congr fun t ht => helem j hj k hk t (by omega)
  refine ⟨⟨hlc, hcap, fun j hjl => ?_⟩, ?_⟩
  · obtain ⟨hm, hle, hlt, hk⟩ := hJ j hjl
    rw [hw j hjl 0 (by omega), hw j hjl 8 (by omega), hw j hjl 16 (by omega)]
    refine ⟨mapped_congr hm (hslot j hjl), hle, hlt, fun k hk' => ?_⟩
    obtain ⟨hm2, hle2, hlt2⟩ := hk k hk'
    rw [hew j hjl k hk' 8 (by omega), hew j hjl k hk' 24 (by omega)]
    exact ⟨mapped_congr hm2 (helem j hjl k hk'), hle2, hlt2⟩
  · unfold bytecodeBlocks
    refine congrArg (· ++ vecBlock 24 cap ptr) (arrayBlocks_congr fun j hjl => ?_)
    rw [hw j hjl 0 (by omega), hw j hjl 8 (by omega), hw j hjl 16 (by omega)]
    refine congrArg (· ++ vecBlock 32 (u64At d (elemAddr ptr 24 j) 0) (u64At d (elemAddr ptr 24 j) 8))
      (arrayBlocks_congr fun k hk => ?_)
    rw [hew j hjl k hk 8 (by omega), hew j hjl k hk 16 (by omega)]

/-- The stacked words' count. -/
theorem stackBytecode_size (ts : List (List Nat)) :
    (ProverAsm.Model.Shim.stackBytecode ts).size = ts.length <<< ProverAsm.Model.Shim.busBits := by
  unfold ProverAsm.Model.Shim.stackBytecode
  suffices ∀ (l : List (Nat × Nat)) (a : Array Nat),
      (l.foldl (fun a w ↦ a.setIfInBounds w.1 w.2) a).size = a.size by
    rw [this, Array.size_replicate]
  intro l
  induction l with
  | nil => intro a; rfl
  | cons w l ih => intro a; rw [List.foldl_cons, ih, Array.size_setIfInBounds]

theorem stackedOf_length (prog : List ProverAsm.Model.Execute.Op) :
    (stackedOf prog).toList.length = 16 * prog.length := by
  rw [Array.length_toList, stackedOf, stackBytecode_size, tuplesOf, List.length_map,
    Nat.shiftLeft_eq, ProverAsm.Model.Shim.busBits, Nat.mul_comm]

/-- **The stacked words in memory that agrees on their block.** -/
theorem words_congr {d d' : DataMem} {p : BitVec 64} {ws : List Nat} (hw : WordsAt d p.toNat ws)
    (ha : ∀ i < 8 * ws.length, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    WordsAt d' p.toNat ws := by
  intro j hj
  have he : ∀ t < 8, d'.get? (elemAddr p.toNat 8 j + BitVec.ofNat 64 t) =
      d.get? (elemAddr p.toNat 8 j + BitVec.ofNat 64 t) := fun t ht => by
    unfold elemAddr; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Repr.addr_add]
    exact ha _ (by omega)
  obtain ⟨hm, hv⟩ := hw j hj
  exact ⟨mapped_congr hm he, by rw [u64At_congr fun t ht => he t (by omega)]; exact hv⟩

/-- **The `Vec`'s entries in memory that agrees on its buffer.** -/
theorem elems_congr {d d' : DataMem} {buf : Nat} {es : List (Nat × Nat × Nat × Nat)}
    (he : ElemsAt d buf es)
    (ha : ∀ i < 32 * es.length, d'.get? (BitVec.ofNat 64 buf + BitVec.ofNat 64 i) =
      d.get? (BitVec.ofNat 64 buf + BitVec.ofNat 64 i)) : ElemsAt d' buf es := by
  intro j hj
  have hb : ∀ t < 32, d'.get? (elemAddr buf 32 j + BitVec.ofNat 64 t) =
      d.get? (elemAddr buf 32 j + BitVec.ofNat 64 t) := fun t ht => by
    unfold elemAddr; rw [Repr.addr_add]; exact ha _ (by omega)
  obtain ⟨h0, h8, h16, h24, hle, hlt⟩ := he j hj
  refine ⟨?_, usize_congr h8 fun t ht => hb t (by omega), usize_congr h16 fun t ht => hb t (by omega),
    usize_congr h24 fun t ht => hb t (by omega), hle, hlt⟩
  exact ProverAsm.Bus.X64.UsizeAt.of_eq h0 fun t ht => hb t (by omega)


/-! ## The runtime across writes on the stack -/

section
variable [Kraken.Labels]

/-- `TABLES`' buffers are `Live`. -/
theorem gPowBlocks_live {Live : BitVec 64 × Nat → Prop} {d : DataMem}
    (h : ProverAsm.Statement.Build.X64.GPowTablesMem Live d) {b : HeapBlock}
    (hb : b ∈ ProverAsm.Statement.Build.X64.gPowBlocks d) : Live b := by
  unfold ProverAsm.Statement.Build.X64.GPowTablesMem at h
  unfold ProverAsm.Statement.Build.X64.gPowBlocks at hb
  obtain ⟨-, -, -, hst⟩ := h
  dsimp only at hb
  split at hb
  · rename_i h0
    rcases hst with h3 | ⟨-, hk2⟩
    · have := h3.2; rw [h0] at this; cases this
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      have hj := List.mem_range.mp hj
      obtain ⟨buf, cap, hc, hp, -, -, hlive, -⟩ := hk2 j hj
      rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hlive
  · cases hb

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData}

/-- **The runtime across writes on the call's stack.** -/
theorem RtIn.stack (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb : List HeapBlock}
    {d d' : MachineData} (h : RtIn rt σ0 m0 nb d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet m0 S a) : RtIn rt σ0 m0 nb d' := by
  have h0 := h
  obtain ⟨-, σ, -, htab, -, -, -, hnf⟩ := h0
  refine RtIn.frame h hs hk hdf (fun a ha => ?_) (fun l hl i hi ha => ?_) (fun i hi ha => ?_)
    (fun b hb i hi ha => ?_)
  · have := stack_ok hpre (hR a ha)
    exact ⟨this.2, fun hu => by unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; simp at this⟩
  · exact (pre_rt hpre).2.2.2.2.2 l hl i hi (hR _ ha)
  · exact (tables_safe hpre hi).1.2.2 (hR _ ha)
  · exact live_off_stack hpre hnf (gPowBlocks_live htab.2 hb) hi (hR _ ha)

/-- **The blocks the function holds are off the stack**: memory changed only on the stack agrees on
them. -/
theorem RtIn.agree (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb : List HeapBlock}
    {d d' : MachineData} (h : RtIn rt σ0 m0 nb d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ a, R a → scratchRet m0 S a) :
    AgreeOn nb d.dmem d'.dmem := by
  obtain ⟨-, σ, -, -, -, -, ⟨-, how⟩, hnf⟩ := h
  intro b hb i hi
  exact (hs _ fun ha => live_off_stack hpre hnf (how b hb).2.1 hi (hR _ ha))

omit [Host] in
/-- A byte in a block that does not wrap is at an offset in it. -/
theorem off_of_inRange {b a : BitVec 64} {n : Nat} (hnw : NoWrap b n) (h : InRange b n a) :
    ∃ i < n, a = b + BitVec.ofNat 64 i := by
  have := (inRange_iff hnw).mp h
  refine ⟨a.toNat - b.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The runtime across writes on the stack and in blocks the function holds** that are not
`TABLES`' buffers. -/
theorem RtIn.write (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb : List HeapBlock}
    {d d' : MachineData} (h : RtIn rt σ0 m0 nb d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet m0 S a ∨
      ∃ b ∈ nb, b ∉ ProverAsm.Statement.Build.X64.gPowBlocks d.dmem ∧ InRange b.1 b.2 a) :
    RtIn rt σ0 m0 nb d' := by
  obtain ⟨hdf0, σ, hrt, htab, hkl, hnl, how, hnf⟩ := h
  have hlive : ∀ b ∈ nb, b ∈ σ.live := fun b hb => (how.2 b hb).2.1
  have hR' : ∀ a, R a → ¬σ.own a := fun a hr ho => by
    rcases hR a hr with hst | ⟨b, hb, -, hin⟩
    · have := stack_ok hpre hst
      rcases hrt.2.2 a ho with h | h
      · exact this.2 h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; simp at this
    · obtain ⟨hnw, -⟩ := (hrt.2.1.1.2.2 b (hlive b hb)).2
      obtain ⟨i, hi, rfl⟩ := off_of_inRange (hrt.2.1.1.2.2 b (hlive b hb)).2.1 hin
      exact hrt.2.1.1.1 b (hlive b hb) i hi ho
  have hsame : ∀ i < 56, d'.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi => by
    refine hs _ fun hr => ?_
    have hsafe := (tables_safe hpre hi).1
    rcases hR _ hr with hst | ⟨b, hb, -, hin⟩
    · exact hsafe.2.2 hst
    · obtain ⟨j, hj, he⟩ := off_of_inRange (hrt.2.1.1.2.2 b (hlive b hb)).2.1 hin
      rcases (how.2 b hb).2.2 j hj with h | h
      · exact hsafe.2.1 (he ▸ h)
      · have := hsafe.1; rw [he] at this; rw [Option.isNone_iff_eq_none.mp h] at this
        simp at this
  have hgp : ∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks d.dmem, ∀ i < b.2,
      d'.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
    intro b' hb' i hi
    have hl' := gPowBlocks_live htab.2 hb'
    refine hs _ fun hr => ?_
    rcases hR _ hr with hst | ⟨b, hb, hng, hin⟩
    · exact live_off_stack hpre hnf hl' hi hst
    · have hne : b ≠ b' := fun he => hng (he ▸ hb')
      have hap := ProverAsm.Bus.X64.BTree.apart_of_mem hrt.2.1.1.2.1 (hlive b hb) hl' hne
      exact not_inRange_of_apart (hrt.2.1.1.2.2 b' hl').2.1 (hrt.2.1.1.2.2 b (hlive b hb)).2.1
        (ProverAsm.Bus.X64.BTree.apart_symm hap) hi hin
  refine ⟨hdf.trans hdf0, σ, hrt.frame hs hk hR' fun l hl i hi hr => ?_, ?_, hkl, ?_, how, hnf⟩
  · rcases hR _ hr with hst | ⟨b, hb, -, hin⟩
    · exact (pre_rt hpre).2.2.2.2.2 l hl i hi hst
    · exact hrt.2.1.2.2.1 b (hlive b hb) l hl i hi hin
  · exact gPowTablesAt_frame htab hk hsame hgp
  · intro b hb hb0
    rcases hnl b hb hb0 with h | h
    · exact .inl h
    · exact .inr (by rw [gPowBlocks_frame hsame]; exact h)

end

/-! ## The phases across memory that agrees -/

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- **`BlkG` in memory that agrees on the function's blocks**, the runtime there. -/
theorem blkG_congr {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : BlkG rt r cj ex g d)
    (ha : AgreeOn ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex) d.dmem d'.dmem)
    (hrt : RtIn rt r.σ0 r.m0 ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex) d') :
    BlkG rt r cj ex g d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hw, hs, -⟩ := h
  obtain ⟨hs', heq⟩ := blocks_congr hs (ha.mono fun b hb => by simp [hb])
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, words_congr hw fun i hi => ?_, hs', by rw [heq]; exact hrt⟩
  rw [stackedOf_length] at hi
  exact ha _ (List.mem_cons_self) i (by simp only; omega)

end
end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
