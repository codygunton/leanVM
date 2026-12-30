module

public import ProverX64V3Clmul.Hints.Insert.Mem

/-!
# `Index::insert`'s probe (x86-64)

From `115` (`tC`, `TF`): the tag bit set, the home slot `h` read; if empty, the key stored there
and the return; else the loop (`140`, `pC`, `PF`) reads the next slot until an empty one, stores the
key there and returns. `probe_spec`: the run reaches the return with the key placed (`DoneI`). The
two bounds checks at the start never fail (`stepT`).
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

public section

/-! ## Geometry -/

/-- A key is zero exactly when its word is. -/
theorem key_eq_zero_iff (y : K) : y = 0 ↔ y.lane.toNat = 0 := by
  obtain ⟨l⟩ := y
  constructor
  · intro h; cases h; rfl
  · intro h
    show (⟨l⟩ : K) = ⟨0⟩
    congr 1
    exact UInt64.toNat_inj.mp h

/-- The bytes `[o, o')` of a range from `b` that does not wrap, as a range. -/
theorem inRange_of_bounds {b q : BitVec 64} {o o' : Nat} (hw : b.toNat + o' ≤ 2 ^ 64)
    (h1 : b.toNat + o ≤ q.toNat) (h2 : q.toNat < b.toNat + o') :
    InRange (b + BitVec.ofNat 64 o) (o' - o) q := by
  have ho : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [Runtime.inRange_iff (by rw [ho]; omega), ho]
  omega

/-- A byte of a live block is not the runtime's. -/
theorem not_own_of_live {σc : RtState} {d : DataMem} (hla : LiveApart σc d) {b : BitVec 64}
    {n : Nat} (hb : (b, n) ∈ σc.live) {q : BitVec 64} (hq : InRange b n q) : ¬ σc.own q := by
  have := hla.1 _ hb (q - b).toNat hq
  have e : b + (q - b) = q := by rw [BitVec.add_comm]; exact BitVec.sub_add_cancel q b
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, e] at this

/-- A byte of a live block is no byte of a GOT slot. -/
theorem not_got_of_live [Kraken.Labels] {σc : RtState} {d : DataMem} (hg : GotSlots σc d)
    {b : BitVec 64} {n : Nat} (hb : (b, n) ∈ σc.live) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : ¬ InRange b n (gotAddr l + BitVec.ofNat 64 i) :=
  hg.2.1 _ hb l hl i hi

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ : RtState} {m0 : MachineData}
  {old : List Region} {Q : RtState → Prop} {hc : IndexHdr} {tc : Index} {g : Nat → BitVec 64}
  {d : MachineData}

/-- The `Index` and the table's blocks: not wrapping, pairwise apart, as numbers. -/
theorem Ctx.geo (h : Ctx rt S σ m0 old Q hc tc g d) :
    (aOf m0).toNat + 56 ≤ 2 ^ 64 ∧ hc.slots.toNat + 16 * tc.slots.size ≤ 2 ^ 64 ∧
      hc.tags.toNat + tc.slots.size ≤ 2 ^ 64 ∧
      ((aOf m0).toNat + 56 ≤ hc.slots.toNat ∨ hc.slots.toNat + 16 * tc.slots.size ≤ (aOf m0).toNat) ∧
      ((aOf m0).toNat + 56 ≤ hc.tags.toNat ∨ hc.tags.toNat + tc.slots.size ≤ (aOf m0).toNat) ∧
      (hc.slots.toNat + 16 * tc.slots.size ≤ hc.tags.toNat ∨
        hc.tags.toNat + tc.slots.size ≤ hc.slots.toNat) := by
  obtain ⟨hnw, hpw⟩ := h.apart
  simp only [IndexHdr.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
  have h1 := hnw _ (by simp [IndexHdr.blocks] : ((aOf m0), indexBytes) ∈ _)
  have h2 := hnw _ (by simp [IndexHdr.blocks] : (hc.slots, 16 * tc.slots.size) ∈
    stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) :: hc.blocks tc.slots.size)
  have h3 := hnw _ (by simp [IndexHdr.blocks] : (hc.tags, tc.slots.size) ∈
    stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) :: hc.blocks tc.slots.size)
  exact ⟨h1, h2, h3, hpw.2.1.1, hpw.2.1.2, hpw.2.2.1⟩

/-- The `Index` and the table's blocks lie below the function's stack (callees' and frame) or above
its return address. -/
theorem Ctx.stack (h : Ctx rt S σ m0 old Q hc tc g d) :
    (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧
      ((aOf m0).toNat + 56 ≤ (rspOf m0).toNat - (S + insertFrame) ∨
        (rspOf m0).toNat + 8 ≤ (aOf m0).toNat) ∧
      (hc.slots.toNat + 16 * tc.slots.size ≤ (rspOf m0).toNat - (S + insertFrame) ∨
        (rspOf m0).toNat + 8 ≤ hc.slots.toNat) ∧
      (hc.tags.toNat + tc.slots.size ≤ (rspOf m0).toNat - (S + insertFrame) ∨
        (rspOf m0).toNat + 8 ≤ hc.tags.toNat) := by
  obtain ⟨hnw, hpw⟩ := h.apart
  have hs := h.stk
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le hs
  have h0 := hnw _ (List.mem_cons_self ..)
  simp only [IndexHdr.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hpw
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hpw
  unfold stackRegion NoWrap at h0
  unfold stackRegion Apart at h1 h2 h3
  simp only [hst] at h0 h1 h2 h3
  have hIF : insertFrame = 80 := rfl
  have hIB : indexBytes = 56 := rfl
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The frame's base, `80` below the entry's RSP. -/
theorem Ctx.frame (h : Ctx rt S σ m0 old Q hc tc g d) {f : BitVec 64}
    (hf : f + BitVec.ofNat 64 insertFrame = rspOf m0) : f.toNat = (rspOf m0).toNat - 80 := by
  have hs := h.stk
  have : f = rspOf m0 - BitVec.ofNat 64 insertFrame := by rw [← hf, BitVec.add_sub_cancel]
  rw [this]
  have hIF : insertFrame = 80 := rfl
  exact toNat_sub_of_le (by omega)

/-- `Ctx` at the next cut: the same table, the ghosts of the slot count and `k` kept. -/
theorem Ctx.next (h : Ctx rt S σ m0 old Q hc tc g d) {g' : Nat → BitVec 64} {d' : MachineData}
    (h21 : g' 21 = g 21) (h22 : g' 22 = g 22) (hdf : d'.df = false)
    (hrun : RtI rt S σ m0 old Q (hc.blocks tc.slots.size) d') : Ctx rt S σ m0 old Q hc tc g' d' :=
  { h with df := hdf, n := h21 ▸ h.n, k := h22 ▸ h.k, run := hrun }

/-- The slot count, at most `2 ^ 60`. -/
theorem Ctx.n_le (h : Ctx rt S σ m0 old Q hc tc g d) : tc.slots.size ≤ 2 ^ 60 := by
  have := h.geo.2.1
  have : (2 : Nat) ^ 64 = 16 * 2 ^ 60 := by norm_num
  omega

/-- The key's home slot is a slot. -/
theorem Ctx.home_lt (h : Ctx rt S σ m0 old Q hc tc g d) : hhOf tc m0 < tc.slots.size :=
  home_fst_lt h.wf.pow _

/-! ## The probe's end -/

/-- **The runtime after the function's own writes** in the `Index` and the table's blocks. -/
theorem Ctx.run_step (hctx : Ctx rt S σ m0 old Q hc tc g d) (hgot : GotApart (aOf m0) indexBytes)
    {d' : MachineData} (hk : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → InRange (aOf m0) indexBytes q ∨ InRegions (hc.blocks tc.slots.size) q)
    (hh : HoleKept d d') : RtI rt S σ m0 old Q (hc.blocks tc.slots.size) d' := by
  obtain ⟨σc, hQ, hF, hbl, hno, hma, hhk⟩ := hctx.run
  have hla : LiveApart σc d.dmem := hF.2.2.1
  have hgs : GotSlots σc d.dmem := hF.2.2.2.2.2.1
  -- A byte of the blocks: the runtime's at the entry, unmapped or old; not the runtime's now.
  have hblk : ∀ q, InRegions (hc.blocks tc.slots.size) q →
      (σ.own q ∨ WrI S m0 q ∨ GI m0 old q ∨ (m0.dmem.get? q).isNone) ∧ ¬ σc.own q ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
    intro q hq
    obtain ⟨b, hb, hqb⟩ := hq
    have hl := (hbl b hb).1
    refine ⟨?_, not_own_of_live hla hl hqb, fun l hl' i hi he ↦
      not_got_of_live hgs hl hl' hi (he ▸ hqb)⟩
    rcases hctx.src q ⟨b, hb, hqb⟩ with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl (.inr h)))
  have hF' : Frame rt σ σc (WrI S m0) (GI m0 old) m0 d' := by
    refine Frame.step hF hk hso (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
    · rcases hX q hq with hq | hq
      · exact ⟨.inr (.inr (.inl (.inl hq))), hno q ⟨_, List.mem_singleton_self _, hq⟩⟩
      · exact ⟨(hblk q hq).1, (hblk q hq).2.1⟩
    · rcases hX _ hq with hq | hq
      · exact hgot l hl i hi hq
      · exact (hblk _ hq).2.2 l hl i hi rfl
  exact ⟨σc, hQ, hF', fun b hb ↦ ⟨(hbl b hb).1, fun i hi ↦ hk _ ((hbl b hb).2.1 i hi),
    (hbl b hb).2.2⟩, hno, hma.of_kept hk, hhk.trans hh⟩

/-- **The store and the return**: from a state `d` of the probe (`Ctx`, the table `t0` in memory,
`tc` or `tc` with the tag bit), memory changed only at the length, at the slot `p` the probe found
(12 bytes) and at the home slot's tag byte, which hold the length plus one, the entry and the tag
with the bit, at the return: `DoneI`. -/
theorem done_store (hctx : Ctx rt S σ m0 old Q hc tc g d) (hgot : GotApart (aOf m0) indexBytes)
    {t0 : Index} (hd : IndexAt d.dmem (aOf m0) hc t0) (hs0 : t0.slots = tc.slots)
    (htag0 : ∀ i, i ≠ hhOf tc m0 → t0.tags[i]? = tc.tags[i]?) {p : Nat}
    (hp : p = Index.vacant tc.slots tc.slots.size (hhOf tc m0)) (hpn : p < tc.slots.size)
    {st' : MachineState} (hk : Kept d.dmem st'.data.dmem)
    (hso : SameOutside d.dmem st'.data.dmem fun q ↦ InRange (aOf m0 + 48#64) 8 q ∨
      InRange (hc.slots + BitVec.ofNat 64 (16 * p)) 12 q ∨
      q = hc.tags + BitVec.ofNat 64 (hhOf tc m0))
    (hlen : WordAt st'.data.dmem (aOf m0 + 48#64) 8 (tc.len + 1))
    (hslot : SlotAt st'.data.dmem (hc.slots + BitVec.ofNat 64 (16 * p)) (xOf m0, kOf m0))
    (htag : st'.data.dmem.get? (hc.tags + BitVec.ofNat 64 (hhOf tc m0)) =
      some ((tagged tc (xOf m0)).tags[hhOf tc m0]!))
    (hexit : st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ SavedRel (RelI σ old) m0 st'.data ∧
      st'.data.df = false) (hh : HoleKept d st'.data) :
    DoneI rt S σ m0 old Q hc tc st' := by
  obtain ⟨hA, hS, hT, hAS, hAT, hST⟩ := hctx.geo
  have hhn : hhOf tc m0 < tc.slots.size := hctx.home_lt
  have hts : tc.tags.size = tc.slots.size := hctx.wf.tags
  have hidx : IndexAt st'.data.dmem (aOf m0) hc (tc.place (xOf m0) (kOf m0)) :=
    IndexAt.store hd hs0 htag0 hts hp hpn hhn hA hS hT hAS hAT hST
      (fun q h1 h2 h3 ↦ hso q fun h ↦ h.elim h1 fun h ↦ h.elim h2 h3) hlen hslot htag
  refine ⟨hexit.1, hexit.2.1, hexit.2.2.1, hexit.2.2.2, hidx,
    hctx.run_step hgot hk hso (fun q hq ↦ ?_) hh⟩
  rcases hq with hq | hq | hq
  · exact .inl (inRange_sub (o := 48) (N := 8) (by decide) hq)
  · refine .inr ⟨_, List.mem_cons_self .., ?_⟩
    rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)] at hq
    show InRange hc.slots (16 * tc.slots.size) q
    rw [Runtime.inRange_iff (by omega)]
    omega
  · refine .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    show InRange hc.tags tc.slots.size q
    rw [hq, Runtime.inRange_iff (by omega), toNat_off (by omega)]
    omega

/-! ## Reading the `Index` -/

/-- A load of a word the memory holds. -/
theorem load_of_wordAt {env : Env} {r off n v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) :
    env.load r off n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2]

/-- The `Index`'s header words, read from region `1` at the `Index`. -/
theorem idx_loads {env : Env} {t : Index} (hb : env.base 1 = aOf m0)
    (h : IndexAt env.mem0 (aOf m0) hc t) :
    env.load 1 8 8 = hc.slots ∧ env.load 1 16 8 = BitVec.ofNat 64 t.slots.size ∧
      env.load 1 32 8 = hc.tags ∧ env.load 1 40 8 = BitVec.ofNat 64 t.slots.size ∧
      env.load 1 48 8 = BitVec.ofNat 64 t.len := by
  obtain ⟨⟨-, h8, h16, -⟩, ⟨-, h32, h40, -⟩, h48, -⟩ := h
  have e : ∀ o o' : Nat, aOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 o' =
      aOf m0 + BitVec.ofNat 64 (o + o') := fun o o' ↦ addr_add _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [load_of_wordAt (by rw [hb]; exact h8), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact load_of_wordAt (by rw [hb]; exact h16)
  · rw [load_of_wordAt (by rw [hb, ← e 24 8]; exact h32), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact load_of_wordAt (by rw [hb, ← e 24 16]; exact h40)
  · exact load_of_wordAt (by rw [hb]; exact h48)

omit [Host] in
/-- A byte as a one-byte word. -/
theorem wordAt_one {d : DataMem} {a : BitVec 64} {b : UInt8} (h : d.get? a = some b) :
    WordAt d a 1 b.toNat := by
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [show i = 0 by omega, h0, h]; rfl
  · simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      h0, h, Option.getD_some, pow_zero, Nat.mul_one, Nat.add_zero]

omit [Host] in
/-- The tag byte with the key's bit, as `tagged` has it. -/
theorem tagged_get (t : Index) (x : K) {i : Nat} (hi : i < t.tags.size)
    (hx : i = (home t.slots.size x).1) :
    (tagged t x).tags[i]! = t.tags[i] ||| (home t.slots.size x).2 := by
  rw [tagged_tags, getElem!_of_getElem? (Array.getElem?_eq_getElem (by simpa using hi)),
    Array.getElem_modify, ite_eq_left hx.symm]

omit [Host] in
/-- The tags of `tagged` off the home slot. -/
theorem tagged_get? (t : Index) (x : K) {i : Nat} (hi : i ≠ (home t.slots.size x).1) :
    (tagged t x).tags[i]? = t.tags[i]? := by
  rw [tagged_tags, Array.getElem?_modify, ite_eq_right (Ne.symm hi)]

omit [Host] in
/-- **The next slot of the probe**, as the code computes it: `(i + 1) & (n - 1)`. -/
theorem next_eval {h j n : Nat} (hn : ∃ e, 0 < e ∧ n = 2 ^ e) (hn64 : n ≤ 2 ^ 60) :
    (BitVec.ofNat 64 ((h + j) % n) + BitVec.ofNat 64 1) &&&
      (BitVec.ofNat 64 n + BitVec.ofNat 64 18446744073709551615) =
      BitVec.ofNat 64 ((h + (j + 1)) % n) := by
  rw [← Index.next_slot_eq hn h j]
  have hn2 : 2 ≤ n := by
    obtain ⟨e, he, rfl⟩ := hn
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have hx : (h + j) % n < n := Nat.mod_lt _ (by omega)
  have hand : ((h + j) % n + 1) &&& (n - 1) ≤ n - 1 := Nat.and_le_right
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e1 : ((h + j) % n % 2 ^ 64 + 1 % 2 ^ 64) % 2 ^ 64 = (h + j) % n + 1 := by omega
  have e2 : (n % 2 ^ 64 + 18446744073709551615 % 2 ^ 64) % 2 ^ 64 = n - 1 := by omega
  rw [e1, e2]
  exact (Nat.mod_eq_of_lt (by omega)).symm

omit [Host] in
/-- `16 i` as the code computes it, `i << 4`, for `16 i < 2 ^ 64`. -/
theorem shl4_eq {i : Nat} (h : 16 * i < 2 ^ 64) :
    BitVec.ofNat 64 i <<< (4 : Nat) = BitVec.ofNat 64 (16 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]
  omega

/-! ## The probe's start -/

/-- **What the code reads at `tC`**: the `Index` at region 1, the tag byte (region 2) and the home
slot (region 3) at the home slot `h`, the slot count `n = 2 ^ e`. -/
structure TFacts (E : Env) (m0 : MachineData) (hc : IndexHdr) (tc : Index) : Prop where
  b1 : E.base 1 = aOf m0
  b2 : E.base 2 = hc.tags + BitVec.ofNat 64 (hhOf tc m0)
  b3 : E.base 3 = hc.slots + BitVec.ofNat 64 (16 * hhOf tc m0)
  home : homeS.eval E = BitVec.ofNat 64 (hhOf tc m0)
  n : E.vars 21 = BitVec.ofNat 64 tc.slots.size
  x : E.vars Reg64.rsi.idx = (xOf m0).lane.toBitVec
  slots : E.load 1 8 8 = hc.slots
  tags : E.load 1 32 8 = hc.tags
  tagsLen : E.load 1 40 8 = BitVec.ofNat 64 tc.slots.size
  len : E.load 1 48 8 = BitVec.ofNat 64 tc.len

theorem tFacts {k : Nat} {st : MachineState}
    (hA : AtI k S σ m0 old tC (TF rt S σ m0 old Q hc tc) g st) :
    TFacts (tC.envAt k g st.data) m0 hc tc := by
  obtain ⟨hctx, hidx⟩ := hA.p
  have hb1 : (tC.envAt k g st.data).base 1 = aOf m0 := hA.fixed.regs .rdi
  obtain ⟨l8, -, l32, l40, l48⟩ := idx_loads hb1 hidx
  have hn : (tC.envAt k g st.data).vars 21 = BitVec.ofNat 64 tc.slots.size := hctx.n
  have hx : (tC.envAt k g st.data).vars Reg64.rsi.idx = (xOf m0).lane.toBitVec :=
    hA.fixed.regs .rsi
  have hhome : homeS.eval (tC.envAt k g st.data) = BitVec.ofNat 64 (hhOf tc m0) :=
    homeS_eval hn hx hctx.wf.pow (by have := hctx.n_le; omega)
  have hal2 := hA.m.aliases (.bin .add .W64 (.load 1 32 8) homeS) 2 0 rfl
  have hal3 := hA.m.aliases (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 homeS (.lit 4))) 3 0 rfl
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hhome, l8, l32, BitVec.ofInt_ofNat,
    BitVec.add_zero] at hal2 hal3
  have h16 : 16 * hhOf tc m0 < 2 ^ 64 := by
    have := hctx.home_lt; have := hctx.n_le; omega
  refine ⟨hb1, hal2.symm, ?_, hhome, hn, hx, l8, l32, l40, l48⟩
  rw [← hal3, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, shl4_eq h16]

omit [Host] in
/-- **The first empty slot** from a full home slot `h`, in a table with room: `D` slots on. -/
theorem exists_first_empty {t : Index} (hwf : t.WF) (hroom : 2 * (t.len + 1) ≤ t.slots.size)
    {h : Nat} (hh : h < t.slots.size) :
    ∃ D < t.slots.size, (t.slots[(h + D) % t.slots.size]!).1 = 0 ∧
      ∀ e < D, (t.slots[(h + e) % t.slots.size]!).1 ≠ 0 := by
  classical
  obtain ⟨j, hj, hj0⟩ := hwf.has_empty hroom
  obtain ⟨d0, hd0, hd0j⟩ := Index.offset_of (by omega) h hj
  have hex : ∃ D, (t.slots[(h + D) % t.slots.size]!).1 = 0 := ⟨d0, by rw [hd0j]; exact hj0⟩
  exact ⟨Nat.find hex, Nat.lt_of_le_of_lt (Nat.find_min' hex (by rw [hd0j]; exact hj0)) hd0,
    Nat.find_spec hex, fun e he ↦ Nat.find_min hex he⟩

/-- A byte of the table's blocks is outer memory or was not data memory at the entry. -/
theorem Ctx.blk_out (h : Ctx rt S σ m0 old Q hc tc g d) {q : BitVec 64}
    (hq : InRegions (hc.blocks tc.slots.size) q) : OutI S σ m0 old q ∨ Unm m0 q := by
  rcases h.src q hq with h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr h))

/-- The slot `i`'s 16 bytes lie in the slots' block. -/
theorem Ctx.slot_in (h : Ctx rt S σ m0 old Q hc tc g d) {i : Nat} (hi : i < tc.slots.size) {j : Nat}
    (hj : j < 16) : InRegions (hc.blocks tc.slots.size)
      (hc.slots + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) := by
  have hS := h.geo.2.1
  refine ⟨_, List.mem_cons_self .., ?_⟩
  show InRange hc.slots (16 * tc.slots.size) _
  rw [Runtime.inRange_iff (by omega), toNat_off (by rw [toNat_off (by omega)]; omega),
    toNat_off (by omega)]
  omega

/-- **The probe loop's slot region is new** (`pC`'s region 2, slot `i`): data memory, not wrapping,
apart from the frame and the `Index`, outer memory or not data memory at the entry. -/
theorem pC_fresh (hctx : Ctx rt S σ m0 old Q hc tc g d) {d' : MachineData}
    (hk : Kept d.dmem d'.dmem) {g' : Nat → BitVec 64}
    (h17 : g' 17 + BitVec.ofNat 64 insertFrame = rspOf m0) (h5 : g' Reg64.rdi.idx = aOf m0)
    {i : Nat} (hi : i < tc.slots.size) (h25 : g' 25 = hc.slots + BitVec.ofNat 64 (16 * i)) :
    Fresh2 m0 d' (OutI S σ m0 old) pC g' 2 := by
  obtain ⟨hgA, hgS, -, hAS, -, -⟩ := hctx.geo
  obtain ⟨htop, -, hstS, -⟩ := hctx.stack
  have hf := hctx.frame h17
  have hs := hctx.stk
  have hIF : insertFrame = 80 := rfl
  have hb : hc.slots.toNat + 16 * i + 16 ≤ 2 ^ 64 := by omega
  have hbn : (hc.slots + BitVec.ofNat 64 (16 * i)).toNat = hc.slots.toNat + 16 * i :=
    toNat_off (by omega)
  obtain ⟨σc, -, -, hbl, -, -⟩ := hctx.run
  have hmap : Mapped d.dmem hc.slots (16 * tc.slots.size) := (hbl _ (List.mem_cons_self ..)).2.1
  refine fresh2_new (p := 2) rfl (by decide) (by rw [← h25]; rfl)
    ((hmap.of_kept hk).shift (by omega)) (by unfold NoWrap; omega) (fun r2 b2 n2 hne hr2 _ ↦ ?_)
    fun j hj ↦ ?_
  · unfold Apart
    rw [hbn]
    match r2, hr2 with
    | 0, hr2 =>
      rw [show (pC.regions g')[0]? = some (g' 17, 88) from rfl, Option.some.injEq,
        Prod.mk.injEq] at hr2
      obtain ⟨rfl, rfl⟩ := hr2
      omega
    | 1, hr2 =>
      rw [show (pC.regions g')[1]? = some (g' Reg64.rdi.idx, 56) from rfl, Option.some.injEq,
        Prod.mk.injEq] at hr2
      obtain ⟨rfl, rfl⟩ := hr2
      rw [h5]
      omega
    | 2, _ => exact absurd rfl hne
    | _ + 3, hr2 => cases hr2
  · rcases hctx.blk_out (hctx.slot_in hi hj) with h | h
    · exact .inl h
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- The probe's next slot, as the code computes it from slot `(h + j) % n`. -/
theorem eval_nextOf {E : Env} {X : Sym} {h j : Nat} (hX : X.eval E = BitVec.ofNat 64 ((h + j) % tc.slots.size))
    (h21 : E.vars 21 = BitVec.ofNat 64 tc.slots.size) (hpow : ∃ e, 0 < e ∧ tc.slots.size = 2 ^ e)
    (hle : tc.slots.size ≤ 2 ^ 60) :
    (nextOf X).eval E = BitVec.ofNat 64 ((h + (j + 1)) % tc.slots.size) := by
  show BinOp.apply .and .W64 (BinOp.apply .add .W64 (X.eval E) (BitVec.ofNat 64 1))
    (BinOp.apply .add .W64 (E.vars 21) (BitVec.ofNat 64 18446744073709551615)) = _
  simp only [BinOp.apply, low_W64, ext_W64, hX, h21]
  exact next_eval hpow hle

/-- Slot `i`'s offset, as the code computes it. -/
theorem eval_shl4 {E : Env} {X : Sym} {i : Nat} (hX : X.eval E = BitVec.ofNat 64 i)
    (hi : 16 * i < 2 ^ 64) : (Sym.bin .shl .W64 X (.lit 4)).eval E = BitVec.ofNat 64 (16 * i) := by
  show BinOp.apply .shl .W64 (X.eval E) (BitVec.ofNat 64 4) = _
  simp only [BinOp.apply, low_W64, ext_W64, hX]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, shl4_eq hi]

/-- **The probe loop's aliases** at slot `(h + j) % n`: the next slot's address. -/
theorem pC_alias {g' : Nat → BitVec 64} {k : Nat} {d' : MachineData} {h j : Nat}
    (h28 : g' 28 = hc.slots) (h26 : g' 26 = BitVec.ofNat 64 ((h + j) % tc.slots.size))
    (h21 : g' 21 = BitVec.ofNat 64 tc.slots.size)
    (h25 : g' 25 = hc.slots + BitVec.ofNat 64 (16 * ((h + (j + 1)) % tc.slots.size)))
    (hpow : ∃ e, 0 < e ∧ tc.slots.size = 2 ^ e) (hle : tc.slots.size ≤ 2 ^ 60) :
    ∀ q ∈ pC.aliases, q.1.eval (pC.envAt k g' d') =
      (pC.envAt k g' d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hpos : 0 < tc.slots.size := by obtain ⟨e, -, he⟩ := hpow; rw [he]; exact Nat.two_pow_pos e
  have hx : (h + (j + 1)) % tc.slots.size < tc.slots.size := Nat.mod_lt _ hpos
  have hsh := eval_shl4 (E := pC.envAt k g' d') (X := nextS) (i := (h + (j + 1)) % tc.slots.size)
    (eval_nextOf (X := .var 26) h26 h21 hpow hle) (by omega)
  have hb : (pC.envAt k g' d').base 2 = g' 25 := rfl
  intro q hq
  simp only [pC, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (g' 28) ((Sym.bin .shl .W64 nextS (.lit 4)).eval _) = _
    rw [hsh, hb, h25, h28, BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
  · show BinOp.apply .add .W64 ((Sym.bin .shl .W64 nextS (.lit 4)).eval _) (g' 28) = _
    rw [hsh, hb, h25, h28, BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _

variable {k : Nat}

/-- **The tag byte's store** at `tC`: the byte with the key's bit. -/
theorem tag_store {st st' : MachineState} {S' : SState}
    (hA : AtI k S σ m0 old tC (TF rt S σ m0 old Q hc tc) g st)
    (hm : Match (tC.envAt k g st.data) S' st'.data)
    (hw : ∀ i < 1, findWrite 2 (0 + i) S'.mem = some (tagW.v, i)) :
    st'.data.dmem.get? (hc.tags + BitVec.ofNat 64 (hhOf tc m0)) =
      some ((tagged tc (xOf m0)).tags[hhOf tc m0]!) := by
  obtain ⟨hctx, hidx⟩ := hA.p
  have hF := tFacts hA
  have hhn : hhOf tc m0 < tc.slots.size := hctx.home_lt
  have hht : hhOf tc m0 < tc.tags.size := by rw [hctx.wf.tags]; exact hhn
  have hr2 : (tC.envAt k g st.data).regions[2]? =
      some (hc.tags + BitVec.ofNat 64 (hhOf tc m0), 1) := by rw [← hF.b2]; rfl
  have htag0 : st.data.dmem.get? (hc.tags + BitVec.ofNat 64 (hhOf tc m0)) =
      some (tc.tags[hhOf tc m0]'hht) := by
    have := hidx.2.2.2.2.2 (hhOf tc m0) (by simpa using hht)
    rw [this, Array.getElem_toList]
  have hlt : (tC.envAt k g st.data).load 2 0 1 =
      BitVec.ofNat 64 (tc.tags[hhOf tc m0]'hht).toNat :=
    load_of_wordAt (by rw [hF.b2, BitVec.add_zero]; exact wordAt_one htag0)
  have htw := hm.bytesAt_write (o := 0) (n := 1) hr2 (by decide) (v := tagW.v) hw
  obtain ⟨e, he, hne⟩ := hctx.wf.pow
  have he64 : e < 64 := by
    by_contra hc
    have h1 : 2 ^ 64 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 := hctx.n_le
    rw [hne] at h2
    omega
  have hv := tag_eval (env := tC.envAt k g st.data) (by rw [hF.n, hne]) hF.x he64
    ((tC.envAt k g st.data).load 2 0 1)
  have hb := htw 0 (by simp)
  simp only [List.getElem_map, List.getElem_range, BitVec.add_zero] at hb
  rw [hb]
  congr 1
  show byteOf (BinOp.apply .or .W8 _ (tagS.eval _)) 0 = _
  refine hv.trans ?_
  rw [hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := (tc.tags[hhOf tc m0]'hht).toNat_lt; omega),
    UInt8.ofNat_toNat, tagged_get tc (xOf m0) hht rfl, hne]

/-- **The store's words**: the length plus one at the `Index`'s `48`, the key and the exponent in
slot `p` (region `r`), as a walk's leaf writes them. -/
theorem store_words {E : Env} {S' : SState} {d' : MachineData} (hm : Match E S' d') {r p L : Nat}
    (hr1 : E.regions[1]? = some (aOf m0, 56))
    (hr : E.regions[r]? = some (hc.slots + BitVec.ofNat 64 (16 * p), 16))
    (hwl : ∀ i < 8, findWrite 1 (48 + i) S'.mem = some (lenW.v, i))
    (hwk : ∀ i < 8, findWrite r (0 + i) S'.mem = some (.var Reg64.rsi.idx, i))
    (hwx : ∀ i < 4, findWrite r (8 + i) S'.mem = some (.un .trunc .W32 (.var 22), i))
    (hl : E.load 1 48 8 = BitVec.ofNat 64 L) (hL : L + 1 < 2 ^ 64)
    (hx : E.vars Reg64.rsi.idx = (xOf m0).lane.toBitVec)
    (hk : (E.vars 22).setWidth 32 = (reg m0 .rdx).setWidth 32) :
    WordAt d'.dmem (aOf m0 + 48#64) 8 (L + 1) ∧
      SlotAt d'.dmem (hc.slots + BitVec.ofNat 64 (16 * p)) (xOf m0, kOf m0) := by
  have hlen := wordAt_of_bytes (hm.bytesAt_write (o := 48) (n := 8) hr1 (by decide) hwl)
  have hkw := wordAt_of_bytes (hm.bytesAt_write (o := 0) (n := 8) hr (by decide) hwk)
  have hxw := wordAt_of_bytes (hm.bytesAt_write (o := 8) (n := 4) hr (by decide) hwx)
  have h8 : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
  have hv1 : (lenW.v.eval E).toNat % 256 ^ 8 = L + 1 := by
    show (BinOp.apply .add .W64 (E.load 1 48 8) (BitVec.ofNat 64 1)).toNat % 256 ^ 8 = _
    simp only [BinOp.apply, low_W64, ext_W64, hl]
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, h8, Nat.mod_eq_of_lt hL]
  have hv2 : ((Sym.var Reg64.rsi.idx).eval E).toNat % 256 ^ 8 = (xOf m0).lane.toNat := by
    show (E.vars Reg64.rsi.idx).toNat % 256 ^ 8 = _
    rw [hx, h8, Nat.mod_eq_of_lt (BitVec.isLt _)]
    rfl
  have hv3 : ((Sym.un .trunc .W32 (.var 22)).eval E).toNat % 256 ^ 4 = kOf m0 := by
    show (ext .W32 (low .W32 (E.vars 22))).toNat % 256 ^ 4 = _
    simp only [ext, low, Width.bits]
    have hlt32 := ((reg m0 .rdx).setWidth 32).isLt
    rw [hk, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (a := ((reg m0 .rdx).setWidth 32).toNat) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hv1] at hlen
  rw [hv2, BitVec.add_zero] at hkw
  rw [hv3] at hxw
  exact ⟨hlen, hkw, hxw⟩

omit [Host] in
/-- The `Index`'s slot in memory, from `tagged`. -/
theorem slot_of_tagged {d : DataMem} {a : BitVec 64} {t : Index} {x : K}
    (h : IndexAt d a hc (tagged t x)) {i : Nat} (hi : i < t.slots.size) :
    SlotAt d (hc.slots + BitVec.ofNat 64 (16 * i)) t.slots[i] := by
  have hs : (tagged t x).slots = t.slots := tagged_slots t x
  generalize tagged t x = t' at h hs
  obtain ⟨s', tg', l'⟩ := t'
  simp only at hs
  subst hs
  exact h.2.2.2.1 i hi

omit [Host] in
/-- The `Index`'s tag byte in memory, from `tagged`. -/
theorem tag_of_tagged {d : DataMem} {a : BitVec 64} {t : Index} {x : K}
    (h : IndexAt d a hc (tagged t x)) {i : Nat} (hi : i < t.slots.size) :
    d.get? (hc.tags + BitVec.ofNat 64 i) = some ((tagged t x).tags[i]!) := by
  obtain ⟨-, -, -, -, hts, htb⟩ := h
  rw [tagged_slots] at hts
  rw [htb i (by rw [Array.length_toList, hts]; exact hi), Array.getElem_toList,
    getElem!_of_getElem? (Array.getElem?_eq_getElem (by rw [hts]; exact hi))]

omit [Host] in
/-- A key's word is zero exactly when the key is. -/
theorem key_word_eq_zero (y : K) : BitVec.ofNat 64 y.lane.toNat = BitVec.ofNat 64 0 ↔ y = 0 := by
  rw [key_eq_zero_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)] at this
  · intro h; rw [h]

/-- A byte of the table's blocks is the run's. -/
theorem Ctx.blk_rw (hC : C.OkW) (h : Ctx C.rt S σ m0 old Q hc tc g d) {q : BitVec 64} (hq : InRegions (hc.blocks tc.slots.size) q) :
    C.Rd d.dmem q ∧ C.Wr d.dmem q := by
  obtain ⟨σc, -, hF, hbl, -⟩ := h.run
  obtain ⟨b, hb, hqb⟩ := hq
  exact hC.live_rw hF.2.1 hF.2.2.1 (hbl b hb).1 hqb

/-- The regions of the probe's start are the run's. -/
theorem tC_in (hC : C.OkW) (hac : InsIn C S m0) {st : MachineState}
    (hA : AtI k S σ m0 old tC (TF C.rt S σ m0 old Q hc tc) g st) : tC.In (C.Rd st.data.dmem) (C.Wr st.data.dmem) g := by
  have hctx := hA.p.1
  have hF := tFacts hA
  have hhn := hctx.home_lt
  have h17 : g 17 = rspOf m0 - 80#64 := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h23 : g 23 = hc.tags + BitVec.ofNat 64 (hhOf tc m0) := hF.b2
  have h24 : g 24 = hc.slots + BitVec.ofNat 64 (16 * hhOf tc m0) := hF.b3
  have hdi : g Reg64.rdi.idx = aOf m0 := hF.b1
  intro r b n hb i hi
  suffices h : C.Rd st.data.dmem (b + BitVec.ofNat 64 i) ∧ C.Wr st.data.dmem (b + BitVec.ofNat 64 i) from ⟨h.1, fun _ ↦ h.2⟩
  match r, hb with
  | 0, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [h17]; exact hac.frame hC hctx.stk hctx.stack.1 hi _
  | 1, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [hdi]; exact hac.idx _ (inRange_off0 hi) _
  | 2, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    obtain ⟨-, -, hT, -⟩ := hctx.geo
    rw [h23]
    refine hctx.blk_rw hC ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    obtain rfl : i = 0 := by omega
    rw [show ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b from fun b ↦ BitVec.add_zero b]
    exact inRange_off0 hhn
  | 3, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [h24]; exact hctx.blk_rw hC (hctx.slot_in hhn hi)
  | _ + 4, hb => cases hb

/-- The regions of the probe's loop, at slot `i`, are the run's. -/
theorem pC_in (hC : C.OkW) (hac : InsIn C S m0) (hctx : Ctx C.rt S σ m0 old Q hc tc g d)
    (h17 : g 17 + BitVec.ofNat 64 insertFrame = rspOf m0) (hdi : g Reg64.rdi.idx = aOf m0) {j : Nat} (hj : j < tc.slots.size)
    (h25 : g 25 = hc.slots + BitVec.ofNat 64 (16 * j)) : pC.In (C.Rd d.dmem) (C.Wr d.dmem) g := by
  have h17' : g 17 = rspOf m0 - 80#64 := by rw [← h17, BitVec.add_sub_cancel]
  intro r b n hb i hi
  suffices h : C.Rd d.dmem (b + BitVec.ofNat 64 i) ∧ C.Wr d.dmem (b + BitVec.ofNat 64 i) from ⟨h.1, fun _ ↦ h.2⟩
  match r, hb with
  | 0, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [h17']; exact hac.frame hC hctx.stk hctx.stack.1 hi _
  | 1, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [hdi]; exact hac.idx _ (inRange_off0 hi) _
  | 2, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [h25]; exact hctx.blk_rw hC (hctx.slot_in hj hi)
  | _ + 3, hb => cases hb

/-- **The probe's start**: the return with the key in its home slot, or the loop at its
first slot. -/
theorem stepT (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hgot : GotApart (aOf m0) indexBytes) {st : MachineState}
    (hA : AtI k S σ m0 old tC (TF C.rt S σ m0 old Q hc tc) g st) :
    Eventually C.tr (fun st' ↦ DoneI C.rt S σ m0 old Q hc tc st' ∨
      ∃ g' D, AtI k S σ m0 old pC
        (PF C.rt S σ m0 old Q hc tc 0 D) g' st') st := by
  obtain ⟨hctx, hidx⟩ := hA.p
  have hF := tFacts hA
  obtain ⟨hgA, hgS, hgT, -, hAT, hST⟩ := hctx.geo
  have hhn : hhOf tc m0 < tc.slots.size := hctx.home_lt
  have hnl := hctx.n_le
  have hreg : (tC.envAt k g st.data).regions = [(g 17, 88), (g Reg64.rdi.idx, 56), (g 23, 1),
      (g 24, 16)] := rfl
  have hr1 : (tC.envAt k g st.data).regions[1]? = some (aOf m0, 56) := by
    rw [hreg, ← hF.b1]; rfl
  have hr2 : (tC.envAt k g st.data).regions[2]? =
      some (hc.tags + BitVec.ofNat 64 (hhOf tc m0), 1) := by rw [hreg, ← hF.b2]; rfl
  have hr3 : (tC.envAt k g st.data).regions[3]? =
      some (hc.slots + BitVec.ofNat 64 (16 * hhOf tc m0), 16) := by rw [hreg, ← hF.b3]; rfl
  -- The tag byte's region is the home slot's byte of the tags.
  have htagIn : ∀ q, InLim (tC.envAt k g st.data) [(2, 0, 1)] q →
      q = hc.tags + BitVec.ofNat 64 (hhOf tc m0) := by
    rintro q ⟨pr, hpr, b, sz, hb, hlo, hhi⟩
    rw [List.mem_singleton] at hpr
    subst hpr
    rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact BitVec.eq_of_toNat_eq (by dsimp only at hlo hhi; omega)
  have htagB : InRegions (hc.blocks tc.slots.size) (hc.tags + BitVec.ofNat 64 (hhOf tc m0)) := by
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    show InRange hc.tags tc.slots.size _
    rw [Runtime.inRange_iff (by omega), toNat_off (by omega)]
    omega
  -- The home slot's key, before the walk.
  obtain ⟨hkey, -⟩ := hidx.2.2.2.1 (hhOf tc m0) hhn
  have hlk : (tC.envAt k g st.data).load 3 0 8 =
      BitVec.ofNat 64 (tc.slots[hhOf tc m0]).1.lane.toNat :=
    load_of_wordAt (by rw [hF.b3, BitVec.add_zero]; exact hkey)
  have hh0 : (hhOf tc m0 + 0) % tc.slots.size = hhOf tc m0 := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hhn]
  refine At2.walkE hC.toOk hp hA (tC_in hC hac hA) wT ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hcs, _⟩ ↦ ?_, fun _ ⟨_, hcs, _⟩ ↦ ?_,
      fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · -- The tags' bounds check: the home slot is below the tags' length.
    have h : (SBool.not (.cmp .ult .W64 homeS (.load 1 40 8))).eval (tC.envAt k g st.data) = true :=
      hcs.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hF.home, hF.tagsLen, BitVec.ult,
      BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not, Width.bits] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact absurd hhn h
  · -- The slots' bounds check: there is a slot.
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 21) (.var 21)) (.lit 0)).eval
        (tC.envAt k g st.data) = true := hcs.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      hF.n, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · -- The home slot empty: the key stored there, the return.
    have hc0 : (SBool.cmp .eq .W64 (.load 3 0 8) (.lit 0)).eval (tC.envAt k g st.data) = true :=
      hcs.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlk, beq_iff_eq] at hc0
    have hz : (tc.slots[hhOf tc m0]).1 = 0 := (key_word_eq_zero _).mp hc0
    have hvac : Index.vacant tc.slots tc.slots.size (hhOf tc m0) = hhOf tc m0 := by
      have := Index.vacant_eq hctx.wf.pow hhn (D := 0) (by omega)
        (by rw [hh0, getElem!_of_getElem? (Array.getElem?_eq_getElem hhn)]; exact hz)
        (fun e he ↦ absurd he (Nat.not_lt_zero e))
      rwa [hh0] at this
    obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc ok_wT_ret
    have hww : writesWithin wT.S2 [(1, 48, 56), (3, 0, 12), (2, 0, 1)] = true := by
      unfold writesWithin; rw [wT_S2_mem]; decide
    have hso := hm.sameOutside_within hA.wf hww
    obtain ⟨hlen, hslot⟩ := store_words hm hr1 hr3 (by rw [wT_S2_mem]; decide)
      (by rw [wT_S2_mem]; decide) (by rw [wT_S2_mem]; decide) hF.len
      (by have := hctx.wf.load; omega) hF.x hctx.k
    refine .done _ (.inl (done_store hctx hgot hidx rfl (fun _ _ ↦ rfl) hvac.symm hhn
      (hm.kept_ro hA.wf) (hso.mono fun q ⟨pr, hpr, b, sz, hb, hlo, hhi⟩ ↦ ?_) hlen hslot
      (tag_store hA hm (by rw [wT_S2_mem]; decide)) ⟨h1, h2, h3, hm.df.trans hctx.df⟩
      (holeKept_of_match hA.wf rfl hm)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl <;> dsimp only at hb hlo hhi
    · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl (inRange_of_bounds (o := 48) (o' := 56) hgA hlo hhi)
    · rw [hr3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hst : (hc.slots + BitVec.ofNat 64 (16 * hhOf tc m0)).toNat =
          hc.slots.toNat + 16 * hhOf tc m0 := toNat_off (by omega)
      have := inRange_of_bounds (o := 0) (o' := 12) (by rw [hst]; omega) hlo hhi
      rw [BitVec.add_zero] at this
      exact .inr (.inl this)
    · exact .inr (.inr (htagIn q ⟨_, List.mem_singleton_self _, b, sz, hb, hlo, hhi⟩))
  · -- The home slot full: the loop at its first slot.
    have hc0 : (SBool.cmp .eq .W64 (.load 3 0 8) (.lit 0)).eval (tC.envAt k g st.data) = false :=
      hcs.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlk, beq_eq_false_iff_ne] at hc0
    have hnz : (tc.slots[hhOf tc m0]).1 ≠ 0 := fun hz ↦ hc0 ((key_word_eq_zero _).mpr hz)
    obtain ⟨D, hDn, hD0, hfull⟩ := exists_first_empty hctx.wf hctx.room hhn
    have hD : 0 < D := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0
      rw [hh0, getElem!_of_getElem? (Array.getElem?_eq_getElem hhn)] at hD0
      exact hnz hD0
    have hww : writesWithin wT.S3 [(2, 0, 1)] = true := by
      unfold writesWithin; rw [wT_S3_mem]; decide
    have hso := hm.sameOutside_within hA.wf hww
    have hk := hm.kept_ro hA.wf
    have hag : ∀ q, q ≠ hc.tags + BitVec.ofNat 64 (hhOf tc m0) →
        st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hso q fun h ↦ hq (htagIn q h)
    have hidx' : IndexAt st'.data.dmem (aOf m0) hc (tagged tc (xOf m0)) :=
      IndexAt.tag hidx hhn hgA hgS hgT hAT hST hag (tag_store hA hm (by rw [wT_S3_mem]; decide))
    have hctx' : Ctx C.rt S σ m0 old Q hc tc (gOf σTP (tC.envAt k g st.data)) st'.data :=
      hctx.next rfl rfl (hm.df.trans hctx.df) (hctx.run_step hgot hk
        (X := fun q ↦ q = hc.tags + BitVec.ofNat 64 (hhOf tc m0))
        (fun q hq ↦ hso q fun h ↦ hq (htagIn q h)) (fun q hq ↦ .inr (hq ▸ htagB))
        (holeKept_of_match hA.wf rfl hm))
    have h26 : gOf σTP (tC.envAt k g st.data) 26 =
        BitVec.ofNat 64 ((hhOf tc m0 + 0) % tc.slots.size) := by rw [hh0]; exact hF.home
    have h25 : gOf σTP (tC.envAt k g st.data) 25 =
        hc.slots + BitVec.ofNat 64 (16 * ((hhOf tc m0 + (0 + 1)) % tc.slots.size)) := by
      have hx : (hhOf tc m0 + (0 + 1)) % tc.slots.size < tc.slots.size :=
        Nat.mod_lt _ (by omega)
      show BinOp.apply .add .W64 ((tC.envAt k g st.data).load 1 8 8)
        ((Sym.bin .shl .W64 (nextOf homeS) (.lit 4)).eval _) = _
      rw [eval_shl4 (eval_nextOf (X := homeS) (h := hhOf tc m0) (j := 0)
        (by rw [hh0]; exact hF.home) hF.n hctx.wf.pow hnl) (by omega), hF.slots]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hfr : Fresh2 m0 st'.data (OutI S σ m0 old) pC (gOf σTP (tC.envAt k g st.data)) 2 :=
      pC_fresh hctx hk hA.fixed.base (hA.fixed.regs .rdi) (Nat.mod_lt _ (by omega)) h25
    have hal := pC_alias (k := k) (d' := st'.data) (g' := gOf σTP (tC.envAt k g st.data)) (j := 0) hF.slots h26 hF.n h25 hctx.wf.pow hnl
    have hcov : ∀ a, InLim (tC.envAt k g st.data) (tC.dirty ++ [(2, 0, 1)]) a ∨
        HI S σ m0 old g a → InLim (pC.envAt k (gOf σTP (tC.envAt k g st.data)) st'.data)
          pC.dirty a ∨ HI S σ m0 old (gOf σTP (tC.envAt k g st.data)) a := by
      intro a h
      rcases h with h | h
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wT_P.2 h)
        · exact .inr (hctx.blk_out (htagIn a h ▸ htagB))
      · exact .inr h
    have hP : PF C.rt S σ m0 old Q hc tc 0 D (gOf σTP (tC.envAt k g st.data)) st'.data :=
      ⟨hctx', hidx', h26, hF.slots, hD, hDn, hfull, hD0⟩
    have hm' : Match (tC.envAt k g st.data) wT.S3 st'.data := hm
    have hpc' : st'.pc = Host.addrOf (k + pC.i) := hpc
    have hA' := hA.nextF (k0 := 18) (σ := σTP) (p := 2) (lim := [(2, 0, 1)]) (B := pC)
      (H' := HI S σ m0 old) (P' := PF C.rt S σ m0 old Q hc tc 0 D) hm' hpc' ok_wT_P.1 hfr hal
      (fun q hq ↦ by cases hq) hcov hP
    exact .done _ (.inr ⟨_, D, hA'⟩)

/-- **A step of the probe's loop**, at slot `j < D` past the home slot: the return with the key in
slot `D`, or the loop at slot `j + 1`. -/
theorem stepP (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hgot : GotApart (aOf m0) indexBytes) {j D : Nat}
    {st : MachineState}
    (hA : AtI k S σ m0 old pC (PF C.rt S σ m0 old Q hc tc j D) g st) :
    Eventually C.tr (fun st' ↦ DoneI C.rt S σ m0 old Q hc tc st' ∨
      ∃ g', AtI k S σ m0 old pC
        (PF C.rt S σ m0 old Q hc tc (j + 1) D) g' st') st := by
  obtain ⟨hctx, hidx, h26, h28, hjD, hDn, hfull, hD0⟩ := hA.p
  obtain ⟨hgA, hgS, -, hAS, -, -⟩ := hctx.geo
  have hnl := hctx.n_le
  have hpow := hctx.wf.pow
  have hhn : hhOf tc m0 < tc.slots.size := hctx.home_lt
  set E := pC.envAt k g st.data with hE
  have hb1 : E.base 1 = aOf m0 := hA.fixed.regs .rdi
  obtain ⟨-, -, -, -, l48⟩ := idx_loads hb1 hidx
  rw [tagged_len] at l48
  set i1 := (hhOf tc m0 + (j + 1)) % tc.slots.size with hi1
  have hi1n : i1 < tc.slots.size := Nat.mod_lt _ (by omega)
  have h16 : 16 * i1 < 2 ^ 64 := by omega
  -- Region 2 is slot `i1`.
  have hnext : nextS.eval E = BitVec.ofNat 64 i1 := eval_nextOf (X := .var 26) h26 hctx.n hpow hnl
  have hb2 : E.base 2 = hc.slots + BitVec.ofNat 64 (16 * i1) := by
    have hal := hA.m.aliases (.bin .add .W64 (.var 28) (.bin .shl .W64 nextS (.lit 4))) 2 0 rfl
    have e : (Sym.bin .add .W64 (.var 28) (.bin .shl .W64 nextS (.lit 4))).eval E =
        hc.slots + BitVec.ofNat 64 (16 * i1) := by
      show BinOp.apply .add .W64 (g 28) ((Sym.bin .shl .W64 nextS (.lit 4)).eval E) = _
      rw [eval_shl4 hnext h16, h28]
      simp only [BinOp.apply, low_W64, ext_W64]
    rw [← e, hal, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hreg : E.regions = [(g 17, 88), (g Reg64.rdi.idx, 56), (g 25, 16)] := rfl
  have hr1 : E.regions[1]? = some (aOf m0, 56) := by rw [hreg, ← hb1]; rfl
  have hr2 : E.regions[2]? = some (hc.slots + BitVec.ofNat 64 (16 * i1), 16) := by
    rw [hreg, ← hb2]; rfl
  obtain ⟨hkey, -⟩ := slot_of_tagged hidx hi1n
  have hlk : E.load 2 0 8 = BitVec.ofNat 64 (tc.slots[i1]).1.lane.toNat :=
    load_of_wordAt (by rw [hb2, BitVec.add_zero]; exact hkey)
  have hget : tc.slots[i1]! = tc.slots[i1] := getElem!_of_getElem? (Array.getElem?_eq_getElem hi1n)
  refine At2.walkE hC.toOk hp hA (pC_in hC hac hctx hA.fixed.base (hA.fixed.regs .rdi) hi1n hb2) wP ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · -- Slot `i1` full: the loop at slot `j + 1`.
    have hc0 : (SBool.not (.cmp .eq .W64 (.load 2 0 8) (.lit 0))).eval E = true := hcs.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlk, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hc0
    have hnz : (tc.slots[i1]).1 ≠ 0 := fun hz ↦ hc0 ((key_word_eq_zero _).mpr hz)
    have hj1 : j + 1 < D := by
      rcases Nat.lt_or_ge (j + 1) D with h | h
      · exact h
      · exfalso
        have : j + 1 = D := by omega
        rw [← this, ← hi1, hget] at hD0
        exact hnz hD0
    have hww : writesWithin wP.S0 [] = true := by unfold writesWithin; rw [wP_S0_mem]; rfl
    have hso := hm.sameOutside_within hA.wf hww
    have hk := hm.kept_ro hA.wf
    have hnil : ∀ q, ¬ InLim E [] q := fun q ⟨_, hp, _⟩ ↦ absurd hp List.not_mem_nil
    have hidx' : IndexAt st'.data.dmem (aOf m0) hc (tagged tc (xOf m0)) :=
      IndexAt.of_agree hidx fun q _ ↦ hso q (hnil q)
    have hctx' : Ctx C.rt S σ m0 old Q hc tc (gOf σPP E) st'.data :=
      hctx.next rfl rfl (hm.df.trans hctx.df) (hctx.run_step hgot hk (X := InLim E [])
        (fun q hq ↦ hso q hq) (fun q hq ↦ absurd hq (hnil q)) (holeKept_of_match hA.wf rfl hm))
    have h26' : gOf σPP E 26 = BitVec.ofNat 64 ((hhOf tc m0 + (j + 1)) % tc.slots.size) := hnext
    have h25 : gOf σPP E 25 =
        hc.slots + BitVec.ofNat 64 (16 * ((hhOf tc m0 + (j + 1 + 1)) % tc.slots.size)) := by
      have hx : (hhOf tc m0 + (j + 1 + 1)) % tc.slots.size < tc.slots.size :=
        Nat.mod_lt _ (by omega)
      show BinOp.apply .add .W64 (g 28) ((Sym.bin .shl .W64 (nextOf nextS) (.lit 4)).eval E) = _
      rw [eval_shl4 (eval_nextOf hnext hctx.n hpow hnl) (by omega), h28]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hfr : Fresh2 m0 st'.data (OutI S σ m0 old) pC (gOf σPP E) 2 :=
      pC_fresh hctx hk hA.fixed.base (hA.fixed.regs .rdi) (Nat.mod_lt _ (by omega)) h25
    have hal := pC_alias (k := k) (d' := st'.data) (g' := gOf σPP E) (j := j + 1) h28 h26' hctx.n h25 hpow hnl
    have hcov : ∀ a, InLim E (pC.dirty ++ []) a ∨ HI S σ m0 old g a →
        InLim (pC.envAt k (gOf σPP E) st'.data) pC.dirty a ∨ HI S σ m0 old (gOf σPP E) a := by
      intro a h
      rcases h with h | h
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wP_P.2 h)
        · exact absurd h (hnil a)
      · exact .inr h
    have hP : PF C.rt S σ m0 old Q hc tc (j + 1) D (gOf σPP E) st'.data :=
      ⟨hctx', hidx', h26', h28, hj1, hDn, hfull, hD0⟩
    have hm' : Match E wP.S0 st'.data := hm
    have hpc' : st'.pc = Host.addrOf (k + pC.i) := hpc
    have hA' := hA.nextF (k0 := 18) (σ := σPP) (p := 2) (lim := []) (B := pC)
      (H' := HI S σ m0 old) (P' := PF C.rt S σ m0 old Q hc tc (j + 1) D) hm' hpc' ok_wP_P.1 hfr hal
      (fun q hq ↦ by cases hq) hcov hP
    exact .done _ (.inr ⟨_, hA'⟩)
  · -- Slot `i1` empty: it is slot `D`; the key stored there, the return.
    have hc0 : (SBool.not (.cmp .eq .W64 (.load 2 0 8) (.lit 0))).eval E = false := hcs.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlk, Bool.not_eq_false',
      beq_iff_eq] at hc0
    have hz : (tc.slots[i1]).1 = 0 := (key_word_eq_zero _).mp hc0
    have hjD' : j + 1 = D := by
      rcases Nat.lt_or_ge (j + 1) D with h | h
      · exact absurd (by rw [← hi1, hget]; exact hz) (hfull (j + 1) h)
      · omega
    have hvac : Index.vacant tc.slots tc.slots.size (hhOf tc m0) = i1 := by
      rw [hi1, hjD']; exact Index.vacant_eq hpow hhn hDn hD0 hfull
    obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc ok_wP_ret
    have hww : writesWithin wP.S1 [(1, 48, 56), (2, 0, 12)] = true := by
      unfold writesWithin; rw [wP_S1_mem]; decide
    have hso := hm.sameOutside_within hA.wf hww
    obtain ⟨hlen, hslot⟩ := store_words hm hr1 hr2 (by rw [wP_S1_mem]; decide)
      (by rw [wP_S1_mem]; decide) (by rw [wP_S1_mem]; decide) l48
      (by have := hctx.wf.load; omega) (hA.fixed.regs .rsi) hctx.k
    have hin : ∀ q, InLim E [(1, 48, 56), (2, 0, 12)] q →
        InRange (aOf m0 + 48#64) 8 q ∨ InRange (hc.slots + BitVec.ofNat 64 (16 * i1)) 12 q := by
      rintro q ⟨pr, hpr, b, sz, hb, hlo, hhi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl <;> dsimp only at hb hlo hhi
      · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl (inRange_of_bounds (o := 48) (o' := 56) hgA hlo hhi)
      · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have hst : (hc.slots + BitVec.ofNat 64 (16 * i1)).toNat = hc.slots.toNat + 16 * i1 :=
          toNat_off (by omega)
        have := inRange_of_bounds (o := 0) (o' := 12) (by rw [hst]; omega) hlo hhi
        rw [BitVec.add_zero] at this
        exact .inr this
    -- The tag byte is not written.
    have htag : st'.data.dmem.get? (hc.tags + BitVec.ofNat 64 (hhOf tc m0)) =
        some ((tagged tc (xOf m0)).tags[hhOf tc m0]!) := by
      obtain ⟨-, -, hgT, -, hAT, hST⟩ := hctx.geo
      have ht : (hc.tags + BitVec.ofNat 64 (hhOf tc m0)).toNat = hc.tags.toNat + hhOf tc m0 :=
        toNat_off (by omega)
      refine (hso _ fun h ↦ ?_).trans (tag_of_tagged hidx hhn)
      rcases hin _ h with h | h
      · rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega), ht]
          at h
        omega
      · rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega), ht]
          at h
        omega
    refine .done _ (.inl (done_store hctx hgot hidx (tagged_slots tc (xOf m0))
      (fun i hi ↦ tagged_get? tc (xOf m0) hi) hvac.symm hi1n (hm.kept_ro hA.wf)
      (hso.mono fun q h ↦ (hin q h).elim .inl fun h ↦ .inr (.inl h)) hlen hslot htag
      ⟨h1, h2, h3, hm.df.trans hctx.df⟩ (holeKept_of_match hA.wf rfl hm)))

/-- **The probe's loop** from slot `j < D`: the return with the key placed. -/
theorem loopP (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hgot : GotApart (aOf m0) indexBytes) {D : Nat} :
    ∀ f j g st, D - j = f →
      AtI k S σ m0 old pC (PF C.rt S σ m0 old Q hc tc j D) g st →
      Eventually C.tr (DoneI C.rt S σ m0 old Q hc tc) st
  | 0, j, g, st, hf, hA => absurd hA.p.2.2.2.2.1 (by omega)
  | f + 1, j, g, st, hf, hA =>
    Eventually.bindR (stepP hC hac hp hgot hA) fun _ h ↦
      h.elim (fun h ↦ .done _ h) fun ⟨g', h⟩ ↦ loopP hC hac hp hgot f (j + 1) g' _ (by omega) h

/-- **The probe**: from `115`, the return with the key placed in the table. -/
theorem probe_spec (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hgot : GotApart (aOf m0) indexBytes) {st : MachineState}
    (hA : AtI k S σ m0 old tC (TF C.rt S σ m0 old Q hc tc) g st) :
    Eventually C.tr (DoneI C.rt S σ m0 old Q hc tc) st :=
  Eventually.bindR (stepT hC hac hp hgot hA) fun _ h ↦
    h.elim (fun h ↦ .done _ h) fun ⟨g', _, h⟩ ↦ loopP hC hac hp hgot _ 0 g' _ rfl h

end

end ProverX64V3Clmul.Hints.Insert
