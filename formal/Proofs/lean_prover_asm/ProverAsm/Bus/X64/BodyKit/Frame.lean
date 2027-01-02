module

public import ProverAsm.Bus.X64.BodyKit.Step
public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Bus.X64.ProductsInto.Facts
import ProverAsm.Heavy

/-!
# The frame of a body: a walk from a state of memory, and what stays

Each walk starts from a template made at the present state, and not from the function's entry. Region `0` of a template is the frame: it starts 8 bytes below the body's RSP, where a call writes its return
address, and ends below the pushed registers (`frameSize`). A code offset `o(%rsp)` is `o + 8` in it.

- `depth`: how far the body's RSP is below the entry's. `kept_body`: `BodyKept` at the body's RSP is `KeptAt` there. `gf_nat`: the address of a word of the frame.
- `FrSame L`: the frame's bytes that are in no range of `L` are the same; `FrSame.word` keeps a word that `L` is clear of. `OwnSame`: the bytes of blocks are the same.
- `walk_from`: a walk from a template that the present state matches. `known_word`: what its words ask. `leaf_word`: a word at a leaf. `frame_bound`: an aligned place of the frame.
- `leaf_keep`: `BodyKept`, `FrSame` and the bytes off the stack, from a cut to a leaf of its walk.
- `frSame_rt`, `frSame_disp`, `ownSame_rt`, `ownSame_disp`: the same across a callee.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut

set_option linter.unusedSectionVars false

@[expose] public section

/-- Word `o` of the local area, for the call entered at `m0`. -/
def gf [LocalArea] (m0 : MachineData) (o : Nat) : BitVec 64 := areaAt m0 LocalArea.bytes o

/-- **How far the body's RSP is below the entry's**: six pushes, up to 56 bytes down to a multiple of 64, and LocalArea.bytes bytes. -/
def depth [LocalArea] (m0 : MachineData) : Nat := LocalArea.bytes + 48 + ((rspOf m0).toNat - 48) % 64

/-- The size of the frame's region: the 8 bytes of a callee's return address and the LocalArea.bytes bytes of the local area. -/
abbrev frameSize [LocalArea] : Nat := LocalArea.bytes + 8

/-- The start of the frame's region. -/
def frameBase [LocalArea] (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 (depth m0 + 8)

/-- The `n` bytes at the code offset `o` are in no range of `L`. -/
def clear (L : List (Nat × Nat)) (o : Nat) (n : Nat := 8) : Bool := L.all fun r ↦ Nat.ble (o + n) r.1 || Nat.ble r.2 o

/-- **The bytes of the frame that are in no range of `L` are the same.** -/
def FrSame [LocalArea] (m0 : MachineData) (L : List (Nat × Nat)) (d d' : DataMem) : Prop :=
  ∀ i < LocalArea.bytes, (∀ r ∈ L, i < r.1 ∨ r.2 ≤ i) → d'.get? (gf m0 i) = d.get? (gf m0 i)

/-- The bytes of the blocks `own` are the same. -/
def OwnSame (own : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop := ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q

/-- The ranges of `lim` in region `0`, as code offsets. -/
def frOf (lim : List (Nat × Nat × Nat)) : List (Nat × Nat) := (lim.filter (·.1 == 0)).map fun p ↦ (p.2.1 - 8, p.2.2 - 8)

/-- A byte that no callee of the call writes, if it is not on the callee's stack: none that the runtime could change at the entry, none of the pool's, none of the caller's blocks. -/
def Still [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (rw : List (BitVec 64 × Nat)) (m0 : MachineData) (q : BitVec 64) : Prop :=
  ¬ RtMem σ T sc.lines m0.dmem q ∧ ¬ PoolByte σ T pool wp cell sc m0 q ∧ ¬ InRegions (rw ++ blocks) q

/-- The word `o(%rsp)` of a template. -/
abbrev fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- Whether the leaf's state has the value `v` at offset `o` of region `r`. -/
def hasWord (A : Cut2) (S : SState) (r o : Nat) (v : Sym) : Bool :=
  Nat.ble (o + 8) (sizeAt A.toCut r) && (List.range 8).all fun i ↦ findWrite r (o + i) (S.mem ++ S.known) == some (v, i)

end

public section

/-! ## The frame's bytes -/

section
variable [LocalArea] {m0 : MachineData} {L L' : List (Nat × Nat)} {d d' d'' : DataMem}

/-- `gf` by the offset from the frame's first word. -/
theorem gf_add (m0 : MachineData) (o i : Nat) : gf m0 (o + i) = gf m0 o + BitVec.ofNat 64 i := by
  unfold gf areaAt
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

theorem FrSame.trans (h : FrSame m0 L d d') (h' : FrSame m0 L' d' d'') : FrSame m0 (L ++ L') d d'' := fun i hi hr ↦
  (h' i hi fun r hr' ↦ hr r (List.mem_append_right _ hr')).trans (h i hi fun r hr' ↦ hr r (List.mem_append_left _ hr'))

/-- The ranges `L` lie in those of `L'`. -/
theorem FrSame.mono (h : FrSame m0 L d d') (hl : (L.all fun r ↦ Nat.ble r.2 r.1 || L'.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : FrSame m0 L' d d' := fun i hi hr ↦
  h i hi fun r hr' ↦ by
    have h1 := List.all_eq_true.mp hl r hr'
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h1
    rcases h1 with h1 | ⟨r', hm, h1, h2⟩
    · omega
    · have := hr r' hm
      omega

theorem FrSame.byte (h : FrSame m0 L d d') {o n i : Nat} (hc : clear L o n = true) (ho : o + n ≤ LocalArea.bytes) (hi : i < n) :
    d'.get? (gf m0 o + BitVec.ofNat 64 i) = d.get? (gf m0 o + BitVec.ofNat 64 i) := by
  rw [← gf_add]
  refine h _ (by omega) fun r hr ↦ ?_
  have := List.all_eq_true.mp hc r hr
  simp only [Bool.or_eq_true, Nat.ble_eq] at this
  omega

/-- **A word of the frame** that no range of `L` meets. -/
theorem FrSame.word (h : FrSame m0 L d d') {o n v : Nat} (hc : clear L o n = true) (ho : o + n ≤ LocalArea.bytes) (hw : WordAt d (gf m0 o) n v) : WordAt d' (gf m0 o) n v :=
  hw.of_agree fun _ hi ↦ h.byte hc ho hi

theorem OwnSame.trans {own : List (BitVec 64 × Nat)} (h : OwnSame own d d') (h' : OwnSame own d' d'') : OwnSame own d d'' := fun b hb q hq ↦ (h' b hb q hq).trans (h b hb q hq)

theorem OwnSame.sub {own own' : List (BitVec 64 × Nat)} (h : OwnSame own d d') (hs : ∀ b ∈ own', b ∈ own) : OwnSame own' d d' := fun b hb ↦ h b (hs b hb)

end

/-! ## Walks from a state -/

section
variable [LocalArea] [Host] {k : Nat} {code : List Directive} {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}

/-- **A walk from the template `A`** that the present state matches. -/
theorem walk_from (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hpc : st.pc = Host.addrOf (k + A.i))
    (hwf : (A.envAt k g st.data).WFRo) (hm : Match (A.envAt k g st.data) A.S st.data) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  walk_then hp hw hwf hret hpc hm cont

end

section
variable [LocalArea] [Kraken.Labels] {A : Cut2} {g : Nat → BitVec 64} {d d1 : MachineData} {ret : BitVec 64} {S : SState}

/-- **Regions that are mapped, do not wrap and are pairwise apart** make a template's environment well formed. -/
theorem wf_of (h1 : ∀ r ∈ A.regions g, Mapped d.dmem r.1 r.2 ∧ NoWrap r.1 r.2) (h2 : (A.regions g).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : (A.env g d ret).WFRo where
  noWrap r b n hb := (h1 _ (List.mem_of_getElem? hb)).2
  mapped r b n hb := (h1 _ (List.mem_of_getElem? hb)).1
  disjointOf r r' b b' n n' _ hne hb hb' := by
    have hb : (A.regions g)[r]? = some (b, n) := hb
    have hb' : (A.regions g)[r']? = some (b', n') := hb'
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp hb'
    have hp := List.pairwise_iff_getElem.mp h2
    rcases Nat.lt_trichotomy r r' with hl | hl | hl
    · have := hp r r' l1 l2 hl
      rw [e1, e2] at this
      exact this
    · exact absurd hl hne
    · have := hp r' r l2 l1 hl
      rw [e1, e2] at this
      exact this.symm

/-- What a template's word asks of memory. -/
theorem known_word {a : BitVec 64} {v : BitVec 64} (h : WordAt d.dmem a 8 v.toNat) {i : Nat} (hi : i < 8) : d.dmem.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf v i) := by
  rw [h.byte hi]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

/-- **A word at a leaf**: the value that the leaf's state has there. -/
theorem leaf_word (hm : Match (A.env g d ret) S d1) {r o : Nat} {v : Sym} (h : hasWord A S r o v = true) {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    WordAt d1.dmem (b + BitVec.ofNat 64 o) 8 (v.eval (A.env g d ret)).toNat := by
  simp only [hasWord, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨hs, hw⟩ := h
  rw [sizeAt_of hb] at hs
  refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.withKnownMemory.mem r b n hb (o + i) (by omega)]
  unfold memByte
  rw [hw i hi]
  show some (Sym.byteOf _ i) = _
  unfold Sym.byteOf
  rw [Nat.pow_mul]

end

/-! ## Where the frame is -/

section
variable [LocalArea] {m0 : MachineData}

theorem depth_bounds (h16 : (rspOf m0).toNat % 16 = 8) (h : 48 ≤ (rspOf m0).toNat) : LocalArea.bytes + 56 ≤ depth m0 ∧ depth m0 ≤ LocalArea.bytes + 104 ∧ depth m0 % 16 = 8 := by
  have hA := LocalArea.mult
  unfold depth
  omega

theorem frameBase_gf (h : depth m0 ≤ (rspOf m0).toNat) : gf m0 0 = rspOf m0 - BitVec.ofNat 64 (depth m0) := by
  have hA := LocalArea.mult
  unfold depth at h ⊢
  have h48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by show 48 ≤ _; omega)]
    rfl
  have hlt := (rspOf m0).isLt
  apply BitVec.eq_of_toNat_eq
  unfold gf areaAt
  have ha : ((rspOf m0 - 48#64) &&& BitVec.ofInt 64 (-64)).toNat = ((rspOf m0).toNat - 48) / 64 * 64 := by
    rw [show BitVec.ofInt 64 (-64) = BitVec.ofNat 64 18446744073709551552 by decide, ProverAsm.Bus.X64.ProductsInto.and_neg64, h48]
    omega
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), ha,
    NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end

/-! ## What stays from a cut to a leaf -/

section
variable [LocalArea] [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' : Nat} {q : BitVec 64} {G Gr X : BitVec 64 → Prop} {L : List (Nat × Nat)}

local notation "Kept'" => KeptAt rt S σ T pool wp tb cell sc
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

theorem Home.depth (H : Home') : LocalArea.bytes + 56 ≤ depth m0 ∧ depth m0 ≤ LocalArea.bytes + 104 ∧ depth m0 % 16 = 8 := depth_bounds H.align (by have := H.rsp; have := H.room; omega)

/-- The body's RSP. -/
theorem Home.gf0 (H : Home') : gf m0 0 = rspOf m0 - BitVec.ofNat 64 (BodyKit.depth m0) := frameBase_gf (by have := H.rsp; have := H.room; have := H.depth; omega)

/-- **`BodyKept` at the body's RSP is `KeptAt` at the body's depth.** -/
theorem kept_body (H : Home') : BodyKept rt S σ T pool wp tb cell sc blocks W (gf m0 0) (rbpSlots m0) m0 σ' lines' own m ↔ Kept' (depth m0) blocks W m0 σ' lines' own m := by
  rw [H.gf0]

theorem Home.gf_nat (H : Home') {o : Nat} (ho : o < LocalArea.bytes + 48) : (gf m0 o).toNat = (rspOf m0).toNat - BodyKit.depth m0 + o := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  have h4 : gf m0 o = gf m0 0 + BitVec.ofNat 64 o := by rw [← gf_add, Nat.zero_add]
  rw [h4, H.gf0, toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]

theorem Home.base_nat (H : Home') : (frameBase m0).toNat = (rspOf m0).toNat - (BodyKit.depth m0 + 8) := by
  have h2 := H.room
  have h3 := H.depth
  exact H.sub (by omega)

theorem frameBase_add (o : Nat) : frameBase m0 + BitVec.ofNat 64 (o + 8) = rspOf m0 - BitVec.ofNat 64 (depth m0) + BitVec.ofNat 64 o := by
  unfold frameBase
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (depth m0) = x
  generalize BitVec.ofNat 64 o = y
  generalize rspOf m0 = z
  generalize BitVec.ofNat 64 8 = w
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_nf
  simp [← BitVec.sub_eq_add_neg]

/-- The code offset `o` in the frame's region. -/
theorem Home.slot (H : Home') (o : Nat) : frameBase m0 + BitVec.ofNat 64 (o + 8) = gf m0 o := by
  rw [frameBase_add, ← H.gf0, ← gf_add, Nat.zero_add]

/-- **An aligned place of the frame**, for an aligned move of a vector. -/
theorem frame_bound (H : Home') {env : Env} {n : Nat} (h0 : env.regions[0]? = some (frameBase m0, n)) {o k : Nat} (hk : k ∈ [16, 32, 64]) (ho : o % k = 0) (hof : o < LocalArea.bytes) :
    ((alignFactAt 0 (o + 8) k).1.eval env).toNat < (alignFactAt 0 (o + 8) k).2 := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  have hb : (env.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int)).toNat = (rspOf m0).toNat - BodyKit.depth m0 + o := by
    rw [Env.base_eq h0, BitVec.ofInt_natCast, H.slot, H.gf_nat (by omega)]
  have hA := LocalArea.mult
  have h64 : ((rspOf m0).toNat - BodyKit.depth m0) % 64 = 0 := by unfold BodyKit.depth at h3 ⊢; omega
  have key : ∀ x : BitVec 64, ∀ j : Nat, j < 64 → (x &&& BitVec.ofNat 64 (2 ^ j - 1)).toNat = x.toNat % 2 ^ j := fun x j hj ↦ by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hj)), Nat.and_two_pow_sub_one_eq_mod]
  show ((env.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int)) &&& BitVec.ofNat 64 (k - 1)).toNat < 1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · rw [show (16 : Nat) - 1 = 2 ^ 4 - 1 from rfl, key _ 4 (by decide), hb]; omega
  · rw [show (32 : Nat) - 1 = 2 ^ 5 - 1 from rfl, key _ 5 (by decide), hb]; omega
  · rw [show (64 : Nat) - 1 = 2 ^ 6 - 1 from rfl, key _ 6 (by decide), hb]; omega

/-- The frame is on the call's stack. -/
theorem Home.slot_stk (H : Home') {o : Nat} (ho : o < LocalArea.bytes + 48) : scratchRet m0 S (gf m0 o) := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  have h4 := H.gf_nat ho
  exact H.stkR.mpr (by omega)

/-- The stack is still. -/
theorem Home.still (H : Home') (hq : scratchRet m0 S q) : Still σ T pool wp cell sc blocks rw m0 q := ⟨(H.stk_rt hq).2, fun hp ↦ (H.poolByte hp).1 hq, H.stk_blocks hq⟩

theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.still_rt (h : Kept' f blocks W m0 σ' lines' own m) (hq : Still σ T pool wp cell sc blocks rw m0 q) : ¬ RtMem σ' T lines' m.dmem q := fun hx ↦
  (h.back hx).elim hq.1 fun hx ↦ hq.2.2 (inr_reg hx)

/-- **A still byte across a call into the runtime.** -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.still_keep_rt (h : Kept' f blocks W m0 σ' lines' own m) (hp : RtPostRel rt Sr σ' σ'' G Gr m m') (hq : Still σ T pool wp cell sc blocks rw m0 q)
    (hs : ¬ scratch m Sr q) (hG : ¬ G q) : m'.dmem.get? q = m.dmem.get? q := hp.2.2.2.1 q fun hx ↦ by
  rcases hx with hx | hx | hx | hx
  · exact h.still_rt hq (.inl hx)
  · exact hs hx
  · exact hG hx
  · exact h.still_rt hq (.inr (.inl hx))

/-- **A still byte across a call that dispatches.** -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.still_keep_disp (h : Kept' f blocks W m0 σ' lines' own m) (hq : Still σ T pool wp cell sc blocks rw m0 q) (hs : ¬ scratch m Sr q) :
    ¬ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q := fun hx ↦ by
  rcases h.disp_back hx with hx | hx | hx
  · exact hs hx
  · exact h.still_rt hq hx
  · exact hq.2.1 (h.disp_pool hx)

/-- A word of the frame is above a callee's stack. -/
theorem slot_scratch (H : Home') (h : Kept' (depth m0 + 8) blocks W m0 σ' lines' own m) (hSr : Sr + LocalArea.bytes + 112 ≤ S) {o : Nat} (ho : o < LocalArea.bytes + 48) : ¬ scratch m Sr (gf m0 o) := fun hx ↦ by
  have h1 := H.rsp
  have h3 := H.depth
  have h2 := H.gf_nat ho
  have := (h.callee_stk H (by omega)).mp hx
  omega

/-- **The frame across a call into the runtime**, which was given only the ranges `L` of it. -/
theorem frSame_rt (H : Home') (h : Kept' (depth m0 + 8) blocks W m0 σ' lines' own m) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (hp : RtPostRel rt Sr σ' σ'' G Gr m m')
    (hG : ∀ o < LocalArea.bytes, G (gf m0 o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) : FrSame m0 L m.dmem m'.dmem := fun o ho hr ↦
  h.still_keep_rt hp (H.still (H.slot_stk (by omega))) (slot_scratch H h hSr (by omega)) fun hg ↦ by
    obtain ⟨r, hm, h1, h2⟩ := hG o ho hg
    have := hr r hm
    omega

/-- **The frame across a call that dispatches.** -/
theorem frSame_disp (H : Home') (h : Kept' (depth m0 + 8) blocks W m0 σ' lines' own m) (hSr : Sr + LocalArea.bytes + 112 ≤ S)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ X q)
    (hX : ∀ o < LocalArea.bytes, X (gf m0 o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) : FrSame m0 L m.dmem m'.dmem := fun o ho hr ↦
  hs _ fun hx ↦ hx.elim (h.still_keep_disp (H.still (H.slot_stk (by omega))) (slot_scratch H h hSr (by omega))) fun hg ↦ by
    obtain ⟨r, hm, h1, h2⟩ := hX o ho hg
    have := hr r hm
    omega

theorem ownSame_rt (H : Home') (h : Kept' f blocks W m0 σ' lines' own m) (hf : 48 ≤ f) (hSr : Sr + f ≤ S) (hp : RtPostRel rt Sr σ' σ'' G Gr m m') {bs : List (BitVec 64 × Nat)}
    (hb : ∀ b ∈ bs, b ∈ own) (hG : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ G q) : OwnSame bs m.dmem m'.dmem := fun b hm q hq ↦
  h.own_keep_rt H hf hSr hp (hb b hm) hq (hG b hm q hq)

theorem ownSame_disp (H : Home') (h : Kept' f blocks W m0 σ' lines' own m) (hSr : Sr + f ≤ S)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ X q) {bs : List (BitVec 64 × Nat)}
    (hb : ∀ b ∈ bs, b ∈ own) (hX : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ X q) : OwnSame bs m.dmem m'.dmem := fun b hm q hq ↦
  hs q fun hx ↦ hx.elim (h.own_keep_disp H hSr (hb b hm) hq) (hX b hm q hq)

/-- **From a cut to a leaf of its walk.** Region `0` of the environment is the frame; `lim` has the ranges that the walk writes: in region `0`, and in regions that lie in `rw` or in held blocks. -/
theorem leaf_keep (H : Home') (h : Kept' (depth m0) blocks W m0 σ' lines' own m) {env : Env} (he : env.mem0 = m.dmem) (hd : env.df = m.df) (hwf : env.WFRo)
    (h0 : env.regions[0]? = some (frameBase m0, frameSize)) {Sy : SState} (hm : Match env Sy m') (hsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ frameSize) ∨ (p.1 ≠ 0 ∧ ∀ b n, env.regions[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRegions rw q ∨ InRegions own q)) :
    Kept' f' blocks W m0 σ' lines' own m' ∧ FrSame m0 (frOf lim) m.dmem m'.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, env.regions[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → m'.dmem.get? q = m.dmem.get? q := by
  have h1 := H.rsp
  have h2 := H.base_nat
  have h3 := H.room
  have h4 := H.depth
  have hs := hm.sameOutside_within hwf hw
  rw [he] at hs
  have hk := hm.kept_ro hwf
  rw [he] at hk
  refine ⟨h.walk H (by omega) hsp (hm.df.trans hd) hk hs fun q ⟨p, hp, b, n, hb, h5, h6⟩ ↦ ?_, fun o ho hr ↦ hs _ fun ⟨p, hp, b, n, hb, h5, h6⟩ ↦ ?_, fun q hq hr ↦ hs q fun ⟨p, hp, b, n, hb, h5, h6⟩ ↦ ?_⟩
  · rcases hl p hp with ⟨hp0, h7⟩ | ⟨hp0, h7⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      unfold frameSize at h7
      refine .inl ⟨H.stk.mpr (by omega), fun hx ↦ ?_⟩
      have := (H.pushes (by omega)).mp hx
      omega
    · obtain ⟨h8, h9⟩ := h7 b n hb
      have hn := hwf.noWrap _ b n hb
      exact .inr (h9 q ((inRange_iff hn).mpr (by omega)))
  · have hn := H.gf_nat (o := o) (by omega)
    rcases hl p hp with ⟨hp0, h7⟩ | ⟨hp0, h7⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have := hr (p.2.1 - 8, p.2.2 - 8) (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hp0]⟩, rfl⟩)
      simp only at this
      omega
    · obtain ⟨h8, h9⟩ := h7 b n hb
      have hw' := hwf.noWrap _ b n hb
      have hst := H.still (H.slot_stk (o := o) (by omega))
      rcases h9 (gf m0 o) ((inRange_iff hw').mpr (by omega)) with hx | ⟨b', hb', hx⟩
      · exact hst.2.2 (inl_reg hx)
      · exact (h.own_src hb' hx).elim hst.1 fun hx ↦ hst.2.2 (inr_reg hx)
  · by_cases hp0 : p.1 = 0
    · rcases hl p hp with ⟨-, h7⟩ | ⟨h7, -⟩
      · rw [hp0, h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        unfold frameSize at h7
        exact hq (H.stkR.mpr (by omega))
      · exact h7 hp0
    · exact hr p hp hp0 b n hb ⟨h5, h6⟩

end

end

end ProverAsm.Bus.X64.BodyKit

