module

public import ProverAsm.Whir.X64.Basis.ExtendTable.Cuts
public import ProverAsm.Whir.X64.Basis.ExtendTable.Values
public import ProverAsm.Bus.X64.LayoutTables.Term.Leaf
public import ProverAsm.Bus.X64.LayoutTables.Extend.Entry

/-!
# `extend_table`: memory

`reserve` may take the old block back. So to the function the old block is the runtime's: `σh` is the runtime's memory
at the entry with the old block. A byte of the `Vec`, of the factors and of the read-only data is the function's to read
(`Mine`). `Blk` is the `Vec`'s block along the run: live, with room for the whole table, from `σh`'s memory or unmapped
memory. `Wr` holds the bytes that a leaf writes: the frame, the `Vec` and the block (`Blk.step`, `lim_wr`).
-/

namespace ProverAsm.Whir.X64.Basis.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Contract.Whir ProverAsm.Model.Whir.StackOpen
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Bus.X64.LayoutTables (RtOk NewBlk rsp_sub holeKept_of_match)
open ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- The runtime's memory at the entry with the old block. -/
def σh (σ0 : RtState) (h : VecHdr) : RtState := { σ0 with own := fun a ↦ σ0.own a ∨ Commit.X64.InRegions (h.block 24) a }

/-- **At a cut of `extend_table`.** -/
abbrev AtC [Host] (k S : Nat) (σ0 : RtState) (h : VecHdr) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 128 (Out 128 [] (σh σ0 h) S m0) (Hp (σh σ0 h) m0) c P g st (rtRel (σh σ0 h).own)

/-- **The `Vec`'s block along the run**: the runtime at some `σ` that owns only `σh`'s memory and what was unmapped; the
block `h1`, live in place of the old one, with room for the table and no larger than `capBound`. -/
structure Blk [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (h : VecHdr) (len n : Nat) (m0 : MachineData) (h1 : VecHdr)
    (σ : RtState) (d : MachineData) : Prop where
  rtOk : RtOk rt (σh σ0 h) m0 σ d
  new : NewBlk (σh σ0 h) m0 σ d h1.ptr (24 * h1.cap.toNat)
  room : len + 2 ^ n ≤ h1.cap.toNat
  le : h1.cap.toNat ≤ capBound len (2 ^ n) h.cap.toNat
  ptr0 : h1.ptr ≠ 0
  ptr8 : h1.ptr.toNat % 8 = 0
  perm : σ.live.Perm (h1.block 24 ++ (h.block 24).foldl List.erase σ0.live)
  hole : HoleKept m0 d

/-- The bytes that a leaf writes: the frame, the `Vec`, the block. -/
def Wr (m0 : MachineData) (h1 : VecHdr) (a : BitVec 64) : Prop :=
  ((rspOf m0).toNat - 128 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8) ∨ InRange (reg m0 .rdi) 24 a ∨
    InRange h1.ptr (24 * h1.cap.toNat) a

/-- A leaf's ranges: on the frame, on the `Vec`, or on born regions. -/
def LimW (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 136)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
    (c.born.contains q.1 && decide (q.2.2 ≤ sizeAt c.toCut q.1))

/-- A cut's born regions are in the block. -/
def InB (c : Cut2) (g : Nat → BitVec 64) (h1 : VecHdr) : Prop :=
  ∀ r ∈ c.born, ∀ b n, (c.regions g)[r]? = some (b, n) →
    ∃ o, b = h1.ptr + BitVec.ofNat 64 o ∧ o + n ≤ 24 * h1.cap.toNat

/-- A cut with the four regions that every cut has, and the label regions. -/
def Std (c : Cut2) : Bool := c.rs.take 4 == rs0 && c.labels == labsAt

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {h h1 : VecHdr} {xs : List E} {fs : List Factor}
  {m0 : MachineData}

/-! ## The precondition -/

theorem pre_disj (hp : ExtendTablePre rt S σ0 h xs fs m0) :
    NoWrap (reg m0 .rdi) 24 ∧ NoWrap (reg m0 .rsi) (32 * fs.length) ∧
      Apart (reg m0 .rdi) 24 (reg m0 .rsi) (32 * fs.length) ∧
      Apart (reg m0 .rdi) 24 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      Apart (reg m0 .rsi) (32 * fs.length) (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      ∀ x ∈ h.block 24, NoWrap x.1 x.2 ∧ Apart (reg m0 .rdi) 24 x.1 x.2 ∧
        Apart (reg m0 .rsi) (32 * fs.length) x.1 x.2 ∧ Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  obtain ⟨hnw, hpw⟩ := hp.apart
  simp only [stackRegion, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := hpw
  refine ⟨hnw _ (List.mem_cons_self ..), hnw _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h1, h2, h4,
    fun x hx ↦ ⟨hnw x (by simp [hx]), h3 x hx, h5 x hx, ?_⟩⟩
  have := h6 x hx
  unfold Apart at this ⊢
  exact this.symm

/-- **The old block's bytes**: data memory, none of the runtime's, off the stack. -/
theorem old_ok (hp : ExtendTablePre rt S σ0 h xs fs m0) {a : BitVec 64} (ha : Commit.X64.InRegions (h.block 24) a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a := by
  obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases ha
  obtain ⟨hl, hm, hnw⟩ := hp.live x hx
  exact ⟨hm i hi, hp.rtPre.2.2.1.1 x hl i hi,
    not_scratchRet_of_apart hnw ((pre_disj hp).2.2.2.2.2 x hx).2.2.2 hp.rtPre.1.1 hp.rtPre.1.2.1 hi⟩

/-- **The frame's context**, on `σh`. -/
theorem ctx (hp : ExtendTablePre rt S σ0 h xs fs m0) (hS : 128 ≤ S) : Ctx 128 S [] (σh σ0 h) m0 :=
  ⟨hp.rtPre.1, fun p hs ho ↦ ho.elim (hp.rtPre.2.2.2.1 p hs) fun hx ↦ (old_ok hp hx).2.2 hs,
    hp.rtPre.2.2.2.2.2, hS, fun _ ha ↦ absurd ha not_inRegions_nil⟩

/-- **A byte of the function's own.** -/
theorem mine_of (hp : ExtendTablePre rt S σ0 h xs fs m0) {a : BitVec 64} {n : Nat} (hmap : Mapped m0.dmem a n)
    (hnw : NoWrap a n) (hst : Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (hno : ∀ i < n, ¬σ0.own (a + BitVec.ofNat 64 i)) (hap : ∀ x ∈ h.block 24, Apart a n x.1 x.2) {i : Nat} (hi : i < n) :
    Mine [] (σh σ0 h) S m0 (a + BitVec.ofNat 64 i) := by
  refine ⟨hmap i hi, fun ho ↦ ho.elim (hno i hi) fun hx ↦ ?_,
    not_scratchRet_of_apart hnw hst hp.rtPre.1.1 hp.rtPre.1.2.1 hi, not_inRegions_nil⟩
  obtain ⟨x, hx, j, hj, he⟩ := InRegions.cases hx
  exact ProverAsm.Bus.X64.LayoutTables.Counted.ne_of_apart (hap x hx) hnw (hp.live x hx).2.2 hi hj he

theorem out_mapped (hp : ExtendTablePre rt S σ0 h xs fs m0) : Mapped m0.dmem (reg m0 .rdi) 24 := fun i hi ↦ by
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i) with h1 | ⟨h1, h2⟩ | h1
  · exact hp.raw.1.1 i h1
  · have := hp.raw.2.1 (i - 8) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 + (i - 8) = i by omega] at this
  · have := ProverAsm.Bus.X64.LayoutTables.Counted.usize_mapped hp.len (i - 16) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this

/-- **The `Vec`'s bytes are the function's.** -/
theorem out_mine (hp : ExtendTablePre rt S σ0 h xs fs m0) {i : Nat} (hi : i < 24) :
    Mine [] (σh σ0 h) S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨h1, -, -, h4, -, h6⟩ := pre_disj hp
  exact mine_of hp (out_mapped hp) h1 h4 (fun j hj ↦ hp.own _ ⟨_, List.mem_cons_self .., inRange_lt hj⟩)
    (fun x hx ↦ (h6 x hx).2.1) hi

/-- **The factors' bytes are the function's.** -/
theorem fac_mine (hp : ExtendTablePre rt S σ0 h xs fs m0) {i : Nat} (hi : i < 32 * fs.length) :
    Mine [] (σh σ0 h) S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  obtain ⟨-, h2, -, -, h5, h6⟩ := pre_disj hp
  exact mine_of hp hp.facsMap h2 h5
    (fun j hj ↦ hp.own _ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), inRange_lt hj⟩)
    (fun x hx ↦ (h6 x hx).2.2.1) hi

/-- **The read-only data's bytes are the function's.** -/
theorem tab_mine (hp : ExtendTablePre rt S σ0 h xs fs m0) {t : Label × List UInt8} (ht : t ∈ extendTables) {i : Nat}
    (hi : i < t.2.length) : Mine [] (σh σ0 h) S m0 ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨-, hm, hnw, hap⟩ := hp.tabs t ht
  refine mine_of hp hm hnw hap (fun j hj ↦ hp.tabsOwn _ (List.mem_map_of_mem ht) j hj) (fun x hx ↦ ?_) hi
  have := hp.tabsBlk x hx t ht
  unfold Apart at this ⊢
  exact this.symm

/-! ## The regions that every cut has -/

variable {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem region_get (hc : Std c = true) {i : Nat} (hi : i < 4) :
    (c.regions g)[i]? = (rs0[i]?).map fun p ↦ (g p.1, p.2) := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [Cut.regions_get, ← hc.1, List.getElem?_take_of_lt hi]

/-- The label regions' addresses. -/
abbrev oneAddr : BitVec 64 := (Kraken.Labels.label! f192OneLabel).toBitVec
abbrev tabAddr : BitVec 64 := (Kraken.Labels.label! ".LCPI656_0").toBitVec

/-- **The bases of the regions that every cut has.** -/
theorem base0 (hA : AtC k S σ0 h m0 c P g st) (hc : Std c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 128 ∧ g 5 = reg m0 .rdi ∧ g 18 = oneAddr ∧ g 19 = tabAddr ∧ g 4 = reg m0 .rsi ∧
      g 3 = reg m0 .rdx := by
  have hl : c.labels = labsAt := by simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have hlab : ∀ l j, labsAt.lookup l = some j → (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j hj ↦ hA.m.labels l j (by show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact hj)
  have h2 := hlab f192OneLabel 2 rfl
  have h3 := hlab ".LCPI656_0" 3 rfl
  rw [Env.base_eq (show (c.envAt k g st.data).regions[2]? = some (g 18, 24) from region_get hc (by decide))] at h2
  rw [Env.base_eq (show (c.envAt k g st.data).regions[3]? = some (g 19, 16) from region_get hc (by decide))] at h3
  exact ⟨base17 hA, hA.fixed.regs .rdi, h2, h3, hA.fixed.regs .rsi, hA.fixed.regs .rdx⟩

/-- The ghosts of the bases. -/
def Bases (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 17 = rspOf m0 - BitVec.ofNat 64 128 ∧ g 5 = reg m0 .rdi ∧ g 18 = oneAddr ∧ g 19 = tabAddr

/-- **A `Std` cut is standard.** -/
theorem std_cut (hp : ExtendTablePre rt S σ0 h xs fs m0) (hb : Bases m0 g) (hc : Std c = true) :
    StdCut 128 4 [1] [] (σh σ0 h) S m0 c g := by
  obtain ⟨h17, h5, h18, h19⟩ := hb
  refine ⟨by rw [region_get hc (by decide), ← h17]; rfl, fun i q n hi0 hi hb ↦ ?_, fun i hi q n hb ↦ ?_,
    fun i hi ↦ by simp only [List.mem_singleton] at hi; subst hi; decide⟩
  · rw [region_get hc hi] at hb
    match i, hi0, hi with
    | 1, _, _ => cases hb; rw [h5]; exact ⟨by decide, (pre_disj hp).1, fun j hj ↦ out_mine hp hj⟩
    | 2, _, _ =>
      cases hb
      rw [h18]
      have ht : (f192OneLabel, [1, 0, 0].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈ extendTables :=
        List.mem_cons_self ..
      exact ⟨by decide, (hp.tabs _ ht).2.2.1, fun j hj ↦ tab_mine hp ht hj⟩
    | 3, _, _ =>
      cases hb
      rw [h19]
      have ht : (".LCPI656_0", Statement.Whir.X64.shuffleA) ∈ extendTables :=
        List.mem_cons_of_mem _ (List.mem_singleton_self _)
      exact ⟨by decide, (hp.tabs _ ht).2.2.1, fun j hj ↦ tab_mine hp ht hj⟩
  · simp only [List.mem_singleton] at hi
    subst hi
    rw [region_get hc (by decide)] at hb
    cases hb
    rw [h5]
    exact hp.got

/-! ## The block -/

theorem Blk.cap_pos (hB : Blk rt σ0 h xs.length fs.length m0 h1 σ st.data) : 0 < h1.cap.toNat := by
  have := Nat.two_pow_pos fs.length
  have := hB.room
  omega

theorem Blk.mem (hB : Blk rt σ0 h xs.length fs.length m0 h1 σ st.data) :
    h1.block 24 = [(h1.ptr, 24 * h1.cap.toNat)] := by
  have := hB.cap_pos
  rw [VecHdr.block, ite_eq_right]
  intro h0
  rw [h0] at this
  exact absurd this (by decide)

/-- The numbers of the block. -/
theorem Blk.nums (hp : ExtendTablePre rt S σ0 h xs fs m0) (hB : Blk rt σ0 h xs.length fs.length m0 h1 σ st.data) :
    24 * h1.cap.toNat + 8 ≤ 2 ^ 63 ∧ h1.ptr.toNat + 24 * h1.cap.toNat ≤ 2 ^ 64 := by
  have := hB.le
  have := hp.fits
  exact ⟨by omega, hB.new.2.1⟩

/-- A byte of the block: data memory, `σh`'s or unmapped at the entry, none of the runtime's now. -/
theorem Blk.byte (hB : Blk rt σ0 h xs.length fs.length m0 h1 σ st.data) {a : BitVec 64}
    (ha : InRange h1.ptr (24 * h1.cap.toNat) a) :
    (st.data.dmem.get? a).isSome ∧ ((σh σ0 h).own a ∨ Unm m0 a) ∧ ¬σ.own a := by
  have hnw := hB.new.2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 ha.2
  exact ⟨hB.new.1 i hi, hB.new.2.2 i hi⟩

omit [Host] in
/-- A block's byte is not a byte of the function's own. -/
theorem not_mine_of_new {a : BitVec 64} (hn : (σh σ0 h).own a ∨ Unm m0 a)
    (hm : (m0.dmem.get? a).isSome ∧ ¬(σh σ0 h).own a) : False := by
  rcases hn with hn | hn
  · exact hm.2 hn
  · unfold Unm at hn
    rw [Option.isNone_iff_eq_none.mp hn] at hm
    exact absurd hm.1 (by simp)

/-- **The block across a leaf** that writes `Wr`'s bytes. -/
theorem Blk.step (hp : ExtendTablePre rt S σ0 h xs fs m0) (hC : Ctx 128 S [] (σh σ0 h) m0)
    (hB : Blk rt σ0 h xs.length fs.length m0 h1 σ st.data) {st' : MachineState} (hh : HoleKept st.data st'.data)
    (hk : Kept st.data.dmem st'.data.dmem) {R : BitVec 64 → Prop} (hs : SameOutside st.data.dmem st'.data.dmem R)
    (hR : ∀ a, R a → Wr m0 h1 a) : Blk rt σ0 h xs.length fs.length m0 h1 σ st'.data := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have h64 : (rspOf m0).toNat < 2 ^ 64 := (rspOf m0).isLt
  have hw : ∀ a, Wr m0 h1 a → ¬σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t := by
    rintro a (⟨h2, h3⟩ | ha | ha)
    · exact ⟨frame_not_own hC hB.rtOk h2 h3, fun l hl t ht he ↦ hC.got l hl t ht (he ▸ frame_stack hC h2 h3)⟩
    · have hnw := (pre_disj hp).1
      refine ⟨?_, fun l hl t ht he ↦ hp.got l hl t ht (he ▸ ha)⟩
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at ha
      obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 ha.2
      exact mine_not_own hB.rtOk (out_mine hp hi)
    · refine ⟨(hB.byte ha).2.2, fun l hl t ht he ↦ ?_⟩
      have hl' : (h1.ptr, 24 * h1.cap.toNat) ∈ σ.live :=
        hB.perm.mem_iff.mpr (List.mem_append_left _ (by rw [hB.mem]; exact List.mem_singleton_self _))
      exact hB.rtOk.rtAt.2.2.2.1 _ hl' l hl t ht (he ▸ ha)
  refine ⟨hB.rtOk.frame hs hk (fun a ha ↦ (hw a (hR a ha)).1) fun l hl t ht ha ↦ (hw _ (hR _ ha)).2 l hl t ht rfl,
    ⟨fun i hi ↦ hk _ (hB.new.1 i hi), hB.new.2⟩, hB.room, hB.le, hB.ptr0, hB.ptr8, hB.perm,
    fun p hi hn ↦ hh p hi (hB.hole p hi hn)⟩

/-- **A leaf's writes are `Wr`'s bytes.** -/
theorem lim_wr (hp : ExtendTablePre rt S σ0 h xs fs m0) (hC : Ctx 128 S [] (σh σ0 h) m0)
    (hA : AtC k S σ0 h m0 c P g st) (hc : Std c = true) (hB : Blk rt σ0 h xs.length fs.length m0 h1 σ st.data)
    (hin : InB c g h1) {lim : List (Nat × Nat × Nat)} (hl : LimW c lim = true) {a : BitVec 64}
    (ha : InLim (c.envAt k g st.data) lim a) : Wr m0 h1 a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  obtain ⟨h17, h5, -⟩ := base0 hA hc
  obtain ⟨q, hq, b, sz, hb, h2, h3⟩ := ha
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at hq'
  rcases hq' with (⟨h0, hs⟩ | ⟨h0, hs⟩) | ⟨h0, hs⟩
  · rw [h0, region_get hc (by decide)] at hb'
    cases hb'
    rw [h17, rsp_sub (by omega)] at h2 h3
    exact .inl ⟨by omega, by omega⟩
  · rw [h0, region_get hc (by decide)] at hb'
    cases hb'
    refine .inr (.inl ?_)
    rw [h5] at h2 h3
    have hnw := (pre_disj hp).1
    unfold NoWrap at hnw
    rw [inRange_iff hnw]
    omega
  · rw [sizeAt_of hb'] at hs
    obtain ⟨o, rfl, ho⟩ := hin _ h0 b sz hb'
    refine .inr (.inr ?_)
    have hnw := hB.new.2.1
    unfold NoWrap at hnw
    rw [toNat_add_ofNat _ _ (by omega)] at h2 h3
    rw [inRange_iff hnw]
    omega

/-- **The leaf**: what each edge of the function gives on memory. -/
theorem leaf (hp : ExtendTablePre rt S σ0 h xs fs m0) (hC : Ctx 128 S [] (σh σ0 h) m0)
    (hA : AtC k S σ0 h m0 c P g st) (hc : Std c = true) (hB : Blk rt σ0 h xs.length fs.length m0 h1 σ st.data)
    (hin : InB c g h1) {lim : List (Nat × Nat × Nat)} (hl : LimW c lim = true) {Sy : SState} {st' : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy lim = true) :
    Blk rt σ0 h xs.length fs.length m0 h1 σ st'.data :=
  hB.step hp hC (holeKept_of_match hm hA.wf rfl) (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw)
    fun _ ha ↦ lim_wr hp hC hA hc hB hin hl ha

/-- **What a cut may have changed**, at the next cut: the ranges on the frame and the `Vec` are covered, those on born
regions lie in the heap. -/
theorem cov (hB : Blk rt σ0 h xs.length fs.length m0 h1 σ st.data)
    (hin : InB c g h1) {B : Cut2} {τ : List (Nat × Sym)} {lF lE : List (Nat × Nat × Nat)}
    (hF : (c.dirty ++ lF).all (covered τ [] c B) = true)
    (hE : lE.all (fun q ↦ c.born.contains q.1 && decide (q.2.2 ≤ sizeAt c.toCut q.1)) = true) {st' : MachineState} :
    ∀ a, InLim (c.envAt k g st.data) (c.dirty ++ (lF ++ lE)) a ∨ Hp (σh σ0 h) m0 g a →
      InLim (B.envAt k (gOf τ (c.envAt k g st.data)) st'.data) B.dirty a ∨
        Hp (σh σ0 h) m0 (gOf τ (c.envAt k g st.data)) a := by
  rintro a (ha | ha)
  · rw [← List.append_assoc, inLim_append] at ha
    rcases ha with ha | ⟨q, hq, b, sz, hb, h2, h3⟩
    · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hF ha)
    · have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
      have hq' := List.all_eq_true.mp hE q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hq'
      rw [sizeAt_of hb'] at hq'
      obtain ⟨o, rfl, ho⟩ := hin _ hq'.1 b sz hb'
      have hnw := hB.new.2.1
      unfold NoWrap at hnw
      rw [toNat_add_ofNat _ _ (by omega)] at h2 h3
      exact .inr (hB.byte (by rw [inRange_iff hnw]; omega)).2.1
  · exact .inr ha

/-- **New regions in the block** at a `Std` cut `B` whose regions from 4 on are its born ones. -/
theorem fresh_blk (hp : ExtendTablePre rt S σ0 h xs fs m0) (hC : Ctx 128 S [] (σh σ0 h) m0)
    (hB : Blk rt σ0 h xs.length fs.length m0 h1 σ st.data) {B : Cut2} {g' : Nat → BitVec 64} (hc : Std B = true)
    (hb : Bases m0 g') (hborn : ∀ r, 4 ≤ r → r < B.rs.length → r ∈ B.born) (hin : InB B g' h1)
    (hpos : B.rs.all (fun q ↦ decide (0 < q.2)) = true)
    (hap : ∀ r r2 b n b2 n2, 4 ≤ r → 4 ≤ r2 → r ≠ r2 → (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → Apart b n b2 n2) :
    Fresh2 m0 st.data (Out 128 [] (σh σ0 h) S m0) B g' 4 := by
  intro r hr b n hbn
  have hlt : r < B.rs.length := by
    by_contra hge
    rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hbn
    cases hbn
  have hn : 0 < n := by
    rw [Cut.regions_get, List.getElem?_eq_getElem hlt] at hbn
    have := List.all_eq_true.mp hpos _ (List.getElem_mem hlt)
    cases hbn
    simpa using this
  have hrb := hborn r hr hlt
  obtain ⟨o, rfl, ho⟩ := hin r hrb b n hbn
  have hnw := hB.new.2.1
  have hbyte : ∀ i < n, (st.data.dmem.get? (h1.ptr + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome ∧
      ((σh σ0 h).own (h1.ptr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
        Unm m0 (h1.ptr + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨hB.new.1 _ (by omega), (hB.new.2.2 _ (by omega)).1⟩
  refine ⟨fun i hi ↦ (hbyte i hi).1, NoWrap.shift hnw (by omega) hn, fun r2 b2 n2 hne hb2 _ ↦ ?_,
    fun hnb ↦ absurd hrb hnb, fun _ i hi ↦ ?_⟩
  · rcases Nat.lt_or_ge r2 4 with h4 | h4
    · have hstd := std_cut hp hb hc
      obtain ⟨hn2, h2⟩ := reg0_ok (k := 0) (d := st.data) hC hstd h4 hb2
      exact ProverAsm.Bus.X64.LayoutTables.apart_of_new hn (fun i hi ↦ (hbyte i hi).2) hn2 h2
    · exact hap r r2 _ _ _ _ hr h4 (Ne.symm hne) hbn hb2
  · rcases (hbyte i hi).2 with ho | hu
    · exact .inl (.inl ho)
    · exact .inr (Option.isNone_iff_eq_none.mp hu)

end

end

end ProverAsm.Whir.X64.Basis.ExtendTable
