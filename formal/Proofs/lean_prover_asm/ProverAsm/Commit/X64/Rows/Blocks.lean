module

public import ProverAsm.Commit.X64.Rows.PlacesFacts

/-!
# `rows`: the heap blocks of the arms that dispatch, and the edges of their cuts

`Blks bs` says that the call's live blocks are `bs`, newest first, and then the caller's. A cut does not name a block as
a region, except the one that it writes. So the blocks can be of any number and size.

- `Blks.leaf`, `Blks.keep`: the blocks after a leaf, and their bytes, off the region that the leaf writes.
- `malloc_held`: one more block.
- `to_edge`: an edge between two cuts with the seven regions `rs1`, and perhaps one more. `fresh_read` and `fresh_new`
  are the eighth region, read or in a new block.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- **The call's live blocks** are `bs`, newest first, then the caller's. -/
def Blks [Host] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bs : List (BitVec 64 × Nat))
    (d : MachineData) : Prop :=
  ∃ σ, RtOk rt σ0 m0 σ d ∧ σ.live = bs ++ σ0.live ∧
    ∀ b ∈ bs, b.1 ≠ 0 ∧ b.1.toNat % 8 = 0 ∧ NewBlk σ0 m0 σ d b.1 b.2

/-- The memory of the blocks `bs` is the same. -/
def SameBlks (bs : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop :=
  ∀ b ∈ bs, ∀ j < b.2, d'.get? (b.1 + BitVec.ofNat 64 j) = d.get? (b.1 + BitVec.ofNat 64 j)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N n : Nat} {σ0 : RtState} {ps : List Nat} {xs : List K}
  {w : BitVec 64} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState} {bs : List (BitVec 64 × Nat)}

/-- Two of the blocks are apart. -/
theorem Blks.apart {d : MachineData} (h : Blks rt σ0 m0 bs d) : bs.Pairwise fun a b => Apart a.1 a.2 b.1 b.2 := by
  obtain ⟨σ, hrt, hl, -⟩ := h
  have := hrt.1.2.1.2.1
  unfold LiveDisjoint at this
  rw [hl, List.pairwise_append] at this
  exact this.1

/-- **A byte of a block was the runtime's or no data memory at the entry.** -/
theorem Blks.new {d : MachineData} (h : Blks rt σ0 m0 bs d) {b : BitVec 64 × Nat} (hb : b ∈ bs) {j : Nat}
    (hj : j < b.2) : σ0.own (b.1 + BitVec.ofNat 64 j) ∨ Unm m0 (b.1 + BitVec.ofNat 64 j) := by
  obtain ⟨σ, -, -, hnb⟩ := h
  exact ((hnb b hb).2.2.2.2 j hj).1

/-- A cut has the seven regions, and perhaps one more, which it reads or which is born. -/
theorem lim_new (hC : Ctx 608 S [] σ0 m0) {M : Nat} (hstd : StdCut 608 M [1] [] σ0 S m0 c g)
    {lim : List (Nat × Nat × Nat)} (hl : WriteOk M [1] c lim = true) {d : MachineData} {a : BitVec 64}
    (h : InLim (c.envAt k g d) lim a) (ha : σ0.own a ∨ Unm m0 a) :
    ∃ r, M ≤ r ∧ ∃ b z, (c.regions g)[r]? = some (b, z) ∧ ∃ i < z, a = b + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hle
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  rcases Nat.lt_or_ge q.1 M with h8 | h8
  · obtain ⟨-, hok⟩ := reg0_ok (k := k) (d := d) hC hstd h8 hb
    rcases ha with h | h
    · exact absurd h (hok i hi).2
    · have := (hok i hi).1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · exact ⟨q.1, h8, b, sz, hb', i, hi, rfl⟩

/-- **The blocks after a leaf**: each region from `M` on is in one of the blocks. -/
theorem Blks.leaf (hC : Ctx 608 S [] σ0 m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hb : Blks rt σ0 m0 bs st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : WriteOk M [1] c lim = true) (hin : ∀ r, M ≤ r → ∀ b z, (c.regions g)[r]? = some (b, z) →
      ∃ x ∈ bs, ∃ o, b = x.1 + BitVec.ofNat 64 o ∧ o + z ≤ x.2) : Blks rt σ0 m0 bs st1.data := by
  obtain ⟨σ, hrt, hlive, hnb⟩ := hb
  refine ⟨σ, rtOk_leaf hC hA hstd hm hw hl hrt fun r hr b z hb => ?_, hlive, fun b hb =>
    ⟨(hnb b hb).1, (hnb b hb).2.1, (hnb b hb).2.2.kept (hm.kept_ro hA.wf)⟩⟩
  obtain ⟨x, hx, o, rfl, hle⟩ := hin r hr b z hb
  have hxl : x ∈ σ.live := by rw [hlive]; exact List.mem_append_left _ hx
  have hlt := (hrt.1.2.1.2.2 x hxl).2.2.2.1
  exact ⟨by omega, gotApart_sub (hrt.1.2.2.2.1 x hxl) (by omega) hle, fun j hj => by
    rw [addr_add]; exact ((hnb x hx).2.2.2.2 (o + j) (by omega)).2⟩

/-- **The blocks' bytes after a leaf** that writes no block. -/
theorem Blks.keep (hC : Ctx 608 S [] σ0 m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hb : Blks rt σ0 m0 bs st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : WriteOk M [1] c lim = true) (hno : ∀ r, M ≤ r → (c.regions g)[r]? = none) :
    SameBlks bs st.data.dmem st1.data.dmem := fun b hx j hj =>
  hm.sameOutside_within hA.wf hw _ fun h => by
    obtain ⟨r, hr, b', z, h', -⟩ := lim_new hC hstd hl h (hb.new hx hj)
    rw [hno r hr] at h'
    cases h'

/-! ## The fixed ghosts and the edges -/

omit [Host] in
/-- The ghosts of the seven regions. -/
structure Fix7 [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) : Prop where
  frame : g 17 = rspOf m0 - BitVec.ofNat 64 608
  res : g 5 = reg m0 .rdi
  tab : g 4 = reg m0 .rsi
  cw : g 3 = reg m0 .rdx
  mal : g 18 = gotAddr "malloc"
  cpy : g 19 = gotAddr "memcpy"
  arg : g 20 = off (rspOf m0) 8

theorem fix7 (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true) :
    Fix7 m0 g := by
  have geq : ∀ {i j z : Nat} {b : BitVec 64}, i < 7 → rs1[i]? = some (j, z) →
      [(rspOf m0 - BitVec.ofNat 64 608, 616), (reg m0 .rdi, 24), (reg m0 .rsi, 48), (reg m0 .rdx, 72),
        (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (off (rspOf m0) 8, 8)][i]? = some (b, z) → g j = b :=
    fun hi h1 h2 => by
      have h := region1_eq hA hc hi
      rw [region1_get hc hi, h1, h2] at h
      exact congrArg Prod.fst (Option.some.inj h)
  exact ⟨geq (i := 0) (by decide) rfl rfl, geq (i := 1) (by decide) rfl rfl, geq (i := 2) (by decide) rfl rfl,
    geq (i := 3) (by decide) rfl rfl, geq (i := 4) (by decide) rfl rfl, geq (i := 5) (by decide) rfl rfl,
    geq (i := 6) (by decide) rfl rfl⟩

omit [Host] in
/-- The ghosts that no edge of the arm sets. -/
def keep7 : List Nat := [3, 4, 5, 9, 17, 18, 19, 20]

omit [Host] in
theorem Fix7.kept [Kraken.Labels] {g g' : Nat → BitVec 64} (h : Fix7 m0 g) (hk : ∀ j ∈ keep7, g' j = g j) :
    Fix7 m0 g' :=
  ⟨(hk 17 (by decide)).trans h.frame, (hk 5 (by decide)).trans h.res, (hk 4 (by decide)).trans h.tab,
    (hk 3 (by decide)).trans h.cw, (hk 18 (by decide)).trans h.mal, (hk 19 (by decide)).trans h.cpy,
    (hk 20 (by decide)).trans h.arg⟩

omit [Host] in
/-- The ranges that an edge may have written: the frame, and a born region. -/
def LimB (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  (c.dirty ++ lim).all fun q => q.1 == 0 && decide (q.2.2 ≤ 608) ||
    c.born.contains q.1 && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-- **What a leaf may have changed**, in the target's terms. -/
theorem edge_cov (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    {B : Cut2} {g' : Nat → BitVec 64} {d' : MachineData} (hB : Std1 B = true) (hd : B.dirty = [(0, 0, 608)])
    (h17 : g' 17 = g 17) {lim : List (Nat × Nat × Nat)} (hl : LimB c lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) (c.dirty ++ lim) a ∨ Hp σ0 m0 g a) :
    InLim (B.envAt k g' d') B.dirty a ∨ Hp σ0 m0 g' a ∨ Out 608 [] σ0 S m0 a := by
  rcases h with h | h
  swap
  · exact .inr (.inl h)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rcases hle with ⟨h0, hle⟩ | ⟨h8, hle⟩
  · left
    rw [h0, region1_get hc (by decide)] at hb'
    cases hb'
    refine ⟨(0, 0, 608), by rw [hd]; exact List.mem_cons_self, g' 17, 616, ?_, ?_, ?_⟩
    · show (B.regions g')[0]? = _
      rw [region1_get hB (by decide)]; rfl
    · rw [h17]; dsimp only at h1 ⊢; omega
    · rw [h17]; dsimp only at h2 ⊢; omega
  · right
    rw [sizeAt_of hb'] at hle
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact (hA.born q.1 h8 b sz hb' i hi).elim .inr fun h => .inl (.inr (by unfold Unm; rw [h]; rfl))

omit [Host] in
/-- The first alias of each cut: the stack argument is above the frame. -/
theorem alias_arg [Host] {B : Cut2} {g' : Nat → BitVec 64} {d' : MachineData} (hB : Std1 B = true)
    (hF : Fix7 m0 g') : (Sym.ptr 0 616).eval (B.envAt k g' d') = (B.envAt k g' d').base 6 + BitVec.ofInt 64 0 := by
  have b0 : (B.envAt k g' d').base 0 = g' 17 := Env.base_eq (region1_get hB (by decide))
  have b6 : (B.envAt k g' d').base 6 = g' 20 := Env.base_eq (region1_get hB (by decide))
  show (B.envAt k g' d').base 0 + BitVec.ofInt 64 616 = _
  rw [b0, b6, hF.frame, hF.arg, show BitVec.ofInt 64 616 = BitVec.ofNat 64 608 + BitVec.ofNat 64 8 from rfl,
    ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact (BitVec.add_zero _).symm

/-- **An edge** between two cuts of the arm. -/
theorem to_edge (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {B : Cut2}
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c B 7 Sy lim = true) (ht : LimB c lim = true) (hB : Std1 B = true)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hgk : GhostsKept σs [] keep7 = true)
    {al : List (Sym × Nat × Int)} (hal : B.aliases = (.ptr 0 616, 6, 0) :: al)
    (hal1 : ∀ q ∈ al, q.1.eval (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hfr : Fresh2 m0 st1.data (Out 608 [] σ0 S m0) B (gOf σs (c.envAt k g st.data)) 7)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) := by
  have gk : ∀ j ∈ keep7, gOf σs (c.envAt k g st.data) j = g j := fun j hj => ghostsKept_gOf hgk hj
  refine hA.next_out (B := B) hm hpc hok hfr (fun q hq => ?_) (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => edge_cov hA hc hB hd (gk 17 (by decide)) ht h) hP
  rw [hal] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact alias_arg hB ((fix7 hA hc).kept gk)
  · exact hal1 q hq

omit [Host] in
/-- The eighth region of a cut that has one. -/
theorem region8 {B : Cut2} {gr z : Nat} (hrs : B.rs = rs1 ++ [(gr, z)]) {g' : Nat → BitVec 64} {r : Nat} (hr : 7 ≤ r)
    {b : BitVec 64} {y : Nat} (h : (B.regions g')[r]? = some (b, y)) : r = 7 ∧ b = g' gr ∧ y = z := by
  have hl := regions_lt (B := B.toCut) h
  rw [hrs] at hl
  have hl8 : r < 8 := hl
  obtain rfl : r = 7 := by omega
  rw [Cut.regions_get, hrs] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- **The eighth region, a new one that the code only reads.** -/
theorem fresh_read (hC : Ctx 608 S [] σ0 m0) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {gr z : Nat}
    (hz : 0 < z) (hB : Std1 B = true) (hrs : B.rs = rs1 ++ [(gr, z)]) (hro : B.ro = [2, 3, 4, 5, 6, 7])
    (hbn : B.born = []) (hF : Fix7 m0 g') (hnw : NoWrap (g' gr) z)
    (hmine : ∀ j < z, Mine [] σ0 S m0 (g' gr + BitVec.ofNat 64 j)) (hres : Apart (g' gr) z (reg m0 .rdi) 24)
    (hk : ∀ j < z, d.dmem.get? (g' gr + BitVec.ofNat 64 j) = m0.dmem.get? (g' gr + BitVec.ofNat 64 j)) :
    Fresh2 m0 d (Out 608 [] σ0 S m0) B g' 7 := by
  intro r hr b y hb
  obtain ⟨rfl, rfl, rfl⟩ := region8 hrs hr hb
  refine ⟨fun j hj => by rw [hk j hj]; exact (hmine j hj).1, hnw, fun r2 b2 z2 hne hb2 hrw => ?_,
    fun _ j hj => (hmine j hj).not_out hC, fun h => by rw [hbn] at h; cases h⟩
  have h2 : r2 ∉ [2, 3, 4, 5, 6, 7] := by
    rcases hrw with h | h
    · rw [hro] at h; exact absurd (by decide) h
    · rwa [hro] at h
  rcases Nat.lt_or_ge r2 7 with h7 | h7
  · rw [region1_get hB h7] at hb2
    match r2, h7 with
    | 0, _ =>
      cases hb2
      rw [hF.frame]
      exact apart_of_sep (Q := fun a => ¬scratchRet m0 S a) hz (by decide) (fun j hj => (hmine j hj).2.2.1)
        fun j hj hn => hn (frame_stack hC (frame_in hC (j := j) hj).1 (frame_in hC (j := j) hj).2)
    | 1, _ => cases hb2; rw [hF.res]; exact hres
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp at h2
  · exact absurd (region8 hrs h7 hb2).1 hne

/-- **The eighth region, a part of a new block.** -/
theorem fresh_new (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) {B : Cut2} {g' : Nat → BitVec 64}
    {d : MachineData} {gr z : Nat} (hz : 0 < z) (hB : Std1 B = true) (hrs : B.rs = rs1 ++ [(gr, z)])
    (hbn : B.born = [7]) (hF : Fix7 m0 g') {σ : RtState} (hnb : NewBlk σ0 m0 σ d (g' gr) z) :
    Fresh2 m0 d (Out 608 [] σ0 S m0) B g' 7 := by
  have hC := hW.ctx hS
  have hO : ∀ x ∈ objs ps xs.length w m0, ∀ j < x.2, (m0.dmem.get? (x.1 + BitVec.ofNat 64 j)).isSome ∧
      ¬σ0.own (x.1 + BitVec.ofNat 64 j) := fun x hx j hj => ⟨(hW.mine hS hx hj).1, (hW.mine hS hx hj).2.1⟩
  have hG : ∀ l ∈ runtimeSyms, ∀ j < 8, (m0.dmem.get? (gotAddr l + BitVec.ofNat 64 j)).isSome ∧
      ¬σ0.own (gotAddr l + BitVec.ofNat 64 j) := fun l hl j hj =>
    ⟨(got_mine hW.rtPre hl hj).1, (got_mine hW.rtPre hl hj).2.1⟩
  have hnew := fun j hj => (hnb.2.2 j hj).1
  intro r hr b y hb
  obtain ⟨rfl, rfl, rfl⟩ := region8 hrs hr hb
  refine ⟨hnb.1, hnb.2.1, fun r2 b2 z2 hne hb2 _ => ?_, fun h => absurd (by rw [hbn]; decide) h, fun _ j hj =>
    (hnew j hj).elim (fun h => .inl (.inl h)) fun h => .inr (Option.isNone_iff_eq_none.mp h)⟩
  rcases Nat.lt_or_ge r2 7 with h7 | h7
  · rw [region1_get hB h7] at hb2
    match r2, h7 with
    | 0, _ =>
      cases hb2; rw [hF.frame]
      exact Term.apart_of_new hz hnew (by decide) fun j hj =>
        stack_ok hC (frame_stack hC (frame_in hC (j := j) hj).1 (frame_in hC (j := j) hj).2)
    | 1, _ =>
      cases hb2; rw [hF.res]
      exact Term.apart_of_new hz hnew (by decide) (hO (reg m0 .rdi, 24) (by simp [objs]))
    | 2, _ =>
      cases hb2; rw [hF.tab]
      exact Term.apart_of_new hz hnew (by decide) (hO (reg m0 .rsi, 48) (by simp [objs]))
    | 3, _ =>
      cases hb2; rw [hF.cw]
      exact Term.apart_of_new hz hnew (by decide) (hO (reg m0 .rdx, 72) (by simp [objs]))
    | 4, _ => cases hb2; rw [hF.mal]; exact Term.apart_of_new hz hnew (by decide) (hG _ (by simp [runtimeSyms]))
    | 5, _ => cases hb2; rw [hF.cpy]; exact Term.apart_of_new hz hnew (by decide) (hG _ (by simp [runtimeSyms]))
    | 6, _ =>
      cases hb2; rw [hF.arg]
      exact Term.apart_of_new hz hnew (by decide) fun j hj => ⟨(hW.arg_mine hS hj).1, (hW.arg_mine hS hj).2.1⟩
  · exact absurd (region8 hrs h7 hb2).1 hne

/-! ## One more block -/

/-- **A `malloc` of `z` bytes** from a leaf of a cut that writes no block, to a cut with the seven regions: a null
result, or one more block. The blocks before it keep their bytes. -/
theorem malloc_held (hC : Ctx 608 S [] σ0 m0) (h16 : (rspOf m0).toNat % 16 = 8) (hSr : Sr + 608 ≤ S) (hmal : MallocSpec rt Sr)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hno : ∀ r, M ≤ r → (c.regions g)[r]? = none)
    (hdf : st.data.df = false) (hb : Blks rt σ0 m0 bs st.data)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call "malloc" i)) {B : Cut2} (hi : B.i = i)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) {z : Nat} (hdi : (reg st1.data .rdi).toNat = z) (h8 : 8 ≤ z)
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] c B 7 Sy lim [] [] = true) (hp : B.rs.length ≤ 7)
    (hl : WriteOk M [1] c lim = true) (ht : LimB c lim = true) (hB : Std1 B = true)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hal : B.aliases = [(.ptr 0 616, 6, 0)])
    (hgk : GhostsKept σs [j] keep7 = true) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ (d2 : MachineData) (g' : Nat → BitVec 64), g' = gC σs [(.rax, j)] [] (c.envAt k g st.data) d2 →
      d2.df = false → SameBlks bs st.data.dmem d2.dmem →
      (g' j = 0 ∧ Blks rt σ0 m0 bs d2 ∧ Host.refuses ∨ g' j ≠ 0 ∧ Blks rt σ0 m0 ((g' j, z) :: bs) d2) → P' g' d2) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' g' st2
      (rtRel σ0.own)) st1 := by
  have hw := callOk2_within hok
  have hsame1 := hb.keep hC hA hstd hm hw hl hno
  obtain ⟨σ1, hrt1, hl1, hnb1⟩ := hb.leaf hC hA hstd hm hw hl fun r hr b z h => by rw [hno r hr] at h; cases h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 608 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  refine Eventually.mono (At2.call hA hm hpc (hmal σ1) ⟨callee_rtPre_rt hC hSr hrsp hk0 hrt1, by rw [hdi]; omega,
    .of_sub h16 hrsp (by decide) ((df_leaf hm).trans hdf)⟩ hi hok (P' := P') (H' := Hp σ0 m0)
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone) ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ2, hal2⟩, hdf2⟩
  have hpost := hal2.1
  have gk : ∀ q ∈ keep7, gC σs [(.rax, j)] [] (c.envAt k g st.data) st2.data q = g q := fun q hq =>
    ghostsKept_gC hgk hq
  have hlt : ∀ {r : Nat} {b : BitVec 64} {y : Nat}, (c.regions g)[r]? = some (b, y) → r < M := fun {r b y} h => by
    rcases Nat.lt_or_ge r M with h' | h'
    · exact h'
    · rw [hno r h'] at h; cases h
  have heff : CallEff (c.envAt k g st.data) (Out 608 [] σ0 S m0) m0 B
      (gC σs [(.rax, j)] [] (c.envAt k g st.data) st2.data) 7 [] (fun a => σ1.own a ∨ scratch st1.data Sr a ∨
        False ∨ (st1.data.dmem.get? a).isNone) st1.data st2.data (rtRel σ0.own) :=
    CallEff.of_rt hpost hk0 (fun a h => hrt1.2 a h) (fun _ h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim)
      (fun r b y hr u hu => hk1 _ (hA.wf.mapped r b y hr u hu)) fun r b y hr u hu h => by
        rcases h with h | h | h
        · exact reg0_not_own hC hstd hrt1 (hlt hr) hr hu h
        · exact scratch_miss hC hSr hstd hrsp (fun r h5 b y hr => absurd (hlt hr) (by omega)) hr hu h
        · exact h
  have hrt2 : RtOk rt σ0 m0 σ2 st2.data := RtOk.of_post_rt hk0 hpost hal2.2.2 hrt1
  have hown2 : ∀ a, σ2.own a → σ1.own a ∨ (st1.data.dmem.get? a).isNone := fun a h => by
    rcases hpost.owns a h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  have hnb2 : ∀ b ∈ bs, b.1 ≠ 0 ∧ b.1.toNat % 8 = 0 ∧ NewBlk σ0 m0 σ2 st2.data b.1 b.2 := fun b hb =>
    ⟨(hnb1 b hb).1, (hnb1 b hb).2.1, (hnb1 b hb).2.2.step_rt hpost.keep hown2 fun u hu =>
      ((hnb1 b hb).2.2.2.2 u hu).2⟩
  have hsame2 : SameBlks bs st.data.dmem st2.data.dmem := fun b hb u hu => by
    refine (hpost.frame _ fun h => ?_).trans (hsame1 b hb u hu)
    have hN := (hnb1 b hb).2.2
    rcases h with h | h | h | h
    · exact (hN.2.2 u hu).2 h
    · exact newBlk_not_stack hC hN hu (callee_out hC hSr hrsp h).2.2
    · exact h
    · have := hN.1 u hu
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hj : gC σs [(.rax, j)] [] (c.envAt k g st.data) st2.data j = reg st2.data .rax := by
    simp only [gC, List.find?, beq_self_eq_true]
  refine ⟨heff, (fun c hc => by cases hc), fresh2_none hp, (fun q hq => ?_),
    (by rw [hbd]; exact fun q hq => by cases hq),
    (fun a h => ?_), hP _ _ rfl hdf2 hsame2 ?_⟩
  · rw [hal] at hq
    obtain rfl := List.mem_singleton.mp hq
    exact alias_arg hB ((fix7 hA hc).kept gk)
  · rw [List.append_nil] at h
    exact (edge_cov hA hc hB hd (gk 17 (by decide)) ht h).imp_right (Or.imp_right .inl)
  · rw [hj]
    rcases hal2.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
    · exact .inl ⟨h0, ⟨σ2, hrt2, by rw [hl2.1, hl1], hnb2⟩, hl2.2⟩
    · rw [hdi] at hl2 hH hal8
      refine .inr ⟨h0, σ2, hrt2, by rw [hl2, hl1]; rfl, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨h0, hal8 3 (by decide) (by simpa using h8), newBlk_of_handed_rt hk0 hrt1.2 hH⟩
      · exact hnb2 b hb

end

end

end ProverAsm.Commit.X64.Rows
