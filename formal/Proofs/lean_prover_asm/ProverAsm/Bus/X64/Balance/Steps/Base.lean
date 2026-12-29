module

public import ProverAsm.Bus.X64.Balance.Edge
public import ProverAsm.Bus.X64.Balance.Forms.Reg
public import ProverAsm.Bus.X64.Balance.Shapes.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `prove_balance`'s part B: what every cut carries

Every cut `A` of part B (1584 to 3466) carries `BaseB A Q`: the direction flag clear, the stack arguments' ghosts
the start's (`ArgsG`), and, for a runtime state `σ` and the blocks `L` the function allocated that the cut's regions
lie in, the state's facts (`StateB`: the runtime at `σ`, the entry's data memory kept, the blocks `L`, the inputs as
at the entry, the live blocks since the entry), the cut's regions `RegOk` (region 0 the frame, 1 to 6 the entry's bytes,
from 7 on within blocks of `L`, `entryB`) and its own facts `Q`.

`edge_step`: a leaf that `leafOk A (.edge B 7)` checks is at `B` with `BaseB B Q'`, given, on the state after the
leaf with the same `σ` and `L`: `B`'s regions from 7 within blocks of `L` and apart unless both are read-only, its
aliases, its bounds and `Q'`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-- The entry regions of part B's cuts: the result and the GOT slots. -/
def entryB : List Nat := [1, 2, 3, 4, 5, 6]

/-- A leaf's `limB` writes are `LimOk` with the entry regions `entryB`. -/
theorem limOk_of {A : Cut2} {lim : List (Nat × Nat × Nat)} (h : limB A lim = true) : LimOk A entryB lim = true := h

/-- A ghost below 31 that `σ` keeps. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} (h : keepsLow σ = true) (env : Env) {j : Nat} (hj : j < 31) :
    gOf σ env j = env.vars j := by
  have hj' := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [beq_iff_eq] at hj'
  show (sv σ j).eval env = _
  rw [hj']
  rfl

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **The live blocks since the entry**: the entry's are still live, and each other one lies in memory that the runtime
owned at the entry or that was not data memory then (`LiveNew`). -/
def LiveSince (σ0 : RtState) (m0 : MachineData) (σ : RtState) : Prop :=
  (∀ b ∈ σ0.live, b ∈ σ.live) ∧ LiveNew σ0 m0 σ

omit [Kraken.Labels] in
/-- `LiveSince` across a step that keeps the entry's blocks live, each new block in such memory. -/
theorem LiveSince.step {σ0 : RtState} {m0 : MachineData} {σ σ' : RtState} (h : LiveSince σ0 m0 σ)
    (hk : ∀ b ∈ σ0.live, b ∈ σ.live → b ∈ σ'.live)
    (hn : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ x, InRange b.1 b.2 x → σ0.own x ∨ Unm m0 x) : LiveSince σ0 m0 σ' :=
  ⟨fun b hb => hk b hb (h.1 b hb), fun b hb h0 => (hn b hb).elim (fun h1 => h.2 b h1 h0) id⟩

omit [Kraken.Labels] in
/-- `LiveSince` where the live blocks are the same. -/
theorem LiveSince.eq {σ0 : RtState} {m0 : MachineData} {σ σ' : RtState} (h : LiveSince σ0 m0 σ)
    (he : σ'.live = σ.live) : LiveSince σ0 m0 σ' :=
  h.step (fun _ _ hb => he ▸ hb) fun _ hb => .inl (he ▸ hb)

omit [Kraken.Labels] in
/-- What holds of each byte of a block holds on its range. -/
theorem forall_range {P : BitVec 64 → Prop} {b : BitVec 64} {n : Nat} (hnw : NoWrap b n)
    (h : ∀ i < n, P (b + BitVec.ofNat 64 i)) : ∀ x, InRange b n x → P x := fun x hx => by
  rw [inRange_iff hnw] at hx
  obtain ⟨i, hi, rfl⟩ := addr_of_range hx.1 hx.2
  exact h i hi

/-- **A block the function allocated is none of the entry's live ones**: its bytes were the runtime's or not data memory
then. -/
theorem Blocks.not_old {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} (h : RtPre rt S σ0 m0)
    {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L) {x : BitVec 64 × Nat}
    (hx : x ∈ L) : x ∉ σ0.live := fun h0 => by
  obtain ⟨hpos, ⟨-, -, hs⟩, -⟩ := hB.2 x hx
  have hla := h.2.2.1
  rcases (hs 0 hpos).1 with h1 | h1
  · exact hla.1 x h0 0 hpos h1
  · have hm := (hla.2.2 x h0).1 0 hpos
    unfold Unm at h1
    rw [Option.isNone_iff_eq_none.mp h1] at hm
    cases hm

/-- **The state's facts**: the runtime at `σ`, the entry's data memory kept, the blocks `L` the function allocated,
the inputs as at the entry, the live blocks since the entry (`LiveSince`). -/
def StateB (σ : RtState) (L : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  RtAt rt σ0 m0 σ d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧ Blocks σ0 m0 σ d L ∧ InputsKept a m0 d.dmem ∧
    LiveSince σ0 m0 σ

/-- **What every cut `A` of part B carries**: the direction flag clear, the stack arguments' ghosts, the state's
facts, `A`'s regions `RegOk` and its own facts `Q`, for a runtime state `σ` and blocks `L`. -/
def BaseB (A : Cut2) (Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ArgsG g m0 ∧ ∃ σ L, StateB rt σ0 m0 a σ L d ∧ RegOk σ0 S m0 A entryB g L ∧ Q σ L g d

/-- **`BaseB` with more entry regions** `X` (from 7 on: the inputs' and the constants' bytes a cut reads through a
region); `BaseE [] A Q` is `BaseB A Q`. -/
def BaseE (X : List Nat) (A : Cut2)
    (Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ArgsG g m0 ∧ ∃ σ L, StateB rt σ0 m0 a σ L d ∧ RegOk σ0 S m0 A (entryB ++ X) g L ∧ Q σ L g d

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- An edge leaf writes within its ranges `limOf`. -/
theorem leafOk_edge_within {A B : Cut2} {lf : Leaf} {p : Nat} {σo : Option (List (Nat × Sym))}
    {wo : Option (List Write)} (hok : leafOk A (.edge B p σo wo) lf = true) :
    writesWithin lf.S (limOf lf.S) = true := by
  unfold leafOk edgeB edgeOk2 at hok
  simp only [Bool.and_eq_true] at hok
  exact hok.1.1.2.1.1.1.1.1.2

omit [Host] in
/-- A call leaf writes within its ranges `limOf`. -/
theorem leafOk_call_within {A : Cut2} {c : CallB} {lf : Leaf} (hok : leafOk A (.callTo c) lf = true) :
    writesWithin lf.S (limOf lf.S) = true := by
  unfold leafOk callB callOk2 at hok
  simp only [Bool.and_eq_true] at hok
  exact hok.1.1.1.2.1.1.1.1.1.1.1.1.1.2

/-- **The state's facts across a leaf** that writes `LimOk` ranges. -/
theorem StateB.leaf {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own)) {σ : RtState} {L : List (BitVec 64 × Nat)}
    {E : List Nat} (hreg : RegOk σ0 S m0 A E g L) (hs : StateB rt σ0 m0 a σ L st.data)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk A E lim = true) : StateB rt σ0 m0 a σ L st'.data := by
  obtain ⟨hrt, hk0, hB, hin, hls⟩ := hs
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  exact ⟨leaf_rt h hS hA hreg hrt hB hm hw hl, hk0.trans hk,
    hB.step (fun b hb => hb) (Kept.toRel hk) fun x hx i hi => ((hB.2 x hx).2.1.2.2 i hi).2,
    leaf_inputs h hS hA hreg hB hin hm hw hl, hls⟩

omit [Host] in
/-- A region of `rsF` under ghosts that agree below 31. -/
theorem rsF_regions {g g' : Nat → BitVec 64} (hg : ∀ j < 31, g' j = g j) {r : Nat} (hr : r < 7) :
    (rsF[r]?).map (fun p => (g' p.1, p.2)) = (rsF[r]?).map (fun p => (g p.1, p.2)) := by
  rw [rsF_eq]
  interval_cases r <;> simp [hg _ (by decide : (17 : Nat) < 31), hg _ (by decide : (5 : Nat) < 31),
    hg _ (by decide : (18 : Nat) < 31), hg _ (by decide : (19 : Nat) < 31), hg _ (by decide : (20 : Nat) < 31),
    hg _ (by decide : (21 : Nat) < 31), hg _ (by decide : (22 : Nat) < 31)]

/-- **`B`'s regions are `RegOk`** with the entry regions `entryB ++ X`: `rsF` under the ghosts below 31 of a cut `A`
at which the run is (the frame, the entry's bytes), then the entry's bytes (`X`) or regions within blocks of `L`. -/
theorem regOkE_of (h : BalanceInputs rt S σ0 a m0) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own)) {extA : List (Nat × Nat)} (hrsA : A.rs =
      rsF ++ extA)
    (hlabA : A.labels = labsF) {B : Cut2} {g' : Nat → BitVec 64} (hg : ∀ j < 31, g' j = g j)
    {ext : List (Nat × Nat)} (hrs : B.rs = rsF ++ ext) {L : List (BitVec 64 × Nat)} {X : List Nat}
    (hblk : ∀ r b n, 7 ≤ r → (B.regions g')[r]? = some (b, n) →
      (r ∈ X ∧ ∀ i < n, EntryByte σ0 S m0 (b + BitVec.ofNat 64 i)) ∨
        (r ∉ X ∧ ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2)) :
    RegOk σ0 S m0 B (entryB ++ X) g' L := by
  intro r b n hb
  rcases Nat.lt_or_ge r 7 with h7 | h7
  · have hl : r < rsF.length := by rw [rsF_eq]; exact h7
    have hbA : (A.regions g)[r]? = some (b, n) := by
      rw [Cut.regions_get, hrsA, List.getElem?_append_left hl, ← rsF_regions hg h7, ← List.getElem?_append_left hl,
        ← hrs, ← Cut.regions_get]
      exact hb
    rcases c0_reg h hA hrsA hlabA h7 hbA with h0 | ⟨h0, he⟩
    · exact .inl h0
    · exact .inr (.inl ⟨h0, List.mem_append_left _ (by simp only [entryB, List.mem_cons, List.not_mem_nil]; omega),
        he⟩)
  · have hnE : r ∉ entryB := by simp only [entryB, List.mem_cons, List.not_mem_nil, or_false]; omega
    rcases hblk r b n h7 hb with ⟨hx, he⟩ | ⟨hx, hl⟩
    · exact .inr (.inl ⟨by omega, List.mem_append_right _ hx, he⟩)
    · exact .inr (.inr ⟨by omega, fun hm => (List.mem_append.mp hm).elim hnE hx, hl⟩)

/-- **`B`'s regions are `RegOk`**: `rsF` under the ghosts below 31 of a cut `A` at which the run is (the frame, the
entry's bytes), then regions within blocks of `L`. -/
theorem regOkB_of (h : BalanceInputs rt S σ0 a m0) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own)) {extA : List (Nat × Nat)} (hrsA : A.rs =
      rsF ++ extA)
    (hlabA : A.labels = labsF) {B : Cut2} {g' : Nat → BitVec 64} (hg : ∀ j < 31, g' j = g j)
    {ext : List (Nat × Nat)} (hrs : B.rs = rsF ++ ext) {L : List (BitVec 64 × Nat)}
    (hblk : ∀ r b n, 7 ≤ r → (B.regions g')[r]? = some (b, n) →
      ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2) :
    RegOk σ0 S m0 B entryB g' L :=
  regOkE_of (X := []) h hA hrsA hlabA hg hrs fun r b n h7 hb => .inr ⟨List.not_mem_nil, hblk r b n h7 hb⟩

omit [Host] in
/-- A byte of a range within a block is one of the block's. -/
theorem sub_addr {x : BitVec 64 × Nat} (hnw : NoWrap x.1 x.2) {b : BitVec 64} {n : Nat} (h1 : x.1.toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ x.1.toNat + x.2) {i : Nat} (hi : i < n) :
    b + BitVec.ofNat 64 i = x.1 + BitVec.ofNat 64 (b.toNat - x.1.toNat + i) ∧ b.toNat - x.1.toNat + i < x.2 := by
  unfold NoWrap at hnw
  refine ⟨BitVec.eq_of_toNat_eq ?_, by omega⟩
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A byte of a cut's region below 7 or in `X`** is data memory at the entry and none of the runtime's then. -/
theorem old_byte (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {B : Cut2} {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} {X : List Nat} (hreg : RegOk σ0 S m0 B (entryB ++ X) g L) {r : Nat}
    (hr : r < 7 ∨ r ∈ X) {b : BitVec 64} {n : Nat} (hb : (B.regions g)[r]? = some (b, n)) :
    ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) := by
  intro i hi
  rcases hreg r b n hb with ⟨rfl, rfl, rfl⟩ | ⟨-, -, he⟩ | ⟨h0, hE, -⟩
  · obtain ⟨hm, hn, -⟩ := frame_entry h.toBalanceEntry hS hi
    exact ⟨hm, hn⟩
  · exact ⟨(he i hi).1, (he i hi).2.1⟩
  · refine absurd (hr.elim (fun hr => List.mem_append_left _ ?_) (List.mem_append_right _)) hE
    simp only [entryB, List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **A cut's regions from 7 on, new**: those of `X` the entry's bytes, mapped, not wrapping, not outer memory, not
born (`hX`); the others born, nonempty, within a block of `L` (`RegOk`); each apart from the others unless both are
read-only (`hap`, for those of `X` and for two blocks' regions). -/
theorem freshE (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} {σ : RtState} {L : List (BitVec 64 × Nat)} {X : List Nat}
    (hreg : RegOk σ0 S m0 B (entryB ++ X) g L)
    (hB : Blocks σ0 m0 σ d L) (hpos : ∀ q ∈ B.rs, 0 < q.2)
    (hborn : ∀ r, 7 ≤ r → r < B.rs.length → r ∉ X → r ∈ B.born)
    (hX : ∀ r ∈ X, 7 ≤ r ∧ r ∉ B.born ∧ ∀ b n, (B.regions g)[r]? = some (b, n) →
      Mapped d.dmem b n ∧ NoWrap b n ∧ ∀ i < n, ¬Quiet σ0 S a m0 (b + BitVec.ofNat 64 i))
    (hap : ∀ r r2 b n b2 n2, 7 ≤ r → r ≠ r2 → (r ∈ X ∨ (7 ≤ r2 ∧ r2 ∉ X)) → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) :
    Fresh2 m0 d (Quiet σ0 S a m0) B g 7 := by
  have hn_of : ∀ {r b n}, (B.regions g)[r]? = some (b, n) → 0 < n ∧ r < B.rs.length := fun {r b n} hb => by
    rw [Cut.regions_get] at hb
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hb
    simp only [Prod.mk.injEq] at he
    obtain ⟨hq', -⟩ := List.getElem?_eq_some_iff.mp hq
    exact ⟨he.2 ▸ hpos q (List.mem_of_getElem? hq), hq'⟩
  intro r hr b n hb
  have hn := hn_of hb
  by_cases hrX : r ∈ X
  · obtain ⟨-, hnb, hf⟩ := hX r hrX
    obtain ⟨hmap, hnw, hno⟩ := hf b n hb
    exact ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro => hap r r2 b n b2 n2 hr (Ne.symm hne) (.inl hrX) hb hb2 hro,
      fun _ => hno, fun hb' => absurd hb' hnb⟩
  obtain ⟨x, hx, h1, h2⟩ : ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2 := by
    rcases hreg r b n hb with ⟨h0, -⟩ | ⟨-, hE, -⟩ | ⟨-, -, hx⟩
    · omega
    · rcases List.mem_append.mp hE with hE | hE
      · simp only [entryB, List.mem_cons, List.not_mem_nil, or_false] at hE
        omega
      · exact absurd hE hrX
    · exact hx
  obtain ⟨-, ⟨hmap, hnw, hsrc⟩, -⟩ := hB.2 x hx
  have hnew : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨he, hj⟩ := sub_addr hnw h1 h2 hi
    rw [he]
    exact (hsrc _ hj).1
  refine ⟨fun i hi => ?_, by unfold NoWrap at hnw ⊢; omega, fun r2 b2 n2 hne hb2 hro => ?_,
    fun hnb => absurd (hborn r hr hn.2 hrX) hnb, fun _ i hi => (hnew i hi).imp .inl Option.isNone_iff_eq_none.mp⟩
  · obtain ⟨he, hj⟩ := sub_addr hnw h1 h2 hi
    rw [he]
    exact hmap _ hj
  · by_cases hold : r2 < 7 ∨ r2 ∈ X
    · exact LayoutTables.apart_of_new hn.1 hnew (hn_of hb2).1 (old_byte h hS hreg hold hb2)
    · exact hap r r2 b n b2 n2 hr (Ne.symm hne) (.inr ⟨by omega, fun h => hold (.inr h)⟩) hb hb2 hro

/-- **A cut's regions from 7 on, new**: each born, nonempty, within a block of `L` (`RegOk`), apart from the
others unless both are read-only (`hap` for two of them). -/
theorem freshB (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} {σ : RtState} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 B entryB g L)
    (hB : Blocks σ0 m0 σ d L) (hpos : ∀ q ∈ B.rs, 0 < q.2) (hborn : ∀ r, 7 ≤ r → r < B.rs.length → r ∈ B.born)
    (hap : ∀ r r2 b n b2 n2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) :
    Fresh2 m0 d (Quiet σ0 S a m0) B g 7 :=
  freshE (X := []) h hS hreg hB hpos (fun r h7 hr _ => hborn r h7 hr) (fun _ h => absurd h List.not_mem_nil)
    fun r r2 b n b2 n2 h7 hne hx hb hb2 hro =>
      hap r r2 b n b2 n2 h7 (hx.elim (fun h => absurd h List.not_mem_nil) (·.1)) hne hb hb2 hro

/-- **A frame slot `o(%rsp)` at `o + 8` of region 0, `o + 8` below `fsz` and `8` modulo `16`, is 16-aligned**: the
entry's RSP is `8` modulo `16`. -/
theorem alignFact_ok (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72)) {o : Nat} (ho : o % 16 = 8)
    (hof : o ≤ fsz) : ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := by
  obtain ⟨hS0, -⟩ := stack_facts h.toBalanceEntry
  have h16 : (rspOf m0).toNat % 16 = 8 := h.align
  have hfz : fsz = 2464 := rfl
  have hlo := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  show (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 15)).toNat < 1
  rw [LayoutTables.and15_toNat, Env.base_eq h0, BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
  omega

/-- **The frame's slots `alignF` are 16-aligned**: the entry's RSP is `8` modulo `16`. -/
theorem alignF_ok (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72)) :
    ∀ q ∈ alignF, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [alignF, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨o, ho, rfl⟩ := hq
  have ho' : o ≤ 1400 ∧ o % 16 = 8 := by
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact alignFact_ok h hS h0 ho'.2 (by show o ≤ 2464; omega)

omit [Host] in
/-- A leaf's `limB` writes that miss the regions `X` are `LimOk` with the entry regions `entryB ++ X`. -/
theorem limOkE_of {A : Cut2} {X : List Nat} {lim : List (Nat × Nat × Nat)} (h : limB A lim = true)
    (hx : lim.all (fun q => !X.contains q.1) = true) : LimOk A (entryB ++ X) lim = true := by
  refine List.all_eq_true.mpr fun q hq => ?_
  have h1 := List.all_eq_true.mp h q hq
  have h2 := List.all_eq_true.mp hx q hq
  rw [List.contains_append]
  revert h2
  cases X.contains q.1
  · intro _
    rw [Bool.or_false]
    exact h1
  · intro h2
    exact absurd h2 (by decide)

/-- **An edge**, with the entry regions `entryB ++ XA` at `A` and `entryB ++ XB` at `B`: a leaf that
`leafOk A (.edge B p)` checks (`p` at least 7, `7` by default) and that writes no region of `XA`, from `A` (its regions
`rsF` then others) with
`BaseE XA A Q`, is at `B` (its regions `rsF` then others, nonempty, those not in `XB` born) with `BaseE XB B Q'`,
given, on the state after the leaf with the same `σ` and `L`: `B`'s regions from 7 the entry's bytes (`XB`) or within
blocks of `L`; those of `XB` mapped, not wrapping, not outer memory, not born; each apart from the others unless both
are read-only (two blocks' regions, or one of `XB`); `B`'s aliases, its bounds past `alignF` and `Q'`. -/
theorem edge_stepE (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2} {XA XB : List Nat}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own))
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF)
    {ext : List (Nat × Nat)} (hrs : B.rs = rsF ++ ext) (hpos : B.rs.all (0 < ·.2) = true)
    (hborn : (List.range' 7 (B.rs.length - 7)).all (fun r => XB.contains r || B.born.contains r) = true)
    {bx : List (Sym × Nat)} (hbd : B.bounds = alignF ++ bx) {lf : Leaf} {σo : Option (List (Nat × Sym))}
    {wo : Option (List Write)} {p : Nat} (hok : leafOk A (.edge B p σo wo) lf = true)
    (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st')
    (hB : ∀ σ L, StateB rt σ0 m0 a σ L st'.data → RegOk σ0 S m0 A (entryB ++ XA) g L → Q σ L g st.data →
      (∀ r b n, 7 ≤ r → (B.regions (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)))[r]? = some (b, n) →
        (r ∈ XB ∧ ∀ i < n, EntryByte σ0 S m0 (b + BitVec.ofNat 64 i)) ∨
          (r ∉ XB ∧ ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2)) ∧
      (∀ r ∈ XB, 7 ≤ r ∧ r ∉ B.born ∧ ∀ b n,
        (B.regions (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)))[r]? = some (b, n) →
        Mapped st'.data.dmem b n ∧ NoWrap b n ∧ ∀ i < n, ¬Quiet σ0 S a m0 (b + BitVec.ofNat 64 i)) ∧
      (∀ r r2 b n b2 n2, 7 ≤ r → r ≠ r2 → (r ∈ XB ∨ (7 ≤ r2 ∧ r2 ∉ XB)) →
        (B.regions (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)))[r]? = some (b, n) →
        (B.regions (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)))[r2]? = some (b2, n2) →
        (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ bx, (q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data)).toNat < q.2) ∧
      Q' σ L (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data)
    (hp7 : 7 ≤ p := by decide) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B Q')
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hlim, hlow⟩ := leafOk_edge_low hok
  have hw := leafOk_edge_within hok
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hA.p
  have hm := hl.1
  have hs' := StateB.leaf h hS hA hreg hs hm hw (limOkE_of hlim hlimA)
  have hg : ∀ j < 31, gOf (sigmaOf A B lf.S) (A.envAt k g st.data) j = g j := fun j hj => gOf_low hlow _ hj
  obtain ⟨hblk, hX, hap, hal, hbd', hq'⟩ := hB σ L hs' hreg hq
  have hregB := regOkE_of h hA hrsA hlabA hg hrs hblk
  have h0 : (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (B.regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hg 17 (by decide), base17 hA]
  refine Balance.At2.edgeStep hA hok hl (fun r hr => freshE h hS hregB hs'.2.2.1 (fun q hq => by
      simpa using List.all_eq_true.mp hpos q hq)
    (fun r h7 hr hnx => by
      have := List.all_eq_true.mp hborn r (List.mem_range'_1.mpr ⟨h7, by omega⟩)
      simp only [Bool.or_eq_true] at this
      exact by simpa using this.resolve_left fun hc => hnx (by simpa using hc)) hX hap r (Nat.le_trans hp7 hr)) hal
    (fun q hq => by
      rw [hbd] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact alignF_ok h hS h0 q hq
      · exact hbd' q hq)
    (fun _ h => .inl (h.elim (fun h => h) .inr))
    ⟨hm.df.trans hdf, fun j hj => (hg _ (by omega)).trans (hargs j hj), σ, L, hs', hregB, hq'⟩

/-- **An edge of part B**: a leaf that `leafOk A (.edge B 7)` checks, from `A` (its regions `rsF` then blocks') with
`BaseB A Q`, is at `B` (its regions `rsF` then blocks', born, nonempty) with `BaseB B Q'`, given, on the state after
the leaf with the same `σ` and `L`: `B`'s regions from 7 within blocks of `L` and apart unless both are read-only,
`B`'s aliases, its bounds past `alignF` and `Q'`. -/
theorem edge_step (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st (rtRel σ0.own))
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF)
    {ext : List (Nat × Nat)} (hrs : B.rs = rsF ++ ext) (hpos : B.rs.all (0 < ·.2) = true)
    (hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true) {bx : List (Sym × Nat)}
    (hbd : B.bounds = alignF ++ bx) {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge B 7 σo wo) lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st')
    (hB : ∀ σ L, StateB rt σ0 m0 a σ L st'.data → RegOk σ0 S m0 A entryB g L → Q σ L g st.data →
      (∀ r b n, 7 ≤ r → (B.regions (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)))[r]? = some (b, n) →
        ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2) ∧
      (∀ r r2 b n b2 n2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 →
        (B.regions (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)))[r]? = some (b, n) →
        (B.regions (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)))[r2]? = some (b2, n2) →
        (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ bx, (q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data)).toNat < q.2) ∧
      Q' σ L (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B Q')
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' (rtRel σ0.own) :=
  edge_stepE (XA := []) (XB := []) h hS hA hrsA hlabA hrs hpos hborn hbd hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl fun σ L hs hreg hq => by
      obtain ⟨hblk, hap, hal, hbd', hq'⟩ := hB σ L hs hreg hq
      exact ⟨fun r b n h7 hb => .inr ⟨List.not_mem_nil, hblk r b n h7 hb⟩, fun r hr => absurd hr List.not_mem_nil,
        fun r r2 b n b2 n2 h7 hne hx hb hb2 hro =>
          hap r r2 b n b2 n2 h7 (hx.elim (fun h => absurd h List.not_mem_nil) (·.1)) hne hb hb2 hro,
        hal, hbd', hq'⟩

/-- **A byte of the frame** below the return address and its 8 bytes is on the entry's stack. -/
theorem frame_scr (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {o : Nat} (ho : o < fsz + 8) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hfz : fsz = 2464 := rfl
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by rw [hlf]; omega), hlf]
  omega

/-- **A call into the runtime from a cut whose gift is partly outside the cut's regions**, entered at the frame's
base with `Sr` bytes of stack: its effect, when the gift `G` lies in the call's ranges `clim` or in `Gx`, whose bytes
were the runtime's at the entry or not data memory and are none of the cut's regions'. The call may release the bytes
`Gr`, all of them in `Gx`. -/
theorem rt_call_eff_mix {Sr : Nat} (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H c P g st (rtRel σ0.own))
    (h0 : c.rs[0]? = some (17, fsz + 72)) {st1 : MachineState}
    (hd : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz) (hk1 : Kept st.data.dmem st1.data.dmem)
    {σ σ' : RtState} (hrt : RtAt rt σ0 m0 σ st1.data) {G Gr Gx : BitVec 64 → Prop} {d2 : MachineData}
    (hpost : RtPostGive rt Sr σ σ' G Gr st1.data d2) {clim : List (Nat × Nat × Nat)}
    (hG : ∀ p, G p → InLim (c.envAt k g st.data) clim p ∨ Gx p) (hGx : ∀ p, Gx p → σ0.own p ∨ Unm m0 p)
    (hrel : ∀ p, Gr p → Gx p) (hGr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? =
      some (b, n) →
      ∀ i < n, ¬Gx (b + BitVec.ofNat 64 i))
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (c.envAt k g st.data) (Quiet σ0 S a m0) m0 B g' p clim
      (fun q => σ.own q ∨ scratch st1.data Sr q ∨ Gx q ∨ (st1.data.dmem.get? q).isNone) st1.data d2 (rtRel σ0.own) := by
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  refine CallEff.of_rt_give hpost hk0 hrt.2.2 (fun q hq => .inl (.inl hq))
    (fun q hq => .inl (callee_out h.toBalanceEntry hSr hd hq)) hG (fun q hq => (hGx q hq).imp_left .inl)
    (fun q hq => ⟨hrel q hq, hGx q (hrel q hq)⟩)
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi hc => ?_
  obtain ⟨hno, hst⟩ := hreg r b n hr i hi
  rcases hc with hc | hc | hc
  · exact hno hc
  · obtain ⟨hs, hlt⟩ := scratch_below h.toBalanceEntry hSr hd hc
    rcases hst with rfl | hst
    · rw [region0 hA h0, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
      have hfz : fsz = 2464 := rfl
      rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hlt
      omega
    · exact hst hs
  · exact hGr r b n hr i hi hc

end

end

end ProverAsm.Bus.X64.Balance.Steps
