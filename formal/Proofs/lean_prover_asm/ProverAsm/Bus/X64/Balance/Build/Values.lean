module

public import ProverAsm.Bus.X64.Balance.Steps.Scan
public import ProverAsm.Transcript.X64Tier.Draw

/-!
# `prove_balance` from `β`'s draw to `push_terms`: the weights' and `β`'s values

`prove_balance` draws `w` (sixteen challenges) and `β` (the seventeenth), and `count_weights` builds the count
side's weights (`F192::ONE`, then zeros). From 871 on, side `s`'s weights are a block of 384 bytes in the frame's
`1888 + 64 s` array (ghost `1239 + 8 s`), its `β` the array's last three words (ghosts `1241 + 8 s` to
`1243 + 8 s`).

- `drawn`, `wtOf`, `betaOf`: the model's values, side `s`'s weight `i` and `β`;
- `WV`: every side's weights in its block, its `β` in its ghosts; `WQ a Q`: a cut's facts `Q` with `WV`;
- `WV.keep`: `WV` where memory agrees on the weights' blocks and the ghosts agree;
- `leaf_keepZ`: a leaf whose writes miss the bytes `Z`, in blocks of `L`, but in the frame keeps them.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open LeanVM.Parameters
open ProverAsm.Transcript.X64Tier (LimbsAt)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-! ## The values -/

/-- **Draw `i` of `prove_balance`'s seventeen**: `w[i]` below 16, `β` at 16. -/
def drawn (a : BalanceArgs) (i : Nat) : E := (sampledN a.ps.sponge 17).1.getD i 0

/-- **Side `s`'s weight `i`**: the drawn `w[i]` on the push and pull sides, `count_weights`' on the count side. -/
def wtOf (a : BalanceArgs) (s i : Nat) : E :=
  if s = 2 then ProverAsm.Model.Bus.Balance.countWeights.getD i 0 else drawn a i

/-- **Side `s`'s `β`**: the drawn `β` on the push and pull sides, `0` on the count side. -/
def betaOf (a : BalanceArgs) (s : Nat) : E := if s = 2 then 0 else drawn a 16

/-- **Side `s`'s sixteen weights** in the 384 bytes from `p`. -/
def WtsAt (a : BalanceArgs) (s : Nat) (d : DataMem) (p : BitVec 64) : Prop :=
  ∀ i < 16, BytesAt d (off p (24 * i)) (wtOf a s i).toBytes

/-- **Every side's weights and `β`**: side `s`'s weights in its block (ghost `1239 + 8 s`), its `β` in ghosts
`1241 + 8 s` to `1243 + 8 s`. -/
def WV (a : BalanceArgs) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ s < 3, WtsAt a s d (g (1239 + 8 * s)) ∧ LimbsAt (betaOf a s) g (1241 + 8 * s)

/-- **A cut's facts `Q` with the weights' and `β`'s values** (`WV`). -/
def WQ (a : BalanceArgs) (Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ L g d => Q σ L g d ∧ WV a g d.dmem

/-- **A cut's facts `Q` in side `s`'s blocks**: `WQ`, and the side's `β` copied to `1136(%rsp)` (ghosts 1142 to
1144). -/
def WQB (a : BalanceArgs) (s : Nat)
    (Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ L g d => WQ a Q σ L g d ∧ LimbsAt (betaOf a s) g 1142

/-- The ghosts `WV` reads: each side's weights' block and its `β`. -/
def wvG : List Nat := (List.range 3).flatMap fun s => [1239 + 8 * s, 1241 + 8 * s, 1242 + 8 * s, 1243 + 8 * s]

/-! ## Limbs and bytes -/

/-- A challenge's limbs in other ghosts that agree with them. -/
theorem LimbsAt.move {x : E} {g g' : Nat → BitVec 64} {v v' : Nat} (h : LimbsAt x g v)
    (he : ∀ k < 3, g' (v' + k) = g (v + k)) : LimbsAt x g' v' := fun k hk t ht => by
  rw [he k hk]; exact h k hk t ht

/-- **An element's bytes from its limbs' words**: memory holds the bytes of the ghosts `v` to `v + 2`. -/
theorem bytesAt_of_limbsAt {x : E} {g : Nat → BitVec 64} {v : Nat} (hx : LimbsAt x g v) {d : DataMem}
    {p : BitVec 64} (hm : ∀ k < 3, ∀ t < 8, d.get? (p + BitVec.ofNat 64 (8 * k + t)) = some (byteOf (g (v + k)) t)) :
    BytesAt d p x.toBytes := fun i hi => by
  have hl : x.toBytes.length = 24 := LayoutTables.E_toBytes_length x
  have hi' : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
  have e := hm (i / 8) (by omega) (i % 8) (by omega)
  rw [← hi', hx (i / 8) (by omega) (i % 8) (by omega), ← hi', List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some] at e
  exact e

/-- **An element's limbs from its bytes**: ghosts `v` to `v + 2` the words of `x`'s bytes at `p`. -/
theorem limbsAt_of_bytesAt {x : E} {d : DataMem} {p : BitVec 64} (hb : BytesAt d p x.toBytes)
    {g : Nat → BitVec 64} {v : Nat} (hg : ∀ k < 3, g (v + k) = word d (p + BitVec.ofNat 64 (8 * k))) :
    LimbsAt x g v :=
  ProverAsm.Transcript.X64Tier.limbsAt_of (fun i hi => by
    have hl : x.toBytes.length = 24 := LayoutTables.E_toBytes_length x
    rw [hb i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]) hg

/-- **`0`'s limbs**: three zero words. -/
theorem limbsAt_zero {g : Nat → BitVec 64} {v : Nat} (h : ∀ k < 3, g (v + k) = 0) : LimbsAt 0 g v :=
  fun k hk t ht => by
    rw [h k hk]
    revert t
    revert k
    decide +kernel

/-- **`count_weights`' limbs**: weight `i` the words `3 i` to `3 i + 2` of `1, 0, 0, …`. -/
theorem limbsAt_count : ∀ i < 16, LimbsAt (ProverAsm.Model.Bus.Balance.countWeights.getD i 0)
    (fun q => BitVec.ofNat 64 (if q = 0 then 1 else 0)) (3 * i) := by
  unfold LimbsAt
  decide +kernel

/-- The push and the pull sides' weights are the same. -/
theorem WtsAt.side {a : BalanceArgs} {s s' : Nat} {d : DataMem} {p : BitVec 64} (h : WtsAt a s d p) (hs : s ≠ 2)
    (hs' : s' ≠ 2) : WtsAt a s' d p := fun i hi => by
  have := h i hi
  simp only [wtOf, ite_eq_right hs] at this
  simp only [wtOf, ite_eq_right hs']
  exact this

/-- Bytes in memory that agrees on them. -/
theorem BytesAt.of_eq {d d' : DataMem} {p : BitVec 64} {bs : List UInt8} (h : BytesAt d p bs)
    (he : ∀ i < bs.length, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : BytesAt d' p bs :=
  fun i hi => by rw [he i hi]; exact h i hi

/-- Side `s`'s weights where memory agrees on their 384 bytes. -/
theorem WtsAt.keep {a : BalanceArgs} {s : Nat} {d d' : DataMem} {p : BitVec 64} (h : WtsAt a s d p)
    (he : ∀ i < 384, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : WtsAt a s d' p :=
  fun i hi => BytesAt.of_eq (h i hi) fun j hj => by
    rw [LayoutTables.E_toBytes_length] at hj
    simp only [off]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact he _ (by omega)

/-- **`WV` where memory agrees on the weights' blocks** and the ghosts agree on `wvG`. -/
theorem WV.keep {a : BalanceArgs} {g g' : Nat → BitVec 64} {d d' : DataMem} (h : WV a g d)
    (hg : ∀ j ∈ wvG, g' j = g j)
    (he : ∀ s < 3, ∀ i < 384, d'.get? (g (1239 + 8 * s) + BitVec.ofNat 64 i) =
      d.get? (g (1239 + 8 * s) + BitVec.ofNat 64 i)) : WV a g' d' := by
  intro s hs
  have hm : ∀ j ∈ [1239 + 8 * s, 1241 + 8 * s, 1242 + 8 * s, 1243 + 8 * s], j ∈ wvG := fun j hj =>
    List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, hj⟩
  obtain ⟨hw, hb⟩ := h s hs
  refine ⟨?_, LimbsAt.move hb fun k hk => hg _ (hm _ (by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega))⟩
  rw [hg _ (hm _ List.mem_cons_self)]
  exact WtsAt.keep hw (he s hs)

/-! ## What a leaf keeps -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A leaf keeps the bytes `Z`** of blocks of `L` that its writes miss but in the frame: a frame byte is on the
entry's stack, no block's. -/
theorem leaf_keepZ (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    {E : List Nat} {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A E g L)
    (hB : Blocks σ0 m0 σ d L) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimOk A E lim = true)
    {Z : BitVec 64 → Prop} (hZ : ∀ p, Z p → InBlk L p)
    (hnz : ∀ q ∈ lim, q.1 = 0 ∨ ∀ p, Z p → ¬InLim (A.envAt k g st.data) [q] p) :
    ∀ p, Z p → st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp =>
  hm.sameOutside_within hA.wf hw p fun ⟨q, hq, hrest⟩ => by
    have hin : InLim (A.envAt k g st.data) [q] p := ⟨q, List.mem_singleton_self _, hrest⟩
    rcases hnz q hq with h0 | hn
    · obtain ⟨b, sz, hb', h1, h2⟩ := hrest
      have hb'' : (A.regions g)[0]? = some (b, sz) := by rw [← h0]; exact hb'
      rcases hreg 0 b sz hb'' with ⟨-, rfl, rfl⟩ | ⟨h00, -⟩ | ⟨h00, -⟩
      · have hfz : fsz = 2464 := rfl
        have hle : q.2.2 ≤ 2416 := by
          have := List.all_eq_true.mp hl q hq
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
          rcases this.1 with ⟨-, hle⟩ | ⟨hne, -⟩
          · exact hle
          · exact absurd h0 (by simpa using hne)
        obtain ⟨hS0, hS1⟩ := stack_facts h
        have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
        have hsr : scratchRet m0 S p := by
          rw [toNat_sub_ofNat (by omega)] at h1 h2
          unfold scratchRet
          rw [inRange_iff (by rw [hlo]; omega), hlo]
          omega
        exact not_src (stack_entry h hsr).1 (stack_entry h hsr).2 (blk_byte hB (hZ p hp)).1
      · exact absurd rfl h00
      · exact absurd rfl h00
    · exact hn p hp hin

/-- **A frame-only leaf keeps the bytes of blocks of `L`.** -/
theorem leaf_keepB (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    {E : List Nat} {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A E g L)
    (hB : Blocks σ0 m0 σ d L) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf Sy) = true) (hl : LimOk A E (limOf Sy) = true)
    (hfo : (limOf Sy).all (·.1 == 0) = true) :
    ∀ p, InBlk L p → st'.data.dmem.get? p = st.data.dmem.get? p :=
  leaf_keepZ h hS hA hreg hB hm hw hl (fun _ hp => hp) fun q hq =>
    .inl (by simpa using List.all_eq_true.mp hfo q hq)

end

/-- **The weights' blocks' bytes are blocks' bytes**: each side's weights' block a block of `L`. -/
theorem wts_inBlk {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)}
    (hB : Blocks σ0 m0 σ d L) {g : Nat → BitVec 64} (hW : ∀ s < 3, (g (1239 + 8 * s), 384) ∈ L) {s : Nat}
    (hs : s < 3) {i : Nat} (hi : i < 384) : InBlk L (g (1239 + 8 * s) + BitVec.ofNat 64 i) :=
  inBlk_of (hW s hs) (hB.2 _ (hW s hs)).2.1.2.1 hi

/-- Side `s`'s weights where memory agrees on the bytes of blocks of `L`, their block among them. -/
theorem WtsAt.keepL {a : BalanceArgs} {s : Nat} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d0 : MachineData}
    {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d0 L) {d d' : DataMem} {p : BitVec 64} (h : WtsAt a s d p)
    (hx : (p, 384) ∈ L) (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : WtsAt a s d' p :=
  h.keep fun _ hi => hk _ (inBlk_of hx (hB.2 _ hx).2.1.2.1 hi)

/-- **`WV` where memory agrees on the bytes of blocks of `L`**, the weights' blocks among them. -/
theorem WV.keepL {a : BalanceArgs} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d0 : MachineData}
    {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d0 L) {g g' : Nat → BitVec 64} {d d' : DataMem}
    (h : WV a g d) (hW : ∀ s < 3, (g (1239 + 8 * s), 384) ∈ L) (hg : ∀ j ∈ wvG, g' j = g j)
    (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : WV a g' d' :=
  h.keep hg fun _ hs _ hi => hk _ (wts_inBlk hB hW hs hi)

/-- **`WV` across a write of `n` bytes from `dst`** apart from the weights' blocks: memory agrees on the bytes of
blocks of `L` outside the write. -/
theorem WV.keepW {a : BalanceArgs} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d0 : MachineData}
    {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d0 L) {g g' : Nat → BitVec 64} {d d' : DataMem}
    (h : WV a g d) (hW : ∀ s < 3, (g (1239 + 8 * s), 384) ∈ L) (hg : ∀ j ∈ wvG, g' j = g j)
    {dst : BitVec 64} {n : Nat} (hnw : NoWrap dst n) (hap : ∀ s < 3, Apart dst n (g (1239 + 8 * s)) 384)
    (hk : ∀ q, InBlk L q → ¬InRange dst n q → d'.get? q = d.get? q) : WV a g' d' :=
  h.keep hg fun s hs _ hi => hk _ (wts_inBlk hB hW hs hi)
    (ProverAsm.Bus.X64.Balance.not_inRange_of_apart (hap s hs) hnw (hB.2 _ (hW s hs)).2.1.2.1
      (ProverAsm.Transcript.X64Tier.inRange_add _ hi))


section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **`WV` across an edge leaf** whose writes miss the weights' blocks but in the frame, from a cut whose blocks
`L` hold the weights' blocks, its ghosts `wvG` kept. -/
theorem WV.edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    {XA : List Nat} {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)}
    (hreg : RegOk σ0 S m0 A (entryB ++ XA) g L) (hB : Blocks σ0 m0 σ d L) {lf : Leaf} {p : Nat}
    {σo : Option (List (Nat × Sym))} {wo : Option (List Write)} (hok : leafOk A (.edge B p σo wo) lf = true)
    (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true) (hl : lf.Holds (A.envAt k g st.data) k st')
    (hZ : ∀ q ∈ limOf lf.S, q.1 = 0 ∨ ∀ s < 3, ∀ i < 384,
      ¬InLim (A.envAt k g st.data) [q] (g (1239 + 8 * s) + BitVec.ofNat 64 i))
    (hW : ∀ s < 3, (g (1239 + 8 * s), 384) ∈ L) (hkw : ∀ j ∈ wvG, g' j = g j) (hv : WV a g st.data.dmem) :
    WV a g' st'.data.dmem :=
  hv.keep hkw fun s hs i hi => leaf_keepZ h hS hA hreg hB hl.1 (leafOk_edge_within hok)
    (limOkE_of (leafOk_edge_low hok).1 hlimA) (Z := fun p => ∃ s < 3, ∃ i < 384, p = g (1239 + 8 * s) + BitVec.ofNat 64 i)
    (fun _ ⟨_, hs, _, hi, he⟩ => he ▸ wts_inBlk hB hW hs hi)
    (fun q hq => (hZ q hq).imp_right fun hn _ ⟨s, hs, i, hi, he⟩ => he ▸ hn s hs i hi) _ ⟨s, hs, i, hi, rfl⟩

omit [Host] in
/-- A frame-only leaf's writes miss the weights' blocks but in the frame. -/
theorem frameOnly_z {lf : Leaf} {env : Env} {g : Nat → BitVec 64} (hfo : (limOf lf.S).all (·.1 == 0) = true) :
    ∀ q ∈ limOf lf.S, q.1 = 0 ∨ ∀ s < 3, ∀ i < 384, ¬InLim env [q] (g (1239 + 8 * s) + BitVec.ofNat 64 i) :=
  fun q hq => .inl (by simpa using List.all_eq_true.mp hfo q hq)

/-- **`WQ` across an edge**: an edge `F` from `A` (facts `Q`) to `B` (facts `Q'`) whose leaf's writes miss the
weights' blocks but in the frame (`hZ`, given the cut's facts), the ghosts `wvG` kept, from a cut whose facts `Q`
hold the weights' blocks among the blocks, carries `WV`. -/
theorem At2.wq (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2} {XA XB : List Nat}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQ a Q)) g st)
    (F : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st →
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B Q') g' st')
    (hQW : ∀ σ L g d, Q σ L g d → ∀ s < 3, (g (1239 + 8 * s), 384) ∈ L)
    {lf : Leaf} {p : Nat} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge B p σo wo) lf = true) (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true)
    (hl : lf.Holds (A.envAt k g st.data) k st')
    (hZ : ∀ σ L, StateB rt σ0 m0 a σ L st.data → RegOk σ0 S m0 A (entryB ++ XA) g L → Q σ L g st.data →
      ∀ q ∈ limOf lf.S, q.1 = 0 ∨
      ∀ s < 3, ∀ i < 384, ¬InLim (A.envAt k g st.data) [q] (g (1239 + 8 * s) + BitVec.ofNat 64 i))
    (hkw : ∀ j ∈ wvG, g' j = g j) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQ a Q')) g' st' := by
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq, hwv⟩ := hA.p
  have hB := F { hA with p := ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ }
  obtain ⟨d1, d2, σ', L', s1, s2, s3⟩ := hB.p
  exact { hB with p := ⟨d1, d2, σ', L', s1, s2, s3,
    WV.edge h hS hA hreg hs.2.2.1 hok hlimA hl (hZ σ L hs hreg hq) (hQW σ L g st.data hq) hkw hwv⟩ }

/-- **`WQ` across an edge whose leaf writes only the frame.** -/
theorem At2.wqF (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2} {XA XB : List Nat}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQ a Q)) g st)
    (F : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st →
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B Q') g' st')
    (hQW : ∀ σ L g d, Q σ L g d → ∀ s < 3, (g (1239 + 8 * s), 384) ∈ L)
    {lf : Leaf} {p : Nat} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge B p σo wo) lf = true) (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true)
    (hl : lf.Holds (A.envAt k g st.data) k st') (hfo : (limOf lf.S).all (·.1 == 0) = true)
    (hkw : ∀ j ∈ wvG, g' j = g j) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQ a Q')) g' st' :=
  At2.wq h hS hA F hQW hok hlimA hl (fun _ _ _ _ _ => frameOnly_z hfo) hkw

/-- **`WV` across a call leaf** that writes only the frame, then a call that keeps the bytes of the blocks `L`
(the weights' blocks among them), the ghosts `wvG` kept. -/
theorem WV.call (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st st1 : MachineState} {d2 : DataMem}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st) {XA : List Nat} {σ : RtState} {d : MachineData}
    {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A (entryB ++ XA) g L) (hB : Blocks σ0 m0 σ d L) {lf : Leaf}
    {c : CallB} (hok : leafOk A (.callTo c) lf = true)
    (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true) (hl : lf.Holds (A.envAt k g st.data) k st1)
    (hfo : (limOf lf.S).all (·.1 == 0) = true) (hW : ∀ s < 3, (g (1239 + 8 * s), 384) ∈ L)
    (hkw : ∀ j ∈ wvG, g' j = g j) (hkeep : ∀ q, InBlk L q → d2.get? q = st1.data.dmem.get? q)
    (hv : WV a g st.data.dmem) : WV a g' d2 := by
  have hW' : ∀ s < 3, (g' (1239 + 8 * s), 384) ∈ L := fun s hs => by
    rw [hkw _ (List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_cons_self⟩)]
    exact hW s hs
  exact (hv.keepL hB hW hkw (leaf_keepB h hS hA hreg hB hl.1 (leafOk_call_within hok)
    (limOkE_of (leafOk_call_low hok).1 hlimA) hfo)).keepL hB hW' (fun _ _ => rfl) hkeep

/-- `BaseE` with `WQ` is `BaseE` with the facts and `WV`. -/
theorem At2.unwq {A : Cut2} {XA : List Nat}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQ a Q)) g st) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st ∧
      WV a g st.data.dmem := by
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq, hwv⟩ := hA.p
  exact ⟨{ hA with p := ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ }, hwv⟩

/-- **`WQB` from `WQ`** and the side's `β` in ghosts 1142 to 1144. -/
theorem At2.wqb {B : Cut2} {XB : List Nat} {s : Nat}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hB : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQ a Q)) g st)
    (hβ : LimbsAt (betaOf a s) g 1142) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQB a s Q)) g st := by
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hB.p
  exact { hB with p := ⟨hdf, hargs, σ, L, hs, hreg, hq, hβ⟩ }

/-- `WQB` is `WQ` and the side's `β`. -/
theorem At2.unwqb {A : Cut2} {XA : List Nat} {s : Nat}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQB a s Q)) g st) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQ a Q)) g st ∧
      LimbsAt (betaOf a s) g 1142 := by
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq, hβ⟩ := hA.p
  exact ⟨{ hA with p := ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ }, hβ⟩

omit [Host] in
/-- A challenge's limbs in three other ghosts that agree with them. -/
theorem LimbsAt.of3 {x : E} {g g' : Nat → BitVec 64} {v w : Nat} (h : LimbsAt x g w)
    (h0 : g' v = g w) (h1 : g' (v + 1) = g (w + 1)) (h2 : g' (v + 2) = g (w + 2)) : LimbsAt x g' v :=
  LimbsAt.move h fun kk hk => by
    rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
end

end

end ProverAsm.Bus.X64.Balance.Steps
